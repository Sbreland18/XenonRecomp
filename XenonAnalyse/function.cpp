#include "function.h"
#include <disasm.h>
#include <vector>
#include <bit>
#include <algorithm>
#include <cassert>
#include <byteswap.h>

size_t Function::SearchBlock(size_t address) const
{
    if (address < base)
    {
        return -1;
    }

    for (size_t i = 0; i < blocks.size(); i++)
    {
        const auto& block = blocks[i];
        const auto begin = base + block.base;
        const auto end = begin + block.size;

        if (begin != end)
        {
            if (address >= begin && address < end)
            {
                return i;
            }
        }
        else // fresh block
        {
            if (address == begin)
            {
                return i;
            }
        }
    }

    return -1;
}

Function Function::Analyze(const void* code, size_t size, size_t base, const JumpTableMap* jumpTables)
{
    Function fn{ base, 0 };

    if (*((uint32_t*)code + 1) == 0x04000048) // shifted ptr tail call
    {
        fn.size = 0x8;
        return fn;
    }

    auto& blocks = fn.blocks;
    blocks.reserve(8);
    blocks.emplace_back();

    const auto* data = (uint32_t*)code;
    const auto* dataStart = data;
    const auto* dataEnd = (uint32_t*)((uint8_t*)code + size);
    std::vector<size_t> blockStack{};
    blockStack.reserve(32);
    blockStack.emplace_back();

    #define RESTORE_DATA() if (!blockStack.empty()) data = (dataStart + ((blocks[blockStack.back()].base + blocks[blockStack.back()].size) / sizeof(*data))) - 1; // continue adds one

    // TODO: Branch fallthrough
    for (; data <= dataEnd ; ++data)
    {
        const size_t addr = base + ((data - dataStart) * sizeof(*data));
        if (blockStack.empty())
        {
            break; // it's hideover
        }

        auto& curBlock = blocks[blockStack.back()];
        DEBUG(const auto blockBase = curBlock.base);
        const uint32_t instruction = ByteSwap(*data);

        const uint32_t op = PPC_OP(instruction);
        const uint32_t xop = PPC_XOP(instruction);
        const uint32_t isLink = PPC_BL(instruction); // call

        ppc_insn insn;
        ppc::Disassemble(data, addr, insn);

        // Sanity check
        assert(addr == base + curBlock.base  + curBlock.size);
        if (curBlock.projectedSize != -1 && curBlock.size >= curBlock.projectedSize) // fallthrough
        {
            blockStack.pop_back();
            RESTORE_DATA();
            continue;
        }

        curBlock.size += 4;
        if (op == PPC_OP_BC) // conditional branches all originate from one opcode, thanks RISC
        {
            if (isLink) // just a conditional call, nothing to see here
            {
                continue;
            }

            // TODO: carry projections over to false
            curBlock.projectedSize = -1;
            blockStack.pop_back();

            // TODO: Handle absolute branches?
            assert(!PPC_BA(instruction));
            const size_t branchDest = addr + PPC_BD(instruction);

            // true/false paths
            // left block: false case
            // right block: true case
            const size_t lBase = (addr - base) + 4;
            const size_t rBase = (addr + PPC_BD(instruction)) - base;

            // these will be -1 if it's our first time seeing these blocks
            auto lBlock = fn.SearchBlock(base + lBase);

            if (lBlock == -1)
            {
                // A branch to the next instruction (`bne +4` after a chain of bdzf) has no false
                // path to bound: both ways continue here, so the block runs on as usual.
                blocks.emplace_back(lBase, 0).projectedSize = rBase == lBase ? size_t(-1) : rBase - lBase;
                lBlock = blocks.size() - 1;

                // push this first, this gets overriden by the true case as it'd be further away
                DEBUG(blocks[lBlock].parent = blockBase);
                blockStack.emplace_back(lBlock);
            }

            size_t rBlock = fn.SearchBlock(base + rBase);
            // A conditional branch below base leaves the function (as the unconditional b
            // path treats it). SearchBlock never finds an address below base, so following it
            // pushed the same block forever (Condemned 2: bgt at 0x8255A894 from 0x8255A948).
            if (rBlock == -1 && branchDest >= base)
            {
                blocks.emplace_back(branchDest - base, 0);
                rBlock = blocks.size() - 1;

                DEBUG(blocks[rBlock].parent = blockBase);
                blockStack.emplace_back(rBlock);
            }

            RESTORE_DATA();
        }
        else if (op == PPC_OP_B || instruction == 0 || (op == PPC_OP_CTR && (xop == 16 || xop == 528))) // b, blr, end padding
        {
            if (!isLink)
            {
                blockStack.pop_back();

                if (op == PPC_OP_B)
                {
                    assert(!PPC_BA(instruction));
                    const size_t branchDest = addr + PPC_BI(instruction);

                    const size_t branchBase = branchDest - base;
                    const size_t branchBlock = fn.SearchBlock(branchDest);

                    if (branchDest < base)
                    {
                        // Branches before base are just tail calls, no need to chase after those
                        RESTORE_DATA();
                        continue;
                    }

                    // carry over our projection if blocks are next to each other
                    const bool isContinuous = branchBase == curBlock.base + curBlock.size;
                    size_t sizeProjection = (size_t)-1;

                    if (curBlock.projectedSize != -1 && isContinuous)
                    {
                        sizeProjection = curBlock.projectedSize - curBlock.size;
                    }

                    if (branchBlock == -1)
                    {
                        blocks.emplace_back(branchBase, 0, sizeProjection);

                        blockStack.emplace_back(blocks.size() - 1);
                        
                        DEBUG(blocks.back().parent = blockBase);
                        RESTORE_DATA();
                        continue;
                    }
                }
                else if (op == PPC_OP_CTR)
                {
                    // BO 0x10 ignores the condition bit and BO 0x04 ignores (does not decrement)
                    // the counter: only with both set is it an unconditional blr/bctr. Checking
                    // 0x10 alone took bdzlr/bdnzlr (BO 0x12/0x10/0x1A/0x18) for a plain blr and
                    // ended the function there, dropping the code after it.
                    const bool conditional = (PPC_BO(instruction) & 0x14) != 0x14;

                    // bctr dispatching a known jump table: continue at each case label
                    // that lies inside the analyzed range.
                    if (!conditional && xop == 528 && jumpTables != nullptr)
                    {
                        auto table = jumpTables->find(addr);
                        if (table != jumpTables->end())
                        {
                            // The table data often sits inline right after the bctr, before
                            // the first case block. Cover it with a data-only block (not
                            // traversed) so the discontinuity pass below keeps the case blocks.
                            size_t firstLabel = SIZE_MAX;
                            for (const uint32_t label : table->second)
                            {
                                if (label > addr && label < base + size)
                                    firstLabel = std::min<size_t>(firstLabel, label);
                            }

                            if (firstLabel != SIZE_MAX && firstLabel > addr + 4 && fn.SearchBlock(addr + 4) == -1)
                                blocks.emplace_back(addr + 4 - base, firstLabel - (addr + 4));

                            for (const uint32_t label : table->second)
                            {
                                if (label < base || label >= base + size || (label & 3) != 0)
                                    continue;

                                if (fn.SearchBlock(label) == -1)
                                {
                                    blocks.emplace_back(label - base, 0);
                                    DEBUG(blocks.back().parent = blockBase);
                                    blockStack.emplace_back(blocks.size() - 1);
                                }
                            }
                        }
                    }

                    if (conditional)
                    {
                        // right block's just going to return
                        const size_t lBase = (addr - base) + 4;
                        size_t lBlock = fn.SearchBlock(base + lBase); // SearchBlock takes an address
                        if (lBlock == -1)
                        {
                            blocks.emplace_back(lBase, 0);
                            lBlock = blocks.size() - 1;

                            DEBUG(blocks[lBlock].parent = blockBase);
                            blockStack.emplace_back(lBlock);
                            RESTORE_DATA();
                            continue;
                        }
                    }
                }

                RESTORE_DATA();
            }
        }
        else if (insn.opcode == nullptr)
        {
            blockStack.pop_back();
            RESTORE_DATA();
        }
    }

    // Sort and invalidate discontinuous blocks
    if (blocks.size() > 1)
    {
        std::sort(blocks.begin(), blocks.end(), [](const Block& a, const Block& b)
        {
            return a.base < b.base;
        });

        size_t discontinuity = -1;
        for (size_t i = 0; i < blocks.size() - 1; i++)
        {
            if (blocks[i].base + blocks[i].size >= blocks[i + 1].base)
            {
                continue;
            }

            // Unoptimised code (Condemned 2's zlib, switch epilogues) puts an unreachable
            // `b <exit>` after each block. A gap made only of unconditional, non-linking,
            // relative branches is dead code inside the function, not its end: cover it so the
            // blocks after it are kept.
            {
                const size_t gapBegin = blocks[i].base + blocks[i].size;
                const size_t gapEnd = blocks[i + 1].base;
                bool deadBranches = (gapEnd - gapBegin) % 4 == 0 && gapEnd <= size;
                for (size_t off = gapBegin; deadBranches && off < gapEnd; off += 4)
                {
                    const uint32_t gapInsn = ByteSwap(dataStart[off / sizeof(*dataStart)]);
                    deadBranches = PPC_OP(gapInsn) == PPC_OP_B && !PPC_BL(gapInsn) && !PPC_BA(gapInsn);
                }
                // A short gap (at most two instructions, e.g. an unreachable `li r3,0` before a
                // shared `blr`) is also dead when an unconditional branch earlier in the
                // function jumps over it to the block that follows.
                // The gap itself must hold no branch: a gap ending in `b` is a separate entry
                // point (Condemned 2's paired this-adjust thunks `addi r3,r3,-N; b f`, reached
                // only through vtables), not dead code.
                bool gapHasBranch = false;
                for (size_t off = gapBegin; off < gapEnd && gapEnd <= size; off += 4)
                {
                    const uint32_t gapOp = PPC_OP(ByteSwap(dataStart[off / sizeof(*dataStart)]));
                    gapHasBranch |= gapOp == PPC_OP_B || gapOp == PPC_OP_BC || gapOp == PPC_OP_CTR;
                }
                if (!deadBranches && !gapHasBranch && gapEnd - gapBegin <= 8 && gapEnd <= size)
                {
                    for (size_t off = 0; off < gapBegin; off += 4)
                    {
                        const uint32_t prior = ByteSwap(dataStart[off / sizeof(*dataStart)]);
                        if (PPC_OP(prior) == PPC_OP_B && !PPC_BL(prior) && !PPC_BA(prior) &&
                            off + int32_t(PPC_BI(prior)) == gapEnd)
                        {
                            deadBranches = true;
                            break;
                        }
                    }
                }
                if (deadBranches)
                {
                    blocks[i].size = gapEnd - blocks[i].base;
                    continue;
                }
            }

            discontinuity = i + 1;
            break;
        }

        if (discontinuity != -1)
        {
            blocks.erase(blocks.begin() + discontinuity, blocks.end());
        }
    }

    fn.size = 0;
    for (const auto& block : blocks)
    {
        // pick the block furthest away
        fn.size = std::max(fn.size, block.base + block.size);
    }
    return fn;
}
