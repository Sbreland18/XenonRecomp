#include <algorithm>
#include <cassert>
#include <iterator>
#include <file.h>
#include <disasm.h>
#include <image.h>
#include <xbox.h>
#include <fmt/core.h>
#include "function.h"

#define SWITCH_ABSOLUTE 0
#define SWITCH_COMPUTED 1
#define SWITCH_BYTEOFFSET 2
#define SWITCH_SHORTOFFSET 3

struct SwitchTable
{
    std::vector<size_t> labels{};
    size_t base{};
    size_t defaultLabel{};
    uint32_t r{};
    uint32_t type{};
};

// A table jump, found by following the register that `mtctr` loads back to its definitions, not by
// the order of its instructions: compilers schedule them differently (lis/addi/rlwinm/lwzx, or
// lis/rlwinm/addi/lwzx with nops in between) and reuse r12 for both halves of the address.
//   absolute:     ctr = table[index]                       (lwzx of index << 2)
//   computed:     ctr = base + (byte table[index] << n)    (rlwinm of lbzx)
//   byte offset:  ctr = base + byte table[index]           (lbzx)
//   short offset: ctr = base + halfword table[index]       (lhzx of index << 1)
struct JumpScanner
{
    static constexpr size_t MaxDistance = 32; // instructions from the jump back to a definition
    static constexpr size_t MaxBoundDistance = 32;

    const uint32_t* code;
    size_t count;
    size_t address;
    size_t first = 0; // the earliest instruction of the sequence

    uint32_t Word(size_t i) const { return ByteSwap(code[i]); }
    static uint32_t Op(uint32_t w) { return w >> 26; }
    static uint32_t Xop(uint32_t w) { return (w >> 1) & 0x3FF; }
    static uint32_t D(uint32_t w) { return (w >> 21) & 31; }
    static uint32_t A(uint32_t w) { return (w >> 16) & 31; }
    static uint32_t B(uint32_t w) { return (w >> 11) & 31; }

    static bool IsBranch(uint32_t w)
    {
        return Op(w) == 16 || Op(w) == 18 || (Op(w) == 19 && (Xop(w) == 16 || Xop(w) == 528));
    }

    // The general register an instruction writes, or -1. Only the forms that can sit in a jump
    // sequence matter; anything else that names the register ends the search in Definition().
    static int Target(uint32_t w)
    {
        switch (Op(w))
        {
        case 7: case 8: case 12: case 13: case 14: case 15: // mulli, subfic, addic(.), addi, addis
        case 32: case 33: case 34: case 35: case 40: case 41: case 42: case 43: case 58:
            return D(w);
        case 20: case 21: case 23: case 24: case 25: case 26: case 27: case 28: case 29: case 30:
            return w == 0x60000000 ? -1 : int(A(w));
        case 31:
            switch (Xop(w))
            {
            case 0: case 4: case 32: case 467: case 144: // compares, traps, mtspr, mtcrf
            case 149: case 151: case 183: case 181: case 215: case 247: case 407: case 439: case 662: case 918: // stores
            case 535: case 567: case 599: case 631: case 663: case 695: case 727: case 759: case 983: // floating point
                return -1;
            case 24: case 26: case 27: case 28: case 58: case 60: case 124: case 284: case 316: case 412: case 444: case 476:
            case 536: case 539: case 792: case 794: case 824: case 826: case 827: case 922: case 954: case 986: // rA forms
                return A(w);
            default:
                return D(w);
            }
        }
        return -1;
    }

    // Index of the instruction before `at` that sets `reg`, within the block that ends in the jump.
    bool Definition(uint32_t reg, size_t at, size_t& found)
    {
        for (size_t i = at; i-- > 0 && at - i <= MaxDistance;)
        {
            const uint32_t w = Word(i);
            if (IsBranch(w))
                return false;
            if (Target(w) == int(reg))
            {
                found = i;
                first = (std::min)(first, i); // windows.h defines a min macro
                return true;
            }
        }
        return false;
    }

    // `reg` as a constant made by lis + addi.
    bool Constant(uint32_t reg, size_t at, uint32_t& value)
    {
        size_t i, j;
        if (!Definition(reg, at, i) || Op(Word(i)) != 14 || A(Word(i)) == 0)
            return false;
        const uint32_t addi = Word(i);
        if (!Definition(A(addi), i, j) || Op(Word(j)) != 15 || A(Word(j)) != 0)
            return false;
        value = (Word(j) << 16) + uint32_t(int32_t(int16_t(addi)));
        return true;
    }

    // `reg` as rlwinm rA,rS,shift,x,31-shift: returns rS and the shift. The whole register is
    // shifted for a 32-bit index; a narrower mask (extracted bits) is not a plain index.
    bool Shifted(uint32_t reg, size_t at, uint32_t& source, uint32_t& shift, size_t& i)
    {
        if (!Definition(reg, at, i) || Op(Word(i)) != 21)
            return false;
        const uint32_t w = Word(i);
        shift = B(w);
        source = D(w);
        return ((w >> 1) & 31) == 31 - shift;
    }

    struct Jump
    {
        uint32_t type, table, base, shift, index;
    };

    // One operand is the constant table address, the other the scaled index.
    bool Load(uint32_t w, size_t at, uint32_t scale, uint32_t& table, uint32_t& index)
    {
        for (const auto& [a, b] : { std::pair(A(w), B(w)), std::pair(B(w), A(w)) })
        {
            const size_t saved = first;
            uint32_t shift = 0;
            size_t i;
            if (Constant(a, at, table))
            {
                if (scale == 0)
                {
                    index = b;
                    return true;
                }
                if (Shifted(b, at, index, shift, i) && shift == scale)
                    return true;
            }
            first = saved;
        }
        return false;
    }

    bool Match(size_t bctr, Jump& jump)
    {
        first = bctr;
        size_t mtctr = bctr;
        do
        {
            if (mtctr == 0 || bctr - mtctr > 8 || IsBranch(Word(mtctr - 1)))
                return false;
            mtctr--;
        } while (Op(Word(mtctr)) != 31 || Xop(Word(mtctr)) != 467 || (Word(mtctr) & 0x1FF800) != 0x090000);

        size_t i;
        if (!Definition(D(Word(mtctr)), mtctr, i))
            return false;
        uint32_t w = Word(i);
        if (Op(w) != 31)
            return false;
        jump = {};
        if (Xop(w) == 23) // lwzx
        {
            jump.type = SWITCH_ABSOLUTE;
            return Load(w, i, 2, jump.table, jump.index);
        }
        if (Xop(w) != 266) // add
            return false;
        for (const auto& [a, b] : { std::pair(A(w), B(w)), std::pair(B(w), A(w)) })
        {
            const size_t saved = first;
            size_t load;
            if (Constant(a, i, jump.base) && Definition(b, i, load))
            {
                jump.type = SWITCH_BYTEOFFSET;
                if (Op(Word(load)) == 21)
                {
                    uint32_t source;
                    if (!Shifted(b, i, source, jump.shift, load) || !Definition(source, load, load))
                        return false;
                    jump.type = SWITCH_COMPUTED;
                }
                w = Word(load);
                if (Op(w) == 31 && Xop(w) == 87) // lbzx
                    return Load(w, load, 0, jump.table, jump.index);
                if (Op(w) == 31 && Xop(w) == 279 && jump.type == SWITCH_BYTEOFFSET) // lhzx
                {
                    jump.type = SWITCH_SHORTOFFSET;
                    return Load(w, load, 1, jump.table, jump.index);
                }
                return false;
            }
            first = saved;
        }
        return false;
    }

    // The number of cases, from the unsigned compare that guards the jump: cmplwi crN,index,K with
    // bgt / ble (K + 1 cases) or bge / blt (K cases) on the same condition register field. The compare may
    // name the register that the index was copied from (`mr`).
    bool Bound(const Jump& jump, size_t bctr, size_t& cases, size_t& defaultLabel)
    {
        int cr = -1;
        bool inclusive = false;
        const uint32_t index = jump.index;
        int copied = -1; // the register the index was copied from; the copy can sit before the compare
        for (size_t i = bctr; i-- > 0 && bctr - i <= MaxBoundDistance;)
        {
            const uint32_t w = Word(i);
            if (Target(w) != int(index))
                continue;
            if (Op(w) == 31 && Xop(w) == 444 && D(w) == B(w))
                copied = D(w);
            break;
        }
        for (size_t i = bctr; i-- > 0 && bctr - i <= MaxBoundDistance;)
        {
            const uint32_t w = Word(i);
            if (cr < 0 && (Op(w) == 16 || (Op(w) == 19 && Xop(w) == 16)))
            {
                const uint32_t bo = D(w), bi = A(w);
                if ((bi & 3) > 1 || ((bo & 0x1C) != 12 && (bo & 0x1C) != 4))
                    continue;
                cr = int(bi >> 2);
                inclusive = (bi & 3) == 1;
                if (Op(w) == 16)
                    defaultLabel = ((w & 2) ? 0 : address + i * 4) + int32_t(int16_t(w & 0xFFFC));
            }
            else if (cr >= 0 && Op(w) == 10 && ((w >> 21) & 1) == 0 && (w >> 23 & 7) == uint32_t(cr) && (A(w) == index || int(A(w)) == copied))
            {
                cases = (w & 0xFFFF) + (inclusive ? 1 : 0);
                return true;
            }
        }
        return false;
    }
};

bool ReadTable(Image& image, const JumpScanner::Jump& jump, SwitchTable& table)
{
    for (size_t i = 0; i < table.labels.size(); i++)
    {
        const size_t width = jump.type == SWITCH_ABSOLUTE ? 4 : jump.type == SWITCH_SHORTOFFSET ? 2 : 1;
        const auto* entry = image.Find(jump.table + i * width);
        if (entry == nullptr)
            return false;
        switch (jump.type)
        {
        case SWITCH_ABSOLUTE:
            table.labels[i] = *(const be<uint32_t>*)entry;
            break;
        case SWITCH_SHORTOFFSET:
            table.labels[i] = jump.base + *(const be<uint16_t>*)entry;
            break;
        default:
            table.labels[i] = jump.base + (uint32_t(*(const uint8_t*)entry) << jump.shift);
            break;
        }
    }
    return true;
}

static std::string out;

template<class... Args>
static void println(fmt::format_string<Args...> fmt, Args&&... args)
{
    fmt::vformat_to(std::back_inserter(out), fmt.get(), fmt::make_format_args(args...));
    out += '\n';
};

int main(int argc, char** argv)
{
    if (argc < 3)
    {
        printf("Usage: XenonAnalyse [input XEX file path] [output jump table TOML file path]");
        return EXIT_SUCCESS;
    }

    const auto file = LoadFile(argv[1]);
    auto image = Image::ParseImage(file.data(), file.size());

    auto printTable = [&](const SwitchTable& table)
        {
            println("[[switch]]");
            println("base = 0x{:X}", table.base);
            println("r = {}", table.r);
            println("default = 0x{:X}", table.defaultLabel);
            println("labels = [");
            for (const auto& label : table.labels)
            {
                println("    0x{:X},", label);
            }

            println("]");
            println("");
        };

    std::vector<SwitchTable> switches{};

    println("# Generated by XenonAnalyse");

    size_t unresolved = 0;
    for (const auto& section : image.sections)
    {
        if (!(section.flags & SectionFlags_Code))
            continue;
        JumpScanner scanner{ (const uint32_t*)section.data, section.size / 4, section.base };
        for (size_t i = 0; i < scanner.count; i++)
        {
            JumpScanner::Jump jump;
            if (scanner.Word(i) != 0x4E800420 || !scanner.Match(i, jump)) // bctr
                continue;
            SwitchTable table{};
            size_t cases = 0;
            const size_t bctr = section.base + i * 4;
            if (!scanner.Bound(jump, i, cases, table.defaultLabel))
            {
                // Without a compare nearby: a table right after its jump ends where the first
                // case's code starts. Cases before the table (loops) do not limit it.
                if (jump.type == SWITCH_ABSOLUTE && jump.table == bctr + 4)
                {
                    size_t end = ~size_t(0);
                    for (; i + 1 + cases < scanner.count && bctr + 4 + cases * 4 < end; cases++)
                    {
                        const size_t label = scanner.Word(i + 1 + cases);
                        if (label > bctr)
                            end = (std::min)(end, label);
                    }
                }
            }
            if (cases == 0)
            {
                println("# REVIEW: table jump at 0x{:X} (table 0x{:X}, r{}) without a bounds check nearby", bctr, jump.table, jump.index);
                fmt::println("REVIEW: table jump at {:X} (table {:X}, r{}) without a bounds check nearby", bctr, jump.table, jump.index);
                unresolved++;
                continue;
            }
            table.type = jump.type;
            table.r = jump.index;
            table.base = section.base + scanner.first * 4;
            table.labels.resize(cases);
            if (!ReadTable(image, jump, table))
            {
                fmt::println("REVIEW: table {:X} of the jump at {:X} runs out of the image", jump.table, bctr);
                unresolved++;
                continue;
            }
            switches.emplace_back(std::move(table));
        }
    }

    const char* const names[] = { "ABSOLUTE", "COMPUTED", "OFFSETED", "SHORT OFFSETED" };
    for (uint32_t type = SWITCH_ABSOLUTE; type <= SWITCH_SHORTOFFSET; type++)
    {
        println("# ---- {} JUMPTABLE ----", names[type]);
        for (const auto& table : switches)
        {
            if (table.type == type)
                printTable(table);
        }
    }
    fmt::println("{} jump tables, {} to review", switches.size(), unresolved);

    std::ofstream f(argv[2]);
    f.write(out.data(), out.size());

    return EXIT_SUCCESS;
}
