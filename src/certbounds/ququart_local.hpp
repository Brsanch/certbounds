// SPDX-License-Identifier: MIT
#pragma once

#include "ququart_matrix.hpp"
#include <bitset>
#include <cstddef>
#include <limits>

namespace spectrum {

struct LocalChecks {
private:
    using Word = std::uint64_t;
    using Basis = std::vector<Word>;

    // Homogeneous binary equations. Pivot on the highest variable, so a
    // solution can be reconstructed in order of increasing variable index.
    struct Equations {
        std::array<Word, 64> rows{};
        Word pivots = 0;

        void add(Word x) {
            while (x) {
                constexpr int width = std::numeric_limits<unsigned long long>::digits;
                const int p = width - 1 - __builtin_clzll(x);
                if (!rows[p]) {
                    rows[p] = x;
                    pivots |= Word{1} << p;
                    return;
                }
                x ^= rows[p];
            }
        }

        // All rows are supported on the supplied set of variables.
        Basis kernel(Word variables) const {
            require((pivots & ~variables) == 0);
            Basis basis;
            for (Word f = variables & ~pivots; f; f &= f - 1) {
                Word x = f & -f;  // Set just this one free bit.
                for (Word v = pivots; v; v &= v - 1)
                    if (__builtin_parityll(x & rows[__builtin_ctzll(v)])) x |= v & -v;
                basis.push_back(x);
            }
            return basis;
        }
    };

    template<class Visit>
    static void span(const Basis& basis, Visit visit) {
        require(basis.size() <= 12);
        const unsigned count = 1u << basis.size();
        // Consecutive Gray codes toggle the low set bit of the step number.
        Word x = 0;
        visit(x);
        for (unsigned step = 1; step < count; ++step) {
            x ^= basis[__builtin_ctz(step)];
            visit(x);
        }
    }

    Row ones{};
    std::array<Mat, 64> forms{};
    Word wedge[16][16]{};
    unsigned triples = 0, assignments = 0, triangles = 0;
    std::array<unsigned, 4> histogram{};

    // Each nonsystematic site contributes six unknown bits. Off-diagonal
    // blocks of the Gram matrix must vanish without help from the axes.
    template<unsigned G, std::size_t T>
    Basis cross_kernel(const std::array<Row, T>& a) const {
        static_assert(G == 6 || G == 7);
        Equations system;
        for (unsigned r = 0; r < 4*T; ++r)
            for (unsigned s = 0; s < 4*(r/4); ++s) {
                Word eq = 0;
                for (unsigned i = 0; i < G; ++i) {
                    const unsigned x = (a[r/4][i] >> (4*(r%4))) & 15;
                    const unsigned y = (a[s/4][i] >> (4*(s%4))) & 15;
                    eq |= wedge[x][y] << (6*i);
                }
                system.add(eq);
            }
        return system.kernel((Word{1} << (6*G)) - 1);
    }

    // A fourth block row needs 15 distinct nonzero combinations escaping
    // the span of the first 12 binary rows on *every* four-site restriction.
    static std::size_t survivors(const std::array<Word, 12>& old, const Basis& extensions) {
        require(extensions.size() == 12);
        std::bitset<4096> blocked;
        for (unsigned sites = 0; sites < 512; ++sites) {
            if (__builtin_popcount(sites) != 4) continue;
            Word mask = 0;
            for (unsigned i = 0; i < 9; ++i)
                if (sites & (1u << i)) mask |= Word{15} << (4*i);

            // The old span on these 16 bits has dimension 12. Its four
            // parity checks characterize membership exactly.
            Equations dual;
            for (Word w : old) dual.add(w & mask);
            const auto checks = dual.kernel(mask);
            require(checks.size() == 4);
            Equations agree;
            for (Word h : checks) {
                Word eq = 0;
                for (unsigned i = 0; i < 12; ++i)
                    if (__builtin_parityll(h & extensions[i])) eq |= Word{1} << i;
                agree.add(eq);
            }
            // Mark all coefficient vectors that fail at this restriction.
            span(agree.kernel(4095), [&](Word x) { blocked.set(x); });
        }
        require(blocked[0]);
        return blocked.size() - blocked.count();
    }

    void check_assignment(const std::array<Row, 3>& a, Word x) {
        ++assignments;
        std::array<Mat, 6> k{};
        for (unsigned i = 0; i < 6; ++i) {
            k[i] = forms[(x >> (6*i)) & 63];
            if (!inv[k[i]]) return;
        }
        // The six graph sites occupy the low 24 bits, then the three axes.
        std::array<Word, 12> old{};
        Equations orthogonal;
        for (unsigned j = 0; j < 3; ++j) {
            Mat axis = 0;
            std::array<Word, 4> equations{};
            for (unsigned i = 0; i < 6; ++i) {
                const Mat b = a[j][i], c = mul(b, k[i]);
                axis ^= mul(c, tr(b));
                for (unsigned h = 0; h < 4; ++h) {
                    old[4*j+h] |= Word((b >> (4*h)) & 15) << (4*i);
                    equations[h] |= Word((c >> (4*h)) & 15) << (4*i);
                }
            }
            if (!inv[axis]) return;  // The diagonal block fixes this axis form.
            for (unsigned h = 0; h < 4; ++h) {
                old[4*j+h] |= Word{1} << (24 + 4*j + h);
                orthogonal.add(equations[h]);
            }
        }
        // The new graph word has zero coordinates on all three old axes.
        const auto count = survivors(old, orthogonal.kernel((Word{1} << 24) - 1));
        require(count < 15 && count < histogram.size());
        ++histogram[count];
    }

public:
    LocalChecks() {
        ones.fill(I);
        // Six bits in upper-triangle order specify any alternating K.
        // wedge[x][y] is the coefficient mask of x K y^T in those bits.
        unsigned bit = 1;
        for (unsigned i = 0; i < 4; ++i)
            for (unsigned j = i+1; j < 4; ++j, bit <<= 1) {
                for (unsigned z = 0; z < 64; ++z)
                    if (z & bit) forms[z] |= (1u << (4*i+j)) | (1u << (4*j+i));
                for (unsigned x = 0; x < 16; ++x)
                    for (unsigned y = 0; y < 16; ++y)
                        if ((((x >> i) & (y >> j)) ^ ((x >> j) & (y >> i))) & 1)
                            wedge[x][y] |= bit;
            }
    }

    void q6(const Row& m, const Row& n) {
        ++triples;
        const std::array<Row, 3> a{ones, m, n};
        span(cross_kernel<6>(a), [&](Word x) { check_assignment(a, x); });
    }

    void q7(const Row& m, const Row& n, const Row& p, const Row& q) {
        ++triangles;
        // Rank 42 leaves only zero forms on the seven graph sites.
        require(cross_kernel<7>(std::array<Row, 5>{ones, m, n, p, q}).empty());
    }

    void finish() const {
        require(triples == 80931 && assignments == 611306 && triangles == 580);
        require(histogram == std::array<unsigned, 4>{3397, 0, 8, 8});
    }
};

}  // namespace spectrum
