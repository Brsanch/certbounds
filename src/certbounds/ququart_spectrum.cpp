// SPDX-License-Identifier: MIT
// Input-free, exhaustive binary-array checks. See docs/design/ququart_spectrum.md.
#include "ququart_local.hpp"
#include "ququart_spreads.hpp"

#include <iostream>

namespace spectrum {
using std::array;
using std::vector;
using Word = std::uint64_t;
using Mask = array<Word,91>;  // 5824 possible blocks after the first two filters

// -2 is the vertical axis, -1 is horizontal, 0 is the diagonal.
// Eliminate two base sites from a third site with slope m[j].
struct Pivot {
    int i, k;
    Mat factor;

    Pivot(const Row& m, int first, int second, int j) : i(first), k(second), factor(0) {
        if (i != -2) {
            Mat a = i == -1 ? 0 : m[i];
            require(inv[a ^ m[k]]);
            factor = mul(inv[a ^ m[k]], a ^ m[j]);
        }
    }
    Mat interpolate(const Row& row) const {
        if (i == -2) return k < 0 ? 0 : row[k];
        Mat x = i == -1 ? 0 : row[i];
        return x ^ mul(x ^ row[k], factor);
    }
};

class Lifts {
    vector<Mask> masks{65536};
    array<vector<Row>,10> prefixes;
    Row previous{};
    int length = 1;

    void append(const Row& m, int j) {
        // Subtracting the two-site interpolant must leave an invertible
        // block. For the initial three sites the forbidden translates
        // are 0, I (already enforced in candidates), and m[j].
        vector<Pivot> pairs;
        for (int k = 1; k < j; ++k)
            for (int i = -2; i < k; ++i) pairs.emplace_back(m,i,k,j);
        auto& dst = prefixes[j+1];
        dst.clear();
        for (Row n : prefixes[j]) {
            Mask bits = masks[m[j]];
            for (const auto& pair : pairs) {
                const auto& ok = masks[pair.interpolate(n)];
                for (std::size_t w = 0; w < bits.size(); ++w) bits[w] &= ok[w];
            }
            for (std::size_t w = 0; w < bits.size(); ++w)
                for (Word x = bits[w]; x; x &= x-1) {
                    n[j] = candidates[64*w + __builtin_ctzll(x)];
                    dst.push_back(n);
                }
        }
    }

public:
    Lifts() {
        require(candidates.size() == 64 * Mask{}.size());
        for (unsigned m = 0; m < masks.size(); ++m)
            for (std::size_t j = 0; j < candidates.size(); ++j)
                if (inv[candidates[j] ^ m]) masks[m][j/64] |= Word{1} << (j%64);
        prefixes[1].push_back(Row{I});
    }

    const vector<Row>& rows(const Row& m, int g) {
        // Reuse only identical labelled prefixes. No automorphisms or
        // relabellings are applied to the lists of third rows.
        require(m[0] == I);
        int j = 1;
        while (j < std::min(length,g) && previous[j] == m[j]) ++j;
        for (; j < g; ++j) append(m,j);
        previous = m;
        length = g;
        return prefixes[g];
    }
};

bool adjacent(const Row& m, const Row& n, const Row& p, int g) {
    // On four base sites, eliminate the first two, then compare the
    // two remaining graph slopes. Sets using a new axis already passed.
    for (int i = -2; i < g-3; ++i) for (int k = i+1; k < g-2; ++k) {
        Row residual{};
        for (int j = k+1; j < g; ++j) {
            Pivot pair(m,i,k,j);
            Mat a = n[j] ^ pair.interpolate(n);
            Mat b = p[j] ^ pair.interpolate(p);
            require(inv[a] && inv[b]);
            residual[j] = mul(b,inv[a]);
            for (int h = k+1; h < j; ++h)
                if (!inv[residual[j] ^ residual[h]]) return false;
        }
    }
    return true;
}

// For every relevant clique, certify the scalar field and the rank-two
// reciprocal criterion directly. Counts alone never imply this property.
void scalar_patch(const Row& m, int g, std::initializer_list<const Row*> extra) {
    // At least eight distinct nonzero entries force a span of dimension
    // at least four. Check that this span is exactly a field of order 16.
    vector<Mat> field{0};
    for (int i = 0; i < g; ++i) {
        if (std::find(field.begin(),field.end(),m[i]) != field.end()) continue;
        const auto size = field.size();
        for (std::size_t j = 0; j < size; ++j) field.push_back(field[j] ^ m[i]);
    }
    auto contains = [&](Mat x) {
        return std::find(field.begin(),field.end(),x) != field.end();
    };
    require(field.size() == 16 && contains(I));
    for (Mat a : field) {
        if (a) require(inv[a] && contains(inv[a]));
        for (Mat b : field) require(mul(a,b) == mul(b,a) && contains(mul(a,b)));
    }
    // After subtracting the all-ones row, every reciprocal row must
    // be a multiple of that for m, with nonzero and distinct factors.
    vector<Mat> factors{0,I};
    require(inv[inv[m[1]] ^ I]);
    for (const auto* row : extra) {
        Mat u = mul(inv[(*row)[1]] ^ I, inv[inv[m[1]] ^ I]);
        require(contains(u) && std::find(factors.begin(),factors.end(),u) == factors.end());
        factors.push_back(u);
        for (int j = 0; j < g; ++j) {
            Mat a = (*row)[j];
            require(contains(a) && inv[a] && (inv[a] ^ I) == mul(u, inv[m[j]] ^ I));
        }
    }
}

struct Census {
    int active = 0, vertices = 0, edges = 0, triangles = 0;

    void visit(int g, const Row& m, const vector<Row>& rows, LocalChecks& local) {
        if (rows.empty()) return;
        ++active;
        vertices += int(rows.size());
        if (g == 6) {
            for (const auto& n : rows) local.q6(m,n);
            return;
        }
        vector<vector<int>> earlier(rows.size());
        for (int r = 0; r < int(rows.size()); ++r) for (int s = 0; s < r; ++s) {
            if (!adjacent(m, rows[r], rows[s], g)) continue;
            ++edges;
            if (g == 9) scalar_patch(m,g,{&rows[r],&rows[s]});
            for (int h : earlier[s]) {
                if (!std::binary_search(earlier[r].begin(),earlier[r].end(),h)) continue;
                ++triangles;
                if (g == 7) local.q7(m,rows[h],rows[s],rows[r]);
                if (g == 8) scalar_patch(m,g,{&rows[h],&rows[s],&rows[r]});
            }
            earlier[r].push_back(s);
        }
    }
};

void replay() {
    init_matrices();
    Similarity sim;
    Lifts lifts;
    LocalChecks local;
    Frames level{Frame{0,0,I}};
    for (int size = 4; size <= 11; ++size) {
        level = grow(level,size,sim);
        std::cout << level.size() << ' ';
        int g = size-2;
        if (g < 6) continue;
        Census counts;
        for (const auto& f : level) {
            Row m{};
            std::copy_n(f.begin()+2,g,m.begin());
            counts.visit(g,m,lifts.rows(m,g),local);
        }
        std::cout << counts.active << ' ' << counts.vertices << ' '
                  << counts.edges << ' ' << counts.triangles << '\n';
    }
    local.finish();
}
}  // namespace spectrum

int main() {
    try {
        spectrum::replay();
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
