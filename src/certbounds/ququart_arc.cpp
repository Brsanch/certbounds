// SPDX-License-Identifier: MIT
// Finite reductions in docs/design/ququart_arc.md. No input or catalog.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
#include <utility>

namespace {
using std::array;
using std::vector;
using Matrix = unsigned;  // Four columns, four bits each, low column first.
using Spread = array<Matrix, 16>;
using Word = std::uint64_t;
constexpr Matrix identity = 0x8421;
constexpr unsigned all = 1u << 16;
unsigned char image[all][16];
Matrix inverse[all];
vector<Matrix> gl;
std::set<Spread> fields;

void require(bool condition) {
    if (!condition) throw std::runtime_error("ququart arc check failed");
}

Matrix times(Matrix a, Matrix b) {
    const auto &t = image[a];
    return t[b & 15] | (t[(b >> 4) & 15] << 4)
        | (t[(b >> 8) & 15] << 8) | (t[b >> 12] << 12);
}

Matrix conjugate(Matrix g, Matrix a) {
    return times(times(g, a), inverse[g]);
}

int product(int x, int y) {
    // GF(16), X^4 + X + 1.
    int z = 0;
    for (; y; y >>= 1) {
        if (y & 1) z ^= x;
        x <<= 1;
        if (x & 16) x ^= 19;
    }
    return z;
}

void prepare() {
    for (Matrix a = 0; a < all; ++a) {
        Matrix b = 0;
        unsigned seen = 0;
        for (int x = 0; x < 16; ++x) {
            unsigned y = 0;
            for (int i = 0; i < 4; ++i)
                if (x & (1 << i)) y ^= (a >> (4*i)) & 15;
            image[a][x] = y;
            seen |= 1u << y;
            for (int i = 0; i < 4; ++i)
                if (y == (1u << i)) b |= x << (4*i);
        }
        if (seen == 65535) {
            inverse[a] = b;
            gl.push_back(a);
        }
    }
    require(gl.size() == 20160);
    Spread scalar{};
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 4; ++j) scalar[i] |= product(i, 1 << j) << (4*j);
    for (auto g : gl) {
        require(times(g, inverse[g]) == identity);
        Spread s{};
        for (int i = 0; i < 16; ++i) s[i] = conjugate(g, scalar[i]);
        std::sort(s.begin(), s.end());
        fields.insert(s);
    }
    require(fields.size() == 336);
}

// A possible row of the lift gives sixteen labelled affine lines. Store
// intersection coordinates at each line. Repetition means triple concurrence.
struct Lift {
    int slope[16][16][16]{};
    int values[16]{};
    unsigned used[16]{};
    vector<Word> choices[16];

    explicit Lift(Spread s) {
        auto pos = std::find(s.begin(), s.end(), identity);
        require(s[0] == 0 && pos != s.end());
        std::swap(s[1], *pos);
        for (int i = 1; i < 16; ++i) for (int j = 0; j < i; ++j) {
            auto d = s[i] ^ s[j];
            require(inverse[d] != 0);
            // Solve u = v (M_i + M_j) by tabulating the forward row map.
            for (int v = 0; v < 16; ++v) {
                int u = 0;
                for (int k = 0; k < 4; ++k) {
                    int a = image[d][1 << k] & v;
                    for (; a; a &= a-1) u ^= 1 << k;
                }
                slope[i][j][u] = v;
            }
        }
    }

    void enumerate(int i, vector<Word> &out) {
        if (i == 16) {
            Word word = 0;
            for (int j = 0; j < 16; ++j) word |= Word(values[j]) << (4*j);
            out.push_back(word);
            return;
        }
        for (int u = 1; u < 16; ++u) {
            unsigned mask = 0, bits[16];
            bool ok = true;
            for (int j = 0; j < i; ++j) {
                auto bit = 1u << slope[i][j][u ^ values[j]];
                if ((used[j] | mask) & bit) { ok = false; break; }
                bits[j] = bit;
                mask |= bit;
            }
            if (!ok) continue;
            used[i] = mask;
            values[i] = u;
            for (int j = 0; j < i; ++j) used[j] |= bits[j];
            enumerate(i+1, out);
            for (int j = 0; j < i; ++j) used[j] ^= bits[j];
        }
    }

    void generate(int c) {
        // Lines 0 and I meet at zero. Forbid c only on line 0.
        used[0] = 1u | (1u << c);
        used[1] = 1;
        enumerate(2, choices[c]);
        std::sort(choices[c].begin(), choices[c].end());
    }

    bool linear(int first, array<Word, 16> &words) const {
        if (first == 16) return true;
        for (auto w : choices[first]) {
            bool ok = true;
            for (int j = 0; j < first; ++j) {
                auto &list = choices[first+j];
                words[first+j] = w ^ words[j];
                if (!std::binary_search(list.begin(), list.end(), words[first+j])) {
                    ok = false;
                    break;
                }
            }
            if (ok && linear(2*first, words)) return true;
        }
        return false;
    }

    // Retain the specific pencil from (I, M, M^2) on a field spread.
    // Adding M to the last row normalizes the first two labels to zero.
    void positive_control(Spread s) {
        std::swap(s[1], *std::find(s.begin(), s.end(), identity));
        for (int c = 1; c < 16; ++c) {
            generate(c);
            Word w = 0;
            for (int i = 0; i < 16; ++i) {
                auto m = times(s[i], s[i]) ^ s[i];
                for (int j = 0; j < 4; ++j) {
                    int bits = image[m][1 << j] & c;
                    for (; bits; bits &= bits-1) w ^= Word(1) << (4*i+j);
                }
            }
            auto &list = choices[c];
            require(std::binary_search(list.begin(), list.end(), w));
            list.assign(1, w);
        }
        array<Word,16> words{};
        require(linear(1, words));
        choices[15].clear();
        require(!linear(1, words));
    }

    bool possible() {
        for (int c = 1; c < 16; ++c) {
            generate(c);
            if (choices[c].empty()) return false;
        }
        array<Word, 16> words{};
        return linear(1, words);
    }
};

struct Spreads {
    vector<Matrix> chosen;
    // To deduplicate completed sets, retain the maps sending a ratio to
    // this run's fixed third matrix. No equivalences between partial lifts.
    vector<vector<Matrix>> maps{all};
    std::set<Spread> handled;
    unsigned complete = 0, regular = 0, rejected = 0;

    void test() {
        ++complete;
        Spread s{};
        std::copy(chosen.begin(), chosen.end(), s.begin());
        std::sort(s.begin(), s.end());
        for (auto x : s) for (auto y : s) if (x != y) require(inverse[x^y] != 0);
        if (handled.count(s)) return;
        if (fields.count(s)) ++regular;
        else {
            require(!Lift(s).possible());
            ++rejected;
        }
        for (auto x : s) for (auto y : s) if (x != y) {
            auto g = inverse[x^y];
            for (auto z : s) if (z != x && z != y) {
                for (auto h : maps[times(g, x^z)]) {
                    Spread t{};
                    for (int i = 0; i < 16; ++i)
                        t[i] = conjugate(h, times(g, s[i]^x));
                    std::sort(t.begin(), t.end());
                    handled.insert(t);
                }
            }
        }
        require(handled.count(s));
    }

    void extend(const vector<Matrix> &available) {
        if (chosen.size() == 16) { test(); return; }
        if (available.size() + chosen.size() < 16) return;
        // In a complete set every nonzero input x must attain every output.
        int count[16][16]{};
        for (auto a : available)
            for (int x = 1; x < 16; ++x) ++count[x][image[a][x]];
        int best = all, input = 0, output = 0;
        for (int x = 1; x < 16; ++x) {
            unsigned covered = 0;
            for (auto a : chosen) covered |= 1u << image[a][x];
            for (int y = 0; y < 16; ++y) if (!(covered & (1u << y))) {
                if (!count[x][y]) return;
                if (count[x][y] < best) {
                    best = count[x][y]; input = x; output = y;
                }
            }
        }
        require(input != 0);
        vector<Matrix> next;
        for (auto a : available) if (image[a][input] == output) {
            next.clear();
            for (auto b : available) if (inverse[a^b]) next.push_back(b);
            chosen.push_back(a);
            extend(next);
            chosen.pop_back();
        }
    }

    void run() {
        std::set<Matrix> done;
        for (auto a : gl) if (inverse[a^identity] && !done.count(a)) {
            vector<Matrix> centralizer;
            for (auto h : gl) {
                auto b = conjugate(h, a);
                done.insert(b);
                maps[b].push_back(inverse[h]);
                if (b == a) centralizer.push_back(h);
            }
            chosen = {0, identity, a};
            // Minimize the least remaining element over the centralizer of a.
            vector<std::pair<Matrix,Matrix>> pool;
            for (auto b : gl) if (inverse[b^identity] && inverse[b^a]) {
                Matrix least = b;
                for (auto h : centralizer) least = std::min(least, conjugate(h, b));
                pool.emplace_back(b, least);
            }
            for (auto [b, least] : pool) if (b == least) {
                vector<Matrix> rest;
                for (auto [c, low] : pool) if (low >= b && inverse[b^c]) rest.push_back(c);
                chosen.push_back(b);
                extend(rest);
                chosen.pop_back();
            }
        }
        require(done.size() == 5824 && regular && rejected);
    }
};

// After choosing a common frame the three fields must agree.
int maximum_overlap() {
    const auto &a = *fields.begin();
    int maximum = 0;
    for (const auto &b : fields) if (a != b) {
        bool member[all]{};
        for (auto y : b) member[y] = true;
        for (const auto &c : fields) if (c != a && c != b) {
            int count = 0;
            for (auto x : a) if (x) {
                for (auto z : c) if (z && member[times(z, x)]) { ++count; break; }
            }
            maximum = std::max(maximum, count);
        }
    }
    return maximum;
}

// Scalar projection. The four axes and points (1,x,f(x),g(x)), x = 2..15.
struct Scalar {
    using Values = array<int, 14>;
    int divide[16][16]{};
    vector<Values> functions;
    Values f{};
    unsigned occupied[14]{};

    Scalar() {
        for (int i = 0; i < 16; ++i) for (int j = 1; j < 16; ++j)
            divide[product(i,j)][j] = i;
    }

    void extend(int i, unsigned values, unsigned ratios) {
        if (i == 14) { functions.push_back(f); return; }
        for (int y = 1; y < (i ? 16 : 2); ++y) {
            auto value = 1u << y, ratio = 1u << divide[y][i+2];
            if ((values & value) || (ratios & ratio)) continue;
            unsigned mask = 0, bits[14];
            bool ok = true;
            for (int j = 0; j < i; ++j) {
                auto bit = 1u << divide[y^f[j]][(i+2)^(j+2)];
                if (bit & (mask | occupied[j])) { ok = false; break; }
                bits[j] = bit;
                mask |= bit;
            }
            if (!ok) continue;
            f[i] = y;
            occupied[i] = mask;
            for (int j = 0; j < i; ++j) occupied[j] |= bits[j];
            extend(i+1, values | value, ratios | ratio);
            for (int j = 0; j < i; ++j) occupied[j] ^= bits[j];
        }
    }

    bool compatible(const Values &a, const Values &b, int size = 14) const {
        unsigned ratios = 0;
        for (int i = 0; i < size; ++i) {
            auto bit = 1u << divide[a[i]][b[i]];
            if (bit & ratios) return false;
            ratios |= bit;
        }
        for (int i = 0; i < size; ++i) {
            unsigned slopes = 0, scaled = 0;
            for (int j = 0; j < i; ++j) {
                auto s = 1u << divide[a[i]^a[j]][b[i]^b[j]];
                auto t = 1u << divide[divide[a[i]][i+2]^divide[a[j]][j+2]]
                                     [divide[b[i]][i+2]^divide[b[j]][j+2]];
                if ((slopes & s) || (scaled & t)) return false;
                slopes |= s;
                scaled |= t;
            }
        }
        return true;
    }
};
} // namespace

int main() {
    prepare();
    Spreads search;
    search.run();
    int overlap = maximum_overlap();
    require(overlap < 14);
    // Positive control: a genuine field spread lifts via a conic.
    Lift control(*fields.begin());
    control.positive_control(*fields.begin());
    Scalar scalar;
    // Length-17 positive control: a projective frame on the twisted cubic.
    Scalar::Values f{}, g{};
    for (int x = 2; x <= 14; ++x) {
        f[x-2] = scalar.divide[x][x^1];
        g[x-2] = scalar.divide[x][x^15];
    }
    require(scalar.compatible(f, g, 13) && !scalar.compatible(f, f, 13));
    scalar.extend(0, 0, 0);
    require(!scalar.functions.empty());
    for (auto &a : scalar.functions) for (auto &b : scalar.functions)
        require(!scalar.compatible(a, b));
    std::cout << search.complete << ' ' << search.regular << ' ' << search.rejected
              << ' ' << overlap
              << ' ' << scalar.functions.size() << '\n';
}
