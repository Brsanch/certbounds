// SPDX-License-Identifier: MIT
// At length 22 the no-seven pencil case requires four affine slices.
// Generate every positive-t slice, then test the forced triple with t = 2.
// See docs/design/ternary_rank11.md for the reduction and occupancy patterns.
#ifdef NDEBUG
#error "rank-eleven replay requires assertions"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr Mask all = (1u << 27) - 1;
constexpr int doubles = 6, directions = 12;
int add[27][27], neg[27], dir[directions];
Mask lines[directions][9];

void geometry() {
    // (x,y,z) has index x+3y+9z. List each affine line by its least point.
    for (int i = 0; i < 27; ++i) {
        for (int j = 0; j < 27; ++j)
            add[i][j] = (i + j) % 3 + 3 * ((i / 3 + j / 3) % 3) + 9 * ((i / 9 + j / 9) % 3);
        neg[i] = add[i][i];
    }
    int k = 0;
    for (int xy : {1, 3, 4, 7})
        for (int t = 0; t < 3; ++t) {
            int d = xy + 9 * t;
            dir[k] = d;
            int n = 0;
            for (int x = 0; x < 27; ++x) {
                int y = add[x][d], z = add[y][d];
                if (x < y && x < z)
                    lines[k][n++] = (1u << x) | (1u << y) | (1u << z);
            }
            assert(n == 9);
            ++k;
        }
}

struct Slice {
    unsigned mask = 0; // which single directions have pattern 122
    int mark[18]{};    // translated so the first single mark is zero
};
std::vector<Slice> slices;

int point(Mask m) {
    assert(__builtin_popcount(m) == 1);
    return __builtin_ctz(m);
}

// Reconstruct the unique exceptional point of each affine line.
void keep(const Mask chosen[], Mask one, Mask two, Mask three, int t) {
    Slice slice;
    int i = 0;
    for (int d = 0; d < directions; ++d) {
        int first = i;
        for (Mask line : lines[d]) {
            if (!(chosen[d] & line))
                continue;
            assert((chosen[d] & line) == line && i < 18);
            int a = __builtin_popcount(line & one);
            int b = __builtin_popcount(line & two);
            int c = __builtin_popcount(line & three);
            int pattern = 100 * a + 10 * b + c;
            if (d < doubles) {
                assert(pattern == 102 || pattern == 21); // 331 or 322
                slice.mark[i++] = point(line & (a ? one : three));
            } else {
                assert(pattern == 120 || pattern == 12); // 122 or 332
                slice.mark[i++] = point(line & (a ? one : two));
                if (a)
                    slice.mask |= 1u << (d - doubles);
            }
        }
        assert(i - first == (d < doubles ? 2 : 1));
    }
    assert(i == 18 && __builtin_popcount(slice.mask) == t);
    int shift = neg[slice.mark[12]];
    for (int& m : slice.mark)
        m = add[m][shift];
    slices.push_back(slice);
}

// Two masks encode a function on the 27 points by its nonzero residues.
struct Function {
    Mask one, two;
};
Function sum(Function x, Function y) {
    Mask z = ~(x.one | x.two), w = ~(y.one | y.two);
    return {(x.one & w) | (y.one & z) | (x.two & y.two),
            (x.two & w) | (y.two & z) | (x.one & y.one)};
}

struct Search {
    Function f;
    int t;
    Mask choices[directions][36], chosen[directions];
    int count[directions], order[directions];
    Mask once[directions + 1]{}, twice[directions + 1]{};

    bool prepare() {
        for (int d = 0; d < directions; ++d) {
            order[d] = d;
            count[d] = 0;
            Mask eligible[9];
            int n = 0;
            for (Mask line : lines[d]) {
                int a = __builtin_popcount(line & f.one);
                int b = __builtin_popcount(line & f.two);
                if (d < doubles) {
                    if ((a == 1 && b == 0) || (a == 0 && b == 2)) {
                        for (int i = 0; i < n; ++i)
                            choices[d][count[d]++] = eligible[i] | line;
                        eligible[n++] = line;
                    }
                } else if ((a == 0 && b == 1) || (a == 1 && b == 2)) {
                    choices[d][count[d]++] = line;
                }
            }
            if (count[d] == 0)
                return false;
        }
        std::sort(order, order + directions,
                  [&](int i, int j) { return count[i] == count[j] ? i < j : count[i] < count[j]; });
        // Points reachable at least once or twice by the unused directions.
        for (int j = directions - 1; j >= 0; --j) {
            int d = order[j];
            Mask possible = 0;
            for (int k = 0; k < count[d]; ++k)
                possible |= choices[d][k];
            twice[j] = twice[j + 1] | (once[j + 1] & possible);
            once[j] = once[j + 1] | possible;
        }
        return true;
    }

    void visit(int j, Mask zero, Mask one, Mask two, Mask three) {
        if (j == directions) {
            if (one == f.one && two == f.two)
                keep(chosen, one, two, three, t);
            return;
        }
        if ((zero & f.one & ~once[j]) || (zero & f.two & ~twice[j]) || (one & f.two & ~once[j]))
            return;
        // A nonempty point of zero residue must eventually be covered thrice.
        Mask residue0 = ~(f.one | f.two);
        if ((one & residue0 & ~twice[j]) || (two & residue0 & ~once[j]))
            return;
        int d = order[j];
        for (int q = 0; q < count[d]; ++q) {
            Mask m = choices[d][q];
            if (m & (three | (one & f.one) | (two & f.two)))
                continue;
            chosen[d] = m;
            visit(j + 1, zero & ~m, (one & ~m) | (zero & m), (two & ~m) | (one & m),
                  three | (two & m));
        }
    }
};

bool minimal(Function f) {
    // A lexicographically smaller translation also sends a zero to the origin.
    auto eval = [&](int i) { return ((f.one >> i) & 1u) + 2 * ((f.two >> i) & 1u); };
    for (Mask z = all & ~(f.one | f.two | 1u); z; z &= z - 1) {
        int x = __builtin_ctz(z);
        for (int i = 1; i < 27; ++i) {
            unsigned a = eval(add[x][i]), b = eval(i);
            if (a < b)
                return false;
            if (a > b)
                break;
        }
    }
    return true;
}

int power(int x, int e) { return e == 0 ? 1 : e == 1 ? x : (x * x) % 3; }

void generate() {
    // All nonconstant reduced monomials of total degree at most three.
    Function basis[16]{};
    int k = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j)
            for (int l = 0; l < 3; ++l) {
                if (i + j + l == 0 || i + j + l > 3)
                    continue;
                assert(k < 16);
                for (int a = 0; a < 27; ++a) {
                    int v = power(a % 3, i) * power(a / 3 % 3, j) * power(a / 9, l) % 3;
                    if (v == 1)
                        basis[k].one |= 1u << a;
                    if (v == 2)
                        basis[k].two |= 1u << a;
                }
                ++k;
            }
    assert(k == 16);
    // Evaluate 3^8 partial sums per half, then combine the halves.
    Function half[2][6561]{};
    for (int h = 0; h < 2; ++h)
        for (int i = 0; i < 6561; ++i)
            for (int n = i, j = 8 * h; n; n /= 3, ++j) {
                Function a = basis[j];
                if (n % 3 == 1)
                    half[h][i] = sum(half[h][i], a);
                if (n % 3 == 2)
                    half[h][i] = sum(half[h][i], {a.two, a.one});
            }

    int total = 0, minimal_count[5]{}, eligible[5]{}, feasible[5]{}, covers[5]{};
    Search search;
    for (auto p : half[0])
        for (auto q : half[1]) {
            ++total;
            Function f = sum(p, q);
            int a = __builtin_popcount(f.one), b = __builtin_popcount(f.two);
            if (a + b != 18 && a + b != 21)
                continue; // only t=2 and t=4 are needed
            int t = a + b == 18 ? 2 : 4;
            if (a % 3 || a < t || a > 12 - 3 * t / 2 || !minimal(f))
                continue;
            ++minimal_count[t];
            search.f = f;
            search.t = t;
            if (!search.prepare())
                continue;
            ++eligible[t];
            auto before = slices.size();
            search.visit(0, all, 0, 0, 0);
            if (slices.size() > before)
                ++feasible[t];
            covers[t] += static_cast<int>(slices.size() - before);
        }
    std::printf("polynomials %d\n", total);
    for (int t : {2, 4})
        std::printf("t %d minimal %d eligible %d feasible %d covers %d\n", t, minimal_count[t],
                    eligible[t], feasible[t], covers[t]);
    assert(covers[4] == 0);
}

// Keys consist of six mask bits followed by five base-27 digits.
// The first single mark is fixed at zero. 64 * 27^5 fits in uint32_t.
std::uint32_t key(const Slice& a) {
    std::uint32_t k = a.mask;
    for (int i = 13; i < 18; ++i)
        k = k * 27 + a.mark[i];
    return k;
}
std::uint32_t target(const Slice& a, const Slice& b) {
    std::uint32_t k = 63 ^ (a.mask | b.mask);
    for (int i = 13; i < 18; ++i)
        k = k * 27 + add[a.mark[i]][b.mark[i]];
    return k;
}

bool match(const Slice& a, const Slice& b, const Slice& c, int d) {
    int x = a.mark[2 * d], y = a.mark[2 * d + 1];
    int u = b.mark[2 * d], v = b.mark[2 * d + 1];
    int r = c.mark[2 * d], s = c.mark[2 * d + 1];
    auto equal = [&](int p, int q) { return (p == r && q == s) || (p == s && q == r); };
    return equal(add[x][u], add[y][v]) || equal(add[x][v], add[y][u]);
}

bool intersections(const Slice& a, const Slice& b) {
    for (int i = 0; i < 18; ++i)
        for (int j = 0; j < i; ++j) {
            int d = dir[i < 12 ? i / 2 : i - 6], e = dir[j < 12 ? j / 2 : j - 6];
            int x = add[a.mark[i]][neg[a.mark[j]]], y = add[b.mark[i]][neg[b.mark[j]]];
            auto multiple = [&](int z) { return z == 0 || z == d || z == neg[d]; };
            if (d == e) {
                // Coincident lines in u+v or u-v give more than one common point.
                if (multiple(add[x][y]) || multiple(add[x][neg[y]]))
                    return false;
            } else {
                auto in_span = [&](int z) {
                    return multiple(z) || multiple(add[z][e]) || multiple(add[z][neg[e]]);
                };
                if (in_span(x) && in_span(y))
                    return false;
            }
        }
    return true;
}

void join() {
    std::unordered_map<std::uint32_t, std::vector<std::size_t>> index;
    for (std::size_t i = 0; i < slices.size(); ++i)
        index[key(slices[i])].push_back(i);
    int pairs = 0, singles = 0, sums = 0, survivors = 0;
    for (const auto& a : slices)
        for (const auto& b : slices) {
            if (a.mask & b.mask)
                continue;
            ++pairs;
            auto it = index.find(target(a, b));
            if (it == index.end())
                continue;
            for (auto j : it->second) {
                ++singles;
                int d = 0;
                while (d < doubles && match(a, b, slices[j], d))
                    ++d;
                if (d != doubles)
                    continue;
                ++sums;
                // Relax the previous matching requirement and try every pairing.
                for (int mask = 0; mask < 64; ++mask) {
                    Slice y = b;
                    for (int k = 0; k < doubles; ++k)
                        if ((mask >> k) & 1)
                            std::swap(y.mark[2 * k], y.mark[2 * k + 1]);
                    if (intersections(a, y)) {
                        ++survivors;
                        break;
                    }
                }
            }
        }
    std::printf("pairs %d single sums %d all sums %d survivors %d\n", pairs, singles, sums,
                survivors);
    assert(survivors == 0);
}
} // namespace

int main() {
    geometry();
    generate();
    join();
}
