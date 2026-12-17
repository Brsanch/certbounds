// Extend four fixed sites in a six-space using 19 directions and offsets.
// See docs/design/ternary_rank7.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <array>
#include <vector>
#include <string>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
using namespace std;
#include "offsets.hpp"

using masks = __uint128_t;
masks bit(int i) {
    return i < 0 ? 0 : masks(1) << i;
}
int add9[9][9];
int sum(int x, int y) {
    return add9[x % 9][y % 9] + 9 * add9[x / 9 % 9][y / 9 % 9] + 81 * add9[x / 81][y / 81];
}
int neg(int x) {
    return sum(x, x);
}
int sub(int x, int y) {
    return sum(x, neg(y));
}
int normal(int x) {
    return min(x, neg(x));
}
int eq[114][4], pt[114], pos[729], picked[19];
masks hit[114][114];
masks compat[114];
long long nodes = 0, counted = 0;
// Each projected point has six lifts, consecutive in the bit mask.
// compat excludes equal projections. hit excludes joins of two lifts.
void setup(int *seed) {
    fill(pos, pos + 729, -1);
    for (int j = 0; j < 19; ++j) {
        int i = 6 * j, b = seed[j] % 9, c = seed[j] / 9;
        for (int a = 1; a < 9; ++a)
            if (a != b && a != c) {
                int x = a + b * 9 + c * 81;
                assert(pos[x] == -1);
                pt[i] = x;
                pos[x] = pos[neg(x)] = i;
                eq[i][0] = normal(b + c * 9);
                eq[i][1] = normal(a + c * 9);
                eq[i][2] = normal(a + b * 9);
                eq[i][3] = normal(sub(a + b * 9, c + c * 9));
                ++i;
            }
        assert(i == 6 * j + 6);
    }
    for (int i = 0; i < 114; ++i) {
        compat[i] = 0;
        for (int j = 0; j < 114; ++j) {
            bool ok = i / 6 != j / 6;
            for (int k = 1; k < 4; k++)
                ok &= eq[i][k] != eq[j][k];
            if (ok)
                compat[i] |= bit(j);
            hit[i][j] = bit(pos[sum(pt[i], pt[j])]) | bit(pos[sub(pt[i], pt[j])]);
        }
    }
}

using Counts = array<unsigned char, 368>;
Counts row[729], bias;
long long valid = 0;
int dot(int a, int b) {
    int r = 0;
    for (; a && b; a /= 3, b /= 3)
        r += a % 3 * (b % 3);
    return r % 3;
}
void capacities() {
    int n = 0;
    for (int u = 1; u < 729; u++)
        if (u < neg(u)) {
            int t = 0;
            for (int q : {1, 9, 81, 91})
                t += !dot(u, q) && !dot(u, 3 * q);
            assert(t <= 2);
            bias[n] = 127 - 12 + 3 * t;
            for (int v = 1; v < 729; v++)
                if (!dot(u, v))
                    row[v][n] = 1;
            n++;
        }
    assert(n == 364);
}
// Each action on the projected point set permutes 28 bits. Tabulate
// images of each seven-bit block to speed up repeated comparisons.
unsigned trans[144][4][128], enc[81];
unsigned minimum(unsigned m) {
    unsigned best = ~0u;
    for (auto &t : trans) {
        unsigned x = t[0][m & 127] | t[1][(m >> 7) & 127] | t[2][(m >> 14) & 127] | t[3][m >> 21];
        best = min(best, x);
    }
    return best;
}
void actions() {
    int n = 0;
    for (int i = 1; i < 81; ++i)
        if (i < neg(i) && i % 9 && i / 9 && i % 9 != i / 9)
            enc[i] = enc[neg(i)] = 1u << n++;
    assert(n == 28);
    n = 0;
    for (int u = 1; u < 9; u++)
        if (u < neg(u))
            for (int v = 1; v < 9; v++)
                if (v != u && v != neg(u)) {
                    int g[9];
                    for (int a = 0; a < 9; ++a)
                        g[a] = sum((a % 3 == 0   ? 0
                                    : a % 3 == 1 ? u
                                                 : neg(u)),
                                   (a / 3 == 0   ? 0
                                    : a / 3 == 1 ? v
                                                 : neg(v)));
                    array<int, 3> p = {0, 1, 2};
                    do {
                        auto &T = trans[n++];
                        unsigned all = 0;
                        for (int a = 1; a < 81; ++a)
                            if (a < neg(a) && enc[a]) {
                                int x[] = {g[a % 9], g[a / 9], 0};
                                unsigned b = enc[sub(x[p[0]], x[p[2]]) + 9 * sub(x[p[1]], x[p[2]])];
                                assert(b && !(all & b));
                                all |= b;
                                int i = __builtin_ctz(enc[a]);
                                for (int j = 0; j < 128; j++)
                                    if (j & (1 << (i % 7)))
                                        T[i / 7][j] |= b;
                            }
                    } while (next_permutation(p.begin(), p.end()));
                }
    assert(n == 144);
}
long long kept = 0;
unsigned first = 0;
// Designate an axis attaining the least key. Keep ties.
void canonical() {

    for (int j = 1; j < 4; j++) {
        unsigned m = 0;
        for (int i : picked)
            m |= enc[eq[i][j]];
        assert(__builtin_popcount(m) == 19);
        for (auto &t : trans) {
            unsigned x =
                t[0][m & 127] | t[1][(m >> 7) & 127] | t[2][(m >> 14) & 127] | t[3][m >> 21];
            if (x < first)
                return;
        }
    }
    ++kept;
    for (int j = 0; j < 19; j++)
        offsets::y[j] = pt[picked[j]];
    if (offsets::check(19)) {
        cerr << "transverse search reached six fixed offsets\n";
        exit(1);
    }
}

// Byte counters start at 127 minus the applicable capacity.
// The high bit indicates overflow of the capacity (at most 19 additions).
void screen() {
    Counts c = bias;
    for (int i : picked) {
        const auto &add = row[pt[i]];
        for (int j = 0; j < 368; j++)
            c[j] += add[j];
    }
    unsigned char bad = 0;
    for (auto b : c)
        bad |= b;
    if (bad & 128)
        return;
    ++valid;
    canonical();
}

// Select a smallest nonempty group after ruling out empty ones.
void go(int d, unsigned groups, masks M) {
    ++nodes;
    if (!groups) {
        ++counted;
        screen();
        return;
    }
    int sel = -1, k = 7;
    for (unsigned b = groups; b; b &= b - 1) {
        int i = __builtin_ctz(b), c = __builtin_popcount(unsigned(M >> (6 * i)) & 63);
        if (c == 0)
            return;
        if (c < k) {
            sel = i;
            k = c;
        }
    }
    unsigned rem = groups ^ (1u << sel);
    for (unsigned b = unsigned(M >> (6 * sel)) & 63; b; b &= b - 1) {
        int i = sel * 6 + __builtin_ctz(b);
        masks blocked = 0;
        for (int j = 0; j < d; ++j)
            blocked |= hit[i][picked[j]];
        picked[d] = i;
        go(d + 1, rem, M & compat[i] & ~blocked);
    }
}
int main(int argc, char **argv) {
    for (int i = 0; i < 9; i++)
        for (int j = 0; j < 9; j++)
            add9[i][j] = (i % 3 + j % 3) % 3 + 3 * ((i / 3 + j / 3) % 3);

    assert(argc == 2 && (string(argv[1]) == "0" || string(argv[1]) == "1"));
    int parity = argv[1][0] - '0';
    actions();
    capacities();
    offsets::init();
    int k, a[19];
    int reps = 0;
    while (cin >> k) {
        for (auto &x : a) {
            cin >> x;
            assert(cin && x > 0 && x < 81);
        }
        assert(k == reps);
        if (k % 2 != parity) {
            ++reps;
            continue;
        }
        first = 0;
        for (auto v : a)
            first |= enc[v];
        assert(__builtin_popcount(first) == 19);
        first = minimum(first);
        setup(a);
        masks R = bit(114) - 1;
        go(0, (1u << 19) - 1, R);
        ++reps;
    }
    assert(cin.eof() && reps == 21166);
    cout << "parity " << parity << " nodes " << nodes << " leaves " << counted << " capacity "
         << valid << " minimal " << kept << "\n";
    cout << "visits";
    for (int d = 1; d <= 6; d++)
        cout << " " << offsets::visits[d];
    cout << "\n";
}
