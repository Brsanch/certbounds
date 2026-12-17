// Test five sites in a hyperplane. See docs/design/ternary_rank7.md.
#include <array>
#include <map>
#include <vector>
#ifdef NDEBUG
#error This check requires assertions.
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
#include "offsets.hpp"

using B = __uint128_t;
constexpr int Q = 729;
int ng[Q], id[Q], pts[84], chosen[84];
unsigned char depth[Q];

int add(int x, int y) {
    return x || y ? (x + y) % 3 + 3 * add(x / 3, y / 3) : 0;
}
int num(B a) {
    return __builtin_popcountll(a) + __builtin_popcountll(a >> 64);
}
int low(B a) {
    return uint64_t(a) ? __builtin_ctzll(a) : 64 + __builtin_ctzll(a >> 64);
}
B mask(int p) {
    return p < 0 ? B(0) : B(1) << p;
}
B ts[84][84], allow[84][84];
constexpr int k = 18;
void emit(B s);
// A completion must be a clique. Greedily build independent color
// classes and branch on the last vertex of a possible completion.
// Vertices in insufficient prefixes remain available in s.
void go(B s, int d) {

    if (d == k) {
        B a = 0;
        for (int j = 0; j < k; j++)
            a |= mask(chosen[j]);
        emit(a);
        return;
    }
    if (num(s) + d < k)
        return;
    int order[84], len = 0;
    int colors = 0;
    B rest = s;
    while (rest) {
        colors++;
        B layer = rest;
        while (layer) {
            int p = low(layer);
            layer &= ~(allow[d][p] | mask(p));
            rest ^= mask(p);
            order[len++] = p;
        }
        if (colors + d < k) {
            if (num(rest) + colors + d < k)
                return;
            len = 0;
        }
    }
    for (int j = len - 1; j >= 0; --j) {
        int i = order[j];
        s ^= mask(i);
        B next = s & allow[d][i];
        if (num(next) + d + 1 < k)
            continue;
        chosen[d] = i;
        for (B t = next; t; t &= t - 1) {
            int p = low(t);
            allow[d + 1][p] = allow[d][p] & ts[p][i];
        }
        go(next, d + 1);
    }
}
int sum3[Q][Q];
using Mat = array<int, 4>;
int det(Mat m) {
    return (m[0] * m[3] - m[1] * m[2]) % 3;
}
Mat diff(Mat a, Mat b) {
    for (int i = 0; i < 4; ++i)
        a[i] -= b[i];
    return a;
}
int act(Mat m, int x) {
    return (m[0] * (x % 3) + m[1] * (x / 3)) % 3 + 3 * ((m[2] * (x % 3) + m[3] * (x / 3)) % 3);
}

vector<int> basis;
// Mark sums on at most two base sites, then test pair and triple
// compatibility on the remaining projective points of H.
void frame(Mat a, Mat b) {
    basis.clear();
    for (int t = 0; t < 9; ++t)
        for (int x : {t, 9 * t, 81 * t, 91 * t, t + 9 * act(a, t) + 81 * act(b, t)})
            basis.push_back(x);
    fill(depth, depth + Q, 3);
    for (int x : basis)
        for (int y : basis)
            depth[sum3[x][y]] = 2;
    for (int x : basis)
        depth[x] = 1;
    depth[0] = 0;
    fill(id, id + Q, -1);
    int n = 0;
    for (int i = 1; i < Q; i++)
        if (depth[i] == 3 && i < ng[i]) {
            assert(n < 84);
            pts[n] = i;
            id[i] = id[ng[i]] = n++;
        }
    assert(n == 84);
    for (int i = 0; i < n; i++) {
        allow[0][i] = 0;
        for (int j = 0; j < n; j++) {
            int u = add(pts[i], pts[j]), v = add(pts[i], ng[pts[j]]);
            if (min(depth[u], depth[v]) >= 2)
                allow[0][i] |= mask(j);
            ts[i][j] = ~(mask(id[u]) | mask(id[v]));
        }
    }
}

struct SiteFrame {
    int L[5][9];
    SiteFrame(Mat a, Mat b) {
        for (int t = 0; t < 9; ++t) {
            L[0][t] = t;
            L[1][t] = 9 * t;
            L[2][t] = 81 * t;
            L[3][t] = 91 * t;
            L[4][t] = t + 9 * act(a, t) + 81 * act(b, t);
        }
    }
};
using Map = array<int, Q>;
vector<Map> sym;
vector<SiteFrame> reps;
int matrix[Q];
vector<Mat> G;
bool equiv(const SiteFrame &F, const SiteFrame &W, bool self) {
    // Map F's first three axes to the selected lines in W and its diagonal to the fourth.
    array<int, 5> p = {0, 1, 2, 3, 4};
    do {
        for (int v = 0; v < Q; v++) {
            int x = v % 9, u = v / 9 % 9, w = v / 81;
            matrix[sum3[sum3[W.L[p[0]][x]][W.L[p[1]][u]]][W.L[p[2]][w]]] = v;
        }
        for (auto g : G) {
            int image[3][9];
            for (int t = 0; t < 9; ++t) {
                int v = matrix[W.L[p[3]][act(g, t)]];
                for (int j = 0; j < 3; j++) {
                    image[j][t] = W.L[p[j]][v % 9];
                    v /= 9;
                }
            }
            auto send = [&](int v) {
                return sum3[sum3[image[0][v % 9]][image[1][v / 9 % 9]]][image[2][v / 81]];
            };
            bool ok = true;
            for (int t : {1, 3}) {
                int u = send(F.L[4][t]);
                bool hit = false;
                for (int z : W.L[p[4]])
                    if (z == u)
                        hit = true;
                if (!hit)
                    ok = false;
            }
            if (!ok)
                continue;
            if (!self)
                return true;
            Map h;
            for (int v = 0; v < Q; ++v)
                h[v] = send(v);
            sym.push_back(h);
        }
    } while (next_permutation(p.begin(), p.end()));
    return false;
}

bool maybe_in_H(int i, B s) {
    // All points on a line inside H could replace i.
    B opt = mask(84) - 1;
    for (B t = s; t; t &= t - 1) {
        int a = low(t);
        opt &= allow[0][a];
        for (B u = t & (t - 1); u; u &= u - 1)
            opt &= ts[a][low(u)];
    }
    assert(opt & mask(i));
    for (B t = opt ^ mask(i); t; t &= t - 1) {
        int j = low(t);
        B other = ~ts[i][j];
        if (num(other) == 2 && (other & opt) == other)
            return true;
    }
    return false;
}

map<int, int> omitted;
int tested, numsets;
void emit(B s) {
    // Keep a minimum under actual automorphisms of this frame.
    ++numsets;
    bool keep = true;
    for (auto &h : sym) {
        B other = 0;
        for (B t = s; t; t &= t - 1) {
            int i = id[h[pts[low(t)]]];
            assert(i >= 0);
            other |= mask(i);
        }
        if (other < s) {
            keep = false;
            break;
        }
    }
    if (!keep)
        return;
    int count = 0;
    vector<int> extra;
    for (int t : reps.back().L[4])
        if (t < ng[t])
            extra.push_back(t);
    assert(extra.size() == 4);
    int drop = 0;
    for (B t = s; t; t &= t - 1) {
        int i = low(t), x = pts[i];
        if (maybe_in_H(i, s ^ mask(i))) {
            ++drop;
            extra.push_back(x);
        } else
            offsets::y[count++] = x;
    }
    ++omitted[drop];
    ++tested;
    if (offsets::check(count, extra)) {
        puts("transverse search reached six fixed offsets");
        exit(1);
    }
}
void test(Mat A, Mat D) {
    SiteFrame F(A, D);
    for (const auto &W : reps)
        if (equiv(F, W, false))
            return;
    reps.push_back(F);
    frame(A, D);
    sym.clear();
    equiv(F, F, true);

    omitted.clear();
    tested = numsets = 0;
    go(mask(84) - 1, 0);
    printf("frame %zu sym %zu sets %d\n", reps.size(), sym.size(), numsets);
    printf("tests %d", tested);
    for (auto p : omitted)
        printf(" drop%d:%d", p.first, p.second);
    puts("");
    fflush(stdout);
}
int main() {
    offsets::init();
    for (int i = 0; i < Q; ++i) {
        for (int j = 0; j < Q; ++j)
            sum3[i][j] = add(i, j);
        ng[i] = sum3[i][i];
    }
    Mat I = {1, 0, 0, 1};
    vector<Mat> M;
    for (int i = 0; i < 81; ++i) {
        Mat m = {i % 3, i / 3 % 3, i / 9 % 3, i / 27};
        if (det(m))
            G.push_back(m);
        if (det(m) && det(diff(m, I)))
            M.push_back(m);
    }
    assert(M.size() == 27);
    int frames = 0;
    for (auto a : M)
        for (auto b : M)
            if (a < b && det(diff(a, b))) {
                test(a, b);
                ++frames;
            }
    assert(frames == 195);
    printf("%d frames\n", frames);
    printf("visits");
    for (int d = 1; d <= 6; d++)
        printf(" %lld", offsets::visits[d]);
    puts("");
}
