// Test lifts of a shortest word with a disjoint short partner.

#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using W = array<int, 16>;
constexpr int R = 243, N = R * R;
int tab[R][R], ng[N], U[N], D[N];
W F[N], V[81];
int add(int x, int y) { return R * tab[x / R][y / R] + tab[x % R][y % R]; }
W sum(W x, const W &y) {
    for (int i = 0; i < 16; i++)
        x[i] = (x[i] + y[i]) % 3;
    return x;
}
int sp(const W &x, const W &y) {
    int v = 0;
    for (int i = 0; i < 16; i += 2)
        v += x[i] * y[i + 1] - x[i + 1] * y[i];
    return (v + 48) % 3;
}
int sym(int x, int y) { return sp(F[x], F[y]); }
int wt(const W &x, const W &y) {
    int d = 0;
    for (int i = 0; i < 16; i += 2)
        d += ((x[i] + y[i]) % 3 || (x[i + 1] + y[i + 1]) % 3);
    return d;
}
void populate(W *W0, int k) {
    W0[0] = {};
    for (int i = 0, j = 1; i < k; i++, j *= 3) {
        W a;
        for (int &x : a) {
            if (!(cin >> x) || x < 0 || x > 2)
                throw std::runtime_error("bad vector");
        }
        for (int p = 0; p < 2 * j; p++)
            W0[p + j] = sum(W0[p], a);
    }
}
int minimum() {
    int r = 8;
    for (int p = 1; p < 9; p++)
        r = min(r, wt(V[p], W{}));
    for (int p = 9; p < 81; p++)
        assert(wt(V[p], W{}) >= 7);
    assert(sp(V[9], V[27]));
    for (int p : {1, 3})
        for (int j : {1, 3, 9, 27})
            assert(!sp(V[p], V[j]));
    return r;
}
int small(int a) { return min(a, ng[a]); }
int minweight;
bool edge(int x, int y) {
    return !sym(x, y) && D[add(x, y)] >= 5 && D[add(x, ng[y])] >= 5 &&
           min(U[add(x, y)], U[add(x, ng[y])]) >= minweight - 2;
}
struct Plane {
    int x, y;
    array<int, 4> points;
};
bool fits(int a, Plane B) {
    for (int b : B.points)
        if (!edge(a, b))
            return false;
    return true;
}
bool fits(Plane A, Plane B) {
    for (int a : A.points)
        if (!fits(a, B))
            return false;
    return true;
}
vector<int> high;
vector<Plane> lines(int w) {
    vector<Plane> L;
    int bound = max(6 - w, w - 1);
    for (int x : high)
        if (U[x] >= bound)
            for (int y : high) {
                if (y <= x || U[y] < bound)
                    continue;
                int u = add(x, y), v = add(x, ng[y]);
                if (small(u) <= y || small(v) <= y || D[u] < 6 || D[v] < 6 || U[u] < bound ||
                    U[v] < bound || !sym(x, y))
                    continue;
                L.push_back({x, y, {x, y, u, v}});
            }
    return L;
}
bool tritest(int x, int y, int z) {
    for (int a : {y, ng[y]})
        for (int b : {z, ng[z]}) {
            int u = add(x, add(a, b));
            if (D[u] < 4 || U[u] < minweight - 3)
                return false;
        }
    return true;
}
long long countaxes, countplane;
vector<int> chosen;
vector<Plane> extras;
bool extendable(int x) {
    for (int y : chosen)
        for (int z : chosen)
            if (y < z && !tritest(x, y, z))
                return false;
    for (int i = 0; i < int(extras.size()); i++)
        for (int a : extras[i].points) {
            for (int j = 0; j < i; j++)
                for (int b : extras[j].points)
                    if (!tritest(x, a, b))
                        return false;
            for (int y : chosen)
                if (!tritest(x, a, y))
                    return false;
        }
    return true;
}
bool transverse(int x, int y) {
    for (int t = 1; t < N; t++) {
        if (t > ng[t] || D[t] < 5 || U[t] < minweight - 2 || !sym(t, x) || !sym(t, y))
            continue;
        bool ok = true;
        for (int z : chosen)
            if (z != x && z != y && sym(t, z))
                ok = false;
        for (auto B : extras)
            if (sym(t, B.x) || sym(t, B.y))
                ok = false;
        if (!ok)
            continue;
        for (int a : {0, x, ng[x]})
            for (int b : {0, y, ng[y]}) {
                int h = add(t, add(a, b));
                if (D[h] < 5 || U[h] < minweight - 2)
                    ok = false;
                if (!ok)
                    break;
                for (int z : chosen)
                    if (z != x && z != y && (min(D[add(h, z)], D[add(h, ng[z])]) < 4))
                        ok = false;
                for (auto B : extras)
                    for (int z : B.points)
                        if (min(D[add(h, z)], D[add(h, ng[z])]) < 4)
                            ok = false;
            }
        if (ok)
            return true;
    }
    return false;
}
bool walk(const vector<int> &opts, int w) {
    if (opts.size() + chosen.size() < size_t(w))
        return false;
    if (chosen.size() == size_t(w)) {
        countaxes++;
        if (w <= 1)
            return true;
        bool dep = false;
        for (int mask = 0; mask < 1 << (w - 1); mask++) {
            int a = chosen[0];
            for (int j = 1; j < w; j++)
                a = add(a, mask >> (j - 1) & 1 ? chosen[j] : ng[chosen[j]]);
            if (!a)
                dep = true;
        }
        if (!dep)
            return false;
        for (int x : chosen)
            for (int y : chosen)
                if (y < x && !transverse(x, y))
                    return false;
        return true;
    }
    for (int i = 0; i < int(opts.size()); i++) {
        int x = opts[i];
        if (!extendable(x))
            continue;
        chosen.push_back(x);
        vector<int> tail;
        for (int j = i + 1; j < int(opts.size()); j++)
            if (edge(x, opts[j]))
                tail.push_back(opts[j]);
        if (walk(tail, w))
            return true;
        chosen.pop_back();
    }
    return false;
}
bool planes(const vector<Plane> &L, const vector<int> &P, int w) {
    if (int(L.size() + extras.size()) < 6 - w)
        return false;
    if (int(extras.size()) == 6 - w) {
        countplane++;
        return walk(P, w > 2 ? w : w - 1);
    }
    for (int i = 0; i < int(L.size()); i++) {
        bool ok = true;
        for (int x : L[i].points)
            if (!extendable(x))
                ok = false;
        if (!ok)
            continue;
        vector<int> A;
        for (int x : P)
            if (fits(x, L[i]))
                A.push_back(x);
        vector<Plane> tail;
        for (int j = i + 1; j < int(L.size()); j++)
            if (fits(L[i], L[j]))
                tail.push_back(L[j]);
        extras.push_back(L[i]);
        if (planes(tail, A, w))
            return true;
        extras.pop_back();
    }
    return false;
}
void solve(int z) {
    populate(V, 4);
    populate(F, 10);
    int r = minimum();
    if (z) {
        if (V[9][14] * V[27][15] % 3 != V[9][15] * V[27][14] % 3) {
            cout << " rank2-null" << endl;
            return;
        }
    }
    high.clear();
    for (int i = 0; i < N; i++) {
        D[i] = 8;
        U[i] = 8;
        for (int j = 0; j < 9; j++)
            U[i] = min(U[i], wt(F[i], V[j]));
        for (int j = 9; j < 81; j++)
            D[i] = min(D[i], wt(F[i], V[j]));
        if (i < ng[i] && D[i] >= 6)
            high.push_back(i);
    }
    cout << " r " << r << " P " << high.size();
    for (int w = 1; w <= min(r, 6); w++) {
        if (w + r < 7)
            continue;
        minweight = w;
        countaxes = 0;
        chosen.clear();
        vector<int> P;
        for (int x : high)
            if (U[x] >= max(7 - w, w - 1))
                P.push_back(x);
        cout << " w" << w;
        countplane = 0;
        extras.clear();
        vector<Plane> L;
        if (w < 6)
            L = lines(w);
        bool possible = planes(L, P, w);
        assert(!possible);
        cout << " L" << L.size() << " A" << P.size() << " B" << countplane;
        cout << " C" << countaxes << (possible ? " OPEN" : "");
    }
    cout << endl;
}
int main() {
    for (int x = 0; x < R; x++)
        for (int y = 0; y < R; y++)
            tab[x][y] = 3 * tab[x / 3][y / 3] + (x % 3 + y % 3) % 3;
    for (int i = 0; i < N; i++)
        ng[i] = add(i, i);
    int t, z, j;
    while (cin >> t >> z >> j) {
        cout << t << " " << z << " " << j;
        solve(z);
    }
}
