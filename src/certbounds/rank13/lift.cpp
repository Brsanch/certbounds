// Test pairs of mutually orthogonal completion planes for the pure case.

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
const int R = 729, N = R * R;
int plus6[R][R], neg[N], wt[N];
int add(int a, int b) { return R * plus6[a / R][b / R] + plus6[a % R][b % R]; }
using V = array<int, 18>;
V plusv(V x, V y) {
    for (int i = 0; i < 18; i++)
        x[i] = (x[i] + y[i]) % 3;
    return x;
}
int sp(const V &a, const V &b) {
    int v = 0;
    for (int i = 0; i < 18; i += 2)
        v += a[i] * b[i + 1] - a[i + 1] * b[i];
    return (v + 72) % 3;
}
vector<V> extend(vector<V> X, V g) {
    int n = X.size();
    for (int i = 0; i < 2 * n; i++) {
        auto v = plusv(X[i], g);
        X.push_back(v);
    }
    return X;
}
vector<V> F;
struct Line {
    int x, y;
    array<int, 4> p;
};
bool edge(const Line &a, const Line &b) {
    for (int x : {a.x, a.y})
        for (int y : {b.x, b.y})
            if (sp(F[x], F[y]))
                return false;
    for (int x : a.p)
        for (int y : b.p)
            if (wt[add(x, y)] < 6 || wt[add(x, neg[y])] < 6)
                return false;
    return true;
}
void solve() {
    vector<V> C(1);
    F.assign(1, {});
    for (int i = 0; i < 15; i++) {
        V x;
        for (int &v : x) {
            if (!(cin >> v) || v < 0 || v > 2)
                throw std::runtime_error("bad vector");
        }
        if (i < 3)
            C = extend(C, x);
        else
            F = extend(std::move(F), x);
    }
    assert(F.size() == N && C.size() == 27);
    vector<int> D;
    for (int a = 0; a < N; a++) {
        int k = 9;
        for (auto y : C) {
            int v = 0;
            for (int i = 0; i < 18; i += 2)
                v += ((F[a][i] + y[i]) % 3) || ((F[a][i + 1] + y[i + 1]) % 3);
            k = min(k, v);
        }
        wt[a] = k;
        if (k >= 7 && a < neg[a])
            D.push_back(a);
    }
    cout << "points " << D.size() << flush;
    vector<Line> L;
    for (int x : D)
        for (int y : D) {
            if (y <= x)
                continue;
            int z = add(x, y);
            if (wt[z] < 7 || min(z, neg[z]) <= y)
                continue;
            int w = add(x, neg[y]);
            if (wt[w] < 7 || min(w, neg[w]) <= y || !sp(F[x], F[y]))
                continue;
            L.push_back({x, y, {x, y, z, w}});
        }
    cout << " lines " << L.size() << flush;
    long long E = 0;
    for (int i = 0; i < int(L.size()); i++)
        for (int j = 0; j < i; j++)
            E += edge(L[i], L[j]);
    cout << " edges " << E << endl;
    assert(!E);
}
int main() {
    for (int x = 0; x < R; x++)
        for (int y = 0; y < R; y++)
            plus6[x][y] = 3 * plus6[x / 3][y / 3] + (x % 3 + y % 3) % 3;
    for (int i = 0; i < N; i++)
        neg[i] = add(i, i);
    int num;
    string t;
    while (cin >> num >> t) {
        cout << num << " " << t << " ";
        solve();
    }
}
