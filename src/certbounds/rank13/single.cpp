// Test lifts of a shortest word without a disjoint short partner.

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
const int R = 243, N = R * R;
using V = array<int, 16>;
int plus5[R][R], neg[N], U[N], D[N];
int add(int a, int b) { return R * plus5[a / R][b / R] + plus5[a % R][b % R]; }
int sp(const V &a, const V &b) {
    int v = 0;
    for (int i = 0; i < 16; i += 2)
        v += a[i] * b[i + 1] - a[i + 1] * b[i];
    return (v + 72) % 3;
}
void extend(vector<V> &X, V g) {
    int n = X.size();
    for (int i = 0; i < 2 * n; i++) {
        V v = X[i];
        for (int j = 0; j < 16; j++)
            v[j] = (v[j] + g[j]) % 3;
        X.push_back(v);
    }
}
vector<V> F;
bool pairgood(int x, int y) {
    return !sp(F[x], F[y]) && D[add(x, y)] >= 5 && D[add(x, neg[y])] >= 5;
}
long long clique(const vector<int> &c, int n) {
    if (int(c.size()) < n)
        return 0;
    if (n == 1)
        return c.size();
    long long L = 0;
    for (int i = 0; i < int(c.size()); i++) {
        vector<int> t;
        for (int j = 0; j < i; j++)
            if (pairgood(c[i], c[j]))
                t.push_back(c[j]);
        L += clique(t, n - 1);
    }
    return L;
}
void solve() {
    vector<V> C(1);
    F.assign(1, {});
    for (int i = 0; i < 14; i++) {
        V x;
        for (int &v : x) {
            if (!(cin >> v) || v < 0 || v > 2)
                throw std::runtime_error("bad vector");
        }
        extend(i < 4 ? C : F, x);
    }
    assert(F.size() == N && C.size() == 81);
    vector<int> P;
    for (int a = 0; a < N; a++) {
        U[a] = D[a] = 8;
        for (int j = 0; j < 81; j++) {
            int v = 0;
            for (int i = 0; i < 16; i += 2)
                v += ((F[a][i] + C[j][i]) % 3) || ((F[a][i + 1] + C[j][i + 1]) % 3);
            int &k = j < 9 ? U[a] : D[a];
            k = min(k, v);
        }
        if (D[a] >= 6 && a < neg[a])
            P.push_back(a);
    }
    vector<int> Q;
    int planes = 0;
    long long five = 0;
    for (int x : P) {
        if (U[x] >= 5)
            Q.push_back(x);
        for (int y : P)
            if (x < y && sp(F[x], F[y]) && D[add(x, y)] >= 6 && D[add(x, neg[y])] >= 6 &&
                U[x] >= 6 && U[y] >= 6 && U[add(x, y)] >= 6 && U[add(x, neg[y])] >= 6) {
                planes++;
                vector<int> q;
                for (int z : P) {
                    if (U[z] < 4 || sp(F[x], F[z]) || sp(F[y], F[z]))
                        continue;
                    bool ok = true;
                    for (int w : {x, y, add(x, y), add(x, neg[y])})
                        if (!pairgood(z, w))
                            ok = false;
                    if (ok)
                        q.push_back(z);
                }
                five += clique(q, 5);
            }
    }
    long long m = clique(Q, 6);
    cout << "deep " << P.size() << " planes " << planes << " points " << Q.size() << " cliques "
         << m << " five " << five << endl;
    assert(!m && planes <= 6 && !five);
}
int main() {
    for (int i = 0; i < R; i++)
        for (int j = 0; j < R; j++)
            plus5[i][j] = 3 * plus5[i / 3][j / 3] + (i % 3 + j % 3) % 3;
    for (int i = 0; i < N; i++)
        neg[i] = add(i, i);
    int i;
    string s;
    while (cin >> i >> s) {
        cout << i << " " << s << " ";
        solve();
    }
}
