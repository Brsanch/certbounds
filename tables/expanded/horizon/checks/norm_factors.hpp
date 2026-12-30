// Factor a monic polynomial of degree at most 14 over the quadratic field.
// Encoding a+i b by a + q b. No random choices or assumed factorization patterns.
#include <vector>
#include <map>
#include <algorithm>
#include <cassert>
#include <stdexcept>
#ifdef NDEBUG
#error enable assertions
#endif
namespace factor {
using namespace std;
using Poly = vector<int>; // increasing degree, empty is zero
static int q, nu, order, sum[361][361], product[361][361], neg[361], recip[361], conjtable[361];
int enc(int a, int b) { return (a % q + q) % q + q * ((b % q + q) % q); }
void init(int p, int v) {
    assert(p == 11 || p == 13 || p == 17 || p == 19);
    q = p;
    nu = v;
    order = q * q;
    for (int x = 0; x < order; ++x) {
        int a = x % q, b = x / q;
        neg[x] = enc(-a, -b);
        conjtable[x] = enc(a, -b);
        for (int y = 0; y < order; ++y) {
            int c = y % q, d = y / q;
            sum[x][y] = enc(a + c, b + d);
            product[x][y] = enc(a * c + nu * b * d, a * d + b * c);
            if (product[x][y] == 1)
                recip[x] = y;
        }
        if (x)
            assert(recip[x]);
    }
}
void trim(Poly &p) {
    while (!p.empty() && !p.back())
        p.pop_back();
}
Poly bar(Poly a) {
    for (int &x : a)
        x = conjtable[x];
    return a;
}
Poly normalize(Poly a) {
    assert(!a.empty());
    int c = recip[a.back()];
    for (int &x : a)
        x = product[x][c];
    return a;
}
Poly times(const Poly &a, const Poly &b) {
    if (a.empty() || b.empty())
        return {};
    Poly p(a.size() + b.size() - 1);
    for (int i = 0; i < int(a.size()); ++i)
        for (int j = 0; j < int(b.size()); ++j)
            p[i + j] = sum[p[i + j]][product[a[i]][b[j]]];
    return p;
}
Poly divide(Poly a, const Poly &b, bool exact = false) {
    assert(!b.empty());
    if (a.size() < b.size()) {
        assert(!exact || a.empty());
        return a;
    }
    Poly t;
    if (exact)
        t.resize(a.size() - b.size() + 1);
    while (a.size() >= b.size()) {
        int k = int(a.size() - b.size());
        int z = product[a.back()][recip[b.back()]];
        if (exact)
            t[k] = z;
        for (int j = 0; j < int(b.size()); ++j)
            a[k + j] = sum[a[k + j]][product[neg[z]][b[j]]];
        trim(a);
    }
    if (exact) {
        assert(a.empty());
        return t;
    }
    return a;
}
Poly gcdpoly(Poly a, Poly b) {
    while (!b.empty()) {
        Poly r = divide(a, b);
        a.swap(b);
        b.swap(r);
    }
    return normalize(a);
}
Poly power(Poly a, int n, const Poly &f) {
    Poly x{1};
    while (n > 0) {
        if (n % 2)
            x = divide(times(x, a), f);
        n /= 2;
        if (n)
            a = divide(times(a, a), f);
    }
    return x;
}
// On a squarefree input recover either a nonconstant fixed element or none.
Poly fixed(const Poly &f) {
    int d = int(f.size()) - 1;
    int A[14][14]{}, pivot[14]{};
    Poly x = power({0, 1}, order, f), w{1};
    for (int j = 0; j < d; ++j) {
        for (int k = 0; k < int(w.size()); ++k)
            A[k][j] = w[k];
        A[j][j] = sum[A[j][j]][neg[1]];
        w = divide(times(w, x), f);
    }
    int r = 0;
    for (int j = 1; j < d; ++j) {
        int k = r;
        while (k < d && !A[k][j])
            ++k;
        if (k == d) {
            Poly z(j + 1);
            z[j] = 1;
            for (int i = 0; i < r; ++i)
                z[pivot[i]] = neg[A[i][j]];
            return z;
        }
        swap(A[r], A[k]);
        int a = recip[A[r][j]];
        for (int c = j; c < d; ++c)
            A[r][c] = product[A[r][c]][a];
        for (int i = 0; i < d; ++i)
            if (i != r && A[i][j]) {
                int b = neg[A[i][j]];
                for (int c = j; c < d; ++c)
                    A[i][c] = sum[A[i][c]][product[b][A[r][c]]];
            }
        pivot[r++] = j;
    }
    return {};
}
void split(const Poly &f, map<Poly, int> &factors) {
    int d = int(f.size()) - 1;
    assert(f.back() == 1 && d >= 1 && d <= 14 && d < q);
    if (d == 1) {
        ++factors[f];
        return;
    }
    Poly df(d);
    for (int i = 1; i <= d; ++i)
        df[i - 1] = product[i][f[i]];
    auto a = gcdpoly(f, df);
    if (a.size() == 1) {
        Poly z = fixed(f);
        if (z.empty()) {
            ++factors[f];
            return;
        }
        assert(power(z, order, f) == z);
        Poly y = power(z, q, f);
        z.resize(d);
        y.resize(d);
        Poly r(d);
        for (int j = 0; j < d; ++j)
            r[j] = sum[z[j]][y[j]];
        trim(r);
        if (r.size() <= 1) {
            r.resize(d);
            for (int j = 0; j < d; ++j)
                r[j] = product[sum[z[j]][neg[y[j]]]][recip[q]];
            trim(r);
        }
        assert(r.size() > 1 && power(r, q, f) == r);
        for (int t = 0; t < q; ++t) {
            auto u = r;
            u[0] = sum[u[0]][neg[t]];
            a = gcdpoly(f, u);
            if (a.size() > 1)
                break;
        }
    }
    assert(a.size() > 1 && a.size() < f.size());
    split(a, factors);
    split(divide(f, a, true), factors);
}
vector<Poly> lifts(const Poly &g) {
    map<Poly, int> factors;
    split(g, factors);
    Poly check{1};
    for (auto &[p, n] : factors)
        for (int i = 0; i < n; ++i)
            check = times(check, p);
    assert(check == g);
    vector<Poly> out{Poly{1}};
    for (auto &[p, n] : factors) {
        Poly b = bar(p);
        if (b == p) {
            if (n % 2)
                return {};
            for (auto &t : out)
                for (int k = 0; k < n / 2; ++k)
                    t = times(t, p);
        } else if (p < b) {
            assert(factors.at(b) == n);
            vector<Poly> next;
            for (auto &t : out)
                for (int j = 0; j <= n; ++j) {
                    auto c = t;
                    for (int k = 0; k < n; ++k)
                        c = times(c, k < j ? p : b);
                    next.push_back(c);
                }
            out.swap(next);
        }
    }
    for (const auto &a : out)
        assert(times(a, bar(a)) == g);
    return out;
}
} // namespace factor
