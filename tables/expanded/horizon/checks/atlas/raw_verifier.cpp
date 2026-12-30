// Exact support checker. The Python driver supplies field and matrix data.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

struct IndepGF {
    int p = 2, deg = 1, Q = 2, sub_q = 1;
    std::vector<std::vector<uint16_t>> add, sub, mul;
    std::vector<uint16_t> inv, conj;

    void init(int prime, int d, const std::vector<int>& poly) {
        p = prime; deg = d;
        Q = 1; for (int i = 0; i < deg; ++i) Q *= p;
        sub_q = 1;
        if (deg % 2 == 0) for (int i = 0; i < deg / 2; ++i) sub_q *= p;
        add.assign(Q, std::vector<uint16_t>(Q, 0));
        sub.assign(Q, std::vector<uint16_t>(Q, 0));
        mul.assign(Q, std::vector<uint16_t>(Q, 0));
        inv.assign(Q, 0);
        conj.assign(Q, 0);

        std::vector<int> pw(deg + 1, 1);
        for (int i = 1; i <= deg; ++i) pw[i] = pw[i - 1] * p;
        auto dec = [&](int u, std::vector<int>& digs) {
            for (int i = 0; i < deg; ++i) digs[i] = (u / pw[i]) % p;
        };
        auto enc = [&](const std::vector<int>& digs) -> uint16_t {
            int s = 0; for (int i = 0; i < deg; ++i) s += ((digs[i] % p + p) % p) * pw[i];
            return (uint16_t)s;
        };
        std::vector<int> da(deg), db(deg), ds(deg), dd(deg), pr(2 * deg);
        for (int a = 0; a < Q; ++a) {
            dec(a, da);
            for (int b = 0; b < Q; ++b) {
                dec(b, db);
                for (int i = 0; i < deg; ++i) {
                    ds[i] = (da[i] + db[i]) % p;
                    dd[i] = (da[i] - db[i] + p) % p;
                }
                add[a][b] = enc(ds);
                sub[a][b] = enc(dd);
                std::fill(pr.begin(), pr.end(), 0);
                for (int i = 0; i < deg; ++i) if (da[i])
                    for (int j = 0; j < deg; ++j) if (db[j])
                        pr[i + j] = (pr[i + j] + da[i] * db[j]) % p;
                for (int k = 2 * deg - 2; k >= deg; --k) {
                    int c = pr[k];
                    if (c) {
                        int sh = k - deg;
                        for (int j = 0; j <= deg; ++j)
                            pr[sh + j] = ((pr[sh + j] - c * poly[j]) % p + p) % p;
                    }
                }
                mul[a][b] = enc(pr);
            }
        }
        for (int a = 1; a < Q; ++a)
            for (int b = 1; b < Q; ++b)
                if (mul[a][b] == 1) { inv[a] = (uint16_t)b; break; }
        if (deg % 2 == 0) {
            for (int a = 0; a < Q; ++a) {
                uint16_t r = 1, b = (uint16_t)a;
                int e = sub_q;
                while (e > 0) { if (e & 1) r = mul[r][b]; b = mul[b][b]; e >>= 1; }
                conj[a] = r;
            }
        }
    }
};

struct RawHermDFS {
    const IndepGF* F;
    int t, n, w;
    uint16_t cols[32][16];

    uint64_t subsets = 0;

    // Index-ordered supports. Quotient by each selected column using its
    // first nonzero coordinate. Retain only the remaining columns.
    bool visit(uint16_t a[][16], int height, int left, int start) {
        uint16_t b[32][16];
        for (int c=start; c<=n-left; ++c) {
            int pivot=0;
            while (pivot<height && !a[c][pivot]) ++pivot;
            if (pivot==height) return false;
            if (left==1) { ++subsets; continue; }
            uint16_t factor[16];
            for (int j=pivot+1; j<height; ++j)
                factor[j]=F->mul[F->inv[a[c][pivot]]][a[c][j]];
            for (int i=c+1; i<n; ++i) {
                const auto &row=F->mul[a[i][pivot]];
                if (left==2) {
                    int j=0;
                    while (j<pivot && !a[i][j]) ++j;
                    if (j==pivot) {
                        ++j;
                        while (j<height && a[i][j]==row[factor[j]]) ++j;
                        if (j==height) return false;
                    }
                    ++subsets;
                } else {
                    for (int j=0; j<pivot; ++j) b[i][j]=a[i][j];
                    for (int j=pivot+1; j<height; ++j)
                        b[i][j-1]=F->sub[a[i][j]][row[factor[j]]];
                }
            }
            if (left>2 && !visit(b,height-1,left-1,c+1)) return false;
        }
        return true;
    }
};
static int mat_rank(const IndepGF& F, int rows, int cols, std::vector<std::vector<uint16_t>> M) {
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i) if (M[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(M[r], M[piv]);
        uint16_t ip = F.inv[M[r][c]];
        if (ip != 1) for (int j = c; j < cols; ++j) M[r][j] = F.mul[ip][M[r][j]];
        for (int i = r + 1; i < rows; ++i) {
            uint16_t fac = M[i][c];
            if (!fac) continue;
            for (int j = c; j < cols; ++j)
                if (M[r][j]) M[i][j] = F.sub[M[i][j]][F.mul[fac][M[r][j]]];
        }
        ++r;
    }
    return r;
}

int main() {
    // Protocol:
    //   kind (HERM|GRAPH) p deg n rows cols d_target
    //   deg+1 ints for mod_poly
    //   rows * cols uint16 entries
    std::string kind;
    int p, deg, n, rows, cols, d_target;
    if (!(std::cin >> kind >> p >> deg >> n >> rows >> cols >> d_target)) return 2;
    if (p < 2 || deg < 1 || deg > 16) {
        printf("FAIL bounds p=%d deg=%d\n", p, deg);
        return 2;
    }
    long long Q_chk = 1;
    for (int i = 0; i < deg; ++i) {
        if (Q_chk > 1024 / p) {
            printf("FAIL bounds field size overflow\n");
            return 2;
        }
        Q_chk *= p;
    }
    int w = d_target - 1;
    if (n < 1 || n > 32 || rows < 1 || cols < 1 || d_target < 1 || w < 0 || w > std::min(16, n)) {
        printf("FAIL bounds n=%d rows=%d cols=%d d=%d w=%d\n", n, rows, cols, d_target, w);
        return 2;
    }
    if (kind == "HERM") {
        if (rows < 1 || rows > 16 || cols != n || w > rows) {
            printf("FAIL bounds HERM n=%d t=%d cols=%d w=%d\n", n, rows, cols, w);
            return 2;
        }
    } else if (kind == "GRAPH") {
        if (rows != n || cols != n) {
            printf("FAIL bounds GRAPH n=%d rows=%d cols=%d\n", n, rows, cols);
            return 2;
        }
    } else {
        printf("FAIL unknown kind %s\n", kind.c_str());
        return 2;
    }
    std::vector<int> poly(deg + 1);
    for (int i = 0; i <= deg; ++i) {
        if (!(std::cin >> poly[i])) return 2;
    }
    std::vector<std::vector<uint16_t>> M(rows, std::vector<uint16_t>(cols));
    for (int r = 0; r < rows; ++r)
        for (int c = 0; c < cols; ++c) {
            unsigned v;
            if (!(std::cin >> v) || v >= (unsigned)Q_chk) {
                printf("FAIL bounds entry (%d,%d)\n", r, c);
                return 2;
            }
            M[r][c] = (uint16_t)v;
        }

    IndepGF F;
    F.init(p, deg, poly);
    for (int i=1;i<F.Q;++i) if (!F.inv[i]) return 2;
    auto t0 = std::chrono::steady_clock::now();

    if (kind == "HERM") {
        int rk = mat_rank(F, rows, cols, M);
        if (rk != rows) { printf("FAIL rank %d != %d\n", rk, rows); return 1; }
        for (int i = 0; i < rows; ++i)
            for (int j = i; j < rows; ++j) {
                uint16_t acc = 0;
                for (int c = 0; c < cols; ++c)
                    acc = F.add[acc][F.mul[M[i][c]][F.conj[M[j][c]]]];
                if (acc != 0) { printf("FAIL comm (%d,%d)\n", i, j); return 1; }
            }
        RawHermDFS ver;
        ver.F = &F; ver.t = rows; ver.n = cols; ver.w = w; ver.subsets = 0;
        for (int c = 0; c < cols; ++c)
            for (int r = 0; r < rows; ++r) ver.cols[c][r] = M[r][c];
        bool ok = (w <= 0) ? true : ver.visit(ver.cols,rows,w,0);
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (!ok) { printf("FAIL dist\n"); return 1; }
        printf("OK HERM rank=%d comm=0 subsets=%llu sec=%.3f\n", rk, (unsigned long long)ver.subsets, sec);
        return 0;
    } else if (kind == "GRAPH") {
        if (rows != n || cols != n) { printf("FAIL shape\n"); return 1; }
        for (int i = 0; i < n; ++i) {
            if (M[i][i] != 0) { printf("FAIL diag %d\n", i); return 1; }
            for (int j = i + 1; j < n; ++j)
                if (M[i][j] != M[j][i]) { printf("FAIL sym (%d,%d)\n", i, j); return 1; }
        }
        // Each archived graph has prime length 29 and is invariant under the
        // full rotation. Thus every 12-set has exactly 29 distinct rotations.
        if (n!=29 || w!=12) return 2;
        for (int i=0;i<n;++i) for (int j=0;j<n;++j)
            if (M[i][j]!=M[(i+1)%n][(j+1)%n]) return 2;
        std::vector<int> S(w);
        for (int i = 0; i < w; ++i) S[i] = i;
        uint64_t subsets = 0;
        while (true) {
            unsigned mask=0;
            for (int x : S) mask|=1u<<x;
            bool least=true;
            for (int x=1;x<n;++x) {
                unsigned r=(mask>>x)|((mask&((1u<<x)-1))<<(n-x));
                if (r<mask) {least=false;break;}
            }
            if (least) {
            bool inS[32]{};
            for (int x : S) inS[x] = true;
            std::vector<std::vector<uint16_t>> sub(w, std::vector<uint16_t>(n - w));
            int col_i = 0;
            for (int u = 0; u < n; ++u) {
                if (inS[u]) continue;
                for (int i = 0; i < w; ++i) sub[i][col_i] = M[u][S[i]];
                ++col_i;
            }
            if (mat_rank(F, w, n - w, sub) < w) { printf("FAIL dist\n"); return 1; }
            subsets+=n;
            }
            int idx = w - 1;
            while (idx >= 0 && S[idx] == n - w + idx) --idx;
            if (idx < 0) break;
            ++S[idx];
            for (int j = idx + 1; j < w; ++j) S[j] = S[j - 1] + 1;
        }
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("OK GRAPH sym=1 diag=0 subsets=%llu sec=%.3f\n", (unsigned long long)subsets, sec);
        return 0;
    }
    return 2;
}
