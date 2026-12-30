// Exact column independence and Hermitian replay for the length 50/51 parents.
// F16 uses bits in the basis 1,w,w^2,w^3 with w^4=w+1.
// F49 uses x+7y for x+yw with w^2=w+4. All input coefficients are field symbols.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <type_traits>

namespace {
using F = std::uint8_t;
using Word = std::uint64_t;

void require(bool ok, const char* reason) {
    if (!ok) {
        std::fprintf(stderr, "%s\n", reason);
        std::exit(1);
    }
}
int read_int() {
    int x;
    require(std::scanf("%d", &x) == 1, "missing integer");
    return x;
}

// Each nibble is an independent F16 element. No carry may cross a lane.
Word times_w(Word x) {
    constexpr Word mask = 0x8888888888888888ULL;
    Word carry = (x & mask) >> 3;
    return ((x & ~mask) << 1) ^ carry ^ (carry << 1);
}
Word scale(Word x, unsigned b) {
    Word y = 0;
    while (b) {
        if (b & 1) y ^= x;
        x = times_w(x);
        b >>= 1;
    }
    return y;
}

template<int q, int k, int d>
struct Replay {
    static constexpr int n = q == 4 ? 51 : 50, Q = q*q, r = (n-k)/2, degree = n-r;
    static constexpr int s = d-1, f = s-3, limit = n*f/s, denominator = 360360;
    static constexpr int shift = q == 7 ? 12 : (k == 27 ? 0 : 6);
    static_assert(s >= 6 && s <= 13 && r >= s && r <= 19 && n-2*r == k);
    using Column = std::conditional_t<q == 4, Word, std::array<F, r>>;
    F mul[Q][Q]{}, sub[Q][Q]{}, inv[Q]{}, bar[Q]{}, G[r][n]{};
    int pos[s]{};
    Word weighted = 0;

    static F add(int a, int b) {
        if (q == 4) return a ^ b;
        return (a+b)%7 + 7*((a/7+b/7)%7);
    }
    static F negative(int a) {
        if (q == 4) return a;
        return (7-a%7)%7 + 7*((7-a/7)%7);
    }
    static F multiply(int a, int b) {
        if (q == 4) {
            int c = 0;
            while (b) {
                if (b & 1) c ^= a;
                b >>= 1;
                a = (a << 1) ^ ((a & 8) ? 19 : 0);
            }
            return c;
        }
        int x = a%7, y = a/7, u = b%7, v = b/7;
        return (x*u+4*y*v)%7 + 7*((x*v+y*u+y*v)%7);
    }

    void setup() {
        for (int a = 0; a < Q; ++a) for (int b = 0; b < Q; ++b) {
            mul[a][b] = multiply(a,b);
            sub[a][b] = add(a,negative(b));
            if (mul[a][b] == 1) inv[a] = b;
            if (q == 4) {
                constexpr Word ones = 0x1111111111111111ULL;
                require(scale(ones*a,b) == ones*mul[a][b], "packed arithmetic");
            }
        }
        F power[Q] = {1};
        for (int i = 1; i < Q; ++i) {
            power[i] = mul[power[i-1]][q == 4 ? 2 : 7];
            require(inv[i] && (power[i] == 1) == (i == Q-1), "field order");
        }
        for (int i = 0; i < Q-1; ++i) bar[power[i]] = power[q*i%(Q-1)];

        for (int j = 0; j <= degree; ++j) {
            int a = read_int();
            require(a >= 0 && a < Q, "field symbol");
            for (int i = 0; i < r; ++i) G[i][i+j] = a;
        }
        // Both end blocks are triangular with nonzero diagonal.
        require(G[0][0] && G[0][degree] == 1, "monic generator and triangular rank");
        F rem[n+1] = {};
        rem[n] = 1;
        rem[0] = negative(power[shift]);
        for (int j = r; j >= 0; --j) {
            F a = rem[degree+j];
            for (int i = 0; i <= degree; ++i)
                rem[j+i] = sub[rem[j+i]][mul[a][G[0][i]]];
        }
        for (F a : rem) require(!a, "generator does not divide twisted modulus");
        gram(r);
    }

    void gram(int rows) const {
        for (int i = 0; i < rows; ++i) for (int j = 0; j < rows; ++j) {
            F x = 0;
            for (int l = 0; l < n; ++l) x = add(x,mul[G[i][l]][bar[G[j][l]]]);
            require(!x, "nonzero Hermitian Gram matrix");
        }
    }

    // The first r-h shifts vanish on the last h sites. A relation among
    // their columns lifts to the parent by adding at most those h columns,
    // since the last h shifts restrict there to an invertible block.
    void restrict_and_scale(int h) {
        require(q == 7 && h >= 0 && h <= 2, "shortening");
        int m = 0, rows = r-h;
        F lift[q] = {};
        for (int a = 1; a < Q; ++a) {
            int norm = mul[a][bar[a]];
            require(norm > 0 && norm < q, "norm outside base field");
            lift[norm] = a;
        }
        for (int j = 0; j < n-h; ++j) {
            int v = read_int();
            require(v >= 0 && v < q && (!v || lift[v]), "invalid norm");
            m += (v != 0);
            for (int i = 0; i < rows; ++i) G[i][j] = mul[G[i][j]][lift[v]];
        }
        gram(rows);
        int rank = 0;
        for (int j = 0; j < n-h && rank < rows; ++j) {
            int p = rank;
            while (p < rows && !G[p][j]) ++p;
            if (p == rows) continue;
            std::swap(G[p],G[rank]);
            for (int i = rank+1; i < rows; ++i) {
                F a = mul[G[i][j]][inv[G[rank][j]]];
                for (int l = j; l < n-h; ++l) G[i][l] = sub[G[i][l]][mul[a][G[rank][l]]];
            }
            ++rank;
        }
        require(rank == rows, "restricted rank");
        std::printf("CHILD %d %d %d\n",m,m-2*rank,d-h);
    }

    Column normalize(Column a) const {
        if constexpr (q == 4) {
            require(a != 0, "dependent prefix");
            int p = __builtin_ctzll(a) & ~3;
            return scale(a,inv[(a >> p) & 15]);
        } else {
            int p = 0;
            while (p < r && !a[p]) ++p;
            require(p < r, "dependent prefix");
            F b = inv[a[p]];
            for (int i = p; i < r; ++i) a[i] = mul[b][a[i]];
            return a;
        }
    }

    void project(const Column v[], int j, Column dest[]) const {
        if constexpr (q == 4) {
            Word x = v[j];
            require(x != 0, "zero pivot");
            int p = __builtin_ctzll(x) & ~3;
            Word multiples[16] = {}, clear[16], factor = x;
            for (int b = 1; b < 16; b <<= 1) {
                for (int z = 0; z < b; ++z) multiples[z+b] = multiples[z] ^ factor;
                factor = times_w(factor);
            }
            for (Word a : multiples) clear[(a >> p) & 15] = a;
            for (int l = j+1; l < n; ++l) dest[l] = v[l] ^ clear[(v[l] >> p) & 15];
        } else {
            Column a = normalize(v[j]);
            int p = 0;
            while (!a[p]) ++p;
            for (int l = j+1; l < n; ++l) {
                F b = v[l][p];
                for (int z = 0; z < r; ++z) dest[l][z] = sub[v[l][z]][mul[b][a[z]]];
            }
        }
    }

    // Choose a shortest f-gap span, rotate its start to zero. Comparing
    // h with the spans starting at 3..f needs only the known prefix.
    // Starts 1,2,f+1,f+2 give the bounds on the two remaining sites.
    void tails(const Column v[]) {
        int h = pos[f], ties = 1;
        for (int i = 3; i <= f; ++i) {
            int span = n+pos[i-3]-pos[i];
            if (span < h) return;
            ties += (span == h);
        }
        int amin = h+pos[1], bmin = h+pos[2], amax = n+pos[f-2]-h, bmax = n+pos[f-1]-h;
        if (amin > amax || bmin > bmax) return;
        Column norm[n];
        for (int j = amin; j <= bmax; ++j) norm[j] = normalize(v[j]);
        for (int a = amin; a <= amax; ++a) for (int b = std::max(bmin,a+1); b <= bmax; ++b) {
            require(norm[a] != norm[b], "dependent terminal pair");
            int t = ties+(a == amin)+(a == amax)+(b == bmin)+(b == bmax);
            weighted += denominator/t;
        }
    }

    void search(int i, const Column v[]) {
        if (i == f+1) {
            tails(v);
            return;
        }
        Column dest[n];
        for (int j = pos[i-1]+1; j <= limit-(f-i); ++j) {
            pos[i] = j;
            project(v,j,dest);
            search(i+1,dest);
        }
    }

    void distance() {
        // Site zero spans the first coordinate. For F16 eliminate two
        // more pivots in scalar arithmetic before packing at most 16 rows.
        Column v[n]{};
        if constexpr (q == 7) {
            for (int i = 1; i < r; ++i) for (int j = 0; j < n; ++j) v[j][i] = G[i][j];
            search(1,v);
        } else {
            for (int j = 1; j <= limit-(f-1); ++j) {
                pos[1] = j;
                int p = 1;
                while (p < r && !G[p][j]) ++p;
                require(p < r, "second pivot");
                F B[r][n] = {};
                for (int l = j+1; l < n; ++l) {
                    F a = mul[inv[G[p][j]]][G[p][l]];
                    for (int i = 1; i < r; ++i) B[i][l] = sub[G[i][l]][mul[G[i][j]][a]];
                }
                for (int l = j+1; l <= limit-(f-2); ++l) {
                    pos[2] = l;
                    int t = 1;
                    while (t < r && !B[t][l]) ++t;
                    require(t < r && t != p, "third pivot");
                    for (int u = l+1; u < n; ++u) {
                        Word z = 0;
                        F b = mul[inv[B[t][l]]][B[t][u]];
                        for (int i = 1; i < r; ++i) if (i != p && i != t)
                            z = (z << 4) | sub[B[i][u]][mul[B[i][l]][b]];
                        v[u] = z;
                    }
                    search(3,v);
                }
            }
        }
        Word choose = 1;
        for (int i = 1; i <= s; ++i) choose = choose*(n+1-i)/i;
        // Count marked starts, even when some rotations fix a support.
        require(weighted*n == choose*denominator, "incomplete support coverage");
        std::printf("PARENT %d %d %d %llu\n",n,k,d,static_cast<unsigned long long>(choose));
    }

    void run(int h) {
        setup();
        if (h == -1) distance();
        else restrict_and_scale(h);
    }
};
}  // namespace

int main() {
    int q = read_int(), k = read_int(), h = read_int();
    if (q == 7 && k == 26) Replay<7,26,10>{}.run(h);
    else if (q == 4 && k == 13) Replay<4,13,14>{}.run(h);
    else if (q == 4 && k == 15) Replay<4,15,13>{}.run(h);
    else if (q == 4 && k == 21) Replay<4,21,11>{}.run(h);
    else if (q == 4 && k == 25) Replay<4,25,10>{}.run(h);
    else if (q == 4 && k == 27) Replay<4,27,9>{}.run(h);
    else if (q == 4 && k == 33) Replay<4,33,7>{}.run(h);
    else require(false, "unsupported parent");
}
