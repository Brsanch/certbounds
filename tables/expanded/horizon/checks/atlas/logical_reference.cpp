// GF(17^2), theta^2 + theta + 3 = 0. Check the 32 old columns of
// [H 0; L I]. Python checks the identity block, rank and Hermitian Gram.
// Neither quick mode nor a submitted witness can disable any support test.
#include <cstdint>
#include <iostream>

namespace {
using E = std::uint16_t;
constexpr int q = 289, n = 32;
E subtract[q][q], multiply[q][q], inverse[q];

int mod(int x) { return (x % 17 + 17) % 17; }

bool tables() {
    for (int a = 0; a < q; ++a) {
        for (int b = 0; b < q; ++b) {
            const int x = a % 17, y = a / 17, u = b % 17, v = b / 17;
            subtract[a][b] = mod(x-u) + 17 * mod(y-v);
            multiply[a][b] = mod(x*u-3*y*v) + 17 * mod(x*v+y*u-y*v);
            if (multiply[a][b] == 1) inverse[a] = b;
        }
        if (a && !inverse[a]) return false;
    }
    return true;
}

// The six coordinate pairs of two residual columns must still span two
// dimensions after any one coordinate is removed. A line covering five
// pairs contains at least one of the first two nonzero pairs. Count zero
// pairs on every line, including the case of just one nonzero pair.
bool loses_rank(const E* a, const E* b) {
    int tried = 0;
    for (int i = 0; i < 6 && tried < 2; ++i) {
        if (!a[i] && !b[i]) continue;
        ++tried;
        int outside = 0;
        for (int j = 0; j < 6; ++j) {
            if (multiply[a[i]][b[j]] != multiply[b[i]][a[j]] && ++outside > 1) break;
        }
        if (outside <= 1) return true;
    }
    return tried == 0;
}

struct Matrix { E col[n][20]; };
std::uint64_t parents = 0, singles = 0, pairs = 0;

// Subtract multiples of column j from the suffix, then drop pivot row p.
// In particular the bottom rows undergo the same column operations as H.
void eliminate(const Matrix& a, Matrix& child, int j, int p, int rows) {
    const E* pivot = a.col[j];
    for (int k = j + 1; k < n; ++k) {
        const E* v = a.col[k];
        const E* scaled = multiply[multiply[v[p]][inverse[pivot[p]]]];
        for (int i = 0; i < p; ++i) child.col[k][i] = v[i];
        for (int i = p + 1; i < rows; ++i)
            child.col[k][i-1] = subtract[v[i]][scaled[pivot[i]]];
    }
}

// Eliminate h remaining parent rows in strictly increasing column order.
// For length 36 only the 14-column MDS test is needed. At length 38 the
// bottom six rows are carried through the identical column operations.
template<int labels>
bool visit(const Matrix& a, int start, int h) {
    if (!h) {
        ++parents;
        if constexpr (labels == 6) {
            for (int j = start; j < n; ++j) {
                const E* v = a.col[j];
                int weight = 0;
                for (int i = 0; i < labels; ++i) weight += v[i] != 0;
                if (weight < 3) return false;
                ++singles;
                for (int k = j + 1; k < n; ++k) {
                    if (loses_rank(v, a.col[k])) return false;
                    ++pairs;
                }
            }
        }
        return true;
    }
    Matrix child;
    for (int j = start; j <= n - h; ++j) {
        const E* pivot = a.col[j];
        int p = 0;
        while (p < h && !pivot[p]) ++p;
        if (p == h) return false;
        eliminate(a, child, j, p, h + labels);
        if (!visit<labels>(child, j + 1, h - 1)) return false;
    }
    return true;
}

// At length 40 test all 16-sets by their s old columns (8 <= s <= 16).
// The other 16-s columns are unit vectors, so the images under L of a
// basis of ker(H_S) must be independent after ANY 16-s row deletions.
std::uint64_t supports[17] = {};

bool enough_weight(const E* v, int s) {
    int weight = 0;
    for (int i = 0; i < 8; ++i) weight += v[i] != 0;
    return weight > 16 - s;
}

// Exact fallback when the fast minors below do not certify independence.
// Here H_S has full row rank, so s = 12 + width.
bool survives(const E* a, const E* b, const E* c = nullptr, const E* d = nullptr) {
    const E* cols[] = {a, b, c, d};
    const int width = d ? 4 : c ? 3 : 2;
    const auto independent = [&](int skip1, int skip2) {
        E v[4][8];
        for (int j = 0; j < width; ++j) {
            for (int i = 0; i < 8; ++i)
                v[j][i] = (i == skip1 || i == skip2) ? 0 : cols[j][i];
        }
        for (int j = 0; j < width; ++j) {
            int p = 0;
            while (p < 8 && !v[j][p]) ++p;
            if (p == 8) return false;
            for (int k = j + 1; k < width; ++k) {
                const E* scaled = multiply[multiply[v[k][p]][inverse[v[j][p]]]];
                for (int i = p; i < 8; ++i)
                    v[k][i] = subtract[v[k][i]][scaled[v[j][i]]];
            }
        }
        return true;
    };
    if (width == 4) return independent(-1, -1);
    for (int i = 0; i < 8; ++i) {
        if (width == 3) {
            if (!independent(i, -1)) return false;
        } else {
            for (int j = i + 1; j < 8; ++j)
                if (!independent(i, j)) return false;
        }
    }
    return true;
}

// Expand the three-row determinant along the last column (x,y,z).
E det3(E ij, E ik, E jk, E x, E y, E z) {
    return subtract[multiply[ij][z]][subtract[multiply[ik][y]][multiply[jk][x]]];
}

// Starting with one kernel image a on 13 columns, adjoin b, c and d
// in increasing order. Three disjoint invertible pairs of rows suffice
// for two deletions, and two disjoint invertible triples for one.
bool extend13(const Matrix& m, int start, const E* a) {
    for (int j = start; j < n; ++j) {
        const E* b = m.col[j];
        const auto minor = [&](int i, int k) {
            return subtract[multiply[a[i]][b[k]]][multiply[a[k]][b[i]]];
        };
        const E m01 = minor(0,1), m45 = minor(4,5);
        if ((!m01 || !m45 || !minor(2,3)) && !survives(a,b)) return false;
        ++supports[14];
        if (j + 1 == n) continue;
        const E m02 = minor(0,2), m12 = minor(1,2), m03 = minor(0,3), m13 = minor(1,3);
        const E m46 = minor(4,6), m56 = minor(5,6);
        E u[n], v[n];
        for (int k = j + 1; k < n; ++k) {
            const E* c = m.col[k];
            u[k] = det3(m01, m02, m12, c[0], c[1], c[2]);
            v[k] = det3(m01, m03, m13, c[0], c[1], c[3]);
            if ((!u[k] || !det3(m45, m46, m56, c[4], c[5], c[6])) &&
                !survives(a,b,c)) return false;
            ++supports[15];
            // Both linear forms u,v vanish on a,b. Independent images
            // of two suffix columns prove rank four, with no deletions.
            for (int l = j + 1; l < k; ++l) {
                if (multiply[u[l]][v[k]] == multiply[u[k]][v[l]] &&
                    !survives(a,b,m.col[l],c)) return false;
                ++supports[16];
            }
        }
    }
    return true;
}

// A missing H pivot contributes a kernel vector. Its eight L entries
// stay fixed as later pivots only transform the unselected suffix. The
// new kernel vectors are independent by their distinct last positions.
// Reject a second missing pivot before all twelve H rows are exhausted.
// Thus every accepted 13-set spans H, without assuming H is MDS.
bool visit40(const Matrix& m, int start, int h, const E* residual) {
    const int s = 12 - h + (residual != nullptr);
    if (s >= 8) ++supports[s];
    if (!h) {
        if (residual) return extend13(m, start, residual);
        for (int j = start; j < n; ++j) {
            if (!enough_weight(m.col[j], 13)) return false;
            ++supports[13];
            if (!extend13(m, j + 1, m.col[j])) return false;
        }
        return true;
    }
    Matrix child;
    for (int j = start; j < n; ++j) {
        const E* v = m.col[j];
        int p = 0;
        while (p < h && !v[p]) ++p;
        if (p == h) {
            if (residual || !enough_weight(v + h, s + 1)) return false;
            if (!visit40(m, j + 1, h, v + h)) return false;
        } else {
            eliminate(m, child, j, p, h + 8);
            if (!visit40(child, j + 1, h - 1, residual)) return false;
        }
    }
    return true;
}
}  // namespace

int main() {
    int length;
    if (!(std::cin >> length) || (length != 36 && length != 38 && length != 40) || !tables()) return 2;
    Matrix a;
    const int rows = length == 36 ? 14 : length / 2;
    for (int i = 0; i < rows; ++i) {
        for (int j = 0; j < n; ++j) {
            int value;
            if (!(std::cin >> value) || value < 0 || value >= q) return 2;
            a.col[j][i] = value;
        }
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 2;
    if (length == 40) {
        if (!visit40(a, 0, 12, nullptr)) {
            std::cerr << "Insufficient H rank or dependent reference support";
            return 1;
        }
        std::cout << "OK";
        for (int s = 8; s <= 16; ++s) std::cout << ' ' << supports[s];
        std::cout << '\n';
        return 0;
    }
    if (!(length == 36 ? visit<0>(a, 0, 14) : visit<6>(a, 0, 13))) {
        std::cerr << "Dependent parent support or insufficient reference weight";
        return 1;
    }
    std::cout << "OK " << parents << ' ' << singles << ' ' << pairs << '\n';
}
