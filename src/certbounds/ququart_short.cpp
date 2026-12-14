// SPDX-License-Identifier: MIT
// No input. See docs/design/ququart_short.md for the projection argument.
#ifdef NDEBUG
#error "Consistency checks must remain enabled."
#endif
// Matrix rows in low-to-high nibbles. A four-space is the graph of a matrix.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using mat = int;
constexpr mat I = 0x8421, INF = 65536;
mat iv[INF], tr[INF], least[INF];
uint8_t row[INF][16];
vector<mat> gl, der, alt, maps[INF];
inline mat mul(mat a, mat b) {
  auto r = row[b];
  return r[a & 15] | (r[(a >> 4) & 15] << 4) | (r[(a >> 8) & 15] << 8) | (r[a >> 12] << 12);
}
inline mat image(mat a, mat b) { return mul(mul(a, b), tr[a]); }
inline mat conj(mat a, mat b) { return mul(mul(a, b), iv[a]); }
void init() {
  for (mat a = 0; a < INF; a++) {
    for (int i = 0; i < 4; i++)
      for (int j = 0; j < 4; j++)
        tr[a] |= ((a >> (4 * i + j)) & 1) << (4 * j + i);
    mat b = 0;
    int ok = 1;
    for (int i = 1; i < 16; i++) {
      row[a][i] = row[a][i & (i - 1)] ^ ((a >> (4 * __builtin_ctz(i))) & 15);
      if (!row[a][i])
        ok = 0;
      if (__builtin_popcount(row[a][i]) == 1)
        b |= i << (4 * __builtin_ctz(row[a][i]));
    }
    if (!ok)
      continue;
    iv[a] = b;
    gl.push_back(a);
    if (tr[a] == a && !(a & I))
      alt.push_back(a);
  }
  assert(gl.size() == 20160 && alt.size() == 28);
  for (mat a : gl) {
    assert(mul(iv[a], a) == I && mul(a, iv[a]) == I);
    if (!iv[a ^ I])
      continue;
    der.push_back(a);
    if (least[a])
      continue;
    for (mat p : gl) {
      mat x = conj(p, a);
      assert(x >= a);
      least[x] = a;
      maps[x].push_back(iv[p]);
    }
  }
  assert(der.size() == 5824);
}
// Test all ordered frames. Transport one residual matrix to the least
// conjugate, then sort its companions under each available transporter.
bool minimal(array<mat, 6> t, int n) {
  for (int v = 0; v < n; v++) {
    mat f[6];
    for (int i = 0; i < n; i++)
      if (i != v)
        f[i] = (t[v] == INF ? t[i] : t[i] == INF ? 0 : iv[t[v] ^ t[i]]);
    for (int u = 0; u < n; u++)
      if (u != v)
        for (int w = 0; w < n; w++)
          if (w != u && w != v) {
            mat d = iv[f[w] ^ f[u]], r[3];
            int k = 0;
            for (int i = 0; i < n; i++)
              if (i != u && i != v && i != w)
                r[k++] = mul(d, f[i] ^ f[u]);
            for (int i = 0; i < k; i++) {
              if (least[r[i]] < t[3])
                return false;
              if (least[r[i]] > t[3] || k == 1)
                continue;
              for (mat p : maps[r[i]]) {
                int z[3];
                z[0] = t[3];
                for (int l = 1; l < k; l++) {
                  int x = conj(p, r[(i + l) % k]);
                  int h = l;
                  while (h > 1 && z[h - 1] > x) {
                    z[h] = z[h - 1];
                    --h;
                  }
                  z[h] = x;
                }
                for (int l = 1; l < k; l++) {
                  if (z[l] > t[l + 3])
                    break;
                  if (z[l] < t[l + 3])
                    return false;
                }
              }
            }
          }
  }
  return true;
}

namespace seven {
using tuple4 = array<mat, 4>;
uint64_t forms, pass[3], rad[5], decorated;
int rank4(mat a) {
  int mask = 0;
  for (int i = 0; i < 16; i++)
    mask |= 1 << row[a][i];
  return __builtin_ctz(__builtin_popcount(mask));
}
void lift(const tuple4 &m, const tuple4 &K) {
  // Set first bottom block equal to identity by changing basis in quotient kernel.
  // X=K3 N3^T ranges over 16 bits. Solve first two row-block orthogonality
  // equations for Y=K2 N2^T and Z=K1 N1^T.
  mat W = iv[m[1] ^ m[2]], D = mul(W, m[1] ^ m[3]), E = mul(W, m[0] ^ m[1]);
  mat G = mul(E, K[0]);
  mat p[4];
  for (int i = 0; i < 4; i++)
    p[i] = iv[m[i]];
  for (mat a : der) {
    if (!iv[m[3] ^ a])
      continue; // pair with the I graph in projection to last two row blocks
    mat X = mul(K[3], tr[a]);
    mat Y = G ^ mul(D, X), Z = K[0] ^ X ^ Y;
    mat b = tr[mul(iv[K[2]], Y)], c = tr[mul(iv[K[1]], Z)];
    if (!iv[b] || !iv[c] || !iv[b ^ c] || !iv[b ^ I] || !iv[c ^ I] || !iv[b ^ a] || !iv[c ^ a])
      continue;
    pass[0]++;
    mat N[4] = {I, c, b, a};
    mat L[4] = {I, mul(c, p[1]), mul(b, p[2]), mul(a, p[3])};
    if (!iv[L[1] ^ I] || !iv[L[2] ^ I] || !iv[L[1] ^ L[2]] || !iv[L[1] ^ L[3]] || !iv[L[2] ^ L[3]])
      continue;
    pass[1]++;
    mat s[4][4] = {};
    for (int i = 0; i < 4; i++)
      for (int j = i + 1; j < 4; j++)
        s[i][j] = mul(N[i] ^ N[j], iv[m[i] ^ m[j]]);
    if (!iv[s[0][1] ^ s[0][2]] || !iv[s[0][1] ^ s[0][3]] || !iv[s[0][2] ^ s[0][3]] ||
        !iv[s[1][2] ^ s[1][3]])
      continue;
    pass[2]++;
    mat sum = 0, h = 0, l = 0;
    for (int i = 0; i < 4; i++) {
      sum ^= image(N[i], K[i]);
      h ^= mul(K[i], tr[N[i]]);
      l ^= mul(m[i], mul(K[i], tr[N[i]]));
    }
    assert(!h && !l);
    rad[rank4(sum)]++;
  }
}
void solve(tuple4 m) {
  auto before = forms;
  // Off-diagonal 4x4 block, then the two diagonal forms must be nonsingular.
  for (mat a : alt)
    for (mat b : alt)
      for (mat c : alt) {
        mat t = mul(a, tr[m[0]]) ^ mul(b, tr[m[1]]) ^ mul(c, tr[m[2]]);
        mat d = mul(t, iv[tr[m[3]]]);
        if ((d & I) || d != tr[d] || !iv[d] || !iv[a ^ b ^ c ^ d])
          continue;
        if (!iv[image(m[0], a) ^ image(m[1], b) ^ image(m[2], c) ^ image(m[3], d)])
          continue;
        forms++;
        lift(m, {a, b, c, d});
      }
  decorated += forms > before;
}
} // namespace seven

uint64_t numbers[7];
array<mat, 6> cur = {INF, 0, I};
void explore(int n) {
  for (mat a : der) {
    if (n == 3 ? least[a] != a : cur[n - 1] >= a)
      continue;
    bool ok = true;
    for (int i = 3; i < n; i++)
      if (!iv[cur[i] ^ a]) {
        ok = false;
        break;
      }
    if (!ok)
      continue;
    cur[n] = a;
    if (!minimal(cur, n + 1))
      continue;
    numbers[n + 1]++;

    if (n == 5)
      seven::solve({I, cur[3], cur[4], cur[5]});
    else
      explore(n + 1);
  }
}
int main() {
  init();
  explore(3);
  if (seven::rad[4])
    return 1;
  for (int i = 4; i <= 6; i++)
    cout << numbers[i] << " ";
  cout << seven::decorated << " " << seven::forms << " ";
  for (auto x : seven::pass)
    cout << x << " ";
  for (auto x : seven::rad)
    cout << x << " ";
  cout << endl;
}
