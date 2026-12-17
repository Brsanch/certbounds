// SPDX-License-Identifier: MIT
// Exact finite-field column-rank checks across all t-site supports (or exact cyclic orbits).
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {

constexpr int MAX_Q = 81;
constexpr int MAX_N = 30;
constexpr int MAX_R = 96;
constexpr int MAX_W = 8;

int p_base = 0, m_deg = 0, q_order = 0;
int n_sites = 0, r_rows = 0, t_weight = 0, site_width = 0, cyclic_mode = 0;

uint8_t add_tbl[MAX_Q][MAX_Q];
uint8_t sub_tbl[MAX_Q][MAX_Q];
uint8_t mul_tbl[MAX_Q][MAX_Q];
uint8_t inv_tbl[MAX_Q];

uint8_t cols[MAX_N * MAX_W][MAX_R];
uint8_t pivots[MAX_R][MAX_R];
bool has_piv[MAX_R];
uint64_t checked = 0;

bool build_field(const std::vector<int>& mod_poly) {
    if (p_base < 2 || p_base > 13 || m_deg < 1 || m_deg > 6)
        return false;
    for (int d = 2; d * d <= p_base; ++d)
        if (p_base % d == 0)
            return false;
    int q = 1;
    for (int i = 0; i < m_deg; ++i) {
        q *= p_base;
        if (q > MAX_Q)
            return false;
    }
    q_order = q;
    if (static_cast<int>(mod_poly.size()) != m_deg + 1 || mod_poly[m_deg] != 1)
        return false;
    for (int c : mod_poly)
        if (c < 0 || c >= p_base)
            return false;

    std::vector<std::array<int, 6>> dec(q_order);
    for (int a = 0; a < q_order; ++a) {
        int tmp = a;
        for (int j = 0; j < m_deg; ++j) {
            dec[a][j] = tmp % p_base;
            tmp /= p_base;
        }
    }
    auto enc = [&](const int* coeffs) -> uint8_t {
        int val = 0, mult = 1;
        for (int j = 0; j < m_deg; ++j) {
            int c = coeffs[j] % p_base;
            if (c < 0) c += p_base;
            val += c * mult;
            mult *= p_base;
        }
        return static_cast<uint8_t>(val);
    };

    for (int a = 0; a < q_order; ++a) {
        for (int b = 0; b < q_order; ++b) {
            int s[6] = {}, d[6] = {}, prod[12] = {};
            for (int j = 0; j < m_deg; ++j) {
                s[j] = (dec[a][j] + dec[b][j]) % p_base;
                d[j] = (dec[a][j] - dec[b][j] + p_base) % p_base;
            }
            for (int i = 0; i < m_deg; ++i)
                for (int j = 0; j < m_deg; ++j)
                    prod[i + j] = (prod[i + j] + dec[a][i] * dec[b][j]) % p_base;
            for (int deg = 2 * m_deg - 2; deg >= m_deg; --deg) {
                int lead = prod[deg];
                if (!lead) continue;
                for (int j = 0; j < m_deg; ++j) {
                    int sub_v = (lead * mod_poly[j]) % p_base;
                    prod[deg - m_deg + j] = (prod[deg - m_deg + j] - sub_v + p_base) % p_base;
                }
                prod[deg] = 0;
            }
            add_tbl[a][b] = enc(s);
            sub_tbl[a][b] = enc(d);
            mul_tbl[a][b] = enc(prod);
        }
    }

    inv_tbl[0] = 0;
    for (int a = 1; a < q_order; ++a) {
        int found = 0;
        for (int b = 1; b < q_order; ++b) {
            if (mul_tbl[a][b] == 1) {
                found = b;
                break;
            }
        }
        if (!found)
            return false;  // Not a field (reducible modulus polynomial).
        inv_tbl[a] = static_cast<uint8_t>(found);
    }
    return true;
}

int insert_col(const uint8_t* src) {
    uint8_t x[MAX_R];
    for (int i = 0; i < r_rows; ++i)
        x[i] = src[i];
    for (int i = 0; i < r_rows; ++i) {
        uint8_t v = x[i];
        if (!v) continue;
        if (!has_piv[i]) {
            uint8_t iv = inv_tbl[v];
            pivots[i][i] = 1;
            for (int k = i + 1; k < r_rows; ++k)
                pivots[i][k] = mul_tbl[x[k]][iv];
            has_piv[i] = true;
            return i;
        }
        for (int k = i; k < r_rows; ++k)
            x[k] = sub_tbl[x[k]][mul_tbl[v][pivots[i][k]]];
    }
    return -1;
}

bool visit_all(int start, int left) {
    int inserted[MAX_W];
    for (int j = start; j <= n_sites - left; ++j) {
        int count = 0;
        bool ok = true;
        for (int w = 0; w < site_width; ++w) {
            int p = insert_col(cols[j * site_width + w]);
            if (p < 0) {
                ok = false;
                break;
            }
            inserted[count++] = p;
        }
        if (!ok) {
            for (int u = count - 1; u >= 0; --u)
                has_piv[inserted[u]] = false;
            return false;
        }
        if (left == 1) {
            ++checked;
        } else if (!visit_all(j + 1, left - 1)) {
            for (int u = count - 1; u >= 0; --u)
                has_piv[inserted[u]] = false;
            return false;
        }
        for (int u = count - 1; u >= 0; --u)
            has_piv[inserted[u]] = false;
    }
    return true;
}

int bits_arr[MAX_N + 1];
int cur_sites[MAX_N];
int cur_len = 0;

bool check_sites_independent() {
    int inserted[MAX_N * MAX_W];
    int count = 0;
    bool ok = true;
    for (int s = 0; s < cur_len && ok; ++s) {
        int j = cur_sites[s];
        for (int w = 0; w < site_width; ++w) {
            int p = insert_col(cols[j * site_width + w]);
            if (p < 0) {
                ok = false;
                break;
            }
            inserted[count++] = p;
        }
    }
    for (int u = count - 1; u >= 0; --u)
        has_piv[inserted[u]] = false;
    return ok;
}

bool visit_cyclic(int i, int period) {
    int need = t_weight - cur_len;
    if (need < 0 || need > n_sites - i + 1)
        return true;
    if (i > n_sites) {
        if (n_sites % period == 0) {
            if (!check_sites_independent())
                return false;
            checked += static_cast<uint64_t>(period);
        }
        return true;
    }
    int repeat = bits_arr[i - period];
    if (repeat == 0) {
        bits_arr[i] = 0;
        if (!visit_cyclic(i + 1, period))
            return false;
    }
    bits_arr[i] = 1;
    cur_sites[cur_len++] = i - 1;
    bool ok = visit_cyclic(i + 1, repeat ? period : i);
    --cur_len;
    return ok;
}

}  // namespace

int main() {
    if (!(std::cin >> p_base >> m_deg) || m_deg < 1 || m_deg > 6)
        return 2;
    std::vector<int> mod_poly(m_deg + 1);
    for (int i = 0; i <= m_deg; ++i)
        if (!(std::cin >> mod_poly[i]))
            return 2;
    if (!build_field(mod_poly))
        return 2;
    if (!(std::cin >> n_sites >> r_rows >> t_weight >> site_width >> cyclic_mode))
        return 2;
    if (n_sites < 2 || n_sites > MAX_N || t_weight < 1 || t_weight > 15 ||
        t_weight > n_sites || site_width < 1 || site_width > MAX_W ||
        r_rows < site_width * t_weight || r_rows > MAX_R ||
        (cyclic_mode != 0 && cyclic_mode != 1))
        return 2;

    int total_cols = n_sites * site_width;
    for (int row = 0; row < r_rows; ++row) {
        for (int c = 0; c < total_cols; ++c) {
            int val;
            if (!(std::cin >> val) || val < 0 || val >= q_order)
                return 2;
            cols[c][row] = static_cast<uint8_t>(val);
        }
    }
    int extra;
    if (std::cin >> extra)
        return 2;

    bool ok = cyclic_mode ? visit_cyclic(1, 1) : visit_all(0, t_weight);
    if (!ok)
        return 1;
    std::cout << checked << '\n';
    return 0;
}
