// Exhaust the two norm equations of QUARTIC.md, including isolated sites.
// Input comes from the independently checked physical matrix, never a witness filter.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <utility>
#include <stdexcept>
#include <vector>

namespace {
using Poly = std::array<int, 5>;
struct E { int x, y; };
struct Site { E t, y; int ratio; };

struct Test {
    int q, nu;
    std::array<int, 9> P{};
    std::vector<Site> sites;
    std::vector<std::pair<int, int>> pairs;
    std::vector<int> roots[23];
    std::int64_t tried = 0, filtered = 0, starts = 0, factors = 0, survivors = 0;

    int mod(int a) const { return (a % q + q) % q; }
    int half(int a) const { return mod(a * ((q + 1) / 2)); }
    int inv(int a) const {
        for (int j = 1; j < q; ++j) if (mod(a * j) == 1) return j;
        throw std::runtime_error("nonunit");
    }
    E add(E a, E b) const { return {mod(a.x + b.x), mod(a.y + b.y)}; }
    E mul(E a, E b) const {
        return {mod(a.x*b.x + nu*a.y*b.y), mod(a.x*b.y + a.y*b.x)};
    }
    int norm(E a) const { return mod(a.x*a.x - nu*a.y*a.y); }
    E eval(const Poly& f, E t) const {
        E result{0, 0};
        for (int j = 4; j >= 0; --j) result = add(mul(result, t), {f[j], 0});
        return result;
    }
    static int square(const Poly& f, int i) {
        int result = 0;
        for (int j = std::max(0, i-4); j <= std::min(i, 4); ++j) result += f[j]*f[i-j];
        return result;
    }
    int element() const {
        int a;
        if (!(std::cin >> a) || a < 0 || a >= q) throw std::runtime_error("bad input");
        return a;
    }
    void load() {
        int h;
        if (!(std::cin >> q >> h) || (q != 11 && q != 13 && q != 17 && q != 19 && q != 23)
            || h < 5 || h > 12) throw std::runtime_error("bad field or site count");
        nu = element();
        for (int j = 0; j < q; ++j) roots[mod(j*j)].push_back(j);
        if (!roots[nu].empty()) throw std::runtime_error("square basis parameter");
        for (int& a : P) a = element();
        if (P[8] != 1 || P[7]) throw std::runtime_error("bad octic");
        bool unequal = false;
        for (int j = 0; j < h; ++j) {
            Site s{{element(), element()}, {element(), element()}, element()};
            if (!s.t.y || !norm(s.y) || s.ratio < 2) throw std::runtime_error("bad singleton");
            for (int k = 0; k < j; ++k) {
                const auto& other = sites[k];
                if (s.t.x != other.t.x || s.t.y != other.t.y) continue;
                if (norm(add(s.y, other.y))) throw std::runtime_error("expected opposite sheets");
                pairs.emplace_back(k, j);
                unequal |= other.ratio != s.ratio;
            }
            sites.push_back(s);
        }
        // Three complete pairs suffice for an inexpensive prefilter. The final
        // norm equations below always use every site, including isolated ones.
        if (pairs.size() > 3) pairs.erase(pairs.begin(), pairs.end()-3);
        std::cin >> std::ws;
        if (!unequal || !std::cin.eof()) throw std::runtime_error("no separation or trailing input");
    }

    // Enumerate every monic K=a+ib with K bar(K)=g. Here e = -nu.
    // At fixed v=b3 and w=b2, degrees 7,6,5 fix a3,a2,a1.
    void lift(const Poly& psi, int lead, const std::array<int, 12>& rhs,
              const std::array<int, 12>& plus) {
        int e = q-nu, ie = inv(e), scale = inv(lead);
        int g[9];
        for (int j = 0; j <= 8; ++j) g[j] = mod((square(psi, j)-4*nu*P[j])*scale);
        if (g[8] != 1) throw std::runtime_error("nonmonic norm");
        Poly a{}, b{};
        auto examine = [&]() {
            for (int j = 0; j <= 8; ++j) {
                if (!mod(square(a, j)+e*square(b, j)-g[j])) continue;
                if (j >= 2) throw std::runtime_error("bad lift");
                return;
            }
            ++factors;
            for (std::size_t j = 0; j < sites.size(); ++j) {
                auto s = sites[j];
                E x = eval(a, s.t), y = eval(b, s.t);
                // Coefficient conjugation leaves the argument t fixed.
                if (mod(lead*norm(add(x, mul({0, 1}, y))) - rhs[j])) return;
                if (mod(lead*s.ratio*norm(add(x, mul({0, -1}, y))) - plus[j])) return;
            }
            ++survivors;
        };
        a[4] = 1;
        a[3] = half(g[7]);
        for (int v = 0; v < q; ++v) {
            b[3] = v;
            a[2] = half(g[6]-a[3]*a[3]-e*v*v);
            int iv = v ? inv(v) : 0;
            for (int w = 0; w < q; ++w) {
                ++starts;
                b[2] = w;
                a[1] = mod(half(g[5])-a[3]*a[2]-e*v*w);
                // a0=c-e*v*b1, v*b0=d+(a3*v-w)*b1,
                // b1^2 - 2*a2*v*b1 + 2*w*b0 = f.
                int c = half(g[4]-a[2]*a[2]-e*w*w-2*a[3]*a[1]);
                int d = mod(ie*(half(g[3])-a[3]*c-a[2]*a[1]));
                int f = mod(ie*(g[2]-a[1]*a[1]-2*a[2]*c));
                if (v) {
                    int A = mod(d*iv), B = mod(a[3]-w*iv);
                    int t = mod(w*B-a[2]*v);
                    for (int root : roots[mod(f-2*w*A+t*t)]) {
                        b[1] = mod(root-t);
                        b[0] = mod(A+B*b[1]);
                        a[0] = mod(c-e*v*b[1]);
                        examine();
                    }
                } else if (w) {
                    a[0] = c;
                    b[1] = mod(d*inv(w));
                    b[0] = half((f-b[1]*b[1])*inv(w));
                    examine();
                } else if (!d) {
                    a[0] = c;
                    for (int root : roots[f]) {
                        b[1] = root;
                        for (int k = 0; k < q; ++k) { b[0] = k; examine(); }
                    }
                }
            }
        }
    }

    int run() {
        load();
        const int size = q*q*q*q*q;
        for (int index = 0; index < size; ++index) {
            ++tried;
            int x = index;
            Poly psi{};
            for (int& c : psi) { c = x%q; x /= q; }
            // Opposite sheets must give the same required norm at t.
            bool possible = true;
            for (auto [first, second] : pairs) {
                auto s = sites[first];
                E p = eval(psi, s.t);
                int left = norm(add(p, mul({0, -2}, s.y)));
                int right = norm(add(p, mul({0, 2}, s.y)));
                if (!left || !right || mod(s.ratio*left-sites[second].ratio*right)) {
                    possible = false;
                    break;
                }
            }
            if (!possible) continue;
            ++filtered;
            std::array<int, 12> rhs{}, plus{};
            for (std::size_t j = 0; j < sites.size(); ++j) {
                auto s = sites[j];
                E p = eval(psi, s.t);
                rhs[j] = mod(s.ratio*norm(add(p, mul({0, -2}, s.y))));
                plus[j] = norm(add(p, mul({0, 2}, s.y)));
            }
            lift(psi, mod(psi[4]*psi[4]-4*nu), rhs, plus);
        }
        if (tried != size || starts != filtered*q*q) return 2;
        std::cout << "QUARTIC " << tried << ' ' << filtered << ' ' << starts << ' '
                  << factors << ' ' << survivors << '\n';
        return survivors ? 1 : 0;
    }
};
}  // namespace
int main() {
    try { return Test{}.run(); }
    catch (const std::exception& e) { std::cerr << e.what() << '\n'; return 2; }
}
