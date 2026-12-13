// SPDX-License-Identifier: MIT
// Exhaustive necessary eight-site tests for two-symbol fibers over GF(16).
// See docs/design/paired_evaluations.md. No search libraries or input files.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace {
using Word = std::uint32_t;
using Map = std::uint16_t;  // four images of binary basis elements, low nibble first
using Fiber = std::array<Map,2>;
using Block = std::array<Fiber,5>;
int mult[16][16], inverse[16];
int image[65536][16];
unsigned annihilator[256];
constexpr int H[] = {1, 8, 12, 10, 15};  // powers of X^3 modulo X^4 + X + 1

void init() {
    for (int a=0; a<16; ++a) for (int b=0; b<16; ++b) {
        int z=0, u=a;
        for (int v=b; v; v>>=1) {
            if (v&1) z ^= u;
            u = (u<<1) ^ ((u&8) ? 19 : 0);
        }
        mult[a][b]=z;
        if (z==1) inverse[a]=b;
    }
    for (int l=0; l<65536; ++l) for (int x=0; x<16; ++x)
        for (int b=0; b<4; ++b) if (x & (1<<b)) image[l][x] ^= (l>>(4*b))&15;
    // An octet encodes two output columns of a 4 x 8 binary matrix.
    for (int u=0; u<256; ++u) for (int v=1; v<16; ++v) {
        unsigned z=u & (v*17);
        z ^= z>>2;
        z ^= z>>1;
        if (!(z&17)) annihilator[u] |= 1u<<v;
    }
}

bool deficient(Word w) {
    return (annihilator[w&255] & annihilator[(w>>8)&255] &
            annihilator[(w>>16)&255] & annihilator[w>>24]) != 0;
}

int power(int x, int k) {
    int y=1;
    for (int j=0; j<k; ++j) y=mult[x][y];
    return y;
}

Map scale(Map l, int out, int in) {
    int m=0;
    for (int i=0; i<4; ++i) m |= mult[out][image[l][mult[in][1<<i]]] << (4*i);
    return static_cast<Map>(m);
}

bool scalar(Map l) {
    return scale(0x8421,image[l][1],1)==l;
}

bool invertible(Map l) {
    return std::find(image[l]+1,image[l]+16,0)==image[l]+16;
}

// Binary matrix of (a,b) -> out * L(in * (a + x b)), linear in L.
struct Contribution {
    Word table[4][16]{};
    void fill(int x, int out, int in) {
        for (int j=0; j<8; ++j) {
            int basis=1<<(j%4);
            int y=mult[in][j<4 ? basis : mult[x][basis]];
            for (int i=0; i<4; ++i) if (y & (1<<i))
                for (int e=0; e<16; ++e) table[i][e] |= Word(mult[out][e])<<(4*j);
        }
    }
    Word operator()(Map l) const {
        return table[0][l&15] ^ table[1][(l>>4)&15] ^
               table[2][(l>>8)&15] ^ table[3][l>>12];
    }
};
using Test = std::array<Contribution,4>;

std::vector<Test> tests(std::array<int,4> points, int a=0, int b=0) {
    std::vector<Test> result;
    for (int u=1; u<16; ++u) for (int v=1; v<u; ++v) {
        Test t;
        bool allowed=true;
        for (int i=0; i<4; ++i) {
            int x=points[i], r=mult[x^u][x^v];
            if (!r) { allowed=false; break; }
            int den=r;
            for (int y:points) if (x!=y) den=mult[den][x^y];
            t[i].fill(x,mult[power(x,a)][inverse[den]],mult[power(x,b)][r]);
        }
        if (allowed) result.push_back(t);
    }
    return result;
}

bool local(const std::vector<Test>& checks, Map l, Map r) {
    for (const auto& t:checks) {
        Word base=0, diff[4];
        for (int i=0; i<4; ++i) {
            base ^= t[i](l);
            diff[i]=t[i](l^r);
        }
        if (deficient(base)) return false;
        if (l==r) continue;
        // Gray order traverses all other assignments of four independent choices.
        for (int i:{0,1,0,2,0,1,0,3,0,1,0,2,0,1,0}) {
            base ^= diff[i];
            if (deficient(base)) return false;
        }
    }
    return true;
}

std::set<Block> local_blocks() {
    std::set<Block> result;
    for (int a=0; a<5; ++a) for (int b=0; b<5; ++b) {
        auto checks=tests({H[0],H[1],H[2],H[3]},a,b);
        std::vector<Map> possible;
        for (int l=0; l<65536; ++l)
            if (local(checks,l,l)) possible.push_back(l);
        for (Map l:possible) for (Map r:possible) {
            if (l>=r || !invertible(l^r) || !local(checks,l,r)) continue;
            Block block;
            for (int i=0; i<5; ++i) {
                int c=power(H[i],a), d=power(H[i],b);
                block[i]={scale(l,c,d),scale(r,c,d)};
                std::sort(block[i].begin(),block[i].end());
            }
            result.insert(block);
        }
    }
    return result;
}

Block canonical(const Block& block) {
    Block best=block;
    for (int c=1; c<16; ++c) for (int d=1; d<16; ++d) {
        Block temp;
        for (int i=0; i<5; ++i) {
            temp[i]={scale(block[i][0],c,d),scale(block[i][1],c,d)};
            std::sort(temp[i].begin(),temp[i].end());
        }
        best=std::min(best,temp);
    }
    return best;
}

int extra_maps(const Block& block, int outside) {
    std::vector<Map> maps;
    for (int i=0; i<65536; ++i) maps.push_back(i);
    for (int i=0; i<5; ++i) for (int j=0; j<i; ++j) for (int k=0; k<j; ++k) {
        for (const auto& t:tests({H[i],H[j],H[k],outside})) {
            for (Map a:block[i]) for (Map b:block[j]) for (Map c:block[k]) {
                Word prefix=t[0](a)^t[1](b)^t[2](c);
                auto bad=[&](Map l) { return deficient(prefix^t[3](l)); };
                maps.erase(std::remove_if(maps.begin(),maps.end(),bad),maps.end());
                if (maps.empty()) return 0;
            }
        }
    }
    return static_cast<int>(maps.size());
}

using Point = std::pair<int,int>;
bool arc(const std::vector<Point>& points, std::array<int,5>& available) {
    available.fill(16);
    std::array<unsigned,5> used{};
    for (int slope=0; slope<16; ++slope) {
        int lines[16]={};
        for (auto [x,y]:points) if (++lines[y^mult[slope][x]]>=4) return false;
        for (int i=0; i<5; ++i) for (int z=0; z<16; ++z) if (lines[z]==3) {
            int y=z^mult[slope][mult[4][H[i]]];
            if (!(used[i] & (1u<<y))) --available[i];
            used[i] |= 1u<<y;
        }
    }
    return true;
}
} // namespace

int main() {
    init();
    for (int i=0; i<5; ++i) if (power(2,3*i)!=H[i]) return 1;
    const auto blocks=local_blocks();
    std::set<Block> nonscalar;
    std::vector<Block> linear;
    for (const auto& block:blocks) {
        bool good=true;
        for (const auto& pair:block) for (Map l:pair) good &= scalar(l);
        if (good) linear.push_back(block);
        else nonscalar.insert(canonical(block));
    }
    std::cout << blocks.size() << " " << linear.size() << " " << nonscalar.size() << std::endl;
    for (const auto& b:nonscalar) for (int x:{2,4})
        if (extra_maps(b,x)) return 2;
    std::array<int,3> counts{};
    for (const auto& first:linear) for (const auto& second:linear) {
        std::vector<Point> points;
        for (int i=0; i<5; ++i) {
            for (Map l:first[i]) points.emplace_back(H[i],image[l][1]);
            for (Map l:second[i]) points.emplace_back(mult[2][H[i]],image[l][1]);
        }
        std::array<int,5> sizes;
        if (!arc(points,sizes)) continue;
        if (sizes[0]>2 || std::any_of(sizes.begin(),sizes.end(),
            [&](int s){ return s!=sizes[0]; })) return 3;
        ++counts[sizes[0]];
    }
    std::cout << counts[0] << " " << counts[1] << " " << counts[2] << std::endl;
}
