// SPDX-License-Identifier: MIT
// Exact binary extensions of a cyclic block of fifteen field-linear sites.
// Build with c++ -O3 -std=c++17. No external libraries or input files.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Vector = array<int,9>;
using Spectrum = vector<int>;
using Test = array<array<uint8_t,16>,9>;

int times16[16][16], alpha[15], inv16[16];

void require(bool ok) {
    if (!ok) throw logic_error("failed orbit check");
}

void init() {
    int x=1;
    for (int &a:alpha) {
        a=x;
        x=2*x^((x&8)?19:0);
    }
    require(x==1 && set<int>(alpha,alpha+15).size()==15);
    for (int i=0;i<15;i++) {
        inv16[alpha[i]]=alpha[(15-i)%15];
        for (int j=0;j<15;j++) times16[alpha[i]][alpha[j]]=alpha[(i+j)%15];
    }
}

vector<int> masks[10];

int shift(int m) { return (m>>1) | ((m&1)<<14); }

// Row reduce the selected columns and return a basis for their annihilator.
vector<Vector> constraints(const Spectrum &a,int mask) {
    Vector rows[9]{};
    int r=0, n=int(a.size());
    for (int t=0;t<15;t++) if ((mask>>t)&1) {
        for (int i=0;i<n;i++) rows[r][i]=alpha[t*a[i]%15];
        ++r;
    }
    int pivot[9], cur=0;
    for (int i=0;i<n;i++) {
        int p=cur;
        while (p<r && !rows[p][i]) ++p;
        if (p==r) { pivot[i]=-1; continue; }
        swap(rows[cur],rows[p]);
        int v=inv16[rows[cur][i]];
        for (int k=0;k<n;k++) rows[cur][k]=times16[v][rows[cur][k]];
        for (int j=0;j<r;j++) if (j!=cur) {
            int f=rows[j][i];
            for (int k=0;k<n;k++) rows[j][k]^=times16[f][rows[cur][k]];
        }
        pivot[i]=cur++;
    }
    vector<Vector> basis;
    for (int j=0;j<n;j++) if (pivot[j]<0) {
        Vector v{};
        v[j]=1;
        for (int i=0;i<n;i++) if (pivot[i]>=0) v[i]=rows[pivot[i]][j];
        basis.push_back(v);
    }
    return basis;
}

bool independent(const Spectrum &a) {
    for (int m:masks[8]) if (constraints(a,m).size()!=a.size()-8) return false;
    return true;
}

vector<Spectrum> spectra(int n) {
    vector<Spectrum> answer;
    set<int> seen;
    for (int m:masks[n]) {
        if (seen.count(m)) continue;
        Spectrum a;
        for (int i=14;i>=0;i--) if ((m>>i)&1) a.push_back(i);
        for (int u=1;u<15;u++) if (gcd(u,15)==1) {
            int t=0;
            for (int i:a) t|=1<<((i*u)%15);
            for (int j=0;j<15;j++,t=shift(t)) seen.insert(t);
        }
        if (!independent(a)) continue;
        // Choose an early unit difference to reduce branching.
        auto it=find_if(a.begin()+1,a.end(),[&](int i){return gcd(a[0]-i,15)==1;});
        require(it!=a.end());
        iter_swap(it,a.begin()+1);
        answer.push_back(a);
    }
    return answer;
}

bool annihilated(const Vector &v,const vector<Vector> &eq) {
    for (const auto &w:eq) {
        int z=0;
        for (int j=0;j<9;j++) z^=times16[v[j]][w[j]];
        if (z) return false;
    }
    return true;
}

struct Search {
    Spectrum a;
    int n;
    Vector v{};
    vector<Test> tests;
    vector<Vector> survivors;
    long long count=0;

    explicit Search(Spectrum s):a(s),n(int(s.size())) {
        for (int mask:masks[n-2]) {
            auto e=constraints(a,mask);
            require(e.size()==2);
            Test t{};
            for (int i=0;i<n;i++) for (int j=0;j<16;j++)
                t[i][j]=times16[j][e[0][i]]+16*times16[j][e[1][i]];
            tests.push_back(t);
        }
    }

    // The first nonzero entry is 1. Cyclic shifts act on the next nonzero
    // entry by powers of alpha^(a[i]-a[first]). After fixing it to 1 we
    // may still quotient by field Frobenius, using the first non-fixed digit.
    void visit(int i=0,int first=-1,int step=1) {
        if (i==n) {
            if (first==-1) return;
            ++count;
            for (const auto &t:tests) {
                int s=t[0][v[0]]^t[1][v[1]]^t[2][v[2]]^t[3][v[3]]^t[4][v[4]]
                     ^t[5][v[5]]^t[6][v[6]]^t[7][v[7]]^t[8][v[8]];
                if (!s) return;
            }
            survivors.push_back(v);
            return;
        }
        if (first!=-2) {
            v[i]=0;
            visit(i+1,first);
            if (first==-1) {
                v[i]=1;
                visit(i+1,i);
            } else {
                int g=gcd(a[i]-a[first],15);
                for (int j=0;j<g;j++) {
                    v[i]=alpha[j];
                    visit(i+1,-2,j?4:1);
                }
            }
            return;
        }
        for (int j=0;j<16;j++) {
            int x=j, k=0;
            do {
                for (int b=0;b<step;b++) x=times16[x][x];
                k+=step;
            } while (x>j);
            if (x==j) {
                v[i]=j;
                visit(i+1,-2,k);
            }
        }
    }

    // Recover all projective points, without assuming a free group action.
    set<uint64_t> expand(const vector<Vector> &reps) {
        set<uint64_t> points;
        for (Vector y:reps) {
            for (int j=0;j<4;j++) {
                for (int k=0;k<15;k++) {
                    uint64_t word=0;
                    int factor=0;
                    for (int i=0;i<n;i++) {
                        int z=times16[y[i]][alpha[k*a[i]%15]];
                        if (z && !factor) factor=inv16[z];
                        word=16*word+times16[z][factor];
                    }
                    points.insert(word);
                }
                for (int &z:y) z=times16[z][z];
            }
        }
        return points;
    }
};

void rank_eight(Search &s) {
    vector<Vector> strong;
    for (Vector v:s.survivors) {
        bool deep=true;
        for (int m:masks[7]) if (annihilated(v,constraints(s.a,m))) {
            deep=false;
            break;
        }
        if (deep) strong.push_back(v);
    }
    auto pts=s.expand(strong);
    require(pts==set<uint64_t>{1,1ULL<<28});
    require(s.expand(s.survivors).size()==2779);
}

// For each simultaneous shift eigenvalue offset, use only binary sums of
// translates of a single vector. The coefficients on the first block are
// arbitrary elements of GF(16).
void rank_nine(Search &s) {
    vector<vector<Vector>> eq[8];
    for (int k=0;k<=6;k++) for (int m:masks[k]) eq[k].push_back(constraints(s.a,m));
    vector<int> shapes[9];
    for (int k=2;k<=8;k++) for (int m:masks[k]) {
        int z=shift(m);
        while (z>m) z=shift(z);
        if (z==m) shapes[k].push_back(m);
    }
    for (int b=0;b<15;b++) {
        int support=0, hits=0;
        for (Vector y:s.survivors) {
            bool ok=true;
            for (int k=8;k>=2 && ok;k--) for (int m:shapes[k]) {
                Vector z{};
                for (int i=0;i<9;i++) {
                    int f=0;
                    for (int j=0;j<15;j++) if (m>>j&1) f^=alpha[(s.a[i]+b)*j%15];
                    z[i]=times16[f][y[i]];
                }
                for (const auto &t:eq[8-k]) if (annihilated(z,t)) {
                    ok=false;
                    break;
                }
                if (!ok) break;
            }
            if (ok) {
                for (int i=0;i<9;i++) if (y[i]) support|=1<<((s.a[i]+b)%15);
                ++hits;
            }
        }
        if (hits) {
            cout<<"offset "<<b<<" union mask "<<support<<endl;
            require(__builtin_popcount(support)<=4 && !(support&1));
        }
    }
}

int main(int argc,char **argv) {
    init();
    for (int m=0;m<(1<<15);m++) {
        int k=__builtin_popcount(m);
        if (k<=9) masks[k].push_back(m);
    }
    int shard=0, total=1;
    require(argc==1 || argc==3);
    if (argc==3) {shard=stoi(argv[1]);total=stoi(argv[2]);}
    require(0<=shard && shard<total && total<=11);
    int index=0;
    for (int n:{8,9}) {
        auto all=spectra(n);
        require(all.size()==(n==8?1:10));
        for (auto &a:all) {
            if (index++%total!=shard) continue;
            Search s(a);
            s.visit();
            cout<<"spectrum";
            for (int e:a) cout<<" "<<e;
            cout<<" tested "<<s.count<<" projective "<<s.expand(s.survivors).size()<<endl;
            if (n==8) rank_eight(s);
            else rank_nine(s);
        }
    }
}
