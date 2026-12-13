// SPDX-License-Identifier: MIT
// Exact nonexistence check for the two regular 15-cycle family over GF(16).
// Compile with c++ -O3 -std=c++17. No data files or solver required.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <stdexcept>
#include <vector>

using namespace std;
using Row = array<int,9>;
using Spectrum = vector<int>;
using Test = array<array<uint8_t,15>,9>;
int mul[16][16], inverse_of[16], power_of[15];
const Spectrum units{1,2,4,7,8,11,13,14};

void init_field() {
    for(int x=0;x<16;x++) for(int y=0;y<16;y++) {
        int t=x;
        for(int j=y;j;j>>=1) {
            if(j&1) mul[x][y]^=t;
            t=(t<<1)^((t&8)?19:0);  // x^4+x+1
        }
        if(mul[x][y]==1) inverse_of[x]=y;
    }
    power_of[0]=1;
    for(int j=1;j<15;j++) power_of[j]=mul[2][power_of[j-1]];
}

Spectrum shift(Spectrum a,int u,int b) {
    for(int &x:a) x=(x*u+b)%15;
    sort(a.begin(),a.end());
    return a;
}

vector<Spectrum> subsets(int k) {
    vector<Spectrum> ans;
    for(int mask=1;mask<(1<<15);mask++) {
        Spectrum s;
        for(int i=0;i<15;i++) if(mask>>i&1) s.push_back(i);
        if(int(s.size())==k) ans.push_back(s);
    }
    return ans;
}

// Independent columns in rows [0,r). If requested, construct two annihilators.
bool eliminate(const Spectrum &a,const Spectrum &indices,Row *dual=nullptr,
               const vector<Row> &extra={}) {
    Row basis[9]{};
    int r=int(a.size());
    for(size_t k0=0;k0<indices.size()+extra.size();k0++) {
        Row v{};
        if(k0<indices.size()) {
            for(int i=0;i<r;i++) v[i]=power_of[a[i]*indices[k0]%15];
        } else v=extra[k0-indices.size()];
        int k=0;
        for(;k<r;k++) if(v[k]) {
            if(!basis[k][k]) {
                int f=inverse_of[v[k]];
                for(int i=k;i<r;i++) basis[k][i]=mul[f][v[i]];
                break;
            }
            int f=v[k];
            for(int i=k;i<r;i++) v[i]^=mul[f][basis[k][i]];
        }
        if(k==r) return false;
    }
    if(dual) {
        int n=0;
        for(int i=0;i<r;i++) if(!basis[i][i]) {
            Row v{};
            v[i]=1;
            for(int k=i-1;k>=0;k--) if(basis[k][k])
                for(int j=k+1;j<=i;j++) v[k]^=mul[basis[k][j]][v[j]];
            dual[n++]=v;
        }
        if(n!=2) throw logic_error("wrong quotient dimension");
    }
    return true;
}

vector<Spectrum> possible(int k) {
    vector<Spectrum> ans;
    auto cuts=subsets(8);
    for(auto a:subsets(k)) {
        bool first=true;
        for(int u:units) for(int b=0;b<15;b++)
            if(shift(a,u,b)<a) first=false;
        if(!first) continue;
        if(all_of(cuts.begin(),cuts.end(),[&](auto &s){return eliminate(a,s);}))
            ans.push_back(a);
    }
    return ans;
}

// A is the larger projection, or either when the ranks coincide.
// C are the shared one-dimensional constituents, in their own order.
struct Filter {
    vector<Test> tests;
    long long count=0, hits=0;
    int n;
    bool exchange;
    Spectrum base,shared;
    int first_pass=0;
    Row z{};

    Filter(const Spectrum &a,Spectrum c,int extra):n(int(c.size())),exchange(n==9),base(a) {
        // Any unit difference normalizes two logarithms to zero.
        int b=1;
        while(b<n && find(units.begin(),units.end(),c[b]-c[0])==units.end()) b++;
        if(b==n) throw logic_error("no normalization");
        swap(c[b],c[1]);
        shared=c;
        auto cuts=subsets(int(a.size())-2);
        for(int gap=0;gap<(extra<0?1:7);gap++) {
            for(auto &s:cuts) {
                Row d[2];
                if(!eliminate(a,s,d)) throw logic_error("dependent first block");
                Test t{};
                for(int i=0;i<n;i++) {
                    int k=int(find(a.begin(),a.end(),c[i])-a.begin());
                    // For rank eight cancel the single extra coordinate of the
                    // second block using its sites at 0 and gap+1.
                    int f=extra<0?1:(1^power_of[((c[i]-extra+15)*(gap+1))%15]);
                    for(int z=0;z<15;z++) {
                        int y=mul[f][power_of[z]];
                        t[i][z]=mul[y][d[0][k]] | (mul[y][d[1][k]]<<4);
                    }
                }
                tests.push_back(t);
            }
        }
    }
    void enumerate(int i=2,int group=255) {
        if(i<n) {
            // Field Frobenius acts on logarithms by 2, block exchange by -1.
            for(int u=0;u<15;u++) {
                int next=0;
                bool least=true;
                for(int j=0;j<8;j++) if(group>>j&1) {
                    int v=units[j]*u%15;
                    if(v<u) {least=false;break;}
                    if(v==u) next|=1<<j;
                }
                if(least) {z[i]=u;enumerate(i+1,next);}
            }
            return;
        }
        count++;
        for(const auto &t:tests) {
            if(!(t[0][0]^t[1][0]^t[2][z[2]]^t[3][z[3]]^t[4][z[4]]^t[5][z[5]]
                 ^t[6][z[6]]^t[7][z[7]]^t[8][z[8]])) return;
        }
        first_pass++;
        if(base.size()==9) {
            static const auto six=subsets(6);
            for(int gap=1;gap<=7;gap++) {
                vector<Row> pair(2);
                for(int i=0;i<n;i++) {
                    int k=int(find(base.begin(),base.end(),shared[i])-base.begin());
                    pair[0][k]=power_of[z[i]];
                    pair[1][k]=power_of[(z[i]+gap*shared[i])%15];
                }
                for(auto &s:six) if(!eliminate(base,s,nullptr,pair)) return;
            }
        }
        hits++;
    }
    void run() {
        // units[0,1,2,4] are 1,2,4,8.
        enumerate(2,exchange?255:23);
        cout<<count<<" tested, "<<first_pass<<" passed first filter, "<<hits<<" survived"<<endl;
        if(hits) throw logic_error("inconclusive");
    }
};

int main() {
    init_field();
    auto e=possible(8),f=possible(9);
    cout<<e.size()<<" "<<f.size()<<endl;
    if(e.size()!=1 || f.size()!=10) throw logic_error("spectrum count");
    int id=0;
    for(auto a:f) {
        cout<<"9 9 "<<id<<endl;
        Filter(a,a,-1).run();
        id++;
    }
    for(auto a:e) {
        for(int i=0;i<15;i++) {
            if(find(a.begin(),a.end(),i)==a.end()) {
                auto s=a;s.push_back(i);sort(s.begin(),s.end());
                bool good=false;
                for(int u:units) for(int b=0;b<15;b++)
                    if(find(f.begin(),f.end(),shift(s,u,b))!=f.end()) good=true;
                if(good) {cout<<"9 8 "<<i<<endl;Filter(s,a,-1).run();}
            }
            for(int j:a) {
                if(find(a.begin(),a.end(),i)!=a.end() && i!=j) continue;
                auto c=a;c.erase(find(c.begin(),c.end(),j));
                auto s=c;s.push_back(i);sort(s.begin(),s.end());
                bool good=false;
                for(int u:units) for(int b=0;b<15;b++)
                    if(find(e.begin(),e.end(),shift(s,u,b))!=e.end()) good=true;
                if(good) {cout<<"8 8 "<<i<<" "<<j<<endl;Filter(a,c,i).run();}
            }
        }
    }
}
