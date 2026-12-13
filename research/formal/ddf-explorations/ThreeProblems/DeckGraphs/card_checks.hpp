#pragma once
// Reproducible side experiments. All signatures are rejection filters.
// A positive witness must pass the exact, directed card-by-card comparison.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace deck_experiments {
using namespace std;
using W=unsigned;
using U=uint64_t;
constexpr int MAX=19;
using Vec=array<W,MAX>;
static int k;
static mt19937_64 rng;
static U coef[12][12][2],tag[MAX][MAX];
static void initialize(U seed) {
    rng.seed(seed);
    for(auto &a:coef)for(auto &b:a)for(auto &x:b)x=rng();
    for(auto &a:tag)for(auto &x:a)x=rng();
}
static U mix(U x) {
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
static W all(int n){return (1u<<n)-1;}
struct Order {
    int n;
    Vec up{},down{};
    explicit Order(int n=0):n(n){}
    void edge(int i,int j){up[i]|=1u<<j; down[j]|=1u<<i;}
    bool valid()const {
        for(int i=0;i<n;i++){
            if((up[i]|down[i])>>i&1)return false;
            for(W s=up[i];s;s&=s-1){
                int j=countr_zero(s);
                if((up[j]&~up[i]) || !(down[j]>>i&1))return false;
            }
        }
        return true;
    }
    bool connected()const{
        W r=1;
        for(int i=0;i<n;++i)for(W s=r;s;s&=s-1){
            int j=countr_zero(s);r|=up[j]|down[j];
        }
        return r==all(n);
    }
    // Each monomial of f[t][i] counts rooted oriented tree maps on t vertices.
    U signature()const{
        U f[12][MAX],out[12][MAX],in[12][MAX];
        U code=0;
        for(int v=0;v<n;++v){
            f[1][v]=1;
            code+=tag[popcount(up[v])][popcount(down[v])];
        }
        for(int t=1;t<k;++t){
            U level=0;
            for(int v=0;v<n;++v){
                U a=0,b=0;
                for(W s=up[v];s;s&=s-1)a+=f[t][countr_zero(s)];
                for(W s=down[v];s;s&=s-1)b+=f[t][countr_zero(s)];
                out[t][v]=a; in[t][v]=b;
                U h=0;
                for(int j=1;j<=t;++j)
                    h+=f[t+1-j][v]*(coef[t][j][0]*out[j][v]+coef[t][j][1]*in[j][v]);
                f[t+1][v]=h;
                level+=h;
            }
            code=mix(code)^level;
        }
        return code;
    }
    U cardKey(W mask)const{
        U code=0,weight[MAX];
        for(W s=mask;s;s&=s-1){
            int v=countr_zero(s);
            weight[v]=tag[popcount(up[v]&mask)][popcount(down[v]&mask)];
            code+=weight[v];
        }
        U z=0;
        for(W s=mask;s;s&=s-1){
            int v=countr_zero(s);
            U a=weight[v];
            for(W t=up[v]&mask;t;t&=t-1)a+=weight[countr_zero(t)]*0xb4758370c5a3c97fULL;
            z+=mix(a);
        }
        return mix(code)+z;
    }
    U deckKey(int j)const{
        U z=0;
        for(W m=0;m<=all(n);++m)if(popcount(m)==j)z+=mix(cardKey(m));
        return z;
    }
    // A chain has exactly choose(t,2) directed pairs in a strict order.
    // Interiors suffice since adding the two bounds is deterministic.
    vector<int> invariants()const{
        vector<int> h(3*(n+1));
        for(int i=0;i<n;++i)for(W t=up[i];t;t&=t-1)
            ++h[popcount(up[i]&down[countr_zero(t)])];
        for(W m=0;m<=all(n);++m){
            int t=popcount(m),e=0;
            for(W s=m;s;s&=s-1)e+=popcount(up[countr_zero(s)]&m);
            if(e==0)++h[n+1+t];
            if(2*e==t*(t-1))++h[2*(n+1)+t];
        }
        return h;
    }
};
static Order fromRows(const array<W,6>&a,int b) {
    Order x(6+b);
    for(int i=0;i<6;i++)for(W s=a[i];s;s&=s-1)x.edge(i,6+countr_zero(s));
    return x;
}
static bool searchIso(const Order&x,const Order&y,W left,Vec&can){
    if(!left)return true;
    int v=-1,best=100;
    for(W s=left;s;s&=s-1){
        int z=countr_zero(s),c=popcount(can[z]);
        if(!c)return false;
        if(c<best){v=z;best=c;}
    }
    W rest=left^(1u<<v);
    for(W s=can[v];s;s&=s-1){
        int u=countr_zero(s);
        Vec next=can;
        W inc=~(y.up[u]|y.down[u]|(1u<<u));
        for(W t=rest;t;t&=t-1){
            int b=countr_zero(t);
            next[b]&=(x.up[v]>>b&1)?y.up[u]:((x.down[v]>>b&1)?y.down[u]:inc);
        }
        if(searchIso(x,y,rest,next))return true;
    }
    return false;
}
static bool iso(const Order&x,const Order&y,W a,W b) {
    Vec can{};
    for(W i=a;i;i&=i-1){
        int u=countr_zero(i);
        for(W j=b;j;j&=j-1){
            int v=countr_zero(j);
            if(popcount(x.up[u]&a)==popcount(y.up[v]&b) &&
               popcount(x.down[u]&a)==popcount(y.down[v]&b))can[u]|=1u<<v;
        }
        if(!can[u])return false;
    }
    return searchIso(x,y,a,can);
}
static bool exactDeck(const Order&x,const Order&y) {
    struct Item{W mask;int count;};
    unordered_map<U,vector<Item>> h;
    for(int side=0;side<2;++side){
        auto &q=side?y:x;
        for(W m=0;m<=all(q.n);++m)if(popcount(m)==k){
            auto &lst=h[q.cardKey(m)];
            bool hit=false;
            for(auto &p:lst)if(iso(x,q,p.mask,m)){
                p.count+=side?-1:1;
                if(p.count<0)return false;
                hit=true;break;
            }
            if(!hit){if(side)return false;lst.push_back({m,1});}
        }
    }
    return true;
}
struct Stats {
    U trials=0, sig=0, identical=0, dual=0, small=0, full=0, exact=0;
    void print()const{
        cout<<" trials="<<trials<<" tree_ties="<<sig<<" iso="<<identical
            <<" dual="<<dual<<" five_card_filter="<<small<<" k_card_filter="<<full
            <<" exact_hits="<<exact<<endl;
    }
    void check(const Order&x,const Order&y){
        ++sig;
        W fullset=all(x.n);
        if(iso(x,y,fullset,fullset)){++identical;return;}
        Order z=y;swap(z.up,z.down);
        if(iso(x,z,fullset,fullset)){++dual;return;}
        if(x.deckKey(5)!=y.deckKey(5))return;
        ++small;
        if(x.deckKey(k)!=y.deckKey(k))return;
        ++full;
        // Compare the full degree multisets exactly at the positive gate.
        auto degrees=[](const Order&q){
            vector<pair<int,int>> d;
            for(int i=0;i<q.n;i++)d.emplace_back(popcount(q.up[i]),popcount(q.down[i]));
            sort(d.begin(),d.end());return d;
        };
        if(degrees(x)!=degrees(y) || x.invariants()!=y.invariants() || !exactDeck(x,y))return;
        ++exact;
        cout<<"HIT k="<<k<<" n="<<x.n+2<<" connected="<<(x.connected()&&y.connected());
        for(const auto &q:{x,y}){cout<<" |";for(int i=0;i<q.n;++i)cout<<" "<<q.up[i];}
        cout<<endl;
    }
};

} // namespace deck_experiments
