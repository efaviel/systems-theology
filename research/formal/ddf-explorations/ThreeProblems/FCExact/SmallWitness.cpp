#include "Catalogue.hpp"

// Emit a proposed positive containment or complete relabeling for every
// extension by the marked point. The Lean finite checker validates the data.
struct Case {
    F a;
    int id;
    int d;
    std::unordered_map<U,U> hits;
};
struct Ptn {
    F a;
    int table;
    int id;
};
int main(int argc,char** argv) {
    if (argc != 2 && argc != 3) return 1;
    int m=stoi(argv[1]);
    if (m!=7 && m!=8 && m!=12) return 1;
    bool capped = argc == 3;
    if (capped && (m != 7 || std::string(argv[2]) != "cap3")) return 1;
    auto red7=read("used7.txt"),red8=read("used8.txt"),old=read("n7.txt");
    auto rows=m==12 ? vector<F>{} : read("o8_"+to_string(m)+".txt");
    sort(red7.begin(),red7.end()); sort(red8.begin(),red8.end()); sort(old.begin(),old.end());
    sort(rows.begin(),rows.end());
    if (capped) {
        std::erase_if(rows, [](const F &a) {
            for (int i = 0; i < 8; ++i) {
                if (std::count_if(a.begin(), a.end(), [i](int s) { return s & (1 << i); }) < 2) return true;
                for (int j = i + 1; j < 8; ++j) {
                    int pair = (1 << i) | (1 << j);
                    if (std::count_if(a.begin(), a.end(), [pair](int s) { return (s & pair) == pair; }) > 3)
                        return true;
                }
            }
            return false;
        });
    }
    std::map<F,int> kept;
    for(int j=0;j<rows.size();++j) kept[rows[j]]=j;
    std::vector<Ptn> patterns;
    for(int j=0;j<red7.size();++j) if(red7[j].size()<=m)patterns.push_back({red7[j],0,j});
    // Eleven already selected source families suffice at twelve blocks.
    const set<int> twelveSources{42,129,278,293,306,406,480,590,607,936,938};
    for(int j=0;j<red8.size();++j)
        if(red8[j].size()<=m && (m!=12 || twelveSources.contains(j)))patterns.push_back({red8[j],1,j});
    U bit[256]{};
    F triples;
    int ixOld=0,ixNew=0;
    for(int a=0;a<256;++a) if(pc(a)==4) {
        if(a<128)bit[a]=U(1)<<ixOld++;
        else {bit[a]=U(1)<<ixNew++;triples.push_back(a);}
    }
    std::vector<Case> bases;
    std::map<int,int> layerId;
    std::unordered_map<U,std::vector<int>> parents;
    for(auto &a: old) {
        int k=a.size(),d=m-k;
        if(d<(capped ? 2 : 0) || d>m/2) continue;
        int j=bases.size();
        bases.push_back({a,layerId[k]++,d,{}});
        U v=0; for(int b:a)v|=bit[b];
        for(U s=v;;s=(s-1)&v){parents[s].push_back(j);if(!s)break;}
    }
    F p{0,1,2,3,4,5,6,7};
    do {
        U inv=0;std::array<int,256> f{};
        for(int i=0;i<8;i++)inv|=U(i)<<(4*p[i]);
        for(int s=1;s<256;s++)f[s]=f[s&(s-1)]|(1<<p[__builtin_ctz(s)]);
        for(auto &ptn:patterns){
            U oldMask=0,newMask=0;
            for(int a:ptn.a){int b=f[a];(b<128?oldMask:newMask)|=bit[b];}
            int degree=__builtin_popcountll(newMask);
            if(degree>m/2)continue;
            auto it=parents.find(oldMask);if(it==parents.end())continue;
            U word=(inv<<16)|(U(ptn.id)<<2)|ptn.table;
            for(int j:it->second)if(degree<=bases[j].d)
                bases[j].hits.try_emplace(newMask,word);
        }
    }while(next_permutation(p.begin(),p.end()));
    std::ofstream out((capped ? "cap3" : "small"+to_string(m))+"-bounded.txt");
    size_t total=0,nonforced=0;
    std::set<F> reached;
    for(auto &base:bases){
        int deg[7]{};
        U incident[7]{};
        for(int j=0;j<7;++j) {
            for(int a:base.a)deg[j]+=(a>>j)&1;
            for(int i=0;i<triples.size();++i)
                if(triples[i]&(1<<j))incident[j]|=U(1)<<i;
        }
        std::array<int,64> oldPairs{};
        std::array<U,64> markedPairs{};
        if (capped) {
            for (int i = 0; i < 8; ++i) for (int j = i + 1; j < 8; ++j) {
                int slot = 8 * i + j;
                int pair = (1 << i) | (1 << j);
                for (int a : base.a) oldPairs[slot] += (a & pair) == pair;
                for (int t = 0; t < triples.size(); ++t)
                    if ((triples[t] & pair) == pair) markedPairs[slot] |= U(1) << t;
            }
        }
        auto impossible=[&](U s)->int{
            int q=__builtin_popcountll(s),d=base.d;
            for(int j=0;j<7;++j){
                int t=__builtin_popcountll(s & incident[j]);
                if(int(base.a.size())-deg[j]+q-t>m-d)return j;
                if(deg[j]+t>4*m-7*d)return 8+j;
            }
            if (capped) {
                for (int i = 0; i < 8; ++i) for (int j = i + 1; j < 8; ++j) {
                    int slot = 8*i + j;
                    if (oldPairs[slot] + __builtin_popcountll(s & markedPairs[slot]) > 3)
                        return 16 + slot;
                }
            }
            return -1;
        };
        auto mark=[&](auto&&self,int start,int left,U s)->void{
            int j=impossible(s);
            if(j>=0){
                bool minimal=true;
                for(U t=s;t;t&=t-1)
                    if(impossible(s^(t&-t))>=0){minimal=false;break;}
                if(minimal)base.hits[s]=U(j)<<2|3;
                return;
            }
            if(!left)return;
            for(int i=start;i<35;++i)self(self,i+1,left-1,s|(U(1)<<i));
        };
        mark(mark,0,base.d,0);
        std::map<U,U> clauses;
        for(auto [s,w]:base.hits){
            bool minimal=true;
            for(U l=s;l;){l=(l-1)&s;if(base.hits.contains(l)){minimal=false;break;}}
            if(minimal)clauses[s]=w;
        }
        auto visit=[&](auto &&self,int start,int d,U s)->void{
            for(U x=s;;x=(x-1)&s){
                if(base.hits.contains(x))return;
                if(!x)break;
            }
            if(!d){
                F a=base.a;
                for(U x=s;x;x&=x-1)a.push_back(triples[__builtin_ctzll(x)]);
                U iso=0;
                auto t=canon(8,a,&iso);
                auto it=kept.find(t);
                if(it==kept.end())throw runtime_error("unlisted residual family");
                clauses[s]=(iso<<16)|(U(it->second)<<2)|2;
                reached.insert(t);++nonforced;return;
            }
            for(int i=start;i+d<=35;i++)self(self,i+1,d-1,s|(U(1)<<i));
        };
        visit(visit,0,base.d,0);
        out<<base.a.size()<<" "<<base.id<<" "<<clauses.size()<<"\n";
        for(auto [k,w]:clauses)out<<k<<" "<<w<<"\n";
        total+=clauses.size();
    }
    if(reached.size()!=rows.size())throw runtime_error("some declared classes not represented");
    cout<<m<<" blocks: "<<bases.size()<<" parents, "<<nonforced<<" unrejected leaves, "<<reached.size()<<" retained types, "<<total<<" clauses."<<endl;
}

