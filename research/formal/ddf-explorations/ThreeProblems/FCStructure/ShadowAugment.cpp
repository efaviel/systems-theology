#include <filesystem>
#include "../FCExact/Catalogue.hpp"

// A finite local condition for the pair shadow on at most nine points.
// The seven- and eight-point catalogue has its own complete verification.
// Here we only ask whether a smaller pair shadow could evade its tests.
namespace {
struct Block {
    int points;
    U pairs;
};
vector<Block> blocks(int n) {
    map<int,int> rank;
    for (int p = 0; p < 1 << n; ++p)
        if (pc(p) == 2) rank[p] = rank.size();
    vector<Block> result;
    for (int g = 0; g < 1 << n; ++g) if (pc(g) == 4) {
        U pairs = 0;
        for (auto [p,j] : rank) if ((p & g) == p) pairs |= U(1) << j;
        result.push_back({g, pairs});
    }
    return result;
}
struct Search {
    int n, m, d;
    vector<Block> triples;
    vector<int> omit7;
    vector<vector<U>> delta7;
    vector<int> family;
    U nodes = 0;
    U leaves = 0;
    explicit Search(int points, int blocksWanted, int degree)
      : n(points), m(blocksWanted), d(degree) {
        for (Block b : blocks(n)) if (b.points >> (n-1)) triples.push_back(b);
        for (int skip=0; skip < 1 << (n-1); ++skip)
            if (pc(skip) == n-7) omit7.push_back(skip);
        delta7.assign(triples.size(), vector<U>(omit7.size()));
        for (int k=0;k<(int)triples.size();++k)
            for (int t=0;t<(int)omit7.size();++t)
                if (!(triples[k].points & omit7[t]))
                    delta7[k][t] = U(1) << ix[strip(triples[k].points,omit7[t])];
    }
    void dfs(int first, int left, U shadow, array<U,36> const &res, Vert const &degrees) {
        ++nodes;
        if (__builtin_popcountll(shadow) >= 2*m) return;
        if (left == 0) {
            ++leaves;
            cerr << "UNRESOLVED " << n << " " << m << " " << d << " " << family.size();
            for (int b:family) cerr << " " << b;
            cerr << endl;
            throw runtime_error("Found an unresolved family");
        }
        for (int k=first;k+left <= (int)triples.size();++k) {
            auto block=triples[k];
            U next=shadow|block.pairs;
            if (__builtin_popcountll(next)>=2*m) continue;
            Vert degs=degrees;
            int need=0;
            for (int i=0;i<n-1;++i) {
                degs[i] += ((block.points>>i)&1);
                const int deficit=std::max(0,d-degs[i]);
                if (deficit>left-1) { need=4*left; break; }
                need+=deficit;
            }
            if (need>3*(left-1)) continue;
            array<U,36> r=res;
            bool ok=true;
            for (int j=0;j<(int)omit7.size();++j) if(delta7[k][j]) {
                r[j]|=delta7[k][j];
                if (!test7(r[j])) {ok=false;break;}
            }
            if (!ok) continue;
            family.push_back(block.points);
            dfs(k+1,left-1,next,r,degs);
            family.pop_back();
        }
    }
    void run(const F& base) {
        family=base;
        U s=0;
        Vert degs{};
        array<U,36> r{};
        static const vector<Block> orig=blocks(8);
        for (int b:base) {
            auto f=find_if(orig.begin(),orig.end(),[b](auto g){return g.points==b;});
            if(f==orig.end())throw runtime_error("Invalid base");
            s|=f->pairs;
            for(int i=0;i<8;++i)degs[i]+=((b>>i)&1);
            for(int j=0;j<(int)omit7.size();++j)if(!(b&omit7[j]))
                r[j]|=U(1)<<ix[strip(b,omit7[j])];
        }
        // A point of degree d has at least s neighbors with binom(s,3)>=d.
        int neighbors=0;
        while(C[neighbors][3]<d)++neighbors;
        if(__builtin_popcountll(s)+neighbors>=2*m)return;
        dfs(0,d,s,r,degs);
    }
};
}

set<F> small_eight(int k, const vector<F>& seven) {
    set<F> out;
    vector<int> triples;
    for(int t=0;t<128;++t)if(pc(t)==3)triples.push_back(128|t);
    for(auto const& b:seven) {
        int d=k-(int)b.size();
        if(d<0||8*d>4*k)continue;
        F f=b;
        auto rec=[&](auto&& self,int first,int left)->void{
            if(!left){
                for(int v=0;v<7;++v){
                    int deg=0; U key=0;
                    for(int g:f)if(g>>v&1)++deg;else key |= U(1)<<ix[strip(g,1<<v)];
                    if(deg<d||!test7(key))return;
                }
                out.insert(canon(8,f));return;
            }
            for(int j=first;j+left<=(int)triples.size();++j){
                f.push_back(triples[j]);self(self,j+1,left-1);f.pop_back();
            }
        };
        rec(rec,0,d);
    }
    return out;
}
int main(int argc,char **argv) {
    try {
        if(argc!=2)throw runtime_error("Supply FCExact build directory");
        filesystem::current_path(argv[1]);
        // Only seven-point restrictions are used in the search. Reuse their
        // same labeled catalogue, except that all larger generators are absent here.
        int j=0;
        for(int a=0;a<MAXMASK;++a)if(pc(a)==4)ix[a]=j++;
        for(int a=0;a<=70;++a){
            C[a][0]=1;
            for(int i=1;i<=min(9,a);++i)C[a][i]=C[a-1][i]+C[a-1][i-1];
        }
        auto seven=read("n7.txt");
        auto checkLayer=[](int n,vector<F> const& fs, int lo, int hi){
            auto en=blocks(n);
            map<int,U> mask;
            for(auto b:en)mask[b.points]=b.pairs;
            map<int, pair<int,int>> bySize;
            for(auto const& f:fs) {
                int m=f.size();
                if(m<lo||m>hi)continue;
                U sh=0;
                for(int b:f)sh|=mask.at(b);
                int used=__builtin_popcountll(sh);
                int required = 2*m + (n <= 8 ? 2 : 0);
                if(used<required)throw runtime_error("Insufficient shadow");
                auto& row=bySize[m];
                if(row.first++==0)row.second=used;
                else row.second=min(row.second,used);
            }
            for(auto [m,r]:bySize)cout<<n<<" points, "<<m<<" blocks, "<<r.first
                <<" types, min shadow "<<r.second<<endl;
        };
        checkLayer(7,seven,1,9);
        checkLayer(8,read("o8_7.txt"),7,7);
        checkLayer(8,read("o8_8.txt"),8,8);
        checkLayer(8,read("n8.txt"),9,11);
        for(int m:{13,14,15})checkLayer(9,read("o9_"+to_string(m)+".txt"),m,m);
        for(int m=5;m<=9;++m)yes7[m].init(C[35][m]);
        relabel(7,seven,[](W key,int m){if(m>=5)yes7[m].set(rank8(key));});
        auto five8=small_eight(5,seven), six8=small_eight(6,seven);
        cout<<"Small eight-point cover sizes "<<five8.size()<<" "<<six8.size()<<endl;
        if (seven.size()!=309 || five8.size()!=610 || six8.size()!=4085)
            throw runtime_error("Unexpected catalogue input");
        checkLayer(8,vector<F>(five8.begin(),five8.end()),5,5);
        checkLayer(8,vector<F>(six8.begin(),six8.end()),6,6);
        auto eight7=read("o8_7.txt"),eight8=read("o8_8.txt"),eightHigh=read("n8.txt");
        if(eight7.size()!=10924 || eight8.size()!=9002 || eightHigh.size()!=68 ||
            read("o9_13.txt").size()!=55396 || read("o9_14.txt").size()!=243 ||
            read("o9_15.txt").size()!=14)
            throw runtime_error("Unexpected number of catalogue rows");
        for (int m=8;m<=12;++m) {
            U nodes=0, leaves=0;
            for(int d=1;9*d<=4*m;++d) {
                int k=m-d;
                if(k>11)continue;
                const int nei = d<=1?3:d<=4?4:5;
                // If the eight-point deletion is too small for the recorded
                // layers, its Kruskal-Katona shadow bound closes the case.
                const int lower[]={0,6,9,10,10,10,13,14};
                if(k<7) {
                    if (lower[k]+nei<2*m) {
                        if(k!=5&&k!=6) throw runtime_error("Small base requires explicit enumeration");
                        Search search(9,m,d);
                        for(auto &b:(k==5?five8:six8))search.run(b);
                        nodes+=search.nodes;leaves+=search.leaves;
                    }
                    continue;
                }
                vector<F> const & layer = k == 7 ? eight7 : k == 8 ? eight8 : eightHigh;
                Search search(9,m,d);
                for(auto &b:layer)if((int)b.size()==k)search.run(b);
                nodes+=search.nodes;leaves+=search.leaves;
            }
            cout<<"nine points, "<<m<<" blocks, "<<nodes<<" search nodes, "<<leaves<<" unresolved"<<endl;
        }
    } catch(const exception& e) {cerr<<e.what()<<endl;return 1;}
}


