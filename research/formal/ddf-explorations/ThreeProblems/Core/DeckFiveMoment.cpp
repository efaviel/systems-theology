// Examine exact integer separating features on the triangular order catalogue.
// Bit j*(j-1)/2+i records the comparison i<j in a linear extension.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int limit = 11;
using Masks = std::array<unsigned,limit>;

struct Order {
    int m = 0;
    Masks past{}, future{};
    Order(int size, Word code) : m(size) {
        for (int j=1; j<m; ++j) {
            past[j] = (code >> (j*(j-1)/2)) & ((1u<<j)-1);
            for (int i=0; i<j; ++i) if (past[j] & (1u<<i)) future[i] |= 1u<<j;
        }
    }
    Order bounded() const {
        Order q(m+2,0);
        q.past.fill(0); q.future.fill(0);
        q.future[0]=(1u<<(m+2))-2;
        q.past[m+1]=(1u<<(m+1))-1;
        for(int i=0;i<m;++i){
            q.past[i+1]=1|(past[i]<<1);
            q.future[i+1]=(1u<<(m+1))|(future[i]<<1);
        }
        return q;
    }
    unsigned deg(int i) const { return std::popcount(future[i])+16*std::popcount(past[i]); }
    // A root and four samples fit on a five-card. This moment needs no profile input.
    Word degree() const {
        Word ans=0;
        for (int i=0; i<m; ++i) {
            Word d=deg(i)+1;
            ans+=d*d*d*d;
        }
        return ans;
    }
    Word intervals() const {
        std::array<int,limit> count{};
        for (int i=0; i<m; ++i) for (int j=i+1; j<m; ++j)
            if (past[j] & (1u<<i)) ++count[std::popcount(future[i]&past[j])];
        Word x=0;
        for (int j=m-2;j>=0;--j) x=64*x+count[j];
        return x;
    }
    Word edgeForm() const {
        Word sum=0;
        for (int j=0; j<m; ++j) for (int i=0; i<j; ++i) if (past[j] & (1u<<i)) {
            Word v = std::popcount(future[i]) + 19*std::popcount(past[i]) +
                     233*std::popcount(future[j]) + 1009*std::popcount(past[j]);
            sum+=v*v*v;
        }
        return sum;
    }
    Word pairForm() const {
        Word sum=0;
        for(int i=0;i<m;++i) for(int j=0;j<m;++j) {
            const unsigned F=future[i], P=past[i], G=future[j], Q=past[j];
            Word t=std::popcount(F)+2*std::popcount(P)+std::popcount(G)+2*std::popcount(Q)
                +3*std::popcount(F & G)+5*std::popcount(P & Q)
                +7*(std::popcount(F & Q)+std::popcount(P & G));
            sum+=t*t*t;
        }
        return sum;
    }
    unsigned cardPattern(const std::array<int,5>& a) const {
        unsigned pat=0;
        for(int j=1;j<5;++j) for(int i=0;i<j;++i)
            if(past[a[j]] & (1u<<a[i])) pat |= 1u<<(j*(j-1)/2+i);
        return pat;
    }
    Word deck(const std::array<Word,1024>& weight) const {
        Word sum=0;
        for(int a=0;a<m-4;++a) for(int b=a+1;b<m-3;++b)
        for(int c=b+1;c<m-2;++c) for(int d=c+1;d<m-1;++d)
        for(int e=d+1;e<m;++e) sum+=weight[cardPattern({a,b,c,d,e})];
        return sum;
    }
    bool isDualTo(const Order& q) const {
        std::array<int,limit> perm{};
        std::vector<int> seq;
        for(int j=0;j<m;++j) seq.push_back(j);
        std::sort(seq.begin(), seq.end(), [&](int a,int b){
            auto options = [&](int v){
                int count=0;
                for(int u=0;u<m;++u) {
                    count += std::popcount(past[v])==std::popcount(q.future[u]) &&
                        std::popcount(future[v])==std::popcount(q.past[u]);
                }
                return count;
            };
            return options(a)<options(b);
        });
        auto go=[&](auto&& self,int s,unsigned used)->bool {
            if(s==m) return true;
            int i=seq[s];
            for(int j=0;j<m;++j) if(!(used&(1u<<j)) &&
                    std::popcount(past[i])==std::popcount(q.future[j]) &&
                    std::popcount(future[i])==std::popcount(q.past[j])) {
                bool ok=true;
                for(int l=0;l<s;++l){int a=seq[l], b=perm[a];
                    ok &= ((past[i]>>a)&1)==((q.future[j]>>b)&1);
                    ok &= ((future[i]>>a)&1)==((q.past[j]>>b)&1);
                }
                if(ok){perm[i]=j;if(self(self,s+1,used|(1u<<j))) return true;}
            }
            return false;
        };
        return go(go,0,0);
    }
};

// For a five-card the multiset of degrees and the multiset of edge
// endpoint-degree pairs are invariant under permutations of its vertices.
Word mix(Word x) {
    x=(x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    x=(x^(x>>27))*UINT64_C(0x94d049bb133111eb);
    return x^(x>>31);
}
std::array<Word,1024> cardWeights(int mode){
    std::array<Word,1024> w{};
    for(unsigned z=0;z<w.size();++z) {
        Order o(5,z); Word h=1;
        for (int i=0;i<5;++i) {
            h+=mix(1+o.deg(i));
            for(int j=i+1;j<5;++j) if(o.past[j]&(1u<<i))
                h+=mix(300+o.deg(i)+128*o.deg(j));
        }
        if(mode==0) {w[z]=mix(h);continue;}
        Word row=0,col=0;
        for(int i=0;i<5;++i){
            Word a=std::popcount(o.future[i]),b=std::popcount(o.past[i]);
            if(mode==1) row+=a*a;
            if(mode==2) row+=a*a+7*b*b;
            if(mode==3) {Word v=1+a+7*b;row+=v*v*v;}
            if(mode==4) {Word v=1+a+7*b;row+=v*v*v*v;}
            col+=b*b;
        }
        if(mode==5) {
            Word x=0;
            for(int i=0;i<5;++i) x+=Word(1u)<<(std::popcount(o.future[i]));
            row=x+31*col;
        }
        w[z]=row*row*row;
    }
    return w;
}

struct Item { Word code; std::array<Word,5> key{}; };
int main(int argc, char** argv) {
    if(argc<3 || argc>7) throw std::runtime_error("usage: DeckFiveMoment m representatives.bin [bounded]");
    bool withBounds=argc>=4;
    int mode=argc>=5?std::stoi(argv[4]):0;
    int m=std::stoi(argv[1]);
    if(m!=8 && m!=9) throw std::runtime_error("supported sizes are 8 and 9");
    std::ifstream f(argv[2],std::ios::binary);
    if(!f) throw std::runtime_error("missing representative catalogue");
    std::vector<Item> items;
    Word z;
    while(f.read(reinterpret_cast<char*>(&z),sizeof(z))) items.push_back({z,{}});
    if(items.size()!=(m==8?16999u:183231u)) throw std::runtime_error("unexpected count");
    const bool omitIntervals=argc>=6;
    auto w=cardWeights(mode);
    for(int stage=0;stage<5;++stage) {
        auto first=items.begin();
        long long eval=0,pairs=0,unresolved=0;
        while(first!=items.end()) {
            auto last=first+1;
            while(last!=items.end() && first->key==last->key) ++last;
            if(last-first>1) {
                for(auto it=first; it!=last;++it) {
                    Order o(m,it->code);
                    if(withBounds) o=o.bounded();
                    ++eval;
                    it->key[stage]= stage==0?o.degree():stage==1?(omitIntervals?0:o.intervals()):stage==2?o.edgeForm():stage==3?o.pairForm():o.deck(w);
                }
            }
            first=last;
        }
        std::sort(items.begin(),items.end(),[](auto const& a,auto const& b){
            return a.key<b.key || (a.key==b.key && a.code<b.code);});
        for(auto it=items.begin();it!=items.end();) {
            auto stop=it+1;while(stop!=items.end() && it->key==stop->key) ++stop;
            long long sz=stop-it;pairs+=sz*(sz-1)/2;
            if(stage>=2) for(auto a=it;a!=stop;++a) for(auto b=a+1;b!=stop;++b)
                if(!Order(m,a->code).isDualTo(Order(m,b->code))) {
                    if(stage==4 && unresolved<3) std::cout<<"unresolved "<<a->code<<" "<<b->code<<"\n";
                    ++unresolved;
                }
            it=stop;
        }
        std::cout<<"m="<<m<<" weight="<<mode<<" stage="<<stage<<" evaluated="<<eval<<" tied_pairs="<<pairs;
        if(stage>=2) std::cout<<" nondual_pairs="<<unresolved;
        std::cout<<"\n";
    }
    if(argc==7) {
        if(!withBounds||!omitIntervals||mode!=3) throw std::runtime_error("export requires bounded mode 3 without intervals");
        std::ofstream out(argv[6],std::ios::binary);
        std::ofstream proof(std::string(argv[6])+".keys",std::ios::binary);
        for(std::size_t i=0;i<items.size();++i) {
            const Item &it=items[i];
            std::array<Word,5> record{it.key[0],it.key[2],it.key[3],it.key[4],1};
            auto required=[&](const Item& other) {
                if(it.key[0]!=other.key[0]) return 1u;
                if(it.key[2]!=other.key[2]) return 2u;
                if(it.key[3]!=other.key[3]) return 3u;
                if(it.key[4]!=other.key[4]) return 4u;
                throw std::runtime_error("unseparated representatives");
            };
            if(i>0) record[4]=std::max<Word>(record[4],required(items[i-1]));
            if(i+1<items.size()) record[4]=std::max<Word>(record[4],required(items[i+1]));
            out.write(reinterpret_cast<const char*>(&it.code),sizeof(it.code));
            proof.write(reinterpret_cast<const char*>(record.data()),sizeof(record));
        }
        if(!out || !proof) throw std::runtime_error("failed writing sorted order");
    }
}
