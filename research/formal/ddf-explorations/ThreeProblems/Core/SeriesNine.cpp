// Exact filters for the directed nine-card decks of series-parallel orders.
// Arithmetic in the fingerprint is the ring Z/2^32. Equal decks necessarily
// give equal fingerprints; any remaining ties are emitted for additional tests.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Word = std::uint32_t;
using Id = std::uint32_t;
using Matrix = std::array<Word,4>;
using Clock = std::chrono::steady_clock;
constexpr int K=9;
constexpr Matrix identity{1,0,0,1};
enum Kind : unsigned char { leaf, series, parallel, fence };

struct Cross {
    Matrix matrix{};
    Matrix diagonal{};
};
struct Node {
    Id left=0,right=0;
    unsigned char size=0;
    Kind kind=leaf;
};
struct Key {
    Matrix card{};
    std::uint64_t profile=0;
    Id id=0;
    bool operator<(const Key& b) const {
        return std::tie(profile,card,id)<std::tie(b.profile,b.card,b.id);
    }
    bool same(const Key& b) const {return profile==b.profile && card==b.card;}
};
struct Slot {
    std::vector<Cross> coefficients;
    int first_degree=0;
    int last_degree=0;
    Id start=0,finish=0;

    const Cross& get(Id id,int order) const {
        return coefficients[std::size_t(id-start)*(last_degree-first_degree+1)
                            +order-first_degree];
    }
};

// Each shear fixes (1,1,1,1) and has its displayed inverse.
static Matrix diagonal(Matrix a) {
    Matrix v{a[0],a[3],a[0]+a[1],a[3]+a[2]};
    v[0]+=7*(v[1]-v[2]);
    v[3]+=11*(v[0]-v[1]);
    v[2]+=5*(v[3]-v[0]);
    v[1]+=13*(v[2]-v[3]);
    return v;
}
static Matrix matrix(Matrix v) {
    v[1]-=13*(v[2]-v[3]);
    v[2]-=5*(v[3]-v[0]);
    v[3]-=11*(v[0]-v[1]);
    v[0]-=7*(v[1]-v[2]);
    return {v[0],v[2]-v[0],v[3]-v[1],v[1]};
}
static void add_series(Matrix& c,const Matrix& a,const Matrix& b) {
    c[0]+=a[0]*b[0]+a[1]*b[2];
    c[1]+=a[0]*b[1]+a[1]*b[3];
    c[2]+=a[2]*b[0]+a[3]*b[2];
    c[3]+=a[2]*b[1]+a[3]*b[3];
}
static void add_parallel(Matrix& c,const Matrix& a,const Matrix& b) {
    for(int j=0;j<4;++j)c[j]+=a[j]*b[j];
}

const Id expected[16]={0,1,2,5,15,48,167,602,2256,8660,33958,135292,546422,
                       2231462,9199869,38237213};
const Id four_counts[16]={0,1,2,5,16,59,246,1081,4936,23072,109978,532489,
                         2612799,12963482,64929904,327851776};
class Census {
    int limit;
    bool width_four;
    bool cards_only;
    const Id* counts;
    std::vector<std::array<Id,4>> fence_children;
    std::string prefix;
    std::array<Slot,16> slots{};
    std::array<std::uint64_t,16> down_power{},up_power{};
    std::vector<Node> nodes;
    std::vector<std::uint64_t> profiles;
    std::vector<Key> keys;

    void add(Kind kind,Id a,Id b,int n) {
        const int an=nodes[a].size,bn=nodes[b].size;
        const Id id=static_cast<Id>(nodes.size());
        const auto hash=(kind==series)
            ? up_power[bn]*profiles[a]+down_power[an]*profiles[b]
            : profiles[a]+profiles[b];
        nodes.push_back({a,b,static_cast<unsigned char>(n),kind});
        if(n<limit)profiles.push_back(hash);
        Slot& out=slots[n];
        const Slot& left=slots[an];
        const Slot& right=slots[bn];
        Matrix top{};
        for(int d=out.first_degree;d<=out.last_degree;++d) {
            Matrix value{};
            for(int i=std::max(0,d-bn);i<=std::min(an,d);++i) {
                const auto& x=left.get(a,i);
                const auto& y=right.get(b,d-i);
                if(kind==series)add_series(value,x.matrix,y.matrix);
                else add_parallel(value,x.diagonal,y.diagonal);
            }
            if(n<limit) {
                if(kind==series)out.coefficients.push_back({value,diagonal(value)});
                else out.coefficients.push_back({matrix(value),value});
            }
            if(d==K)top=(kind==series?value:matrix(value));
        }
        if(n>=K)keys.push_back({top,cards_only ? hash & 0x7fffffffffffffffull : hash,id});
    }

    // The two disjoint outer cover edges of N cover its four named ports.
    // Inclusion-exclusion on removing these edges gives three SP expressions.
    // If any port is empty, it evaluates the induced quotient exactly.
    static void add_fence(Matrix& out,const Cross& a,const Cross& b,
                          const Cross& c,const Cross& d) {
        Matrix cd{},ab{},bc{},left{},right{};
        add_parallel(cd,c.diagonal,d.diagonal);
        add_parallel(ab,a.diagonal,b.diagonal);
        add_series(bc,b.matrix,c.matrix);
        add_series(left,b.matrix,matrix(cd));
        add_series(right,matrix(ab),c.matrix);
        const Matrix l=diagonal(left),r=diagonal(right),middle=diagonal(bc);
        for(int j=0;j<4;++j) {
            out[j]+=a.diagonal[j]*l[j]+(r[j]-a.diagonal[j]*middle[j])*d.diagonal[j];
        }
    }
    void add_fence_order(Id a,Id b,Id c,Id d,int n) {
        const int an=nodes[a].size,bn=nodes[b].size,cn=nodes[c].size,dn=nodes[d].size;
        const Id id=static_cast<Id>(nodes.size());
        const auto h=up_power[cn]*profiles[a]+up_power[cn+dn]*profiles[b]+
                     down_power[an+bn]*profiles[c]+down_power[bn]*profiles[d];
        nodes.push_back({static_cast<Id>(fence_children.size()),0,
                         static_cast<unsigned char>(n),fence});
        fence_children.push_back({a,b,c,d});
        if(n<limit)profiles.push_back(h);
        Slot& out=slots[n];
        Matrix top{};
        for(int j=out.first_degree;j<=out.last_degree;++j) {
            Matrix val{};
            for(int ia=std::max(0,j-bn-cn-dn);ia<=std::min(an,j);++ia)
                for(int ib=std::max(0,j-ia-cn-dn);ib<=std::min(bn,j-ia);++ib)
                    for(int ic=std::max(0,j-ia-ib-dn);ic<=std::min(cn,j-ia-ib);++ic)
                        add_fence(val,slots[an].get(a,ia),slots[bn].get(b,ib),
                                  slots[cn].get(c,ic),slots[dn].get(d,j-ia-ib-ic));
            if(n<limit)out.coefficients.push_back({matrix(val),val});
            if(j==K)top=matrix(val);
        }
        if(n>=K)keys.push_back({top,cards_only ? h & 0x7fffffffffffffffull : h,id});
    }
    void all_fences(int n) {
        for(int an=1;an+3<=n;++an)for(int bn=1;an+bn+2<=n;++bn)
            for(int cn=1;an+bn+cn+1<=n;++cn) {
                const int dn=n-an-bn-cn;
                for(Id a=slots[an].start;a<slots[an].finish;++a)
                    for(Id b=slots[bn].start;b<slots[bn].finish;++b)
                        for(Id c=slots[cn].start;c<slots[cn].finish;++c)
                            for(Id d=slots[dn].start;d<slots[dn].finish;++d)
                                add_fence_order(a,b,c,d,n);
            }
    }
    void write_order(std::ostream& out,Id i) const {
        const Node& p=nodes[i];
        if(p.kind==leaf){out<<'x';return;}
        if(p.kind==fence) {
            out<<"N(";
            const auto& child=fence_children[p.left];
            for(int j=0;j<4;++j) {
                if(j)out<<',';
                write_order(out,child[j]);
            }
            out<<')';return;
        }
        out<<(p.kind==series?'S':'P')<<'(';
        write_order(out,p.left);out<<',';write_order(out,p.right);out<<')';
    }
    void report(int n) {
        if(n<K)return;
        std::ofstream audit(prefix+"_"+std::to_string(n)+".samples");
        for(std::uint64_t j=0;j<24;++j) {
            const auto& k=keys[(j*0x9e3779b97f4a7c15ull)%keys.size()];
            write_order(audit,k.id);
            for(auto x:k.card)audit<<" "<<x;
            audit<<" "<<k.profile<<"\n";
        }
        std::sort(keys.begin(),keys.end());
        std::ofstream file(prefix+"_"+std::to_string(n)+".ties");
        if(!file)throw std::runtime_error("could not open tie output");
        std::uint64_t pairs=0;
        std::size_t groups=0;
        for(std::size_t a=0;a<keys.size();) {
            std::size_t b=a+1;
            while(b<keys.size() && keys[a].same(keys[b]))++b;
            if(b>a+1) {
                ++groups;pairs+=(b-a)*(b-a-1ull)/2;
                for(std::size_t i=a;i<b;++i) {
                    if(i>a)file<<' ';
                    write_order(file,keys[i].id);
                }
                file<<'\n';
            }
            a=b;
        }
        std::cout<<"  distinct-filter groups with ties "<<groups
                 <<", candidate pairs "<<pairs<<"\n";
    }
public:
    Census(int n,std::string out,bool four,bool cards):limit(n),width_four(four),cards_only(cards),
        counts(four?four_counts:expected),prefix(std::move(out)) {
        std::size_t total=0;
        for(int j=1;j<=n;++j)total+=counts[j];
        nodes.reserve(total);
        profiles.reserve(total-counts[n]);
        if(width_four)fence_children.reserve(total/4);
        down_power[0]=up_power[0]=1;
        // For ordinary cards, u and v are 1 modulo 128. Modulo 2^63,
        // (u-1)^a(v-1)^b vanishes for a+b>=9, leaving at most eight
        // chosen neighbours in addition to their marked centre.
        const std::uint64_t u=cards_only?0x92e6af81a2f46881ull:0x92e6af81a2f468a5ull;
        const std::uint64_t v=cards_only?0xc17e0dbdef4f3781ull:0xc17e0dbdef4f371bull;
        for(int j=1;j<=n;++j) {
            down_power[j]=down_power[j-1]*u;
            up_power[j]=up_power[j-1]*v;
        }
    }
    void run() {
        const auto start=Clock::now();
        const Matrix symbol{873211u,9146773u,6240163u,604061u};
        if(matrix(diagonal(symbol))!=symbol || matrix(diagonal(identity))!=identity)
            throw std::runtime_error("basis mismatch");
        const Matrix ones{1,1,1,1};
        if(diagonal(identity)!=ones)throw std::runtime_error("empty parallel factor");
        slots[1].first_degree=0;slots[1].last_degree=1;
        slots[1].start=0;slots[1].finish=1;
        slots[1].coefficients={{identity,diagonal(identity)},{symbol,diagonal(symbol)}};
        nodes.push_back({0,0,1,leaf});profiles.push_back(1);
        for(int n=2;n<=limit;++n) {
            auto& s=slots[n];
            s.start=static_cast<Id>(nodes.size());
            s.first_degree=std::max(0,K-(limit-n));s.last_degree=std::min(K,n);
            if(n<limit)
                s.coefficients.reserve(std::size_t(counts[n])*(s.last_degree-s.first_degree+1));
            keys.clear();
            if(n>=K)keys.reserve(counts[n]);
            for(Kind kind:{series,parallel})for(int an=1;an<n;++an) {
                int bn=n-an;
                if(kind==parallel&&an>bn)continue;
                for(Id a=slots[an].start;a<slots[an].finish;++a) {
                    if(nodes[a].kind==kind)continue;
                    for(Id b=slots[bn].start;b<slots[bn].finish;++b) {
                        if(kind==parallel) {
                            const Id first=(nodes[b].kind==parallel?nodes[b].left:b);
                            if(a>first)continue;
                        }
                        add(kind,a,b,n);
                    }
                }
            }
            if(width_four)all_fences(n);
            s.finish=static_cast<Id>(nodes.size());
            if(s.finish-s.start!=counts[n])throw std::runtime_error("inventory mismatch");
            std::cout<<"n="<<n<<" directed types "<<s.finish-s.start<<", seconds "
                     <<std::chrono::duration<double>(Clock::now()-start).count()<<"\n";
            report(n);
            std::cout.flush();
        }
    }
};
int main(int argc,char** argv) {
    if(argc<3 || argc>5){std::cerr<<"usage: SeriesNine <limit 9..15> <output prefix> [width4] [cards-only]\n";return 2;}
    int n=std::atoi(argv[1]);
    if(n<K||n>15)return 2;
    bool four=false,cards=false;
    for(int i=3;i<argc;++i) {
        const std::string option=argv[i];
        if(option=="width4")four=true;
        else if(option=="cards-only")cards=true;
        else return 2;
    }
    Census(n,argv[2],four,cards).run();
}
