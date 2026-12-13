// Exact reconstruction for an ordered chain of three middle points.
#define DDF_INCOMPARABLE_MIDDLE_LIBRARY
#include "AntichainPairCensus.cpp"

namespace three_chain {
using middle::Mask;
using middle::Word;
constexpr int M=middle::max_masks;
struct Triple {std::array<Mask,3> mark,common; Word tag;};
struct Range {int start,end;};
struct Records {
    std::vector<Triple> values;
    std::vector<Range> all,ambiguous;
    void set(const middle::Side& side,const anti_fixed::Info& info) {
        values.clear();all.clear();ambiguous.clear();
        std::array<Mask,M> common{};
        common[0]=(1U<<side.other)-1;
        for (Mask outer=1;outer<(1U<<side.n);++outer) {
            int v=std::countr_zero(outer);
            common[outer]=common[outer&(outer-1)]&side.rows[v];
            if (!common[outer] || info.normalized[outer]!=outer) continue;
            for (Mask mid=outer;mid;mid=(mid-1)&outer) if (info.normalized[mid]==mid)
                for (Mask inner=mid;inner;inner=(inner-1)&mid) if (info.normalized[inner]==inner) {
                    Word tag=(Word(info.full[inner])<<30)|(Word(info.medium[inner])<<20)
                        |(Word(info.medium[mid])<<10)|Word(info.medium[outer]);
                    values.push_back({{inner,mid,outer},{common[inner],common[mid],common[outer]},tag});
                }
        }
        std::sort(values.begin(),values.end(),[](const auto& p,const auto& q){return p.tag<q.tag;});
        for (int i=0;i<int(values.size());) {
            int j=i+1;
            while (j<int(values.size()) && values[i].tag==values[j].tag) ++j;
            all.push_back({i,j});if (j>i+1) ambiguous.push_back({i,j});
            i=j;
        }
    }
};
struct Marks {std::array<Mask,3> l,u;};
static Records low,high;
static std::array<std::array<Word,M>,16> edge_sum;
static Word generated,checked,degree_only,subset_only,triples_only,by_orbit,by_tree,by_card,residual;
static Word possible,candidates,orbit_tests,tree_tests,pair_tests,card_tests;
static int parts=1,part=0,stage;
static bool trace=false,count_mode=false;
static Word counted;
void prepare(const Matrix& base) {
    row=base;middle::cols=transpose(row,a);
    middle::lower.init(row,a,b);middle::upper.init(middle::cols,b,a);
    anti_fixed::tags();
    auto& f=middle::root_value;
    auto& m=anti_fixed::medium_value;
    auto& w=anti_fixed::weak_value;
    anti_fixed::lo.init(middle::lower,f.data(),m.data(),w.data());
    anti_fixed::hi.init(middle::upper,f.data()+a,m.data()+a,w.data()+a);
    middle::actions_ready=false;
}
void init_edges() {
    for (int i=0;i<a;++i) {
        auto& values=edge_sum[i]; values[0]=0;
        for (Mask s=1;s<(1U<<b);++s) {
            int j=std::countr_zero(s);const Word x=middle::lower.deg[i],y=middle::upper.deg[j];
            Word v=(row[i]&(1U<<j))?(71+31*x+43*y+17*x*y+53*x*x+59*y*y):0;
            values[s]=values[s&(s-1)]+v;
        }
    }
}
Word coloured_edges(Marks p) {
    Word total=0;
    constexpr Word left_coef[]={0x372214199c63b669ULL,0x06439934bfb87449ULL,0xf93f07a5721a75a3ULL};
    constexpr Word right_coef[]={0x86fa33e25a9a3a7dULL,0x7a127d7bf5899081ULL,0x5c8e5199a31ed9d9ULL};
    for (int q=0;q<3;++q) for (Mask s=p.l[q];s;s&=s-1) {
        const auto& values=edge_sum[std::countr_zero(s)];
        for (int h=0;h<3;++h) total+=left_coef[q]*right_coef[h]*values[p.u[h]];
    }
    return total;
}
middle::Host host(const Marks& p) {
    middle::Host h({0,0});
    const int z=a+b;h.n=z+3;
    for (int i=0;i<3;++i) {
        const Mask lower=p.l[i],upper=p.u[2-i],zi=1U<<(z+i);
        h.down[z+i]=lower|(((1U<<i)-1U)<<z);
        h.up[z+i]=(upper<<a)|((7U^( (1U<<(i+1))-1U))<<z);
        for (Mask s=lower;s;s&=s-1) h.up[std::countr_zero(s)]|=zi;
        for (Mask s=upper;s;s&=s-1) h.down[a+std::countr_zero(s)]|=zi;
    }
    return h;
}
Word degree_tag(const middle::Host& h) {
    static const auto table=[]{
        std::array<Word,256> labels{};
        for (unsigned i=0;i<labels.size();++i) labels[i]=middle::mix(0xbb456741U+i);
        return labels;
    }();
    Word sum=0;
    for (int i=0;i<h.n;++i) sum+=table[16*std::popcount(h.down[i])+std::popcount(h.up[i])];
    return sum;
}
bool feasible(const Triple& l,const Triple& u) {
    return !(u.mark[2]&~l.common[0]) && !(u.mark[1]&~l.common[1]) && !(u.mark[0]&~l.common[2]);
}
bool equivalent(const Marks& x,const Marks& y) {
    middle::find_actions();
    for (const auto& g:middle::actions) {
        bool same=true;
        for (int i=0;i<3;++i)
            same= same && g.lower_image[x.l[i]]==y.l[i] && g.upper_image[x.u[i]]==y.u[i];
        if (same) return true;
    }
    return false;
}
void print_marks(const Marks& p) {
    for (auto x:p.l) std::cout<<" "<<x;
    for (auto x:p.u) std::cout<<" "<<x;
}
void emit(const char* msg,const Marks& x,const Marks& y) {
    std::cout<<msg;
    for (int i=0;i<a;++i) std::cout<<" "<<row[i];
    std::cout<<" |";print_marks(x);print_marks(y);std::cout<<"\n";
}
struct Seen {
    Marks mark;
    Word edges=0,tree=0,pair_score=0,cards=0;
    bool have_edges=false,have_tree=false,have_pair=false,have_cards=false;
};
std::vector<Seen> entries;
void test(const Marks& now) {
    Seen cur{now};
    for (auto& old:entries) {
        ++orbit_tests;
        if (!count_mode) {
            if (!cur.have_edges) {cur.edges=coloured_edges(now);cur.have_edges=true;}
            if (!old.have_edges) {old.edges=coloured_edges(old.mark);old.have_edges=true;}
            if (cur.edges!=old.edges) continue;
        }
        if (equivalent(old.mark,now)) return;
        if (count_mode) continue;
        stage=std::max(stage,3);++tree_tests;
        if (!cur.have_tree) {cur.tree=host(now).tree();cur.have_tree=true;}
        if (!old.have_tree) {old.tree=host(old.mark).tree();old.have_tree=true;}
        if (cur.tree!=old.tree) continue;
        ++pair_tests;
        if (!cur.have_pair) {cur.pair_score=anti_fixed::two_vertex_score(host(now));cur.have_pair=true;}
        if (!old.have_pair) {old.pair_score=anti_fixed::two_vertex_score(host(old.mark));old.have_pair=true;}
        if (cur.pair_score!=old.pair_score) continue;
        stage=std::max(stage,4);++card_tests;
        if (trace) emit("HARD",now,old.mark);
        if (!cur.have_cards) {cur.cards=host(now).local_cards();cur.have_cards=true;}
        if (!old.have_cards) {old.cards=host(old.mark).local_cards();old.have_cards=true;}
        if (cur.cards==old.cards) {
            stage=5;++residual;
            if (residual<=30) emit("TIE",now,old.mark);
        }
    }
    entries.push_back(cur);
    if (count_mode) ++counted;
}
void visit() {
    ++generated;
    if (parts>1) {
        Word code=0;for (int i=0;i<a;++i) code=(code<<b)|row[i];
        if (middle::mix(code)%unsigned(parts)!=unsigned(part)) return;
    }
    ++checked;prepare(row);
    if (!count_mode) {
        if (middle::lower.forced_by_degree() && middle::upper.forced_by_degree()) {++degree_only;return;}
        if (anti_fixed::lo.medium_injective && anti_fixed::hi.medium_injective) {++subset_only;return;}
    }
    low.set(middle::lower,anti_fixed::lo);high.set(middle::upper,anti_fixed::hi);
    if (!count_mode && low.ambiguous.empty() && high.ambiguous.empty()) {++triples_only;return;}
    stage=2;init_edges();
    for (auto l:low.all) {
        const auto& groups=(!count_mode && l.end-l.start==1)?high.ambiguous:high.all;
        for (auto u:groups) {
            entries.clear();
            for (int i=l.start;i<l.end;++i) {
                const auto& x=low.values[i];
                for (int j=u.start;j<u.end;++j) {
                    const auto& y=high.values[j];++possible;
                    if (!feasible(x,y)) continue;
                    ++candidates;test({x.mark,y.mark});
                }
            }
        }
    }
    if (stage==2) ++by_orbit;
    if (stage==3) ++by_tree;
    if (stage==4) ++by_card;
}
void extend(int i,Mask cuts,Mask used) {
    const Mask full=(1U<<b)-1;
    for (Mask x:legal[cuts][weight[i]]) {
        if (i && weight[i]==weight[i-1] && x>row[i-1]) break;
        if (i+1==a && (x|used)!=full) continue;
        row[i]=x;
        if (!canonical(i+1)) continue;
        if (i+1==a) visit();
        else extend(i+1,cuts|((x^(x>>1))&(full>>1)),used|x);
    }
}
void sequences(int i,int last,int sum) {
    if (i==a) {extend(0,0,0);return;}
    for (int w=1;w<=last;++w) if (sum+w*(a-i)>=b) {weight[i]=w;sequences(i+1,w,sum+w);}
}
using Key=std::pair<Word,Word>;
using Cross=std::map<Key,std::vector<Marks>>;
Word cross_bases,cross_placements,cross_trees,cross_cards,cross_residual;
Cross cross_types(const Matrix& x) {
    prepare(x);low.set(middle::lower,anti_fixed::lo);high.set(middle::upper,anti_fixed::hi);
    Cross g;
    for (const auto& l:low.values) for (const auto& u:high.values) if (feasible(l,u)) {
        Marks p{l.mark,u.mark};auto h=host(p);++cross_placements;
        g[{degree_tag(h),h.tree()}].push_back(p);
    }
    return g;
}
void cross_test(const Matrix& x,const Matrix& y) {
    ++cross_bases;
    auto X=cross_types(x),Y=cross_types(y);
    for (const auto& [key,g]:X) if (Y.count(key)) {
        const auto& bmarks=Y.at(key);
        for (const auto& p:g) {
            incomparable::set_base(x);auto h=host(p);auto score=anti_fixed::two_vertex_score(h);
            incomparable::set_base(y);
            bool have=false;Word cards=0;
            for (const auto& q:bmarks) {
                ++cross_trees;auto j=host(q);
                if (score!=anti_fixed::two_vertex_score(j)) continue;
                ++cross_cards;
                if (trace) {
                    std::cout<<"CROSS";
                    for (auto pair:{std::pair(x,p),std::pair(y,q)}) {
                        std::cout<<" |";
                        for (int i=0;i<a;++i) std::cout<<" "<<pair.first[i];
                        std::cout<<" :";print_marks(pair.second);
                    }
                    std::cout<<"\n";
                }
                if (!have) {cards=h.local_cards();have=true;}
                if (cards==j.local_cards()) {++cross_residual;std::cout<<"TIE cross\n";}
            }
        }
    }
}
int cross(int argc,char** argv) {
    for (int arg=2;arg<argc;++arg) {
        std::ifstream in(argv[arg]);if (!in) return 2;
        std::string line;
        cross_bases=cross_placements=cross_trees=cross_cards=cross_residual=0;
        while (std::getline(in,line)) if (line.starts_with("PAIR ")) {
            std::replace(line.begin(),line.end(),'|',' ');std::istringstream s(line.substr(5));s>>a>>b;
            Matrix x{},y{};for (int i=0;i<a;++i) s>>x[i];for (int i=0;i<a;++i) s>>y[i];
            if (!s) return 2;
            cross_test(x,y);
        }
        std::cout<<"CROSS_TOTAL "<<cross_bases<<" "<<cross_placements<<" "<<cross_trees<<" "<<cross_cards<<" "<<cross_residual<<"\n";
    }
    return 0;
}
}
int main(int argc,char** argv) {
    using namespace three_chain;
    if (argc<3) return 2;
    if (std::string(argv[argc-1])=="trace") {trace=true;--argc;}
    else if (std::string(argv[argc-1])=="audit") {count_mode=true;--argc;}
    for (int i=0;i<16;++i) middle::salts[i]=middle::mix(0xaaf39d1U+i);
    if (std::string(argv[1])=="cross") return cross(argc,argv);
    if (argc!=3 && argc!=5) return 2;
    a=std::atoi(argv[1]);b=std::atoi(argv[2]);
    if (argc==5) {parts=std::atoi(argv[3]);part=std::atoi(argv[4]);}
    if (a<1 || b<a || b>middle::limit || a+b>12 || parts<1 || part<0 || part>=parts) return 2;
    auto begin=std::chrono::steady_clock::now();prepare_rows();three_chain::sequences(0,b,0);
    if (count_mode) {std::cout<<"ORBITS "<<a<<" "<<b<<" "<<checked<<" "<<counted<<"\n";return 0;}
    std::cout<<"SUMMARY r u parts part bases checked degree subsets triples orbit trees cards residual pairs feasible orbit_tests tree_tests pair_tests card_tests seconds\n";
    std::cout<<"TOTAL "<<a<<" "<<b<<" "<<parts<<" "<<part<<" "<<generated<<" "<<checked<<" "<<degree_only<<" "<<subset_only
        <<" "<<triples_only<<" "<<by_orbit<<" "<<by_tree<<" "<<by_card<<" "<<residual<<" "<<possible<<" "<<candidates
        <<" "<<orbit_tests<<" "<<tree_tests<<" "<<pair_tests<<" "<<card_tests<<" "
        <<std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<<std::endl;
}
