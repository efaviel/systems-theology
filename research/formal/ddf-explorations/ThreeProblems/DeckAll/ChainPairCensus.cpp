// Exhaustive reinsertions of a pair of comparable middle points.
#define DDF_FIXED_MIDDLE_LIBRARY
#include "MarkCensus.cpp"
#include <unordered_map>

namespace chain_pair {
using middle::Mask;
using middle::Word;
using middle::lower;
using middle::upper;
using middle::cols;
using middle::root_value;
struct Colours { Mask strong,covered; };
struct Marking { Colours rows,cols; };
struct Entry { Marking marks; int next; Word tree=0,card=0; bool tree_known=false,card_known=false; };
unordered_map<Word,int> heads;
vector<Entry> entries;
Word generated,checked,by_degree,by_subset,by_orbit,by_tree,by_card,residual;
Word feasible,candidates,orbits,tree_checks,card_checks;
int stage,parts=1,part=0;
bool trace=false;
int twin=-1;

void tags5() {
    const int n=a+b;
    array<Mask,16> near{};
    array<Word,16> d{},v2{},v3{};
    for (int i=0;i<a;++i) { near[i]=row[i]<<a; d[i]=lower.deg[i]; }
    for (int j=0;j<b;++j) { near[a+j]=cols[j]; d[a+j]=upper.deg[j]; }
    auto neighbors=[&](int i,const auto& v) {
        Word s=0;
        for (Mask x=near[i];x;x&=x-1) s+=v[countr_zero(x)];
        return s;
    };
    for (int i=0;i<n;++i) v2[i]=37*d[i]*d[i]+43*neighbors(i,d);
    for (int i=0;i<n;++i) v3[i]=97*d[i]*v2[i]+59*neighbors(i,v2);
    for (int i=0;i<n;++i) {
        root_value[i]=113*v2[i]*v2[i]+127*d[i]*v3[i]+107*neighbors(i,v3);
        for (int j=(i<a?0:a);j<(i<a?a:n);++j) if (i!=j) {
            Word c=popcount(near[i]&near[j]);
            root_value[i]+=c*c*(7297+61*c+313*d[j]+317*d[i]);
        }
    }
}

middle::Host host(Marking m) {
    middle::Host p({0,0});
    const int z=a+b,w=z+1;
    p.n=w+1;
    p.down[z]=m.rows.strong;
    p.down[w]=m.rows.covered | (1U<<z);
    p.up[z]=(m.cols.covered<<a) | (1U<<w);
    p.up[w]=m.cols.strong<<a;
    for (int i=0;i<a;++i) {
        if (m.rows.strong&(1U<<i)) p.up[i]|=1U<<z;
        if (m.rows.covered&(1U<<i)) p.up[i]|=1U<<w;
    }
    for (int j=0;j<b;++j) {
        if (m.cols.strong&(1U<<j)) p.down[a+j]|=1U<<w;
        if (m.cols.covered&(1U<<j)) p.down[a+j]|=1U<<z;
    }
    if (twin>=0) p.clone_vertex(z+twin);
    return p;
}

bool equivalent(Marking x,Marking y) {
    middle::find_actions();
    for (const auto& act:middle::actions)
        if (act.lower_image[x.rows.strong]==y.rows.strong &&
            act.lower_image[x.rows.covered]==y.rows.covered &&
            act.upper_image[x.cols.strong]==y.cols.strong &&
            act.upper_image[x.cols.covered]==y.cols.covered) return true;
    return false;
}
void emit(const char* prefix,Marking x,Marking y) {
    cout<<prefix;
    for (int i=0;i<a;++i) cout<<" "<<row[i];
    cout<<" |";
    for (auto p:{x,y}) cout<<" "<<p.rows.strong<<" "<<p.rows.covered<<" "<<p.cols.strong<<" "<<p.cols.covered;
    cout<<"\n";
}
void compare(Marking now,Word key) {
    auto it=heads.find(key);
    const int index=it==heads.end()?-1:it->second;
    Entry candidate{now,index};
    for (int j=index;j>=0;j=entries[j].next) {
        Entry& old=entries[j];
        ++orbits;
        if (equivalent(now,old.marks)) return;
        ++tree_checks;
        stage=max(stage,3);
        if (!candidate.tree_known) { candidate.tree=host(now).tree(); candidate.tree_known=true; }
        if (!old.tree_known) { old.tree=host(old.marks).tree(); old.tree_known=true; }
        if (candidate.tree!=old.tree) continue;
        ++card_checks;
        stage=max(stage,4);
        if (trace) emit("HARD",now,old.marks);
        if (!candidate.card_known) { candidate.card=host(now).local_cards(); candidate.card_known=true; }
        if (!old.card_known) { old.card=host(old.marks).local_cards(); old.card_known=true; }
        if (candidate.card==old.card) {
            ++residual; stage=5;
            if (residual<=50) emit("TIE",now,old.marks);
        }
    }
    heads[key]=int(entries.size());
    entries.push_back(candidate);
}

void visit() {
    ++generated;
    if (parts>1) {
        Word code=0;
        for (int i=0;i<a;++i) code=(code<<b)|row[i];
        if (middle::mix(code)%unsigned(parts)!=unsigned(part)) return;
    }
    ++checked;
    cols=transpose(row,a); lower.init(row,a,b); upper.init(cols,b,a);
    if (lower.forced_by_degree() && upper.forced_by_degree()) { ++by_degree; return; }
    tags5();
    if (lower.injects(root_value.data()) && upper.injects(root_value.data()+a)) { ++by_subset; return; }
    lower.mark_sets(root_value.data()); upper.mark_sets(root_value.data()+a);
    middle::actions_ready=false;
    entries.clear(); heads.clear(); stage=2;
    for (const auto &[tag,s]:lower.selections) {
        const int s_id=lower.bucket[s];
        const Mask upper_allowed=lower.common[s];
        for (Mask t=upper_allowed;t;t=(t-1)&upper_allowed) {
            const int t_id=upper.bucket[t];
            if (t_id<0) continue;
            const Mask lower_extra=upper.common[t]&~s,upper_extra=upper_allowed&~t;
            const bool fixed=lower.frequency[s_id]==1 && upper.frequency[t_id]==1;
            for (Mask r=lower_extra;;r=(r-1)&lower_extra) {
                const Mask e=s|r;
                const int e_id=lower.bucket[e];
                if (e_id>=0) {
                    const bool sides_fixed=fixed && lower.frequency[e_id]==1;
                    Word prefix=(Word(s_id)<<27)|(Word(t_id)<<18)|(Word(e_id)<<9);
                    for (Mask c=upper_extra;;c=(c-1)&upper_extra) {
                        const Mask f=t|c;
                        const int f_id=upper.bucket[f];
                        if (f_id>=0) {
                            ++feasible;
                            if (!(sides_fixed && upper.frequency[f_id]==1)) {
                                ++candidates;
                                compare({{s,e},{t,f}},prefix|unsigned(f_id));
                            }
                        }
                        if (!c) break;
                    }
                }
                if (!r) break;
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
void sequences(int i,int last,int size) {
    if (i==a) { extend(0,0,0); return; }
    for (int w=1;w<=last;++w) if (size+w*(a-i)>=b) {
        weight[i]=w;
        sequences(i+1,w,size+w);
    }
}
}

int main(int argc,char** argv) {
    if (argc==4 || argc==6) {
        const string mode=argv[argc-1];
        if (mode=="top-twin-trace") chain_pair::twin=1;
        else if (mode=="bottom-twin-trace") chain_pair::twin=0;
        else if (mode!="trace") return 2;
        chain_pair::trace=true; --argc;
    }
    if (argc!=3 && argc!=5) return 2;
    a=atoi(argv[1]); b=atoi(argv[2]);
    if (argc==5) { chain_pair::parts=atoi(argv[3]); chain_pair::part=atoi(argv[4]); }
    if (a<1 || b<a || b>9 || a+b>13 || chain_pair::parts<1 ||
        chain_pair::part<0 || chain_pair::part>=chain_pair::parts) return 2;
    if (chain_pair::twin>=0 && a+b>12) return 2;
    for (int i=0;i<16;++i) middle::salts[i]=middle::mix(0xaaf39d1U+i);
    auto begin=chrono::steady_clock::now();
    prepare_rows(); chain_pair::sequences(0,b,0);
    using namespace chain_pair;
    cout<<"rows cols parts part generated checked degree subset orbits tree cards unresolved feasible candidates orbit_tests tree_tests card_tests seconds\n";
    cout<<a<<" "<<b<<" "<<parts<<" "<<part<<" "<<generated<<" "<<checked<<" "<<by_degree<<" "
        <<by_subset<<" "<<by_orbit<<" "<<by_tree<<" "<<by_card<<" "<<residual<<" "
        <<feasible<<" "<<candidates<<" "<<orbits<<" "<<tree_checks<<" "<<card_checks<<" "
        <<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
}
