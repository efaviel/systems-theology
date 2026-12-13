// Exhausting incomparable middle pairs on one fixed active base.
#define TWO_MIDDLE_SHARED
#include "AntichainPairCross.cpp"
#include <map>

namespace anti_fixed {
using middle::Mask;
using middle::Word;
using incomparable::Rectangle;
using incomparable::Pair;
using middle::lower;
using middle::upper;
using middle::cols;
constexpr int M=middle::max_masks;
struct Info {
    array<Mask,M> normalized{};
    array<int,M> full{},medium{},weak{},fg{},mg{},wg{},degree_sum{};
    bool full_injective,medium_injective,weak_injective;
    void init(const middle::Side& side,const Word* f,const Word* m,const Word* w) {
        int end=1<<side.n;
        array<Word,M> fv{},mv{},wv{};
        vector<pair<Word,Mask>> fs,ms,ws;
        normalized[0]=0;degree_sum[0]=0;
        for (Mask s=0;s<unsigned(end);++s) {
            if (s) {
                int i=bit_width(s)-1;
                Mask old=s^(1U<<i), lift=normalized[old],allowed=(side.previous_twin[i]|(1U<<i))&~lift;
                normalized[s]=lift|(allowed&-allowed);
                degree_sum[s]=degree_sum[old]+side.deg[i];
                fv[s]=fv[old]+f[i]+middle::salts[side.deg[i]];
                mv[s]=mv[old]+m[i]+middle::salts[side.deg[i]];
                wv[s]=wv[old]+w[i];
            }
            if (s==normalized[s]) {fs.emplace_back(fv[s],s);ms.emplace_back(mv[s],s);ws.emplace_back(wv[s],s);}
        }
        auto ids=[&](auto& keys,auto& id,auto& freq) {
            sort(keys.begin(),keys.end());
            int group=-1; Word last=0;
            bool inject=true;
            for (auto [key,s]:keys) {
                if (group<0 || key!=last) { ++group; freq[group]=0; last=key; }
                id[s]=group;
                if (++freq[group]>1) inject=false;
            }
            for (int s=0;s<end;++s) id[s]=id[normalized[s]];
            return inject;
        };
        full_injective=ids(fs,full,fg);medium_injective=ids(ms,medium,mg);weak_injective=ids(ws,weak,wg);
    }
    Mask second(Mask p,Mask q) const {
        return normalized[p&q] | (normalized[p|q]&~normalized[p]);
    }
    bool same_code_forces_class(Mask s,bool strong) const {
        return strong ? fg[full[s]]==1 : wg[weak[s]]==1;
    }
};
Info lo,hi;
array<Word,16> weak_value,medium_value;
void tags() {
    int n=a+b; array<Mask,16> adj{};
    array<Word,16> d{},v2{},v3{};
    for (int i=0;i<a;++i) {adj[i]=row[i]<<a;d[i]=lower.deg[i];}
    for (int j=0;j<b;++j) {adj[a+j]=cols[j];d[a+j]=upper.deg[j];}
    auto edges=[&](int i,const auto& vals) {
        Word sum=0;
        for (Mask w=adj[i];w;w&=w-1) sum+=vals[countr_zero(w)];
        return sum;
    };
    for (int i=0;i<n;++i) {
        Word dn=edges(i,d);
        weak_value[i]=0x5fda6cc90f639d87ULL +0xb80b1506edb453cfULL*d[i]
            +0x869d142074823cddULL*d[i]*d[i]+0x87b503bd126dd03dULL*dn;
        v2[i]=37*d[i]*d[i]+43*dn;
    }
    for (int i=0;i<n;++i) v3[i]=97*d[i]*v2[i]+59*edges(i,v2);
    for (int i=0;i<n;++i) {
        Word h=113*v2[i]*v2[i]+127*d[i]*v3[i]+107*edges(i,v3);
        Word mid=v3[i]+0x5dedfa108e4f0063ULL*v2[i];
        for (int j=(i<a?0:a);j<(i<a?a:n);++j) if (i!=j) {
            Word common=popcount(adj[i]&adj[j]);
            h+=common*common*(7297+61*common+313*d[j]+317*d[i]);
            mid+=0x6f4ebaa9c548d16dULL*common*common;
        }
        middle::root_value[i]=h;
        medium_value[i]=mid;
    }
}
struct Record {
    Rectangle r; int dimensions,degree_pair,weak_code,middle_code,full_code;
    bool normalized,weak_unique,middle_unique,full_unique;
};
int mark_code(Rectangle p) { return int(p.lower)*M+int(p.upper); }
int image_code(Rectangle p,const middle::Action& act) {
    return int(act.lower_image[p.lower])*M+int(act.upper_image[p.upper]);
}
array<array<Word,M>,16> across{};
void prepare_across() {
    // Cross comparisons between the predecessor set of one middle and the
    // successor set of the other. At most three attached leaves are counted.
    for (int i=0;i<a;++i) {
        auto& sums=across[i]; sums[0]=0;
        for (Mask s=1;s<(1U<<b);++s) {
            int j=countr_zero(s);
            Word l=lower.deg[i],u=upper.deg[j];
            Word edge=(row[i]&(1U<<j)) ? (311+l*41+u*59+l*u*73+l*l*u*83+l*u*u*101) : 0;
            sums[s]=sums[s&(s-1)]+edge;
        }
    }
}
Word cross_sum(Rectangle x,Rectangle y) {
    Word forward=0,backward=0;
    for (Mask s=x.lower;s;s&=s-1) forward+=across[countr_zero(s)][y.upper];
    for (Mask s=y.lower;s;s&=s-1) backward+=across[countr_zero(s)][x.upper];
    return Word(popcount(x.upper))*popcount(y.lower)*forward
        +Word(popcount(y.upper))*popcount(x.lower)*backward;
}
Word signature(int one,int two,int ia,int ib,int ua,int ub,bool different) {
    // Folding the IDs can only merge buckets, leaving every true mate together.
    Word x=Word(one)*0x9a936f32792baaabULL+Word(two)*0x83a78d5142485901ULL;
    Word y=Word(ia)*0xd37b186edb27045dULL+Word(ib)*0x8cd82d367ad21823ULL
        +Word(ua)*0xba5ea37853486491ULL+Word(ub)*0xf803272a95a96591ULL;
    return middle::mix(x)^rotl(middle::mix(y),27)^Word(different);
}
Pair swap_normalized(Pair m) {
    auto x=m.second,y=m.first;
    return {{lo.normalized[x.lower],hi.normalized[x.upper]}, {lo.second(x.lower,y.lower),hi.second(x.upper,y.upper)}};
}
struct Entry {
    Pair p; int next; bool has_tree=false,has_pair=false,has_card=false; Word tree=0,pair=0,card=0;
};
Word two_vertex_score(const middle::Host& h) {
    array<Word,16> labels{};
    for (int i=0;i<h.n;++i) labels[i]=67*popcount(h.down[i])+113*popcount(h.up[i]);
    Word total=0;
    for (int i=0;i<h.n;++i) for (int j=0;j<h.n;++j) if (i!=j) {
        Mask low=h.down[i]&h.down[j],high=h.up[i]&h.up[j],mid=h.up[i]&h.down[j];
        Word f=7+labels[i]+41*labels[j]+137*popcount(low)+193*popcount(high)+263*popcount(mid);
        Word g=53*f*f;
        for (Mask s=low;s;s&=s-1) g+=167*labels[countr_zero(s)];
        for (Mask s=high;s;s&=s-1) g+=347*labels[countr_zero(s)];
        for (Mask s=mid;s;s&=s-1) g+=443*labels[countr_zero(s)];
        Word v=f*g*g*g;
        total+=((h.up[i]&(1U<<j))?179U:((h.down[i]&(1U<<j))?211U:241U))*v;
    }
    return total;
}
class HeadTable {
    struct Slot { Word key=0; unsigned version=0; int head=-1; };
    vector<Slot> slots=vector<Slot>(4096);
    unsigned version=0;
    size_t occupied=0;
    Slot& slot(Word key) {
        size_t id=key&(slots.size()-1);
        while (slots[id].version==version && slots[id].key!=key) id=(id+1)&(slots.size()-1);
        return slots[id];
    }
    void grow() {
        vector<Slot> larger(2*slots.size());
        slots.swap(larger);
        for (const auto& p:larger) if (p.version==version) slot(p.key)=p;
    }
public:
    void clear() { ++version;occupied=0; }
    int& locate(Word key) {
        if (3*occupied>=2*slots.size()) grow();
        Slot& p=slot(key);
        if (p.version!=version) { p={key,version,-1};++occupied; }
        return p.head;
    }
};
HeadTable heads;
vector<Entry> entries;
bool tracing=false,counting_orbits=false;
int part=0,parts=1,stage;
Word generated,checked,weak_skip,orbit_skip,tree_skip,card_skip,residual;
Word placements,candidates,iso_checks,tree_checks,pair_checks,card_checks;

void emit(const char* label,Pair x,Pair y) {
    cout<<label;
    for (int i=0;i<a;++i) cout<<" "<<row[i];
    cout<<" |";
    for (auto z:{x,y}) cout<<" "<<z.first.lower<<" "<<z.first.upper<<" "<<z.second.lower<<" "<<z.second.upper;
    cout<<'\n';
}
void compare(Pair p,Word key) {
    int& bucket=heads.locate(key);
    int index=bucket;
    Entry current{p,index};
    for (int i=index;i>=0;i=entries[i].next) {
        Entry& old=entries[i]; ++iso_checks;
        stage=max(stage,3);++tree_checks;
        if (!current.has_tree) {current.tree=incomparable::inserted(p).tree();current.has_tree=true;}
        if (!old.has_tree) {old.tree=incomparable::inserted(old.p).tree();old.has_tree=true;}
        if (current.tree!=old.tree) continue;
        ++pair_checks;
        if (!current.has_pair) {current.pair=two_vertex_score(incomparable::inserted(p));current.has_pair=true;}
        if (!old.has_pair) {old.pair=two_vertex_score(incomparable::inserted(old.p));old.has_pair=true;}
        if (current.pair!=old.pair) continue;
        stage=max(stage,4);++card_checks;
        if (tracing) emit("HARD",p,old.p);
        if (!current.has_card) {current.card=incomparable::inserted(p).local_cards();current.has_card=true;}
        if (!old.has_card) {old.card=incomparable::inserted(old.p).local_cards();old.has_card=true;}
        if (current.card==old.card) {
            ++residual; stage=5;
            if (residual<=30) emit("TIE",p,old.p);
        }
    }
    bucket=int(entries.size()); entries.push_back(current);
}
void visit() {
    ++generated;
    if (parts>1) {
        Word code=0; for (int i=0;i<a;++i) code=(code<<b)|row[i];
        if (middle::mix(code)%unsigned(parts)!=unsigned(part)) return;
    }
    ++checked;
    cols=transpose(row,a);lower.init(row,a,b);upper.init(cols,b,a);
    tags();lo.init(lower,middle::root_value.data(),medium_value.data(),weak_value.data());
    hi.init(upper,middle::root_value.data()+a,medium_value.data()+a,weak_value.data()+a);
    const bool full=lo.full_injective && hi.full_injective;
    if (!counting_orbits && full && lo.weak_injective && hi.weak_injective) {++weak_skip;return;}
    const bool medium=lo.medium_injective && hi.medium_injective && full;
    vector<Record> recs; map<int,vector<int>> by_dimensions;
    unordered_map<int,int> weak_frequency,mid_frequency,full_frequency;
    for (auto r:incomparable::rectangles()) {
        int dim=16*popcount(r.lower)+popcount(r.upper);
        int degree_pair=128*lo.degree_sum[r.lower]+hi.degree_sum[r.upper];
        int weak=lo.weak[r.lower]*M+hi.weak[r.upper],full_id=lo.full[r.lower]*M+hi.full[r.upper];
        int mid=lo.medium[r.lower]*M+hi.medium[r.upper];
        bool norm=r.lower==lo.normalized[r.lower] && r.upper==hi.normalized[r.upper];
        if (norm) { ++weak_frequency[weak]; ++mid_frequency[mid]; ++full_frequency[full_id]; }
        by_dimensions[medium ? dim*16384+degree_pair : dim].push_back(int(recs.size()));
        recs.push_back({r,dim,degree_pair,weak,mid,full_id,norm,false,false,false});
    }
    for (auto& v:recs) {
        v.weak_unique=weak_frequency[v.weak_code]==1;
        v.middle_unique=mid_frequency[v.middle_code]==1;
        v.full_unique=full_frequency[v.full_code]==1;
    }
    entries.clear();heads.clear();middle::actions_ready=false;stage=2;
    middle::find_actions();
    prepare_across();
    for (const auto& x:recs) if (x.normalized) {
        const int x_code=mark_code(x.r);
        vector<int> stabilizer;
        bool first_in_orbit=true;
        for (size_t j=0;j<middle::actions.size();++j) {
            const int img=image_code(x.r,middle::actions[j]);
            if (img<x_code) { first_in_orbit=false;break; }
            if (img==x_code && j>0) stabilizer.push_back(int(j));
        }
        if (!first_in_orbit) continue;
        auto compare_second=[&](const Record& y) {
            if (x.dimensions>y.dimensions) return;
            const bool diff=x.dimensions!=y.dimensions;
            const bool mids=!diff && x.degree_pair!=y.degree_pair;
            if (mids && x.degree_pair>y.degree_pair) return;
            const int id1=diff?x.full_code:mids?x.middle_code:x.weak_code;
            const int id2=diff?y.full_code:mids?y.middle_code:y.weak_code;
            if (!diff && !mids && id1>id2) return;
            Mask a1=x.r.lower,b1=x.r.upper,a2=y.r.lower,b2=y.r.upper;
            if (a2!=lo.second(a1,a2) || b2!=hi.second(b1,b2)) return;
            ++placements;
            Mask ai=a1&a2,bi=b1&b2,au=a1|a2,bu=b1|b2;
            if (!counting_orbits && (diff?x.full_unique:mids?x.middle_unique:x.weak_unique)
                && (diff?y.full_unique:mids?y.middle_unique:y.weak_unique)
                && lo.same_code_forces_class(ai,true) && hi.same_code_forces_class(bi,true)) return;
            int y_code=mark_code(y.r);
            for (int j:stabilizer) if (image_code(y.r,middle::actions[j])<y_code) return;
            Pair p{x.r,y.r};
            if (!diff && !mids && id1==id2) {
                Pair rev=swap_normalized(p);
                for (const auto& act:middle::actions) {
                    int first=image_code(rev.first,act);
                    if (first<x_code || (first==x_code && image_code(rev.second,act)<y_code)) return;
                }
            }
            ++candidates;
            if (counting_orbits) return;
            Word key=signature(id1,id2,lo.full[ai],hi.full[bi],lo.full[au],hi.full[bu],diff);
            if (mids) key^=0x75cba6cf128db013ULL;
            key^=middle::mix(cross_sum(x.r,y.r));
            compare(p,key);
        };
        if (full && !counting_orbits) {
            for (int j:by_dimensions[medium ? x.dimensions*16384+x.degree_pair : x.dimensions]) compare_second(recs[j]);
        } else for (const auto& y:recs) compare_second(y);
    }
    if (stage==2) ++orbit_skip;
    if (stage==3) ++tree_skip;
    if (stage==4) ++card_skip;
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
    for (int v=1;v<=last;++v) if (sum+v*(a-i)>=b) {weight[i]=v;sequences(i+1,v,sum+v);}
}
}
#ifndef DDF_INCOMPARABLE_MIDDLE_LIBRARY
int main(int argc,char** argv) {
    if (argc==4 || argc==6) {
        const string mode=argv[argc-1];
        if (mode=="trace") anti_fixed::tracing=true;
        else if (mode=="audit") anti_fixed::counting_orbits=true;
        else return 2;
        --argc;
    }
    if (argc!=3 && argc!=5) return 2;
    a=atoi(argv[1]);b=atoi(argv[2]);
    if (argc==5) {anti_fixed::parts=atoi(argv[3]);anti_fixed::part=atoi(argv[4]);}
    if (a<1 || b<a || b>10 || a+b>13 || anti_fixed::parts<1 || anti_fixed::part<0 || anti_fixed::part>=anti_fixed::parts) return 2;
    for (int i=0;i<16;++i) middle::salts[i]=middle::mix(0xaaf39d1U+i);
    auto begin=chrono::steady_clock::now();prepare_rows();anti_fixed::sequences(0,b,0);
    using namespace anti_fixed;
    if (counting_orbits) {
        cout<<"ORBITS "<<a<<" "<<b<<" "<<generated<<" "<<candidates<<endl;
        return 0;
    }
    cout<<"r u parts part generated checked immediate orbit tree card residual normalized candidates orbit_tests tree_tests card_tests pair_tests seconds\n";
    cout<<a<<" "<<b<<" "<<parts<<" "<<part<<" "<<generated<<" "<<checked<<" "<<weak_skip<<" "<<orbit_skip<<" "<<tree_skip
        <<" "<<card_skip<<" "<<residual<<" "<<placements<<" "<<candidates<<" "<<iso_checks<<" "<<tree_checks<<" "<<card_checks<<" "<<pair_checks<<" "
        <<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
}
#endif
