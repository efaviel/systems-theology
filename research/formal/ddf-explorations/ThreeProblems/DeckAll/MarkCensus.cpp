// Single-core fixed-base reconstruction for the unique middle point.
// Reuse the read-only canonical prefix generator from the height-two census.
#define main height_two_census_main
#include "../DeckGraphs/census.cpp"
#undef main
#include <limits>
#include <string>
#include <tuple>

namespace middle {

using Mask = unsigned;
using Word = uint64_t;
constexpr int limit = 10;
constexpr int max_masks = 1 << limit;
int parts = 1, part = 0;
bool audit_small = false, trace_cards = false, triple_middle = false;
Word generated, tested, degree_only, injective, orbit_only, trees, cards, unresolved;
Word marking_count, distinct_orbit_tests, tree_tests, card_tests;
int last_stage;
Matrix cols;
array<Word,16> root_value;
array<Word,16> salts;

Word mix(Word x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

struct Side {
    int n = 0, other = 0;
    array<Mask,limit> rows{}, previous_twin{};
    array<int,limit> deg{};
    // One gain per signed change of the number marked in each twin class.
    array<int,limit> capacity{}, group_start{}, group_end{};
    array<Word,limit> gain{};
    int groups = 0, classes = 0;
    array<Word,max_masks> sum{};
    array<Mask,max_masks> common{};
    array<int,max_masks> bucket{}, frequency{};
    vector<pair<Word,Mask>> selections;
    void init(const Matrix& m,int count,int opposite) {
        n=count;
        other=opposite;
        groups=classes=0;
        for (int i=0;i<n;++i) {
            rows[i]=m[i];
            deg[i]=popcount(m[i]);
            previous_twin[i]=0;
            for (int j=0;j<i;++j) if (m[j]==m[i]) previous_twin[i] |= 1U<<j;
        }
    }
    bool forced_by_degree() const {
        for (int i=0;i<n;++i) for (int j=0;j<i;++j)
            if (deg[i]==deg[j] && rows[i]!=rows[j]) return false;
        return true;
    }
    void prepare_gains(const Word* values) {
        for (int d=1;d<=other;++d) {
            const int first=classes;
            for (int i=0;i<n;++i) if (deg[i]==d && !previous_twin[i]) {
                capacity[classes]=int(count(rows.begin(),rows.begin()+n,rows[i]));
                gain[classes++]=values[i];
            }
            if (classes>first+1) {
                group_start[groups]=first;
                group_end[groups++]=classes;
            } else classes=first;
        }
    }
    bool has_zero(int g,int i,int balance,Word total,bool changed) const {
        if (g==groups) return changed && !total;
        if (i+1==group_end[g]) {
            if (abs(balance)>capacity[i]) return false;
            return has_zero(g+1,(g+1<groups)?group_start[g+1]:0,0,
                            total-Word(balance)*gain[i],changed || balance!=0);
        }
        for (int d=-capacity[i];d<=capacity[i];++d)
            if (has_zero(g,i+1,balance+d,total+Word(d)*gain[i],changed || d!=0)) return true;
        return false;
    }
    bool injects(const Word* values) {
        prepare_gains(values);
        return !has_zero(0,0,0,0,false);
    }
    void mark_sets(const Word* values) {
        selections.clear();
        bucket.fill(-1);
        sum[0]=0;
        common[0]=(1U<<other)-1;
        for (Mask mask=1;mask<(1U<<n);++mask) {
            const int i=bit_width(mask)-1;
            const Mask rest=mask^(1U<<i);
            if (rest && bucket[rest]<0) continue;
            if ((previous_twin[i]&rest)!=previous_twin[i]) continue;
            bucket[mask]=0;
            sum[mask]=sum[rest]+values[i]+salts[deg[i]];
            common[mask]=common[rest]&rows[i];
            selections.emplace_back(sum[mask],mask);
        }
        sort(selections.begin(),selections.end());
        int id=-1;
        Word previous=0;
        for (auto [tag,mask]:selections) {
            if (id<0 || tag!=previous) { previous=tag; frequency[++id]=0; }
            bucket[mask]=id;
            ++frequency[id];
        }
    }
};
Side lower,upper;

void root_tags() {
    const int n=a+b;
    array<Mask,16> near{};
    array<Word,16> d{},v2{},v3{},v4{},v5{};
    for (int i=0;i<a;++i) { near[i]=row[i]<<a; d[i]=lower.deg[i]; }
    for (int j=0;j<b;++j) { near[a+j]=cols[j]; d[a+j]=upper.deg[j]; }
    auto adjacent=[&](int i,const auto& values) {
        Word total=0;
        for (Mask x=near[i];x;x&=x-1) total+=values[countr_zero(x)];
        return total;
    };
    for (int i=0;i<n;++i) v2[i]=37*d[i]*d[i]+43*adjacent(i,d);
    for (int i=0;i<n;++i) v3[i]=97*d[i]*v2[i]+59*adjacent(i,v2);
    for (int i=0;i<n;++i) v4[i]=113*v2[i]*v2[i]+127*d[i]*v3[i]+107*adjacent(i,v3);
    for (int i=0;i<n;++i) v5[i]=137*v2[i]*v3[i]+139*d[i]*v4[i]+149*adjacent(i,v4);
    for (int i=0;i<n;++i) {
        root_value[i]=173*v3[i]*v3[i]+179*v2[i]*v4[i]+181*d[i]*v5[i]+191*adjacent(i,v5);
        // Two fixed same-rank vertices and at most five further witnesses.
        for (int j=(i<a?0:a);j<(i<a?a:n);++j) if (i!=j) {
            Word c=popcount(near[i]&near[j]);
            root_value[i]+=c*c*(7297+c*61+d[j]*313)
                *(371+d[i]*317+c*d[j]*29);
        }
    }
}

struct Action {
    array<Mask,max_masks> lower_image{},upper_image{};
};
vector<Action> actions;
bool actions_ready;
void find_actions() {
    if (actions_ready) return;
    actions_ready=true;
    actions.clear();
    array<int,limit> permutation{},chosen{};
    auto fill=[&](auto&& self,int i,Mask remaining)->void {
        if (i<a) {
            for (Mask s=remaining;s;s&=s-1) {
                const int j=countr_zero(s);
                if (lower.deg[i]!=lower.deg[j] || root_value[i]!=root_value[j]) continue;
                bool ordered=true;
                for (int h=0;h<i;++h) if (row[h]==row[i] && permutation[h]>=j) ordered=false;
                if (!ordered) continue;
                permutation[i]=j;
                self(self,i+1,remaining^(1U<<j));
            }
            return;
        }
        Action next;
        for (Mask s=1;s<(1U<<a);++s)
            next.lower_image[s]=next.lower_image[s&(s-1)] | (1U<<permutation[countr_zero(s)]);
        Mask unused=(1U<<b)-1;
        for (int j=0;j<b;++j) {
            Mask w=unused;
            while (w && cols[countr_zero(w)]!=next.lower_image[cols[j]]) w&=w-1;
            if (!w) return;
            chosen[j]=countr_zero(w);
            unused^=1U<<chosen[j];
        }
        for (Mask s=1;s<(1U<<b);++s)
            next.upper_image[s]=next.upper_image[s&(s-1)] | (1U<<chosen[countr_zero(s)]);
        actions.push_back(next);
    };
    fill(fill,0,(1U<<a)-1);
    if (actions.empty()) abort();
}
struct Mark { Mask rows,cols; };
bool equivalent(Mark p,Mark q) {
    find_actions();
    for (const auto& act:actions)
        if (act.lower_image[p.rows]==q.rows && act.upper_image[p.cols]==q.cols) return true;
    return false;
}

struct Host {
    array<Mask,16> up{}, down{};
    int n;
    explicit Host(Mark marks) : n(a+b+1) {
        const int z=n-1;
        for (int i=0;i<a;++i) {
            up[i]=row[i]<<a;
            if (marks.rows&(1U<<i)) up[i]|=1U<<z;
        }
        up[z]=marks.cols<<a;
        for (int j=0;j<b;++j) {
            down[a+j]=cols[j];
            if (marks.cols&(1U<<j)) down[a+j]|=1U<<z;
        }
        down[z]=marks.rows;
    }
    void clone_vertex(int source) {
        const int copy=n++;
        down[copy]=down[source];up[copy]=up[source];
        for (Mask s=down[source];s;s&=s-1) up[countr_zero(s)]|=1U<<copy;
        for (Mask s=up[source];s;s&=s-1) down[countr_zero(s)]|=1U<<copy;
    }
    Word tree() const {
        array<Word,16> v1{},v2{},v3{};
        auto neighbors=[&](int i,const auto& f) {
            Word low=0,high=0;
            for (Mask s=down[i];s;s&=s-1) low+=f[countr_zero(s)];
            for (Mask s=up[i];s;s&=s-1) high+=f[countr_zero(s)];
            return pair(low,high);
        };
        for (int i=0;i<n;++i) v1[i]=97*popcount(down[i])+211*popcount(up[i]);
        for (int i=0;i<n;++i) {
            auto [l,h]=neighbors(i,v1);
            v2[i]=13*v1[i]*v1[i]+29*l+47*h;
        }
        for (int i=0;i<n;++i) {
            auto [l,h]=neighbors(i,v2);
            v3[i]=73*v1[i]*v2[i]+109*l+151*h;
        }
        Word total=0;
        for (int i=0;i<n;++i) {
            auto [l,h]=neighbors(i,v3);
            Word v4=101*v1[i]*v3[i]+197*v2[i]*v2[i]+233*l+317*h;
            total+=v4*v4;
        }
        return total;
    }
    Word local_cards() const {
        static array<Word,256> label=[]{
            array<Word,256> t{};
            for (unsigned i=0;i<t.size();++i) t[i]=mix(0x97d7ac69U+i);
            return t;
        }();
        Word total=0;
        for (Mask s=0;s<(1U<<n);++s) if (popcount(s)==9) {
            Word card=0;
            for (Mask w=s;w;w&=w-1) {
                const int i=countr_zero(w);
                card+=label[16*popcount(down[i]&s)+popcount(up[i]&s)];
            }
            total+=mix(card);
        }
        return total;
    }
};

Host one_marked_host(Mark marks) {
    Host h(marks);
    if (triple_middle) {h.clone_vertex(a+b);h.clone_vertex(a+b);}
    return h;
}

struct Entry { Mark mark; int next; Word tree_value=0,card_value=0; bool has_tree=false,has_card=false; };
array<Word,max_masks*max_masks> version{};
array<int,max_masks*max_masks> first{};
vector<Entry> nodes;
void compare_mark(Mark now,int key) {
    if (version[key]!=tested) {
        version[key]=tested;
        first[key]=-1;
    }
    Entry candidate{now,first[key]};
    for (int i=first[key];i>=0;i=nodes[i].next) {
        Entry& earlier=nodes[i];
        ++distinct_orbit_tests;
        if (equivalent(now,earlier.mark)) return;
        ++tree_tests;
        last_stage=max(last_stage,3);
        if (!candidate.has_tree) {
            candidate.has_tree=true; candidate.tree_value=one_marked_host(now).tree();
        }
        if (!earlier.has_tree) {
            earlier.has_tree=true; earlier.tree_value=one_marked_host(earlier.mark).tree();
        }
        if (candidate.tree_value!=earlier.tree_value) continue;
        ++card_tests;
        last_stage=max(last_stage,4);
        if (trace_cards) {
            cout<<"HARD";
            for (int j=0;j<a;++j) cout<<" "<<row[j];
            cout<<" | "<<now.rows<<" "<<now.cols<<" "<<earlier.mark.rows<<" "<<earlier.mark.cols<<"\n";
        }
        if (!candidate.has_card) {
            candidate.has_card=true; candidate.card_value=one_marked_host(now).local_cards();
        }
        if (!earlier.has_card) {
            earlier.has_card=true; earlier.card_value=one_marked_host(earlier.mark).local_cards();
        }
        if (candidate.card_value==earlier.card_value) {
            last_stage=5;
            ++unresolved;
            if (unresolved<=30) {
                cout<<"TIE";
                for (int j=0;j<a;++j) cout<<" "<<row[j];
                cout<<" | "<<now.rows<<" "<<now.cols<<" "<<earlier.mark.rows<<" "<<earlier.mark.cols<<endl;
            }
        }
    }
    first[key]=int(nodes.size());
    nodes.push_back(candidate);
}

Mask normalize(Mask marks,const Side& side) {
    Mask result=0;
    for (int i=0;i<side.n;++i) if (!side.previous_twin[i]) {
        Mask group=0;
        for (int j=i;j<side.n;++j) if (side.rows[j]==side.rows[i]) group|=1U<<j;
        int needed=popcount(group&marks);
        for (;needed>0;--needed) {
            result|=group&-group;
            group&=group-1;
        }
    }
    return result;
}
void audit() {
    root_tags();
    const bool l=lower.injects(root_value.data()),u=upper.injects(root_value.data()+a);
    actions_ready=false;
    find_actions();
    cout<<"AUDIT";
    for (int i=0;i<a;++i) cout<<" "<<row[i];
    cout<<" |";
    for (int i=0;i<a+b;++i) cout<<" "<<root_value[i];
    cout<<" | "<<l<<" "<<u<<"\n";
    for (Mask s=1;s<(1U<<a);++s) {
        Mask available=(1U<<b)-1;
        for (Mask w=s;w;w&=w-1) available&=row[countr_zero(w)];
        for (Mask t=available;t;t=(t-1)&available) {
            const Mask x=normalize(s,lower),y=normalize(t,upper);
            Mask key=~0U;
            for (const auto& act:actions)
                key=min(key,(act.lower_image[x]<<b)|act.upper_image[y]);
            cout<<"MARK "<<s<<" "<<t<<" "<<key<<"\n";
        }
    }
    cout<<"END\n";
}
void visit() {
    ++generated;
    if (parts>1) {
        Word code=0;
        for (int i=0;i<a;++i) code=(code<<b)|row[i];
        if (mix(code) % unsigned(parts)!=unsigned(part)) return;
    }
    ++tested;
    cols=transpose(row,a);
    lower.init(row,a,b); upper.init(cols,b,a);
    if (audit_small) { audit(); return; }
    if (lower.forced_by_degree() && upper.forced_by_degree()) { ++degree_only; return; }
    root_tags();
    if (lower.injects(root_value.data()) && upper.injects(root_value.data()+a)) { ++injective; return; }
    lower.mark_sets(root_value.data()); upper.mark_sets(root_value.data()+a);
    nodes.clear();
    actions_ready=false;
    last_stage=2;
    for (const auto &[tag,s]:lower.selections) {
        const int id=lower.bucket[s];
        for (Mask t=lower.common[s];t;t=(t-1)&lower.common[s]) {
            const int jd=upper.bucket[t];
            if (jd<0 || (lower.frequency[id]==1 && upper.frequency[jd]==1)) continue;
            ++marking_count;
            compare_mark({s,t},id*max_masks+jd);
        }
    }
    if (last_stage==2) ++orbit_only;
    if (last_stage==3) ++trees;
    if (last_stage==4) ++cards;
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
void weight_sequences(int i,int last,int size) {
    if (i==a) { extend(0,0,0); return; }
    for (int w=1;w<=last;++w) if (size+w*(a-i)>=b) {
        weight[i]=w;
        weight_sequences(i+1,w,size+w);
    }
}

} // namespace middle

#ifndef DDF_FIXED_MIDDLE_LIBRARY
int main(int argc,char** argv) {
    if (argc==4 || argc==6) {
        string mode=argv[argc-1];
        middle::audit_small=(mode=="audit");
        middle::triple_middle=(mode=="triple-trace");
        middle::trace_cards=(mode=="trace" || middle::triple_middle);
        if (!middle::audit_small && !middle::trace_cards) return 2;
        --argc;
    }
    if (argc!=3 && argc!=5) { cerr<<"usage: MarkCensus lower upper [parts index] [trace|audit|triple-trace]\n"; return 2; }
    a=atoi(argv[1]); b=atoi(argv[2]);
    if (argc==5) { middle::parts=atoi(argv[3]); middle::part=atoi(argv[4]); }
    if (a<1 || b<a || b>middle::limit || a+b>14 || middle::parts<1 || middle::part<0 || middle::part>=middle::parts) return 2;
    if ((middle::audit_small && a+b>9) || (middle::triple_middle && a+b>12)) return 2;
    for (int i=0;i<16;++i) middle::salts[i]=middle::mix(0xaaf39d1U+i);
    auto begin=chrono::steady_clock::now();
    prepare_rows();
    middle::weight_sequences(0,b,0);
    cout<<"rows cols partitions partition generated checked degree unique orbit trees cards unresolved_pairs candidate_marks orbit_tests tree_tests card_tests seconds\n";
    cout<<a<<" "<<b<<" "<<middle::parts<<" "<<middle::part<<" "<<middle::generated<<" "<<middle::tested<<" "
        <<middle::degree_only<<" "<<middle::injective<<" "<<middle::orbit_only<<" "<<middle::trees<<" "
        <<middle::cards<<" "<<middle::unresolved<<" "<<middle::marking_count<<" "
        <<middle::distinct_orbit_tests<<" "<<middle::tree_tests<<" "<<middle::card_tests<<" "
        <<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
}
#endif
