// Reproducible side experiments for small bounded orders.
#include "card_checks.hpp"
using namespace std;
using namespace deck_experiments;

static vector<Order> extensions(const Order&g) {
    vector<Order> out;
    auto add=[&](W before,W after){
        Order q=g;
        ++q.n;
        for(W s=before;s;s&=s-1)q.edge(countr_zero(s),g.n);
        for(W s=after;s;s&=s-1)q.edge(g.n,countr_zero(s));
        assert(q.valid());
        out.push_back(q);
    };
    W full=all(g.n);
    add(0,0);
    for(W m=1;m<=full;++m){
        bool lo=true,hi=true;
        for(W s=m;s && (lo||hi);s&=s-1){
            int i=countr_zero(s);
            if(g.up[i]&~m)hi=false;
            if(g.down[i]&~m)lo=false;
        }
        if(lo)add(m,0);
        if(hi)add(0,m);
    }
    // Both nonempty forces a lower-only past and an upper-only future.
    for(W m=1;m<64;++m){
        W u=full;
        for(W s=m;s;s&=s-1)u&=g.up[countr_zero(s)];
        for(W t=u;t;t=(t-1)&u)add(m,t);
    }
    shuffle(out.begin(),out.end(),rng);
    return out;
}
struct Witness {int b; array<W,6> x,y;};
static const Witness bases[]={
    {8,{240,204,163,30,73,19},{240,204,163,30,81,11}},
    {8,{248,230,209,135,60,43},{248,230,209,141,58,39}},
    {10,{960,816,652,330,166,43},{960,816,652,330,178,43}},
    {10,{992,796,210,43,137,52},{992,796,210,43,140,49}},
    {10,{992,920,838,572,155,55},{992,920,838,572,227,87}},
    {10,{1008,910,872,789,197,154},{1008,910,872,789,198,153}},
    {10,{1008,910,617,87,540,102},{1008,910,617,87,550,92}},
    {10,{1008,972,931,798,621,315},{1008,972,931,798,633,303}},
    {10,{1016,967,948,811,206,115},{1016,967,948,811,211,110}}
};
static void markers() {
    initialize(1976006509);
    int nr=0;
    for(auto &p:bases){
        k=p.b==8?9:10;
        auto x=fromRows(p.x,p.b),y=fromRows(p.y,p.b);
        assert(x.valid() && y.valid());
        auto a=extensions(x),b=extensions(y);
        unordered_multimap<U,int> h;
        for(int i=0;i<int(a.size());++i)h.emplace(a[i].signature(),i);
        Stats s;
        s.trials=U(a.size())*b.size();
        for(auto &q:b){
            auto [first,last]=h.equal_range(q.signature());
            for(auto it=first;it!=last;++it)s.check(a[it->second],q);
        }
        cout<<"marker "<<++nr<<" k="<<k<<" left="<<a.size()<<" right="<<b.size();
        s.print();
    }
}
static const array<int,8> sizes={1,2,2,3,3,3,3,3};
static Order inflate(const array<int,9>&p){
    Order g(15);
    int start[10]{};
    for(int i=0;i<9;i++)start[i+1]=start[i]+sizes[p[i]];
    for(int i=0;i<9;i++){
        int m=p[i],a=start[i];
        if(m==2 || m>=4)g.edge(a,a+1);
        if(m==5 || m==7)g.edge(a,a+2);
        if(m==6)g.edge(a+2,a+1);
        if(m==7)g.edge(a+1,a+2);
    }
    for(int i=0;i<3;++i){
        auto link=[&](int a,int b){
            for(int x=start[a];x<start[a+1];x++)
                for(int y=start[b];y<start[b+1];y++)g.edge(x,y);
        };
        link(i,i+3);link(i+3,i+6);link(i,i+6);link(i,6+(i+1)%3);
    }
    assert(g.valid());
    return g;
}
static void substitutions() {
    initialize(1682801613);
    k=9;
    array<int,9> p{};
    vector<Order> orders;
    U allcount=0;
    auto rec=[&](auto&&self,int idx,int remaining)->void{
        if(!remaining && idx==9){
            ++allcount;
            for(int d=1;d<=2;++d){
                array<int,9> rot{};
                for(int i=0;i<9;i++)rot[i]=p[i-i%3+(i+d)%3];
                if(rot<p)return;
            }
            orders.push_back(inflate(p));return;
        }
        if(idx==9 || remaining>2*(9-idx))return;
        for(int m=0;m<8;m++){
            int cost=sizes[m]-1;
            if(cost>remaining)break;
            p[idx]=m;
            self(self,idx+1,remaining-cost);
        }
    };
    rec(rec,0,6);
    shuffle(orders.begin(),orders.end(),rng);
    Stats st;
    st.trials=U(orders.size())*(orders.size()-1)/2;
    unordered_multimap<U,int> h;
    for(int i=0;i<int(orders.size());++i){
        U key=orders[i].signature();
        auto [first,last]=h.equal_range(key);
        for(auto it=first;it!=last;++it)st.check(orders[it->second],orders[i]);
        h.emplace(key,i);
    }
    cout<<"substitution labeled="<<allcount<<" cyclic_representatives="<<orders.size();
    st.print();
}
static void controls(){
    initialize(1976006509);
    for(auto &p:bases){
        k=p.b==8?8:9;
        auto x=fromRows(p.x,p.b),y=fromRows(p.y,p.b);
        assert(x.signature()==y.signature());
        assert(!iso(x,y,all(x.n),all(y.n)));
        assert(x.deckKey(k)==y.deckKey(k));
        assert(exactDeck(x,y));
        ++k;
        assert(!exactDeck(x,y));
    }
    cout<<"PASS all nine positive and next-level negative controls"<<endl;
}
// The parity trade has all even or all odd transversals as four columns.
// A common column is a nonzero six-bit mask. Two necessary polynomial
// identities are proved in verdict_trade.txt.
struct Trade {
    int m;
    array<W,8> c{};
    array<array<W,4>,2> parity{};
    array<array<U,64>,48> labels{};
    int sign[48]{};
    U cubic=0, alternate=0;
    Stats st;
    explicit Trade(int level):m(level-3) {
        k=level;
        array<int,2> p{};
        array<U,8> randomTags{};
        for(auto &x:randomTags)x=rng();
        int idx=0;
        for(unsigned z=0;z<8;z++){
            int side=popcount(z)%2;
            array<int,3> sel{};
            W word=0;
            for(int i=0;i<3;i++){sel[i]=2*i+((z>>i)&1);word|=1u<<sel[i];}
            parity[side][p[side]++]=word;
            do{
                for(W v=0;v<64;v++){
                    int mask=0;
                    for(int i=0;i<3;++i)mask|=((v>>sel[i])&1)<<i;
                    labels[idx][v]=randomTags[mask];
                }
                sign[idx++]=side?-1:1;
            }while(next_permutation(sel.begin(),sel.end()));
        }
        assert(idx==48);
    }
    bool cubicPass() const {
        int delta[3][5]{};
        for(int j=0;j<m;++j){
            int d=popcount(c[j]);
            for(int i=0;i<3;i++){
                int z=int((c[j]>>(2*i))&1)-int((c[j]>>(2*i+1))&1);
                if(!z)continue;
                for(int q=0;q<=k-7;q++){delta[i][q]+=z;z*=d;}
            }
        }
        int cost=4;
        for(auto &a:delta){
            int q=0;while(q<=k-7 && !a[q])++q;
            cost+=1+q;
        }
        return cost>k;
    }
    bool alternatingPass()const{
        U total=0;
        for(int h=0;h<48;h++){
            U s=0,part=0;
            for(int j=0;j<m;j++)s+=labels[h][c[j]];
            for(int j=0;j<m;j++)part+=mix(s-labels[h][c[j]]);
            if(sign[h]>0)total+=part;else total-=part;
        }
        return !total;
    }
    Order graph(int side)const{
        Order q(m+10);
        for(int j=0;j<m+4;++j){
            W col=j<m?c[j]:parity[side][j-m];
            for(W s=col;s;s&=s-1)q.edge(countr_zero(s),6+j);
        }
        return q;
    }
    void test(){
        ++st.trials;
        if(!cubicPass())return;
        ++cubic;
        if(!alternatingPass())return;
        ++alternate;
        auto x=graph(0),y=graph(1);
        if(x.signature()==y.signature())st.check(x,y);
    }
    void generate(int pos,W bottom){
        if(pos==m){test();return;}
        for(W j=bottom;j<64;++j){c[pos]=j;generate(pos+1,j);}
    }
    void exhaustive(){
        c[0]=9;c[1]=36;c[2]=18;
        generate(3,1);
    }
    void sample(int count){
        for(int j=0;j<count;++j){
            for(int i=0;i<m;i++)c[i]=1+rng()%63;
            if(j%2){
                // Complementary pairs bias half the sample toward equal row degrees.
                for(int i=1;i<m;i+=2){
                    if(c[i-1]==63)c[i-1]=1+rng()%62;
                    c[i]=63^c[i-1];
                }
            }
            test();
        }
    }
    void report(const string &name)const{
        cout<<name<<" k="<<k<<" cubic_pass="<<cubic<<" alternating_pass="<<alternate;
        st.print();
    }
};
static void trades(){
    initialize(1212625286);
    for(int level:{10,11}){
        Trade a(level);
        a.exhaustive(); a.report("fixed_matching");
        Trade b(level);
        b.sample(250000); b.report("sample");
    }
}
static void tradeControls(){
    initialize(1212625286);
    Trade a(9);
    a.c={9,36,18,3,3,12};
    auto x=a.graph(0),y=a.graph(1);
    assert(x.valid() && y.valid());
    assert(a.cubicPass() && a.alternatingPass());
    assert(!iso(x,y,all(x.n),all(y.n)) && exactDeck(x,y));
    Trade b(10);
    b.c={1,4,16,9,36,18,3};
    assert(!b.cubicPass() && !exactDeck(b.graph(0),b.graph(1)));
    cout<<"PASS positive and negative parity controls"<<endl;
}
// Enumerate graphs on the six row labels up to the 48 block symmetries.
// Common 4-columns can also be treated as complements of graph edges.
struct CubicGroup {
    array<array<W,64>,48> action{};
    vector<W> edges;
    CubicGroup(){
        array<int,3> axes{0,1,2};
        int idx=0;
        do{
            for(W sw=0;sw<8;++sw){
                for(W mask=0;mask<64;++mask){
                    W image=0;
                    for(W bits=mask;bits;bits&=bits-1){
                        const int i=countr_zero(bits),a=i/2,t=i%2;
                        image|=1u<<(2*axes[a]+(t^((sw>>a)&1)));
                    }
                    action[idx][mask]=image;
                }
                ++idx;
            }
        }while(next_permutation(axes.begin(),axes.end()));
        for(W m=1;m<64;++m)if(popcount(m)==2)edges.push_back(m);
    }
    vector<W> stabilizer(const array<W,8>&cols,int length)const{
        vector<W> keep;
        array<W,8> tmp{};
        for(W j=0;j<action.size();++j){
            for(int i=0;i<length;++i)tmp[i]=action[j][cols[i]];
            sort(tmp.begin(),tmp.begin()+length);
            if(lexicographical_compare(tmp.begin(),tmp.begin()+length,cols.begin(),cols.begin()+length))return {};
            if(equal(tmp.begin(),tmp.begin()+length,cols.begin()))keep.push_back(j);
        }
        return keep;
    }
};
static void edgeCore(){
    initialize(2049056978);
    CubicGroup group;
    for(int length : {4,5,6,7}){
        Trade a(10);
        array<W,8> common{};
        int representatives=0;
        auto recExtra=[&](auto&&self,int t,W start,const vector<W>&stab)->void{
            if(t==7){
                for(W act:stab){
                    array<W,3> vals{};
                    for(int i=length;i<7;++i)vals[i-length]=group.action[act][common[i]];
                    sort(vals.begin(),vals.begin()+7-length);
                    if(lexicographical_compare(vals.begin(),vals.begin()+7-length,common.begin()+length,common.begin()+7))return;
                }
                a.c=common;a.test();
                if(length>=6){
                    // Dual column choices: complement any graph edge carrying
                    // a sign while preserving multiplicities of equal masks.
                    // The all-positive choice has already been tested.
                    for(W sign=1;sign<(1u<<length);++sign){
                        bool sortedSign=true;
                        for(int i=1;i<length;++i)if(common[i]==common[i-1] && ((sign>>(i-1))&3)==1)sortedSign=false;
                        if(!sortedSign)continue;
                        a.c=common;
                        for(W z=sign;z;z&=z-1)a.c[countr_zero(z)]^=63;
                        a.test();
                    }
                }
                return;
            }
            for(W x=start;x<64;++x){
                // For length 4 and 5 the remaining masks have different
                // weights. Larger numbers of edge columns are covered later.
                if(popcount(x)==2)continue;
                common[t]=x;self(self,t+1,x,stab);
            }
        };
        auto rec=[&](auto&&self,int t,int start)->void{
            if(t==length){
                auto stab=group.stabilizer(common,length);
                if(stab.empty())return;
                ++representatives;
                recExtra(recExtra,length,1,stab);
                return;
            }
            for(int i=start;i<int(group.edges.size());++i){
                common[t]=group.edges[i];self(self,t+1,i);
            }
        };
        rec(rec,0,0);
        cout<<"general_matching edge_count="<<length<<" edge_orbits="<<representatives;
        a.report("");
    }
}
// Canonical enumeration of every multiset of common columns, modulo the
// group permuting the three row pairs and independently exchanging each pair.
struct Choice {
    array<W,8> values{};
    U smaller=0, equal=0;
};
struct DecoratedParity {
    int level,capacity;
    U decorations=0, orderedOnly=0, twins=0, rankTwo=0, differentDegrees=0;
    Stats stats;
    explicit DecoratedParity(int level,int capacity):level(level),capacity(capacity){}
    void add(const Trade&trial,U stabilizer,const CubicGroup&group){
        // An odd cube symmetry fixing every common column individually
        // preserves every internal order and every inclusion rule below.
        for(unsigned i=0;i<48;++i)if((stabilizer>>i&1) && (popcount(i%8)&1)){
            bool fixes=true;
            for(int j=0;j<capacity;j++)if(group.action[i][trial.c[j]]!=trial.c[j]){fixes=false;break;}
            if(fixes){++twins;return;}
        }
        auto score=[&](Order&left,Order&right,bool tall){
            if((stats.trials&16383)==0)assert(left.valid() && right.valid());
            if(!tall){++rankTwo;return;}
            ++stats.trials;
            array<W,MAX> d1{},d2{};
            for(int i=0;i<left.n;i++){
                d1[i]=popcount(left.up[i])+32*popcount(left.down[i]);
                d2[i]=popcount(right.up[i])+32*popcount(right.down[i]);
            }
            sort(d1.begin(),d1.begin()+left.n);sort(d2.begin(),d2.begin()+right.n);
            if(d1!=d2){++differentDegrees;return;}
            if(left.signature()==right.signature())stats.check(left,right);
        };
        Order h(capacity);
        auto finish=[&](){
            ++decorations;
            W choices=0;
            // Only active masks can add an edge to or from a parity column.
            for(int j=0;j<capacity;j++){
                W x=trial.c[j];
                for(int side=0;side<2;side++)for(W p:trial.parity[side])
                    if(p!=x && ((x&p)==p || (x&p)==x)){choices|=1u<<j;}
            }
            for(W active=choices;;active=(active-1)&choices){
                auto x=trial.graph(0),y=trial.graph(1);
                bool tall=false;
                Order *sides[]={&x,&y};
                for(int side=0;side<2;side++){
                    auto&q=*sides[side];
                    for(int j=0;j<capacity;j++)for(W t=h.up[j];t;t&=t-1){
                        q.edge(6+j,6+countr_zero(t));tall=true;
                    }
                    for(W t=active;t;t&=t-1){
                        int j=countr_zero(t);
                        for(int i=0;i<4;i++){
                            W p=trial.parity[side][i],c=trial.c[j];
                            if(c==p)continue;
                            if((p&c)==p){q.edge(6+capacity+i,6+j);tall=true;}
                            if((p&c)==c){q.edge(6+j,6+capacity+i);tall=true;}
                        }
                    }
                    if(active){
                        // Close all paths through upper vertices. Subset
                        // containment already supplies every lower-upper edge.
                        for(int i=6;i<q.n;i++)
                            for(W t=q.down[i]&~63u;t;t&=t-1){
                                int u=countr_zero(t);
                                for(W v=q.up[i]&~q.up[u];v;v&=v-1)q.edge(u,countr_zero(v));
                            }
                    }
                }
                if(!active && tall)++orderedOnly;
                score(x,y,tall);
                if(!active)break;
            }
        };
        auto extend=[&](auto&&self,int p)->void{
            if(p==capacity){finish();return;}
            W incoming=0,outgoing=0;
            for(int j=0;j<p;j++){
                if((trial.c[j]&~trial.c[p])==0)incoming|=1u<<j;
                if((trial.c[p]&~trial.c[j])==0)outgoing|=1u<<j;
            }
            for(W d=incoming;;d=(d-1)&incoming){
                bool ideal=true;
                for(W t=d;t;t&=t-1)if(h.down[countr_zero(t)]&~d){ideal=false;break;}
                if(ideal)for(W u=outgoing;;u=(u-1)&outgoing){
                    bool ok=(d&u)==0;
                    for(W t=u;t&&ok;t&=t-1)ok=(h.up[countr_zero(t)]&~u)==0;
                    for(W t=d;t&&ok;t&=t-1)ok=(u&~h.up[countr_zero(t)])==0;
                    if(ok){
                        for(W t=d;t;t&=t-1)h.edge(countr_zero(t),p);
                        for(W t=u;t;t&=t-1)h.edge(p,countr_zero(t));
                        self(self,p+1);
                        for(W t=d;t;t&=t-1)h.up[countr_zero(t)]^=1u<<p;
                        for(W t=u;t;t&=t-1)h.down[countr_zero(t)]^=1u<<p;
                        h.up[p]=h.down[p]=0;
                    }
                    if(!u)break;
                }
                if(!d)break;
            }
        };
        extend(extend,0);
    }
    void report()const{
        cout<<"nested n="<<12+capacity<<" k="<<level<<" twin_orbits_skipped="<<twins
            <<" common_orders="<<decorations<<" nonempty_orders_without_parity_links="<<orderedOnly
            <<" height_two_skipped="<<rankTwo<<" different_degrees="<<differentDegrees;
        stats.print();
    }
};
struct ParityOrbits {
    static constexpr U groupMask=(U(1)<<48)-1;
    CubicGroup group;
    Trade trial;
    int limit;
    DecoratedParity *decorated;
    vector<vector<W>> classes;
    vector<array<vector<Choice>,9>> pieces;
    map<array<U,3>,vector<const Choice*>> cache;
    U odd=0,weighted=0,earlyIso=0;
    explicit ParityOrbits(int level, DecoratedParity *target=nullptr):trial(level),limit(target?target->capacity:level-3),decorated(target){
        trial.m=limit;
        W covered[64]{};
        for(W m=1;m<64;++m)if(!covered[m]){
            vector<W> orbit;
            for(auto &g:group.action){
                W x=g[m];
                if(!covered[x]){covered[x]=1;orbit.push_back(x);}
            }
            sort(orbit.begin(),orbit.end());
            classes.push_back(orbit);
        }
        // A singleton orbit is evaluated last. Every remaining number of
        // copies of its single value is then allowed.
        stable_sort(classes.begin(),classes.end(),[](const auto&x,const auto&y){return x.size()>y.size();});
        assert(classes.back()==vector<W>{63});
        for(unsigned i=0;i<48;i++)if(popcount(i%8)&1)odd|=U(1)<<i;
        pieces.resize(classes.size());
        for(int c=0;c+1<int(classes.size());++c){
            array<W,8> data{};
            auto rec=[&](auto&&self,int pos,int start)->void{
                Choice choice;choice.values=data;
                for(unsigned i=0;i<48;++i){
                    array<W,8> tmp{};
                    for(int j=0;j<pos;++j)tmp[j]=group.action[i][data[j]];
                    sort(tmp.begin(),tmp.begin()+pos);
                    if(lexicographical_compare(tmp.begin(),tmp.begin()+pos,data.begin(),data.begin()+pos))
                        choice.smaller |= U(1)<<i;
                    else if(equal(tmp.begin(),tmp.begin()+pos,data.begin()))choice.equal |= U(1)<<i;
                }
                pieces[c][pos].push_back(choice);
                if(pos==limit)return;
                for(int i=start;i<int(classes[c].size());++i){
                    data[pos]=classes[c][i];self(self,pos+1,i);
                    // Ignore later stale data. Only the first pos positions
                    // are ever used for orbit comparisons.
                }
            };
            rec(rec,0,0);
        }
    }
    const vector<const Choice*>& choices(int c,int amt,U stabilizer){
        auto [it,created]=cache.try_emplace({U(c),U(amt),stabilizer});
        if(created){
            for(auto &part:pieces[c][amt])if(!(part.smaller&stabilizer))it->second.push_back(&part);
        }
        return it->second;
    }
    U burnside()const{
        U sum=0;
        for(auto &g:group.action){
            array<bool,64> done{};
            array<U,9> f{}; f[0]=1;
            for(int i=1;i<64;i++)if(!done[i]){
                int at=i,t=0;
                do{done[at]=true;at=g[at];++t;}while(at!=i);
                for(int j=t;j<=limit;j++)f[j]+=f[j-t];
            }
            sum+=f[limit];
        }
        assert(sum%48==0);
        return sum/48;
    }
    void enumerate(int i,int used,U stabilizer){
        if(i+1==int(classes.size())){
            for(int j=used;j<limit;j++)trial.c[j]=63;
            weighted+=48/popcount(stabilizer);
            if(decorated){++trial.st.trials;decorated->add(trial,stabilizer,group);return;}
            if(stabilizer&odd){++earlyIso;++trial.st.trials;}
            else trial.test();
            return;
        }
        for(int count=0;count+used<=limit;++count){
            for(const Choice *ch:choices(i,count,stabilizer)){
                for(int j=0;j<count;j++)trial.c[used+j]=ch->values[j];
                enumerate(i+1,used+count,stabilizer & ch->equal);
            }
        }
    }
    void run(){
        auto expected=burnside();
        enumerate(0,0,groupMask);
        assert(expected==trial.st.trials);
        U raw=1;
        for(int i=1;i<=limit;i++)raw=raw*(62+i)/i;
        assert(raw==weighted);
        cout<<"all_parity k="<<k<<" labeled_column_multisets="<<raw<<" independent_orbit_count="<<expected<<" cube_isomorphisms="<<earlyIso;
        trial.report("");
    }
};
static void parityOrbits(int level){
    initialize(2049056978);
    ParityOrbits search(level);
    search.run();
}
int main(int argc,char **argv){
    if(argc!=2)return 1;
    string mode=argv[1];
    if(mode=="marker")markers();
    else if(mode=="blocks")substitutions();
    else if(mode=="controls"){controls();tradeControls();}
    else if(mode=="trade")trades();
    else if(mode=="edgeCore")edgeCore();
    else if(mode=="parity10")parityOrbits(10);
    else if(mode=="parity11")parityOrbits(11);
    else if(mode=="nested"){
        initialize(2049056978);
        for(int capacity:{3,4,5}){
            DecoratedParity out(capacity==3?8:9,capacity);
            ParityOrbits search(out.level,&out);
            search.run();out.report();
        }
    }
    else return 1;
}
