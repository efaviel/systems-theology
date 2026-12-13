/*
 * All 17-vertex height-two interiors with a uniform-degree rank.
 * Both row-column orientations are included in the order range. A weight
 * and its complement are handled together, retaining zero columns until
 * the last test. They can represent full columns before complementation.
 */
#define main previous_census_main
#include "census.cpp"
#undef main
#include "card_checks.hpp"
using Wide = unsigned __int128;
struct UniformRecord {
    uint64_t hash;
    Wide code;
    bool operator<(const UniformRecord& other)const{
        return hash<other.hash || (hash==other.hash && code<other.code);
    }
};
static vector<UniformRecord> records;
static Matrix recover(Wide code){
    Matrix m{};
    for(int i=a-1;i>=0;--i){m[i]=static_cast<Row>(code)&((1u<<b)-1);code>>=b;}
    return m;
}
static int mainWeight,exceptionWeight;
static bool allProfiles=false;
static U aggregate[6]{};
static void uniform_record(){
    if(allProfiles){
        Row covered=0;
        for(int i=0;i<a;i++)covered|=row[i];
        if(covered!=(1u<<b)-1)return;
    }
    auto col=transpose(row,a);
    Matrix d{};
    U hash=0;
    Wide code=0;
    for(int j=0;j<b;++j){
        d[j]=popcount(col[j]);
        hash+=degree_tag[d[j]];
        for(int l=0;l<j;++l)
            hash+=pair_tag[1][d[j]][d[l]][popcount(col[j]&col[l])];
    }
    for(int i=0;i<a;++i){
        code=(code<<b)|row[i];
        for(Row x=row[i];x;x&=x-1)hash+=edge_tag[weight[i]][d[countr_zero(x)]];
        for(int j=0;j<i;++j)hash+=pair_tag[0][weight[i]][weight[j]][popcount(row[i]&row[j])];
    }
    records.push_back({hash,code});
}
static void uniform_fill(int i,Row cuts){
    Row full=(1u<<b)-1;
    for(Row x:legal[cuts][weight[i]]){
        if(i && weight[i]==weight[i-1] && x>row[i-1])break;
        row[i]=x;
        if(!canonical(i+1))continue;
        if(i+1==a)uniform_record();
        else uniform_fill(i+1,cuts|((x^(x>>1))&(full>>1)));
    }
}
template<class Func>
static U refine(Func f){
    sort(records.begin(), records.end());
    size_t written=0;
    for(size_t i=0;i<records.size();){
        size_t end=i+1;
        while(end<records.size() && records[end].hash==records[i].hash)++end;
        if(end>i+1)for(size_t j=i;j<end;j++){
            auto r=records[j];
            records[written++]={deck_experiments::mix(r.hash)^f(recover(r.code)),r.code};
        }
        i=end;
    }
    records.resize(written);
    return written;
}
static deck_experiments::Order convert(const Matrix&m,bool flip){
    deck_experiments::Order q(a+b);
    for(int i=0;i<a;i++)
        for(Row t=(flip?((1u<<b)-1):0u)^m[i];t;t&=t-1)
            q.edge(i,a+countr_zero(t));
    return q;
}
static U tripleWeight[2][8];
static U triple_moment(const Matrix&m,int n,int opposite,int side){
    U hash=0;
    for(int i=0;i<n;++i)for(int j=0;j<i;++j)for(int h=0;h<j;++h){
        // For three ordered distinct roots sum the seventh powers of an
        // arbitrary linear form in the eight column-pattern multiplicities.
        // Expansion counts colored patterns with at most three roots plus
        // seven additional vertices (allowing repeated choices).
        int d[3]={popcount(m[i]),popcount(m[j]),popcount(m[h])};
        int both[3]={popcount(m[j]&m[h]),popcount(m[i]&m[h]),popcount(m[i]&m[j])};
        int all3=popcount(m[i]&m[j]&m[h]);
        // These are the coefficients of the same linear forms in the
        // common-neighbor coordinates; symmetrization permutes the roots.
        int perms[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        auto &t=tripleWeight[side];
        for(auto &p:perms){
            U x=t[0]*opposite+t[7]*all3+t[1]*d[p[0]]+t[2]*d[p[1]]+t[3]*d[p[2]]
                +t[4]*both[p[0]]+t[5]*both[p[1]]+t[6]*both[p[2]];
            hash+=power(x,7);
        }
    }
    return hash;
}
static void evaluate(){
    auto count=records.size();
    U pass1=refine([](const Matrix&m){return local_hash(m);});
    U pass2=refine([](const Matrix&m){return convert(m,false).signature();});
    U pass3=refine([](const Matrix&m){return triple_moment(m,a,b,0)+triple_moment(transpose(m,a),b,a,1);});
    sort(records.begin(),records.end());
    deck_experiments::Stats stats;
    U candidates=0;
    for(size_t i=0;i<records.size();i++){
        for(size_t j=i+1;j<records.size() && records[j].hash==records[i].hash;j++){
            ++candidates;
            auto x=recover(records[i].code),y=recover(records[j].code);
            // Projection on induced cards of size five stops most algebraic ties.
            auto p=convert(x,false),q=convert(y,false);
            if(p.deckKey(5)!=q.deckKey(5))continue;
            if(p.deckKey(k)!=q.deckKey(k))continue;
            // The directed check treats rank-isolates as uncolored. For a
            // positive claim insist on an active matrix, in either orientation.
            for(bool c:{false,true}){
                auto X=convert(x,c),Y=convert(y,c);
                bool active=true;
                for(int u=0;u<X.n;u++)
                    if(!(X.up[u]|X.down[u]) || !(Y.up[u]|Y.down[u]))active=false;
                if(active)stats.check(X,Y);
            }
        }
    }
    if(allProfiles){
        U values[]={U(count),pass1,pass2,pass3,candidates,stats.exact};
        for(int i=0;i<6;i++)aggregate[i]+=values[i];
        return;
    }
    if(exceptionWeight<0)cout<<"uniform "<<a<<" "<<b<<" "<<mainWeight;
    else cout<<"exception "<<a<<" "<<b<<" "<<mainWeight<<" "<<exceptionWeight;
    cout<<" total="<<count<<" group1="<<pass1
        <<" group2="<<pass2<<" group3="<<pass3<<" candidates="<<candidates<<" hits="<<stats.exact<<endl;
}
int main(int argc,char**argv){
    if(argc<3 || argc>5)return 1;
    k=10;deck_experiments::k=k;deck_experiments::initialize(1782587207);
    mt19937_64 rand(2049056978);
    for(auto &r:tripleWeight)for(U &t:r)t=rand();
    tags();
    int lo=atoi(argv[1]),hi=atoi(argv[2]);
    const int interior = argc>=4 ? atoi(argv[3]) : 17;
    const bool exceptions = argc==5 && string(argv[4])=="exception";
    allProfiles = argc==5 && string(argv[4])=="all";
    if(argc==5 && !allProfiles && !exceptions)return 1;
    if(interior<15 || interior>17 || lo<5 || hi>interior-5 || lo>hi)return 1;
    for(a=lo;a<=hi;a++){
        b=interior-a;
        prepare_rows();
        if(allProfiles){
            fill(begin(aggregate),end(aggregate),0);
            auto seq=[&](auto&&self,int i,int maxw,int sum)->void{
                if(i==a){records.clear();uniform_fill(0,0);evaluate();return;}
                for(int w=1;w<=maxw;w++)if(sum+w*(a-i)>=b){
                    weight[i]=w;self(self,i+1,w,sum+w);
                }
            };
            seq(seq,0,b,0);
            cout<<"all_profiles "<<a<<" "<<b<<" total="<<aggregate[0]<<" group1="<<aggregate[1]
                <<" group2="<<aggregate[2]<<" group3="<<aggregate[3]<<" candidates="<<aggregate[4]<<" hits="<<aggregate[5]<<endl;
            continue;
        }
        for(Row split=0;split<(1u<<(b-1));split++)legal[split][0].push_back(0);
        for(int w=exceptions?1:2;w<=b/2;w++)for(int ex=exceptions?0:-1;ex<=(exceptions?b:-1);ex++){
            if(ex==w || (2*w==b && ex>b/2))continue;
            mainWeight=w;exceptionWeight=ex;
            for(int i=0;i<a;i++)weight[i]=w;
            if(ex>=0)weight[ex>w ? 0 : a-1]=ex;
            records.clear();
            uniform_fill(0,0);
            evaluate();
        }
    }
    return 0;
}
