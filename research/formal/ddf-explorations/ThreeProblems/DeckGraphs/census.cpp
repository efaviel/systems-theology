/*
 * Exhaustive height-two search. See HeightTwo.tex for the reductions.
 * Run "census k nmin nmax" for active interior orders nmin through nmax.
 * Row and column labels are forgotten, but their roles are never interchanged
 * in a deck comparison. The two global extrema are implicit.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

using namespace std;
using U = uint64_t;
using Row = unsigned;
using Matrix = array<Row, 16>;
using Key = pair<U,U>;
static int k, a, b;
static U seen, ties, duals, matches;
static vector<Key> pile;
static vector<Row> legal[1<<12][16];
static Matrix row, weight;

// Compare every weight-preserving row order, sorting columns in each.
// Each nonempty block contains the columns with an identical chosen prefix.
struct Blocks {
    Row mask[16]{};
    int n;
    explicit Blocks(Row initial) : mask{initial}, n(1) {}
    Blocks() = default;
    Row split(Row x, Blocks &out) const {
        Row answer=0;
        out.n=0;
        for(int j=0;j<n;++j){
            Row hi=mask[j]&x, lo=mask[j]^hi;
            if(hi){ out.mask[out.n++]=hi; answer=((answer+1)<<popcount(hi))-1; }
            if(lo){ out.mask[out.n++]=lo; answer<<=popcount(lo); }
        }
        return answer;
    }
};
static bool greater_order(int i, Row remaining, const Blocks &blocks) {
    if(!remaining) return false;
    for(Row left=remaining;left;left&=left-1){
        int t=countr_zero(left);
        if(weight[t]!=weight[i]) break;
        if(t && (remaining&(1u<<(t-1))) && row[t]==row[t-1]) continue;
        Blocks next;
        Row z=blocks.split(row[t],next);
        if(z>row[i] || (z==row[i] && greater_order(i+1, remaining^(1u<<t), next))) return true;
    }
    return false;
}
static bool canonical(int n) {
    int i=0;
    while(i+1<n && weight[i]!=weight[i+1]) ++i;
    if(i+1==n) return true;
    Blocks p((1u<<b)-1);
    for(int j=0;j<i;++j){ Blocks q; p.split(row[j],q); p=q; }
    return !greater_order(i, (1u<<n)-(1u<<i), p);
}
static U power(U v, int t){ U r=1; while(t--)r*=v; return r; }

// Every term is a necessary invariant. Unsigned wraparound is intentional.
// A signature tie is always checked with exact directed decks.
static U degree_tag[16], edge_tag[16][16], pair_tag[2][16][16][16];
static void tags(){
    mt19937_64 rng(123456789);
    for(U &v:degree_tag) v=rng();
    for(int s=1;s<=k-2;++s)for(int t=0;t+s<=k-2;++t){
        U c=rng();
        for(int i=1;i<16;++i)for(int j=1;j<16;++j)
            edge_tag[i][j]+=c*power(i,s)*power(j,t);
    }
    for(auto &table:pair_tag)for(int r=1;r<=k-2;++r)
        for(int s=0;s+r<=k-2;++s)for(int t=0;t<=s && t+s+r<=k-2;++t){
            U c=rng();
            for(int i=1;i<16;++i)for(int j=1;j<16;++j)for(int h=1;h<16;++h)
                table[i][j][h]+=c*power(h,r)*(power(i,s)*power(j,t)+power(j,s)*power(i,t));
        }
}
static Matrix transpose(const Matrix &m,int nr){
    Matrix col{};
    for(int i=0;i<nr;++i)
        for(Row x=m[i];x;x&=x-1) col[countr_zero(x)]|=1u<<i;
    return col;
}
static void record(){
    ++seen;
    Matrix col=transpose(row,a), d;
    U hash=0, code=0;
    for(int j=0;j<b;++j){
        d[j]=popcount(col[j]);
        hash+=degree_tag[d[j]];
        for(int l=0;l<j;++l)
            hash+=pair_tag[1][d[j]][d[l]][popcount(col[j]&col[l])];
    }
    for(int i=0;i<a;++i){
        code=(code<<b)|row[i];
        for(Row x=row[i];x;x&=x-1)hash+=edge_tag[weight[i]][d[countr_zero(x)]];
        for(int l=0;l<i;++l)
            hash+=pair_tag[0][weight[i]][weight[l]][popcount(row[i]&row[l])];
    }
    pile.emplace_back(hash,code);
}

// Legal rows are nonincreasing within all current equal-column blocks.
static void fill_matrix(int i, Row cuts, Row used){
    Row full=(1u<<b)-1;
    for(Row x:legal[cuts][weight[i]]){
        if(i && weight[i]==weight[i-1] && x>row[i-1]) break;
        if(i+1==a && (x|used)!=full) continue;
        row[i]=x;
        if(!canonical(i+1))continue;
        if(i+1==a) record();
        else fill_matrix(i+1,cuts|((x^(x>>1))&(full>>1)),used|x);
    }
}
static Matrix unpack(U code){
    Matrix m{};
    for(int i=a-1;i>=0;--i){ m[i]=code&((1u<<b)-1); code>>=b; }
    return m;
}

// For k <= 9, tabulate an exact canonical code for every rectangular k-card.
// Delete isolates first. The total card order recovers their multiplicity.
static vector<unsigned> card_type[10];
static map<U,unsigned> index_of;
static unsigned classify(unsigned raw,int p, int q){
    Matrix m{};
    Row cols=0;
    int nr=0;
    for(int i=0;i<p;++i,raw>>=q) if(Row x=raw&((1u<<q)-1)){ m[nr++]=x; cols|=x; }
    int nc=popcount(cols);
    for(int i=0;i<nr;++i){
        Row t=0;
        for(Row x=cols;x;x&=x-1)t=(t<<1)|((m[i]>>countr_zero(x))&1);
        m[i]=t;
    }
    // Permute the smaller dimension. Sort the other in every trial.
    bool flip=nr<nc;
    if(flip)m=transpose(m,nr);
    int r=max(nr,nc), c=min(nr,nc);
    Matrix order, temp;
    iota(order.begin(),order.end(),0u);
    U best=~U(0);
    do{
        for(int i=0;i<r;++i){
            Row x=0;
            for(int j=0;j<c;++j)x=(x<<1)|((m[i]>>order[j])&1);
            temp[i]=x;
        }
        sort(temp.begin(),temp.begin()+r);
        U out=0;
        for(int i=0;i<r;++i)out=(out<<c)|temp[i];
        best=min(best,out);
    }while(next_permutation(order.begin(),order.begin()+c));
    U key=(best<<8)|(nr<<4)|nc;
    return index_of.emplace(key,static_cast<unsigned>(index_of.size())).first->second;
}
static void prepare_cards(){
    for(int p=0;p<=k;++p){
        int q=k-p;
        for(Row raw=0;raw<(1u<<(p*q));++raw)card_type[p].push_back(classify(raw,p,q));
    }
}
using Histogram = vector<int>;
static Histogram deck(const Matrix &m){
    Histogram counts(index_of.size());
    for(Row cols=0;cols<(1u<<b);++cols){
        int q=popcount(cols), p=k-q;
        if(p<0 || p>a)continue;
        Matrix rows{};
        for(int i=0;i<a;++i)for(Row t=cols;t;t&=t-1)
            rows[i]=(rows[i]<<1)|((m[i]>>countr_zero(t))&1);
        for(Row rs=0;rs<(1u<<a);++rs)if(popcount(rs)==p){
            unsigned code=0;
            for(Row t=rs;t;t&=t-1)code=(code<<q)|rows[countr_zero(t)];
            ++counts[card_type[p][code]];
        }
    }
    return counts;
}
static Histogram antichains(const Matrix &m){
    Histogram out(a+b+1);
    for(Row x=0;x<(1u<<a);++x){
        Row nbr=0;
        for(Row t=x;t;t&=t-1)nbr|=m[countr_zero(t)];
        int v=b-popcount(nbr), y=1;
        for(int j=0;j<=v;++j){
            out[popcount(x)+j]+=y;
            y=y*(v-j)/(j+1);
        }
    }
    return out;
}
static Matrix degrees(const Matrix &m){
    auto col=transpose(m,a);
    Matrix sorted{};
    for(int j=0;j<b;++j)sorted[j]=popcount(col[j]);
    sort(sorted.begin(),sorted.begin()+b);
    return sorted;
}
static bool dual(const Matrix &x,const Matrix &y){
    if(a!=b)return false;
    Matrix yt=transpose(y,a);
    sort(yt.begin(), yt.begin()+a);
    Matrix perm, trial{};
    iota(perm.begin(),perm.end(),0u);
    do{
        for(int i=0;i<a;++i){
            Row v=0;
            for(int j=0;j<b;++j)v=(v<<1)|((x[i]>>perm[j])&1);
            trial[i]=v;
        }
        sort(trial.begin(),trial.begin()+a);
        if(trial==yt)return true;
    }while(next_permutation(perm.begin(),perm.begin()+a));
    return false;
}
// Each rooted feature counts homomorphisms of a directed bipartite graph
// with at most four vertices. Squaring glues two roots (at most seven
// vertices), multiplying across an edge uses at most eight vertices.
static U local_hash(const Matrix &m){
    Matrix c=transpose(m,a);
    U f[2][16]{};
    U answer=0;
    for(int side=0;side<2;++side){
        const Matrix &x=side?c:m, &y=side?m:c;
        int n=side?b:a;
        for(int i=0;i<n;++i){
            U u=0,v=0,w=0,z=0;
            for(Row s=x[i];s;s&=s-1){
                U d=popcount(y[countr_zero(s)]);
                u+=d;
                v+=d*d;
            }
            for(int j=0;j<n;++j){
                U t=popcount(x[i]&x[j]);
                w+=t*popcount(x[j]);
                z+=t*t;
            }
            U d=popcount(x[i]);
            U h=0xac7172f8e7bc8123ull*u + 0xe5cb905cf9b86cf9ull*v
                +0xf153eeab50ef1c2bull*w + 0xb796ec4418aee197ull*z
                +0xa27d2cf632cd433full*d*u + 0x84b3a21ad65c7d11ull*d*d*d;
            f[side][i]=h;
            answer+=(side?0x4c593a12ac2eeacfull:0xb2946f7667a91d3bull)*h*h*power(d,k-7);
        }
    }
    if(k>=8)for(int i=0;i<a;++i)for(Row s=m[i];s;s&=s-1)
        answer+=f[0][i]*f[1][countr_zero(s)];
    return answer;
}
static void compare(U s,U t){
    ++ties;
    assert(s!=t);
    auto x=unpack(s), y=unpack(t);
    if(k>=7 && local_hash(x)!=local_hash(y))return;
    if(degrees(x)!=degrees(y) || antichains(x)!=antichains(y) || deck(x)!=deck(y))return;
    if(dual(x,y)){ ++duals; return; }
    ++matches;
    cout<<"MATCH "<<k<<" "<<a<<" "<<b;
    for(auto m:{x,y}){ cout<<" |"; for(int i=0;i<a;++i) cout<<' '<<m[i]; }
    cout<<endl;
}
static void sequences(int i,int last,int sum){
    if(i==a){
        pile.clear();
        fill_matrix(0,0,0);
        sort(pile.begin(),pile.end());
        for(size_t j=1;j<pile.size();++j)
            for(size_t h=j;h>0 && pile[h-1].first==pile[j].first;--h)
                compare(pile[h-1].second,pile[j].second);
        return;
    }
    for(int w=1;w<=last;++w)if(sum+w*(a-i)>=b){
        weight[i]=w;
        sequences(i+1,w,sum+w);
    }
}
static void prepare_rows(){
    Row full=(1u<<b)-1;
    for(Row c=0;c<(1u<<(b-1));++c){
        for(auto &v:legal[c])v.clear();
        for(Row x=1;x<=full;++x)if(!(x&~(x>>1)&(full>>1)&~c))
            legal[c][popcount(x)].push_back(x);
    }
}
int main(int argc,char **argv){
    if(argc<4 || argc>5){cerr<<"usage: census k nmin nmax [rank or negative rank cap]\n";return 1;}
    k=atoi(argv[1]);
    int lo=atoi(argv[2]), hi=atoi(argv[3]), only=argc==5?atoi(argv[4]):0;
    if(k<3 || k>9 || lo<=k || hi>16 || lo>hi)return 1;
    tags(); prepare_cards();
    cout<<"k n a b active_types filter_pairs dual_pairs collisions seconds"<<endl;
    for(int n=lo;n<=hi;++n)for(a=1;a<=n/2;++a){
        if(only>0 ? only!=a : only<0 && a> -only)continue;
        b=n-a;
        auto begin=chrono::steady_clock::now();
        seen=ties=duals=matches=0;
        // For one or two rows, degree profiles force all multiplicities.
        if(a==1)seen=1;
        else if(a==2){for(int i=0;i<=b;++i)for(int j=i;i+j<=b;++j)if(j<b)++seen;}
        else{ prepare_rows(); sequences(0,b,0); }
        cout<<k<<" "<<n<<" "<<a<<" "<<b<<" "<<seen<<" "<<ties<<" "<<duals<<" "<<matches
            <<" "<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
    }
    return 0;
}
