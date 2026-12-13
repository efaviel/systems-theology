#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using W=unsigned;
using U=uint64_t;

static unordered_map<U,int> cache;
static unordered_map<U,int> values;
static vector<W> up,down;
static bool bipartite;

static W full(int n){return (1u<<n)-1;}
static int rootedClass(W subset,int a,int b) {
    // The first mark is always present. The second mark, if present,
    // occupies the second fixed position in the exact code.
    unsigned n=popcount(subset), mark=b<0?1:2;
    array<int,10> verts{},degrees{};
    verts[0]=a;
    if(mark==2)verts[1]=b;
    int next=mark;
    for(W s=subset&~((1u<<a)|(b<0?0:1u<<b));s;s&=s-1)verts[next++]=countr_zero(s);
    auto bitCode=[&]{
        // Use only the two bits for the strict relation on each unordered pair.
        U r=0;
        for(unsigned i=0;i<n;i++)for(unsigned j=0;j<i;j++){
            r=(r<<2)|(up[verts[i]]>>verts[j]&1)|((up[verts[j]]>>verts[i]&1)<<1);
        }
        return ((r<<4)|n)<<1|(mark-1);
    };
    U raw=bitCode();
    auto lookup=cache.find(raw);
    if(lookup!=cache.end())return lookup->second;
    for(unsigned i=mark;i<n;i++){
        int v=verts[i];
        degrees[v]=popcount(down[v]&subset)*64+popcount(up[v]&subset)*4+
                   ((up[v]>>a)&1)*2+(mark==2?(up[v]>>b)&1:0);
    }
    sort(verts.begin()+mark,verts.begin()+n,[&](int x,int y){return degrees[x]!=degrees[y]?degrees[x]<degrees[y]:x<y;});
    U best=~U(0);
    auto recur=[&](auto&&self,unsigned i)->void{
        if(i>=n){best=min(best,bitCode());return;}
        unsigned j=i+1;
        while(j<n && degrees[verts[j]]==degrees[verts[i]])++j;
        // All intra-block permutations are tried.
        do{self(self,j);}while(next_permutation(verts.begin()+i,verts.begin()+j));
    };
    recur(recur,mark);
    int id=values.emplace(best,static_cast<int>(values.size()+1)).first->second;
    cache.emplace(raw,id);
    return id;
}
static bool canSwap(int n,int a,int b){
    array<W,10> allowed{};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(popcount(down[i])==popcount(down[j]) && popcount(up[i])==popcount(up[j]) &&
        ((i==a)==(j==b)) && ((i==b)==(j==a)))allowed[i]|=1u<<j;
    auto rec=[&](auto&&self,W remaining,array<W,10>&p)->bool{
        if(!remaining)return true;
        int v=countr_zero(remaining);
        for(W s=remaining;s;s&=s-1)if(popcount(p[countr_zero(s)])<popcount(p[v]))v=countr_zero(s);
        remaining^=1u<<v;
        for(W s=p[v];s;s&=s-1){
            int w=countr_zero(s);
            auto q=p;
            for(W t=remaining;t;t&=t-1){
                int j=countr_zero(t);
                q[j]&=(up[v]>>j&1)?up[w]:((down[v]>>j&1)?down[w]:(~(up[w]|down[w]|(1u<<w))));
            }
            if(self(self,remaining,q))return true;
        }
        return false;
    };
    return rec(rec,full(n),allowed);
}
static int n;
static uint64_t processed,marked,exchanged,eligible,hist[12];
static vector<bool> printed(12);
static void test(){
    ++processed;
    for(int a=0;a<n;a++)if(!up[a])for(int b=a+1;b<n;b++)if(!up[b]){
        ++marked;
        if(popcount(down[a])!=popcount(down[b])){++hist[2];continue;}
        if(canSwap(n,a,b)){++exchanged;continue;}
        ++eligible;
        W pa=1u<<a,pb=1u<<b,rest=full(n)^(pa|pb);
        int j=3;
        for(;j<=min(8,n);j++){
            vector<int> x,y,u,v;
            for(W s=rest;;s=(s-1)&rest){
                int c=popcount(s);
                if(c==j-1){
                    x.push_back(rootedClass(s|pa,a,-1));y.push_back(rootedClass(s|pb,b,-1));
                }else if(c==j-2){
                    u.push_back(rootedClass(s|pa|pb,a,b));v.push_back(rootedClass(s|pa|pb,b,a));
                }
                if(!s)break;
            }
            sort(x.begin(),x.end());sort(y.begin(),y.end());
            sort(u.begin(),u.end());sort(v.begin(),v.end());
            if(x!=y || u!=v)break;
        }
        ++hist[j];
        if((!printed[j] && j>=4) || j>=(n+1)/2){
            printed[j]=true;
            cout<<"example "<<n<<" "<<j<<" "<<a<<" "<<b;
            for(auto r:up)cout<<" "<<r;
            cout<<endl;
        }
    }
}
static void enumerateOrders(int i,W twins,vector<W>&ideals){
    const W prev=i?down[i-1]:0;
    for(W d:ideals){
        if(bipartite && d){
            bool valid=true;
            for(W s=d;s;s&=s-1)if(down[countr_zero(s)]){valid=false;break;}
            if(!valid)continue;
        }
        if(popcount(d)<popcount(prev) || (popcount(d)==popcount(prev)&&d<prev) || (d&twins&~(d<<1)))continue;
        down[i]=d;
        for(W s=d;s;s&=s-1)up[countr_zero(s)]|=1u<<i;
        if(i+1==n)test();
        else{
            vector<W> next=ideals;
            for(W e:ideals)if((e&d)==d)next.push_back(e|(1u<<i));
            W term=(i && d==prev)?(1u<<i):0;
            enumerateOrders(i+1, (twins&~(d^(d<<1)))|term,next);
        }
        for(W s=d;s;s&=s-1)up[countr_zero(s)]^=1u<<i;
        down[i]=0;
    }
}
int main(int argc,char**argv){
    if(argc<3||argc>4)return 1;
    bipartite=argc==4 && string(argv[3])=="height2";
    for(n=atoi(argv[1]);n<=atoi(argv[2]);++n){
        if(n<3 || n>10)return 1;
        processed=marked=exchanged=eligible=0;
        fill(begin(hist),end(hist),0);fill(printed.begin(),printed.end(),false);
        up.assign(n,0);down.assign(n,0);
        vector<W> ideals={0};enumerateOrders(0,0,ideals);
        cout<<"all_posets "<<n<<" representatives "<<processed<<" marked "<<marked
            <<" symmetric "<<exchanged<<" equal_degree_asymmetric "<<eligible<<" hist";
        for(int j=2;j<=n+1;j++)cout<<" "<<hist[j];
        cout<<endl;
    }
}
