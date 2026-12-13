// A second replay engine for FCPositive's preorder certificates.
// It stores a dense residual matrix, tracks current positive arcs by bitsets,
// and computes the FULL generator and weight automorphism group by enumeration.
// No max-flow or symmetry result from the search process is an input.
//
// Usage: FCBranch.exe file.tree < problem.txt
// Problem: n m, followed by m distinct masks and n integer weights.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;
using Int = int64_t;
using Word = uint64_t;
using Vec = vector<int>;
static void require(bool x,const char* s){if(!x)throw runtime_error(s);}

struct Network {
    int src,dst,n,words;
    Int required=0,sent=0;
    vector<Int> cap;
    vector<Word> active;
    Vec depth,queue;
    struct Change{int at;Int before;};
    vector<Change> edits;
    explicit Network(int size):src(size),dst(size+1),n(size+2),words((n+63)/64),
        cap(n*n),active(n*words),depth(n),queue(n){}
    void assign(int v,int z,Int value,bool save=true){
        int at=n*v+z;
        if(save)edits.push_back({at,cap[at]});
        Word &a=active[words*v+z/64], bit=Word(1)<<(z%64);
        if(value)a|=bit;else a&=~bit;
        cap[at]=value;
    }
    void enforce(int v,int z){
        if(v!=z && cap[n*v+z]<required)assign(v,z,required);
    }
    void restore(size_t mark,Int flow){
        while(edits.size()>mark){
            auto [i,b]=edits.back();edits.pop_back();
            assign(i/n,i%n,b,false);
        }
        sent=flow;
    }
    bool levels(){
        fill(depth.begin(),depth.end(),-1);
        Word unseen[17];fill_n(unseen,words,~Word(0));
        unseen[src/64]^=Word(1)<<(src%64);
        depth[src]=0;queue[0]=src;int end=1;
        for(int j=0;j<end;j++){
            int v=queue[j];
            for(int b=0;b<words;b++){
                Word x=active[v*words+b]&unseen[b];unseen[b]^=x;
                while(x){
                    int z=64*b+countr_zero(x);x&=x-1;
                    depth[z]=depth[v]+1;
                    if(z==dst)return true;
                    queue[end++]=z;
                }
            }
        }
        return false;
    }
    Int augment(int v,Int lim){
        if(v==dst)return lim;
        Int remains=lim;
        for(int b=0;b<words;b++){
            Word x=active[v*words+b];
            while(x){
                int z=64*b+countr_zero(x);x&=x-1;
                if(depth[z]!=depth[v]+1)continue;
                Int c=cap[v*n+z];
                Int moved=augment(z,min(c,remains));
                if(moved){
                    assign(v,z,c-moved);
                    assign(z,v,cap[z*n+v]+moved);
                    remains-=moved;
                    if(!remains)return lim;
                }
            }
        }
        depth[v]=-1;
        return lim-remains;
    }
    bool sufficient(){
        while(sent<required && levels()){
            Int f=augment(src,required-sent);
            require(f>0,"residual inconsistency");
            sent+=f;
        }
        return sent>=required;
    }
};

struct Replay {
    int n,N;
    Vec g,w;
    vector<Vec> aut;
    Network net;
    istream &tree;
    long long nodes=0;
    explicit Replay(int n,int m,istream &stream):n(n),N(1<<n),g(m),w(n),net(N),tree(stream){
        Vec in(N),deg(n);
        int support=0;
        for(int &x:g){
            require(bool(cin>>x)&&x>=0&&x<N&&popcount(unsigned(x))==4&&!in[x],"invalid block");
            support|=x;in[x]=1;
            for(int i=0;i<n;i++)deg[i]+=(x>>i)&1;
        }
        Int sum=0;
        for(int i=0;i<n;i++){
            require(bool(cin>>w[i])&&w[i]>=0&&w[i]<=1000000&&(!w[i]||((support>>i)&1)),"weight");
            sum+=w[i];
        }
        cin>>ws;require(sum>0 && cin.eof(),"zero weights or trailing input");
        for(int i=0;i<N;i++){
            Int cost=-sum;
            for(int j=0;j<n;j++)if((i>>j)&1)cost+=2*w[j];
            if(cost<0){net.required-=cost;net.assign(N,i,-cost,false);}
            if(cost>0)net.assign(i,N+1,cost,false);
        }
        for(int i=0;i<N;i++)for(int z:g)net.enforce(i,i|z);
        net.edits.clear();
        // Isolating by equal degree and weight only accelerates enumeration.
        // Every accepted permutation is checked on the complete generator set.
        Vec perm(n);iota(perm.begin(),perm.end(),0);
        do {
            bool ok=true;
            for(int j=0;j<n;j++)if(w[j]!=w[perm[j]]||deg[j]!=deg[perm[j]]){ok=false;break;}
            if(!ok)continue;
            for(int a:g){
                int b=0;
                for(int y=a;y;y&=y-1)b|=1<<perm[countr_zero(unsigned(y))];
                if(!in[b]){ok=false;break;}
            }
            if(!ok)continue;
            Vec p(N);
            for(int a=1;a<N;a++)p[a]=p[a&(a-1)] | (1<<perm[countr_zero(unsigned(a))]);
            aut.push_back(std::move(p));
            require(aut.size()<=8192,"oversized symmetry group");
        }while(next_permutation(perm.begin(),perm.end()));
        require(!aut.empty(),"identity missing");
    }
    void visit(const Vec& group,int level){
        int token;
        require(level<=N && bool(tree>>token)&&token>=0&&token<=N,"malformed certificate");
        ++nodes;
        bool proved=net.sufficient();
        if(!token){require(proved,"insufficient cut at leaf");return;}
        int a=token-1;
        size_t checkpoint=net.edits.size();Int flow=net.sent;
        Vec stabilizer;
        for(int i:group)if(aut[i][a]==a)stabilizer.push_back(i);
        net.enforce(N,a);
        for(int b=0;b<N;b++)net.enforce(b,a|b);
        visit(stabilizer,level+1);
        net.restore(checkpoint,flow);
        // group is the full pointwise stabilizer of all inclusions on
        // the path. Every earlier excluded orbit is invariant under it.
        for(int i:group)net.enforce(aut[i][a],N+1);
        visit(group,level+1);
        net.restore(checkpoint,flow);
    }
    void check(){
        Vec group(aut.size());iota(group.begin(),group.end(),0);
        visit(group,0);
        tree>>ws;require(tree.eof(),"trailing tree data");
        cout<<"PASS "<<nodes<<" nodes, "<<aut.size()<<" symmetries\n";
    }
};
int main(int argc,char**argv){
    try {
        require(argc==2,"expected tree filename");
        ifstream stream(argv[1]);int n,m;
        require(stream && (cin>>n>>m) && n>=4&&n<=10&&m>=1&&m<=210,"header or tree file");
        Replay(n,m,stream).check();
    }catch(const exception &e){cerr<<e.what()<<'\n';return 1;}
}
