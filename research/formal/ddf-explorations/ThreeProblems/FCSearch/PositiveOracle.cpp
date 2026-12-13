#include "../FCExact/Catalogue.hpp"
#include <sstream>
struct Pat {int n; F a;};
struct Entry {int pat; Vert map;};
vector<Pat> pats;
map<pair<int,F>,int> byclass;
int compact(const F &a) { int m=0; for(int v:a)m|=v; return m; }
F restring(int n,const F &a,int set) {
    F res;
    for(int b:a) if((b&set)==b)res.push_back(strip(b,((1<<n)-1)^set));
    return res;
}
void add(int n,F g){
    int support=compact(g);
    F co=restring(n,g,support);
    int r=pc(support);
    auto key=make_pair(r,canon(r,co));
    if(byclass.count(key))return;
    byclass[key]=int(pats.size());pats.push_back({n,g});
}
F four;
int tocode(int b){return ix[b];}
W code(const F &g) {W x=0; for(int m:g) x|=W(1)<<ix[m];return x;}
int sigcount=0;
bool first_image(const Pat&src,int ambient,const F &dst, Vert &p) {
    F ord(src.n);iota(ord.begin(),ord.end(),0);
    auto deg=[&](int i) {int n=0;for(int a:src.a)n+=a>>i&1;return n;};
    stable_sort(ord.begin(),ord.end(),[&](int i,int j){return deg(i)>deg(j);});
    vector<W> tgt(ambient);
    for(int i=0;i<ambient;i++) for(int j=0;j<(int)dst.size();j++)if(dst[j]>>i&1)tgt[i]|=W(1)<<j;
    vector<U> bit(src.n);for(int k=0;k<src.n;k++)for(int j=0;j<(int)src.a.size();j++)if(src.a[j]>>ord[k]&1)bit[k]|=U(1)<<j;
    struct Bucket {U s;W t;};
    array<array<Bucket,35>,11> row{};
    row[0][0]={(U(1)<<src.a.size())-1,(W(1)<<dst.size())-1};
    auto go=[&](auto&& self,int depth,int used,int cnt)->bool{
        if(depth==src.n)return true;
        for(int x=0;x<ambient;x++)if(!(used>>x&1)){
            int len=0;bool ok=true;
            for(int j=0;j<cnt;j++){
                Bucket b=row[depth][j];
                U s1=b.s&bit[depth],s0=b.s&~bit[depth];
                W t1=b.t&tgt[x],t0=b.t&~tgt[x];
                if(__builtin_popcountll(s1)>pc(t1)||__builtin_popcountll(s0)>pc(t0)){ok=false;break;}
                if(s1)row[depth+1][len++]={s1,t1};
                if(s0)row[depth+1][len++]={s0,t0};
            }
            if(ok){p[ord[depth]]=x;if(self(self,depth+1,used|1<<x,len))return true;}
        }
        return false;
    };
    return go(go,0,0,1);
}
optional<Entry> exact(int n,const F&f){
    if(f.size()<5)return {};
    int supp=compact(f); F co=restring(n,f,supp);
    int r=pc(supp); auto it=byclass.find({r,canon(r,co)});
    if(it==byclass.end())return {};
    Vert v{};
    if(!first_image(pats[it->second],n,f,v))return {}; // padding of isolated coordinates
    return Entry{it->second,v};
}
map<pair<int,F>,optional<Entry>> memo;
optional<Entry> find_small(int n, const F&f){
    if(f.size()<5)return {};
    auto key=make_pair(n,f);
    auto it=memo.find(key);if(it!=memo.end())return it->second;
    auto result=exact(n,f);
    if(!result && f.size()>5){
        for(int i=0;i<(int)f.size();i++){
            F g=f;g.erase(g.begin()+i);
            result=find_small(n,g);
            if(result)break;
        }
    }
    memo.emplace(key,result);return result;
}
bool find_in(const F &a,Entry &out){
    for(int r=7;r<=8;r++){
        for(int set=1;set<1024;set++)if(pc(set)==r){
            F f=restring(10,a,set);
            int size=f.size();if(size<5)continue;
            W z=code(f);
            if(r==7? test7(z) : test8(z)&&small(z,size,70))continue;
            if(auto c=find_small(r,f)) {
                out=*c;
                Vert lifts{};int used=0;
                for(int i=0;i<10;i++)if(set>>i&1)lifts[used++]=i;
                for(int i=0;i<pats[out.pat].n;i++)out.map[i]=lifts[out.map[i]];
                return true;
            }
        }
    }
    for(int j=int(pats.size())-1;j>=0&&pats[j].n==9;j--){
       if(a.size()<pats[j].a.size())continue;
       if(first_image(pats[j],10,a,out.map)){out.pat=j;return true;}
    }
    return false;
}
int main(int argc,char **argv) {
    if(argc!=2) return 1;
    init(10);
    for(string file:{"foundation.jobs", "supplement.jobs"}){
        ifstream input(file);string line;
        if(!input)throw runtime_error("Missing "+file);
        while(getline(input,line)){
            istringstream t(line);int n,m;t>>n>>m;F blocks(m);
            for(int &a:blocks)t>>a;
            add(n,blocks);
        }
    }
    ifstream nine(argv[1]);string l;
    while(getline(nine,l)){istringstream t(l); int n,q,x;t>>n;
        for(int i=0;i<n;i++)t>>x;t>>q;F g(q);for(int&a:g)t>>a;add(n,g);}
    cerr<<pats.size()<<" patterns"<<endl;
    int m;
    while(cin>>m){
        F g(m);for(int&a:g)cin>>a;sort(g.begin(),g.end());
        Entry e;
        if(find_in(g,e)){
            auto&s=pats[e.pat];
            cout<<s.n<<' '<<s.a.size();for(int a:s.a)cout<<' '<<a;
            for(int i=0;i<s.n;i++)cout<<' '<<e.map[i];cout<<'\n';
        }else cout<<"0\n";
    }
}


