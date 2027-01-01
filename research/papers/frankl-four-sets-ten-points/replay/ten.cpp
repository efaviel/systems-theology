// Exhaustive minimum-degree augmentation under hereditary deletion constraints.
// C++20 on native Windows. No external libraries.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Fam=vector<int>;
U binom[71][14];
int ord[1024];
vector<Fam> readfile(const string& name,int n) {
  ifstream f(name);
  if(!f)throw runtime_error(name);
  vector<Fam> rows;
  int m;
  while(f>>m) {
    Fam r(m);
    for(int& e:r) if(!(f>>e) || e<=0 || e>=(1<<n) || popcount((unsigned)e)!=4) throw runtime_error("bad input");
    sort(r.begin(),r.end());
    if(adjacent_find(r.begin(),r.end())!=r.end())throw runtime_error("duplicate edge");
    rows.push_back(r);
  }
  return rows;
}
// Zero means empty. Full keys, linear probing, no false positives or negatives.
struct Table{
  static constexpr size_t M=(1<<21)-1;
  U keys[M+1]{};
  size_t used=0;
  U* find(U key){
    size_t h=(key*11400714819323198485ULL)>>(64-21);
    while(keys[h] && keys[h]!=key)h=(h+1)&M;
    return keys+h;
  }
  bool add(U key){
    U* p=find(key);
    if(*p)return false;
    *p=key;
    if(++used>M*3/4)throw runtime_error("table full");
    return true;
  }
} tables[2];
U key(U rank,int m){return (rank<<4)+m;}
vector<Fam> catalog[2];
void init(){
  for(int i=0,k=0;i<1024;i++)if(popcount((unsigned)i)==4)ord[i]=k++;
  for(int i=0;i<=70;i++){
    binom[i][0]=1;
    for(int j=1;j<=min(i,13);j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];
  }
  for(int n:{7,8}){
    catalog[n-7]=readfile("ten_input"+to_string(n)+".txt",n);
    auto& table=tables[n-7];
    vector<int> p(n);
    iota(p.begin(),p.end(),0);
    array<int,12> counts{};
    do {
      int perm[256]={};
      for(int e=1;e<(1<<n);e++)perm[e]=perm[e&(e-1)]|(1<<p[countr_zero((unsigned)e)]);
      for(auto& f:catalog[n-7]){
        int idx[12],m=0;
        for(int e:f)idx[m++]=ord[perm[e]];
        sort(idx,idx+m);
        U r=0;
        for(int i=0;i<m;i++)r+=binom[idx[i]][i+1];
        counts[m]+=table.add(key(r,m));
      }
    }while(next_permutation(p.begin(),p.end()));
    cout<<"labelled n="<<n;
    for(int i=1;i<12;i++)if(counts[i])cout<<" "<<i<<"="<<counts[i];
    cout<<endl;
    if(n==7 ? table.used!=665021 : counts[9]!=389480 || counts[10]!=68460 || counts[11]!=10080)
      throw runtime_error("catalog mismatch");
  }
}
// Canonical representative. Group points by sorted rows of the codegree matrix,
// diagonal entries being degrees. Exhaust all permutations of tied points.
Fam canon(const Fam& f,int n) {
  array<array<int,10>,10> a{};
  vector<int> p(n);
  iota(p.begin(),p.end(),0);
  for(int e:f)for(int i=0;i<n;i++)if(e>>i&1)
    for(int j=0;j<n;j++)a[i][j]+=(e>>j)&1;
  for(int i=0;i<n;i++)sort(a[i].begin(),a[i].end());
  stable_sort(p.begin(),p.end(),[&](int x,int y){return a[x]<a[y];});
  vector<pair<int,int>> groups;
  for(int i=0,j;i<n;i=j){
    j=i+1;
    while(j<n && a[p[j]]==a[p[i]])j++;
    if(j-i>=2)groups.emplace_back(i,j);
  }
  Fam best,trial(f.size());
  auto rec=[&](auto& self,size_t g)->void{
    if(g<groups.size()){
      auto [l,h]=groups[g];
      do{self(self,g+1);}while(next_permutation(p.begin()+l,p.begin()+h));
    }else{
      int b[10];
      for(int i=0;i<n;i++)b[p[i]]=1<<i;
      for(size_t i=0;i<f.size();i++){
        int v=0;
        for(unsigned j=f[i];j;j&=j-1)v|=b[countr_zero(j)];
        trial[i]=v;
      }
      sort(trial.begin(),trial.end());
      if(best.empty()||trial<best)best=trial;
    }
  };
  rec(rec,0);
  return best;
}
struct Restrict{int id,kind,idx;};
struct State{U rank=0;int m=0;};
struct Search {
  int n,m,d,upper;
  vector<Restrict> updates[1024];
  int num=0;
  Fam options,chosen;
  int deg[10]{};
  set<Fam> found;
  U nodes=0,tries=0,leaves=0,bases=0;
  State st[140]{};
  Search(int n,int m):n(n),m(m){
    const int high=1<<(n-1);
    // Only restrictions containing the newly added point can change.
    for(int size:{8,7,9})if(size<n){
      for(int r=high;r<2*high;r++)if(popcount((unsigned)r)==size){
        for(int e=0;e<2*high;e++)if(popcount((unsigned)e)==4 && (e&r)==e){
          int v=0,j=0;
          for(int i=0;i<n;i++)if(r>>i&1)v|=((e>>i)&1)<<j++;
          updates[e].push_back({num,size-7,ord[v]});
        }
        num++;
      }
    }
    for(int e=high;e<2*high;e++)if(popcount((unsigned)e)==4)options.push_back(e);
    if(num>140)throw runtime_error("overflow");
  }
  // Every projection of the increasing edge order is increasing. This makes
  // the combinadic rank of each restricted family incremental.
  bool valid(int e){
    tries++;
    for(auto t:updates[e]){
      auto a=st[t.id];
      int k=a.m+1;
      if(t.kind==2){
        if(k>=16)return false;
      }else if(t.kind==1){
        if(k>=12 || (k>=9 && !*tables[1].find(key(a.rank+binom[t.idx][k],k))))return false;
      }else{
        if(k>=10 || (k>=4 && !*tables[0].find(key(a.rank+binom[t.idx][k],k))))return false;
      }
    }
    return true;
  }
  void push(int e){
    chosen.push_back(e);
    for(auto t:updates[e]){
      auto& a=st[t.id];
      ++a.m;
      if(t.kind!=2)a.rank+=binom[t.idx][a.m];
    }
    for(int i=0;i<n-1;i++)deg[i]+=e>>i&1;
  }
  void pop(int e){
    chosen.pop_back();
    for(auto t:updates[e]){
      auto& a=st[t.id];
      if(t.kind!=2)a.rank-=binom[t.idx][a.m];
      --a.m;
    }
    for(int i=0;i<n-1;i++)deg[i]-=e>>i&1;
  }
  void dfs(const int* src,int len,int left){
    nodes++;
    int need=0,mandatory=0,avoid=0;
    for(int i=0;i<n-1;i++){
      if(deg[i]+left<d || deg[i]>upper)return;
      if(deg[i]+left==d)mandatory|=1<<i;
      if(deg[i]==upper)avoid|=1<<i;
      need+=max(0,d-deg[i]);
    }
    if(need>3*left)return;
    if(!left){
      leaves++;
      auto row=canon(chosen,n);
      found.emplace(row);
      return;
    }
    int pool[84],k=0;
    for(int j=0;j<len;j++){
      int e=src[j];
      if((e&mandatory)==mandatory && !(e&avoid) && valid(e))pool[k++]=e;
    }
    if(k<left)return;
    for(int j=0;j<=k-left;j++){
      int e=pool[j];
      push(e);
      dfs(pool+j+1,k-j-1,left-1);
      pop(e);
    }
  }
  void base(const Fam& f){
    d=m-int(f.size());
    if(d<0 || d*n>4*m)return;
    upper=4*m-(n-1)*d;
    ++bases;
    for(int e:f){
      if(!valid(e))throw runtime_error("base already fails a restriction");
      push(e);
    }
    dfs(options.data(),int(options.size()),d);
    for(auto it=f.rbegin();it!=f.rend();it++)pop(*it);
  }
};
// A six-triple link on eight points. Each entry omits the pointed vertex.
using Six=array<int,6>;
const vector<Six> six_shapes={
  {88,168,176,200,208,224},{112,168,176,200,208,224},
  {148,168,176,200,208,224},{152,168,176,200,208,224},
  {161,194,196,200,208,224},{168,176,196,200,208,224},
  {176,194,196,200,208,224},{193,194,196,200,208,224}
};
int coeff(int x,int y){return (1<<popcount(unsigned(x&y)))-1;}
void require(bool good,const char* explanation){
  if(!good)throw runtime_error(explanation);
}
bool unit6(const Six& f){
  // A cycle in the graph of intersections of size <=1 supplies equal
  // masses on its vertices. Detect one by merging connected components.
  int rep[6]={0,1,2,3,4,5};
  for(int i=0;i<6;i++)for(int j=0;j<i;j++)if(coeff(f[i],f[j])<=1){
    int a=rep[i],b=rep[j];
    if(a==b)return true;
    for(int& u:rep)if(u==a)u=b;
  }
  // Find a feasible unit vector. Only an exactly checked vector can pass.
  using I=int64_t;
  I tab[36][7]{};
  int basis[35],var[6]={0,1,2,3,4,5},m=0;
  auto add=[&](int mask){
    for(int i=0;i<6;i++)tab[m][i]=coeff(mask,f[i]);
    tab[m][6]=popcount(unsigned(mask));
    basis[m]=6+m;
    m++;
  };
  for(int x:f)add(x);
  for(int x=1;x<256;x++)if(popcount(unsigned(x))==2)add(x);
  for(int j=0;j<6;j++)tab[m][j]=-1;
  I den=1;
  for(int iter=0;iter<100;iter++){
    if(tab[m][6]>=den){
      I p[6]{},sum=0;
      for(int i=0;i<m;i++)if(basis[i]<6)p[basis[i]]=tab[i][6];
      for(I a:p){if(a<0)return false;sum+=a;}
      if(!sum)return false;
      for(int s=1;s<256;s++){
        int size=popcount(unsigned(s));
        if(size!=2 && find(f.begin(),f.end(),s)==f.end())continue;
        I lhs=0;
        for(int j=0;j<6;j++)lhs+=p[j]*coeff(s,f[j]);
        if(lhs>size*sum)return false;
      }
      return true;
    }
    int c=0;
    for(int j=1;j<6;j++)if(tab[m][j]<tab[m][c])c=j;
    if(tab[m][c]>=0)return false;
    int r=-1;
    for(int i=0;i<m;i++)if(tab[i][c]>0){
      if(r<0 || pair{tab[i][6]*tab[r][c],basis[i]}<pair{tab[r][6]*tab[i][c],basis[r]})r=i;
    }
    if(r<0)return false;
    I pivot=tab[r][c];
    swap(basis[r],var[c]);
    for(int i=0;i<=m;i++)if(i!=r){
      I u=tab[i][c];
      for(int j=0;j<=6;j++){
        I v=j==c ? -u : (pivot*tab[i][j]-u*tab[r][j])/den;
        require(v>=-1000000000LL && v<=1000000000LL,"six-link arithmetic limit");
        tab[i][j]=v;
      }
    }
    tab[r][c]=den;
    den=pivot;
  }
  return false;
}
void check_six(){
  set<Six> retained;
  int p[8]={0,1,2,3,4,5,6,7};
  do{
    for(auto row:six_shapes){
      for(int& x:row){
        int z=0;
        for(int j=0;j<8;j++)if(x>>j&1)z|=1<<p[j];
        x=z;
      }
      sort(row.begin(),row.end());
      retained.insert(row);
    }
  }while(next_permutation(p,p+8));
  require(retained.count(Six{7,11,19,35,67,131}),"pair star missing");
  int checked=0,other=0;
  for(int b:{25,56}){
    Fam rest;
    for(int e=1;e<256;e++)if(popcount(unsigned(e))==3 && e!=7 && e!=b)rest.push_back(e);
    require(rest.size()==54,"triple count");
    for(int i=0;i<54;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)for(int l=0;l<k;l++){
      Six f={7,b,rest[l],rest[k],rest[j],rest[i]};
      checked++;
      if(unit6(f))continue;
      sort(f.begin(),f.end());
      require(retained.count(f),"missing six-link");
      other++;
    }
  }
  require(checked==632502,"six-link coverage");
  cout<<"six-link pair-normalized tests="<<checked<<" retained labelled tests="<<other<<" shapes="<<six_shapes.size()<<endl;
}
struct Pointed: Search {
  using Search::Search;
  struct Pattern{
    Fam rows;
    int occ[10]{};
    int twin[10]{};
  };
  vector<Pattern> shapes;
  U arranged=0;
  void prepare(int k){
    vector<Fam> all;
    if(n==9 && k==6){
      for(auto f:six_shapes){
        Fam row;
        for(int e:f)row.push_back(256|e);
        all.push_back(row);
      }
    }else if(n==10 && k==7){
      // Pair 7,8. Seven leaves, or six leaves and an exception.
      // A missing leaf either lies in the exception or does not.
      all={{897,898,900,904,912,928,960},
           {833,898,900,904,912,928,960},
           {864,898,900,904,912,928,960}};
    }else if(n==10 && k==8){
      all={{864,897,898,900,904,912,928,960}};
    }else throw runtime_error("unknown link shape");
    for(auto& L:all){
      Pattern pat;
      pat.rows=L;
      for(int i=0;i<n-1;i++){
        for(int e:L)pat.occ[i]+=e>>i&1;
        pat.twin[i]=-1;
        for(int j=0;j<i;j++){
          int pair=(1<<i)|(1<<j);
          Fam test=L;
          for(auto& e:test)if(popcount(unsigned(e&pair))==1)e^=pair;
          sort(test.begin(),test.end());
          if(test==L)pat.twin[i]=j;
        }
      }
      shapes.push_back(pat);
    }
  }
  int pos[10];
  void arrange(const Pattern& p,int j,unsigned used){
    if(j==n-1){
      ++arranged;
      int ext[10],k=0;
      for(int e:p.rows){
        int b=1<<(n-1);
        for(int i=0;i<n-1;i++)if(e>>i&1)b|=1<<pos[i];
        ext[k++]=b;
      }
      sort(ext,ext+k);
      int t=0;
      for(;t<k && valid(ext[t]);t++)push(ext[t]);
      if(t==k){
        ++leaves;
        found.insert(canon(chosen,n));
      }
      while(t)pop(ext[--t]);
      return;
    }
    int lo=p.twin[j]<0?0:pos[p.twin[j]]+1;
    for(int x=lo;x<n-1;x++)if(!(used>>x&1) && deg[x]+p.occ[j]>=d && deg[x]+p.occ[j]<=upper){
      pos[j]=x;
      arrange(p,j+1,used|(1<<x));
    }
  }
  void compute(const vector<Fam>& rows,int mind,int k){
    auto start=chrono::steady_clock::now();
    d=mind;
    upper=4*m-k-(n-2)*mind;
    prepare(k);
    for(auto& f:rows){
      if(m-int(f.size())!=k)throw runtime_error("wrong size");
      ++bases;
      for(int e:f){
        if(!valid(e))throw runtime_error("bad input row");
        push(e);
      }
      for(const auto& p:shapes)arrange(p,0,0);
      for(auto it=f.rbegin();it!=f.rend();it++)pop(*it);
    }
    cout<<"n="<<n<<" m="<<m<<" mind="<<d<<" k="<<k<<" bases="<<bases<<" patterns="<<shapes.size()<<" arrangements="<<arranged<<" tries="<<tries<<" leaves="<<leaves<<" distinct="<<found.size()<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
};
void last_case(const vector<Fam>& rows){
    Search s(10,20);
    s.d=7;
    s.upper=20;
    int matching=0;
    for(auto& f:rows){
      for(int e:f){
        if(!s.valid(e))throw runtime_error("invalid base");
        s.push(e);
      }
      // Star point v, ordered pair a,b, deleted leaf w (last label).
      for(int i=0;i<9;i++)if(5<=s.deg[i] && s.deg[i]<=7){
        int v=1<<i,common=511;
        for(int e:f)if(e&v)common&=e;
        for(int j=0;j<9;j++)if(j!=i && (common>>j&1))for(int l=0;l<9;l++)if(l!=j && l!=i){
          int a=1<<j,b=1<<l,t=v|a|b,num=0;
          for(int e:f)num+=((e&t)==t);
          if(num<5)continue;
          int oldextra=s.deg[i]-num;
          for(auto [stars,exception]:{pair{7,0},pair{7,1},pair{6,1}}){
            int newstar=stars-num,newextra=exception-oldextra;
            if(newstar<0||newstar>1||newextra<0||newextra>1)continue;
            int degv=stars+exception,mind=degv==7 ? 5:4;
            int dega=degv+mind,degb=stars+mind;
            s.upper=7+(80-49-degv-dega-degb);
            if(s.deg[j]+7<dega || s.deg[l]+7<degb)continue;
            ++matching;
            Fam allowed;
            for(int e:s.options)if(!(e&v) || (newstar && (e&t)==t) || (newextra && (e&t)==(v|a)))allowed.push_back(e);
            // Lower bounds at v,a,b. Any extra extensions retained here
            // only enlarge the set requiring individual certification.
            s.deg[i]-=degv-7;
            s.deg[j]-=dega-7;
            s.deg[l]-=degb-7;
            s.dfs(allowed.data(),int(allowed.size()),7);
            s.deg[i]+=degv-7;
            s.deg[j]+=dega-7;
            s.deg[l]+=degb-7;
          }
        }
      }
      for(auto it=f.rbegin();it!=f.rend();it++)s.pop(*it);
    }
    cout<<"n=10 m=20 d=7 bases="<<rows.size()<<" matching="<<matching<<" nodes="<<s.nodes<<" tries="<<s.tries<<" leaves="<<s.leaves<<" distinct="<<s.found.size()<<endl;
    require(s.found.empty(),"last case survivors");
}
// Sectioned positive certificates with masses in increasing vertex, edge order.
vector<Fam> discard(ifstream& in,const set<Fam>& rows,int n,int expected){
  int count;
  require(bool(in>>count) && count==expected,"wrong section count");
  auto remaining=rows;
  auto field=[&](int hi){
    int a;
    require(bool(in>>a) && a>=0 && a<=hi,"invalid certificate field");
    return a;
  };
  for(int t=0;t<count;t++){
    Fam f(field(20));
    for(int& x:f)x=field((1<<n)-1);
    require(remaining.erase(f)==1,"positive certificate does not match generated family");
    int w[10]{},cost[1024]{};
    for(int i=0;i<n;i++){
      w[i]=field(1000000);
      require(w[i]>0,"zero point weight");
    }
    for(int s=1;s<(1<<n);s++)cost[s]=cost[s&(s-1)]+w[countr_zero(unsigned(s))];
    for(int i=0;i<n;i++){
      Fam link,p;
      int64_t total=0;
      for(int x:f)if(x>>i&1){
        link.push_back(x^(1<<i));
        p.push_back(field(1000000));
        total+=p.back();
      }
      require(total>0,"zero mass");
      for(int s=0;s<(1<<n);s++)if(!(s>>i&1)){
        int64_t lhs=0;
        bool allowed=true;
        for(size_t j=0;j<link.size();j++){
          if((link[j]&s)==link[j] && s!=link[j]){allowed=false;break;}
          lhs+=p[j]*coeff(s,link[j]);
        }
        if(allowed)require(lhs*w[i]<=total*cost[s],"allocation failed");
      }
    }
  }
  cout<<"certified n="<<n<<" generated="<<rows.size()<<" FC="<<count<<" retained="<<remaining.size()<<endl;
  return vector<Fam>(remaining.begin(),remaining.end());
}
bool marked(const Fam& f){
  for(int i=0;i<9;i++){
    int v=1<<i,common=511,d=0;
    for(int e:f)if(e&v){common&=e;d++;}
    if(d<5 || d>7)continue;
    for(int j=0;j<9;j++)if(j!=i && (common>>j&1))
      for(int l=0;l<9;l++)if(l!=j && l!=i){
        int t=v|(1<<j)|(1<<l),size=0;
        for(int e:f)size+=((e&t)==t);
        if(size>=5 && size<=6 && d-size<=1)return true;
      }
  }
  return false;
}
vector<Fam> plain(int n,int m,const vector<Fam>& rows,int expected){
  Search s(n,m);
  for(auto& f:rows)s.base(f);
  cout<<"n="<<n<<" m="<<m<<" bases="<<s.bases<<" nodes="<<s.nodes<<" leaves="<<s.leaves<<" distinct="<<s.found.size()<<endl;
  require(s.found.size()==size_t(expected),"unexpected orbit count");
  return vector<Fam>(s.found.begin(),s.found.end());
}
set<Fam> pointed(int n,int m,const vector<Fam>& rows,int d,int k,int expected){
  Pointed s(n,m);
  s.compute(rows,d,k);
  require(s.found.size()==size_t(expected),"unexpected pointed orbit count");
  return s.found;
}
set<Fam> as_set(const vector<Fam>& rows){
  return set<Fam>(rows.begin(),rows.end());
}
int main(){
  try{
    init();
    check_six();
    ifstream cert("positive.txt");
    require(bool(cert),"missing certificates");
    auto eight=plain(8,8,catalog[0],63608);
    plain(9,16,catalog[1],0);
    auto b15=plain(9,15,catalog[1],14);
    auto b14=plain(9,14,catalog[1],419);
    auto b13=plain(9,13,catalog[1],38541);
    auto b12=plain(9,12,catalog[1],49463);
    auto t5=plain(10,20,b15,81);
    require(discard(cert,as_set(t5),10,81).empty(),"minimum degree five");
    auto extra=pointed(9,14,eight,6,6,1389);
    require(discard(cert,extra,9,1389).empty(),"nine-point high minimum");
    auto left14=discard(cert,as_set(b14),9,414);
    auto t6=plain(10,20,left14,4);
    require(discard(cert,as_set(t6),10,4).empty(),"minimum degree six");
    pointed(10,20,b13,7,7,0);
    pointed(10,20,b12,7,8,0);
    set<Fam> stars;
    for(auto& f:b13)if(marked(f))stars.insert(f);
    require(stars.size()==8315,"marked bases");
    auto left13=discard(cert,stars,9,8280);
    last_case(left13);
    string trailing;
    require(!(cert>>trailing),"trailing certificate");
    cout<<"PASS: no non-FC 20-set family on 10 labels under the stated inputs."<<endl;
  }catch(const exception& ex){cerr<<ex.what()<<endl;return 1;}
}
