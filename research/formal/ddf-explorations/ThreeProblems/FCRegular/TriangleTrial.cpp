#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include "TriangleCertificate.h"

using U = uint64_t;
using I = uint32_t;
using Row = std::array<int,12>;
using Grid = std::array<I,72>;

static U mix(U x){
 x+=0x9e3779b97f4a7c15ULL;
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;
 return x^(x>>31);
}
struct Keys{
 std::vector<U> keys;std::vector<I> ids;I used=0;size_t mask;
 explicit Keys(size_t exp):keys(size_t(1)<<exp),ids(size_t(1)<<exp),mask(keys.size()-1){}
 I id(U key){
  size_t k=mix(key)&mask;
  while(ids[k] && keys[k]!=key)k=(k+1)&mask;
  if(!ids[k]){if(3*size_t(used)>2*mask)throw std::runtime_error("color table full");keys[k]=key;ids[k]=++used;}
  return ids[k];
 }
};
int entry(int i,int j){return 8*i+j-(j>i);}
int pairIndex(int i,int j){return i*(i-1)/2+j;}
int bit(int x,int u){return x>>u&1;}
int count(int x){return std::popcount(unsigned(x));}
struct Shape{
 int deg[9]={},col[9]={},cd[9][9]={};
 explicit Shape(const Row& r){
  std::array<U,8> seen{};
  for(int m:r){
    if(m<0 || m>=512 || count(m)!=4)throw std::runtime_error("invalid nine-point block");
    const U flag=U(1)<<(m%64);
    if(seen[m/64]&flag)throw std::runtime_error("repeated nine-point block");
    seen[m/64]|=flag;
  }
  for(int k=0;k<12;k++)for(int i=0;i<9;i++)if(bit(r[k],i))col[i]|=1<<k;
  for(int i=0;i<9;i++){deg[i]=count(col[i]);for(int j=0;j<9;j++)cd[i][j]=count(col[i]&col[j]);}
 }
 bool admissible(int cap)const{
  for(int i=0;i<9;++i){
   if(deg[i]<8-cap || deg[i]>8)return false;
   for(int j=0;j<i;++j)if(cd[i][j]>cap)return false;
  }
  return true;
 }
};
bool iso(const Row& src,const Shape& a,const Row& target,const Shape& b){
 int p[9];int poss[9]={};
 for(int i=0;i<9;i++){
  for(int j=0;j<9;j++)if(a.deg[i]==b.deg[j])poss[i]|=1<<j;
  if(!poss[i])return false;
 }
 auto fn=[&](auto& rec,int u,int used)->bool{
  if(u==9){
   Row mapped;
   for(int k=0;k<12;k++){int m=0;for(int i=0;i<9;i++)m|=bit(src[k],i)<<p[i];mapped[k]=m;}
   std::sort(mapped.begin(),mapped.end());
   return mapped==target;
  }
  for(int avail=poss[u]&~used;avail;avail&=avail-1){
   int j=std::countr_zero(unsigned(avail));bool ok=true;
   for(int i=0;i<u;i++)if(a.cd[u][i]!=b.cd[j][p[i]]){ok=false;break;}
   if(ok){p[u]=j;if(rec(rec,u+1,used|(1<<j)))return true;}
  }
  return false;
 };
 return fn(fn,0,0);
}
int quotient(const char* input,const char* output){
 std::ifstream src(input);std::ofstream dest(output);
 if(!src||!dest)throw std::runtime_error("quotient files unavailable");
 std::unordered_map<U,std::vector<std::pair<Row,Shape>>> groups;
 int classes=0;
 for(int n;src>>n;){
   if(n!=12)throw std::runtime_error("expected twelve blocks");
   Row a;for(int& x:a)if(!(src>>x))throw std::runtime_error("truncated input row");
   std::sort(a.begin(),a.end());Shape s(a);
   U tag[9],key=0;
   for(int i=0;i<9;i++){
     U f=mix(s.deg[i]+100);
     for(int j=0;j<9;j++)f+=mix(9*s.deg[j]+s.cd[i][j]);
     tag[i]=mix(f);key+=tag[i];
   }
   for(int b:a){U z=0;for(int i=0;i<9;i++)if(b>>i&1)z+=tag[i];key+=mix(z);}
   auto& bin=groups[key];bool known=false;
   for(auto& [b,t]:bin)if(iso(a,s,b,t)){known=true;break;}
   if(!known){
     bin.emplace_back(a,s);dest<<12;for(int x:a)dest<<' '<<x;dest<<'\n';classes++;
   }
 }
 if(!dest)throw std::runtime_error("quotient output failed");
 std::cout<<classes<<" exact classes, "<<groups.size()<<" invariant buckets"<<std::endl;
 return 0;
}
U extremalPairs(const Row& row,const Shape& shape,int mode){
 if(!mode)return (U(1)<<36)-1;
 U chosen=0,best=~U(0);
 for(int i=1;i<9;i++)for(int j=0;j<i;j++){
   const int remaining=(~(shape.col[i]|shape.col[j]))&4095;
   const int blocks=count(remaining);
   U label=0;
   if(mode==1)label=blocks;
   else if(mode==2)label=12-blocks;
   else{
     U vertex[9]={};
     label=mix(32+blocks);
     for(int u=0;u<9;u++)if(u!=i&&u!=j){
       vertex[u]=mix(count(shape.col[u]&remaining));
       label+=vertex[u];
     }
     for(int k=remaining;k;k&=k-1){
       U w=0;
       for(int v=row[std::countr_zero(unsigned(k))];v;v&=v-1)w+=vertex[std::countr_zero(unsigned(v))];
       label+=mix(w);
     }
     label=mix(label+U(mode)*0x12345);
     if(mode==4)label=(label>>4)|(U(12-blocks)<<60);
     if(mode==5)label=(label>>4)|(U(blocks)<<60);
   }
   if(label<best){best=label;chosen=0;}
   if(label==best)chosen|=U(1)<<pairIndex(i,j);
 }
 return chosen;
}
Grid grid(const Row& a,const Shape& s,Keys& keys,int level){
 static std::array<U,224> tags=[](){std::array<U,224> z{};for(int i=0;i<224;i++)z[i]=mix(i);return z;}();
 Grid g;int q[9],ds[9]; U h[9];int cols[8][4];
 for(int i=0;i<9;++i){
  int m=0;
  for(int z:a)if(!bit(z,i)){
   int l=0;for(int w=z;w;w&=w-1)cols[m][l++]=std::countr_zero(unsigned(w));
   ++m;
  }
  for(int u=0;u<9;u++){q[u]=s.col[u]&~s.col[i];ds[u]=count(q[u]);}
  for(int j=0;j<9;j++)if(i!=j){
   U z=mix(1024+ds[j]);
   for(int u=0;u<9;u++)if(u!=i){
    int t=2*(9*ds[u]+count(q[u]&q[j]))+(u==j);
    h[u]=tags[t];z+=h[u];
   }
   if(level>=2)for(int k=0;k<m;k++)z+=mix(h[cols[k][0]]+h[cols[k][1]]+h[cols[k][2]]+h[cols[k][3]]);
   g[entry(i,j)]=keys.id(z);
  }
 }
 return g;
}
int main(int argc,char**argv){
 if(argc==4 && std::string(argv[1])=="--quotient")return quotient(argv[2],argv[3]);
 std::string candidateFile="../FCSearch/.build/o9_12.txt";
 std::string extraFile;
 while(argc>=3){
   const std::string flag=argv[1];
   if(flag=="--input")candidateFile=argv[2];
   else if(flag=="--positive")extraFile=argv[2];
   else break;
   argv+=2;argc-=2;
 }
 if(argc<2)return 2;
 int cap=std::stoi(argv[1]);int limit=argc>2?std::stoi(argv[2]):0;int level=argc>3?std::stoi(argv[3]):2;
 int mode=argc>4?std::stoi(argv[4]):0;
 bool compact=argc>5 && std::stoi(argv[5])!=0;
 const bool hasFile=argc>6;
 const bool replay=hasFile && argc>7 && std::string(argv[7])=="replay";
 const bool exportLayer=replay && argc>9;
 const int chosenLayer=exportLayer?std::stoi(argv[8]):-1;
 std::ofstream layerOut;
 if(exportLayer){
   layerOut.open(argv[9]);
   if(!layerOut)throw std::runtime_error("layer export failed");
 }
 if(hasFile && (!compact || mode || limit))throw std::runtime_error("certificates require all rows and all pairs");
 std::ifstream proofIn;
 std::ofstream proofOut;
 if(hasFile){
   if(replay)proofIn.open(argv[6],std::ios::binary);
   else proofOut.open(argv[6],std::ios::binary);
   if((replay&&!proofIn)||(!replay&&!proofOut))throw std::runtime_error("certificate open failed");
 }
 std::ifstream in(candidateFile),fin("../FCDual/Weights9.txt");
 if(!in||!fin)return 1;
 std::vector<std::pair<Row,Shape>> positives;
 int ar;while(fin>>ar){int d;for(int i=0;i<9;i++)fin>>d;fin>>d;Row r{};
  for(int i=0,t;i<d;i++){fin>>t;if(d==12)r[i]=t;}
  if(d==12){std::sort(r.begin(),r.end());positives.emplace_back(r,Shape(r));}}
 if(!extraFile.empty()){
   std::ifstream extras(extraFile);if(!extras)throw std::runtime_error("positive input unavailable");
   int n;while(extras>>n){
     if(n!=12)throw std::runtime_error("expected positive twelve-block row");
     Row r;for(int& x:r)if(!(extras>>x))throw std::runtime_error("truncated positive row");
     std::sort(r.begin(),r.end());positives.emplace_back(r,Shape(r));
   }
 }
 std::vector<Grid> grids;std::vector<int> indices;std::vector<U> selected;I colors;
 std::vector<Row> originals;std::vector<U> colorValues;
 auto start=std::chrono::steady_clock::now();
 auto secs=[&](){return std::chrono::duration_cast<std::chrono::seconds>(std::chrono::steady_clock::now()-start).count();};
 {
  Keys keys((cap==3 || limit)?21:25);
  int num=0,n,screened=0,removed=0;Row a;
  while(in>>n){if(n!=12)return 3;for(int& t:a)in>>t;++num;
   Shape s(a);if(!s.admissible(cap))continue;
   ++screened;bool bad=false;for(auto&[p,b]:positives)if(iso(a,s,p,b)){bad=true;break;}
   if(bad){++removed;continue;}
   indices.push_back(num-1);grids.push_back(grid(a,s,keys,level));
   if(exportLayer)originals.push_back(a);
   selected.push_back(extremalPairs(a,s,mode));
   if(limit && (int)grids.size()>=limit)break;
   if(grids.size()%100000==0)std::cerr<<"rows "<<grids.size()<<" colors "<<keys.used<<" seconds "<<secs()<<std::endl;
  }
  colors=keys.used+1;
  if(exportLayer){
    colorValues.resize(colors);
    for(size_t k=0;k<keys.ids.size();k++)if(keys.ids[k])colorValues[keys.ids[k]]=keys.keys[k];
  }
  std::cout<<"computing "<<grids.size()<<" candidates, "<<removed<<" positives, "<<colors<<" colors, "<<secs()<<" sec"<<std::endl;
 }
 std::vector<int> active(grids.size());for(int i=0;i<(int)active.size();i++)active[i]=i;
 if(hasFile){
   for(I field:{I(20261207),I(cap),I(level),I(grids.size()),colors}){
     if(replay){
       if(triangle_certificate::get(proofIn)!=field)throw std::runtime_error("certificate header mismatch");
     }else triangle_certificate::put(proofOut,field);
   }
 }
 for(int round=0;!active.empty();round++){
  if(replay){
    auto table=triangle_certificate::readTable(proofIn,colors);
    if(triangle_certificate::get(proofIn)!=active.size())throw std::runtime_error("certificate layer mismatch");
    std::vector<int> next;
    for(int k:active){
      const int witness=proofIn.get();
      if(witness<0||witness>36)throw std::runtime_error("invalid witness");
      const auto& g=grids[k];
      if(round==chosenLayer){
        layerOut<<witness;
        for(int a:originals[k])layerOut<<' '<<a;
        for(I t:g)layerOut<<' '<<colorValues[t];
        layerOut<<'\n';
      }
      for(int i=1;i<9;i++)for(int j=0;j<i;j++){
        I a=g[entry(i,j)],b=g[entry(j,i)];
        if(!table[a].accepts(b)||!table[b].accepts(a))throw std::runtime_error("missing active arc");
        if(witness==1+pairIndex(i,j) && !triangle_certificate::separates(table[a],table[b]))
          throw std::runtime_error("witness neighborhoods meet");
      }
      if(witness==0)next.push_back(k);
    }
    std::cout<<"verified round "<<round<<" active "<<active.size()<<" -> "<<next.size()<<" seconds "<<secs()<<std::endl;
    if(next.size()==active.size())throw std::runtime_error("incomplete chart");
    active.swap(next);
    continue;
  }
  std::vector<U> edges;edges.reserve(active.size()*72);
  for(int k:active){const auto&g=grids[k];for(int i=1;i<9;i++)for(int j=0;j<i;j++)
    if(selected[k]>>pairIndex(i,j)&1){
      edges.push_back((U(g[entry(i,j)])<<32)|g[entry(j,i)]);
      edges.push_back((U(g[entry(j,i)])<<32)|g[entry(i,j)]);
    }}
  std::sort(edges.begin(),edges.end());edges.erase(std::unique(edges.begin(),edges.end()),edges.end());
  std::vector<I> pos(colors+1),to;to.reserve(edges.size());
  for(U e:edges){++pos[(e>>32)+1];to.push_back(I(e));}
  for(I i=1;i<=colors;i++)pos[i]+=pos[i-1];
  std::vector<U>().swap(edges);
  auto hasCommon=[&](I a,I b){
   auto va=to.begin()+pos[a],ea=to.begin()+pos[a+1],vb=to.begin()+pos[b],eb=to.begin()+pos[b+1];
   if(ea-va>eb-vb){std::swap(va,vb);std::swap(ea,eb);}
   if((ea-va)*8 < eb-vb){for(;va!=ea;va++)if(std::binary_search(vb,eb,*va))return true;}
   else{while(va!=ea && vb!=eb){if(*va<*vb)++va;else if(*vb<*va)++vb;else return true;}}
   return false;
  };
  std::vector<int> next;
  std::vector<char> used(colors),positive(colors);
  std::vector<U> witnesses;
  std::vector<char> rowWitness;
  for(int k:active){
   const auto&g=grids[k];I cost=~I(0),left=0,right=0;char witness=0;
   for(int i=1;i<9 && cost;i++)for(int j=0;j<i;j++){
    if(!(selected[k]>>pairIndex(i,j)&1))continue;
    I a=g[entry(i,j)],b=g[entry(j,i)];
    I penalty=(used[a]?0:pos[a+1]-pos[a])+(used[b]?0:pos[b+1]-pos[b]);
    if(penalty>=cost || hasCommon(a,b))continue;
    left=a;right=b;cost=compact?penalty:0;witness=1+pairIndex(i,j);
    if(!cost)break;
   }
   if(hasFile)rowWitness.push_back(witness);
   if(!left){next.push_back(k);continue;}
   if(compact){
     used[left]=used[right]=1;
     if(std::pair(pos[right+1]-pos[right],right)<std::pair(pos[left+1]-pos[left],left))std::swap(left,right);
     positive[left]=1;
     witnesses.push_back((U(left)<<32)|right);
   }
  }
  if(compact){
    std::sort(witnesses.begin(),witnesses.end());
    witnesses.erase(std::unique(witnesses.begin(),witnesses.end()),witnesses.end());
    std::vector<std::vector<I>> partners(colors);
    std::vector<triangle_certificate::Neighbors> table(hasFile?colors:0);
    for(U e:witnesses)partners[I(e)].push_back(e>>32);
    U original=0,entries=0;I marked=0;std::vector<I> stamp(colors,~I(0));
    for(I a=0;a<colors;a++)if(used[a]){
      I degree=pos[a+1]-pos[a];original+=degree;marked++;
      if(positive[a]){
        entries+=degree;
        if(hasFile){table[a].forbidden=false;table[a].terms.assign(to.begin()+pos[a],to.begin()+pos[a+1]);}
        continue;
      }
      I forbidden=0;
      std::vector<I> excluded;
      for(I b:partners[a])for(I j=pos[b];j<pos[b+1];j++){
        I t=to[j];
        if(stamp[t]!=a){stamp[t]=a;forbidden++;if(hasFile)excluded.push_back(t);}
      }
      entries+=std::min(forbidden,degree);
      if(hasFile){
        if(forbidden<degree){std::sort(excluded.begin(),excluded.end());table[a].terms.swap(excluded);}
        else{table[a].forbidden=false;table[a].terms.assign(to.begin()+pos[a],to.begin()+pos[a+1]);}
      }
    }
    std::cout<<"certificate marked "<<marked<<" witnesses "<<witnesses.size()
       <<" positive arcs "<<original<<" signed entries "<<entries<<std::endl;
    if(hasFile){
      triangle_certificate::writeTable(proofOut,table);
      triangle_certificate::put(proofOut,I(rowWitness.size()));
      proofOut.write(rowWitness.data(),rowWitness.size());
    }
  }
  std::cout<<"round "<<round<<" arcs "<<to.size()<<" active "<<active.size()<<" -> "<<next.size()<<" seconds "<<secs()<<std::endl;
  if(active.size()==next.size()){
    if(next.size()<=1000){for(int k:next)std::cout<<indices[k]<<' ';std::cout<<std::endl;}
    return 4;
  }
  active.swap(next);
 }
 if(replay && proofIn.peek()!=std::char_traits<char>::eof())throw std::runtime_error("extra certificate layers");
 return 0;
}
