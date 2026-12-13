// Generate directed containment witnesses. The Lean checker validates each one.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using std::array;
using std::vector;
using U = std::uint64_t;
using Row = vector<int>;

vector<Row> read(const std::filesystem::path &path) {
  std::ifstream f(path);
  if (!f) throw std::runtime_error("Cannot open " + path.string());
  vector<Row> rows;
  int k;
  while (f >> k) {
    if (k<0 || k>70) throw std::runtime_error("Invalid row length");
    Row a(k);
    for (int &b : a) {
      if (!(f >> b) || b<0 || b>=256 || std::popcount(unsigned(b))!=4)
        throw std::runtime_error("Invalid four-set in " + path.string());
    }
    std::sort(a.begin(), a.end());
    rows.push_back(a);
  }
  if (!f.eof()) throw std::runtime_error("Invalid row header in " + path.string());
  std::sort(rows.begin(), rows.end());
  return rows;
}
struct Pattern { Row row; int kind, id; };
struct Base {
  Row row; int id, degree;
  std::unordered_map<U,U> table;
};
int main(int argc, char** argv) {
  if (argc!=3) throw std::runtime_error("Expected input and output directories");
  std::filesystem::path in(argv[1]), out(argv[2]);
  vector<Pattern> patterns;
  for(int kind=0;kind<3;++kind) {
    auto t=read(in/(kind==0?"used7.txt":kind==1?"used8.txt":"n8.txt"));
    int id=0;
    for(auto& r:t) {
      if(kind==2 && r.size()!=9) continue;
      patterns.push_back({r,kind,id++});
    }
  }
  array<U,256> block{};
  int o=0,z=0;
  for(unsigned i=0;i<256;++i) if(std::popcount(i)==4)
    block[i]=U(1)<<(i<128?o++:z++);
  vector<Base> bases;
  std::map<int,int> layerID;
  std::unordered_map<U,vector<int>> parents;
  for(auto& row:read(in/"n7.txt")) {
    if(row.size()<5 || row.size()>9) continue;
    int i=bases.size();
    bases.push_back({row,layerID[row.size()]++,9-int(row.size()),{}});
    U old=0; for(int a:row) old|=block[a];
    for(U s=old;;s=(s-1)&old) {parents[s].push_back(i); if(!s)break;}
  }
  array<int,8> p{}; std::iota(p.begin(),p.end(),0);
  do {
    U addr=0;
    array<unsigned,256> f{};
    for(unsigned i=0;i<8;++i) addr|=U(i)<<(4*p[i]);
    for(unsigned i=1;i<256;++i) f[i]=f[i&(i-1)]|(1u<<p[std::countr_zero(i)]);
    for(const auto& pat:patterns){
      if (pat.row.size()>9)continue;
      U old=0,ne=0;
      for(int a:pat.row) {unsigned y=f[a];(y<128?old:ne)|=block[y];}
      int deg=std::popcount(ne);
      if(deg>4)continue;
      auto it=parents.find(old);if(it==parents.end())continue;
      U proof=(addr<<12)|(pat.id<<2)|pat.kind;
      for(int i:it->second){
        auto& ba=bases[i];
        if(deg<=ba.degree)ba.table.try_emplace(ne,proof);
      }
    }
  }while(std::next_permutation(p.begin(),p.end()));
  std::ofstream data(out/"cover.txt");
  data.exceptions(std::ios::failbit | std::ios::badbit);
  std::map<int,array<long long,9>> totals;
  for(auto& ba:bases){
    int k=ba.row.size(),d=ba.degree;
    auto& stats=totals[k];
    vector<std::pair<U,U>> minimal;
    for(auto [x,p]:ba.table) {
      bool needed=true;
      for(U y=x; y;){y=(y-1)&x;if(ba.table.contains(y)){needed=false;break;}}
      if(needed)minimal.emplace_back(x,p);
    }
    std::sort(minimal.begin(),minimal.end());
    data<<k<<" "<<ba.id<<" "<<minimal.size()<<"\n";
    for(auto [ums,word]:minimal){data<<ums<<" "<<word<<"\n";stats[std::popcount(ums)]++;}
    auto visit=[&](auto&& self,int start,int rem,U x)->void{
      if(ba.table.contains(x)) return;
      for(U y=x;y;){y=(y-1)&x;if(ba.table.contains(y))return;}
      if(!rem) {stats[7]++; if(stats[7]<4)std::cerr<<"Missing "<<k<<" "<<ba.id<<" "<<x<<"\n";return;}
      stats[8]++;
      for(int i=start; i+rem<=35;++i)self(self,i+1,rem-1,x|(U(1)<<i));
    };
    visit(visit,0,d,0);
    stats[5]++;stats[6]+=ba.table.size();
  }
  for(auto [k,r]:totals) if(r[7]) throw std::runtime_error("Uncovered marked augmentation");
  for(auto [k,r]:totals){std::cout<<"size "<<k;for(auto n:r)std::cout<<" "<<n;std::cout<<"\n";}
}

