#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <set>
#include <vector>
#include <unordered_map>
using U = std::uint64_t;
int main(int argc,char** argv){
 if(argc!=3)return 2;
 std::ifstream f(argv[1]);std::ofstream g(argv[2]);int k,b,n;
 if(!f)throw std::runtime_error("Cannot open the witness catalogue");
 g.exceptions(std::ios::failbit | std::ios::badbit);
 unsigned total=0;
 while(f>>k>>b>>n){
  std::vector<U> keys(n),words(n);
  std::unordered_map<U,int> ix;
  for(int j=0;j<n;++j){if(!(f>>keys[j]>>words[j]))throw std::runtime_error("Incomplete witness");ix[keys[j]]=j;}
  std::vector<std::vector<int>> by(n),leaves;
  std::priority_queue<std::pair<int,int>> q;
  int d=9-k;
  auto go=[&](auto&& self,int i,int rem,U s)->void{
   if(!rem){
    int l=leaves.size();leaves.emplace_back();
    for(U x=s;;x=(x-1)&s){
     auto it=ix.find(x);if(it!=ix.end()){leaves.back().push_back(it->second);by[it->second].push_back(l);}
     if(!x)break;
    }
    if(leaves.back().empty())throw std::runtime_error("uncovered");
    return;
   }
   for(;i+rem<=35;++i)self(self,i+1,rem-1,s|(U(1)<<i));
  }; go(go,0,d,0);
  std::vector<bool> ok(leaves.size()),selected(n);
  std::vector<int> cnt(n);
  for(int j=0;j<n;++j){cnt[j]=by[j].size();q.emplace(cnt[j],j);}
  auto choose=[&](int j){
   if(selected[j])return;
   selected[j]=true;
   for(auto l:by[j])if(!ok[l]){ok[l]=true;for(int e:leaves[l])--cnt[e];}
  };
  for(auto& a:leaves)if(a.size()==1)choose(a[0]);
  while(!q.empty()){auto [v,j]=q.top();q.pop(); if(!cnt[j])continue;
   if(v!=cnt[j]){q.emplace(cnt[j],j);continue;} choose(j);
  }
  int m=std::count(selected.begin(),selected.end(),true);
  g<<k<<" "<<b<<" "<<m<<"\n";
  for(int j=0;j<n;++j)if(selected[j])g<<keys[j]<<" "<<words[j]<<"\n";
  total+=m;
 }
 std::cout<<"Used "<<total<<" subsets\n";
}

