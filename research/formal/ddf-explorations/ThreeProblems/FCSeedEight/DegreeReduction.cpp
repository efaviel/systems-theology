#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
using Rows = std::vector<std::vector<int>>;

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  std::ifstream in7(argv[1]), in(argv[2]);
  std::ofstream out(argv[3]);
  if (!in7 || !in || !out) throw std::runtime_error("Cannot open the degree-certificate inputs or output");
  out.exceptions(std::ios::failbit | std::ios::badbit);
  Rows catalogue;
  for (int size; in7 >> size;) {
    std::vector<int> row(size);
    for (int &a : row) in7 >> a;
    std::sort(row.begin(), row.end());
    catalogue.push_back(row);
  }
  std::sort(catalogue.begin(), catalogue.end());
  std::map<int, Rows> layers;
  for (auto &row : catalogue) layers[int(row.size())].push_back(row);
  std::array<Mask, 7> incident{};
  int index = 0;
  for (unsigned mask = 0; mask < 128; ++mask) {
    if (std::popcount(mask) != 3) continue;
    for (int j=0; j<7; ++j) if (mask & (1u<<j)) incident[j] |= Mask(1)<<index;
    ++index;
  }
  std::map<int, std::array<long long,4>> counts;
  for (int k,b,n; in >> k >> b >> n;) {
    std::unordered_map<Mask,Mask> witness;
    for (int j=0; j<n; ++j) {
      Mask set, proof;
      if (!(in >> set >> proof)) throw std::runtime_error("Incomplete positive witness");
      witness[set] = proof;
    }
    const auto &base = layers[k][b];
    int d = 9-k;
    std::array<int,7> degree{};
    for (int a : base) for (int j=0; j<7; ++j) degree[j] += (a>>j)&1;
    auto violation = [&](Mask s) {
      int chosen = std::popcount(s);
      for (int j=0; j<7; ++j) {
        int hits = std::popcount(s & incident[j]);
        // Even if each remaining triple contains j, its final degree is too small.
        if (degree[j]+hits+d-chosen<d) return j;
        if (degree[j]+hits>36-7*d) return j+8;
      }
      return -1;
    };
    std::unordered_map<Mask,Mask> clauses;
    for (auto [s,w] : witness) if (violation(s)<0) clauses[s]=w;
    auto walk = [&](auto &&self, int lo, int depth, Mask s) -> void {
      int v = violation(s);
      if (depth==d) {
        counts[k][0]++;
        if (v<0) counts[k][1]++;
      }
      if (v>=0) {
        bool minimal=true;
        for(Mask x=s;x;x&=x-1) if(violation(s ^ (x & -x))>=0) { minimal=false; break; }
        if(minimal) clauses[s]=(Mask(v+1)<<32)|3;
      }
      if(depth<d) for(int j=lo;j<35;++j) self(self,j+1,depth+1,s|(Mask(1)<<j));
    };
    walk(walk,0,0,0);
    std::vector<std::pair<Mask,Mask>> sorted(clauses.begin(),clauses.end());
    std::sort(sorted.begin(),sorted.end());
    out<<k<<" "<<b<<" "<<sorted.size()<<"\n";
    for(auto [s,w]:sorted) {
      out<<s<<" "<<w<<"\n";
      ++counts[k][(w%4==3)?3:2];
    }
  }
  for(auto [k,s]:counts) std::cout<<k<<" raw "<<s[0]<<" admissible "<<s[1]<<" positive "<<s[2]<<" degree "<<s[3]<<"\n";
}
