#pragma once

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

namespace regular_seed {

using Word = std::uint64_t;
using Row = std::array<int,12>;
using Allowed = std::array<std::unordered_set<Word>,6>;

inline Word mix(Word x) {
  x = (x^(x>>30))*0xbf58476d1ce4e5b9ULL;
  x = (x^(x>>27))*0x94d049bb133111ebULL;
  return x^(x>>31);
}

inline int count(int x) { return std::popcount(unsigned(x)); }
inline int first(int x) { return std::countr_zero(unsigned(x)); }

// Both sides use the same unlabeled eight-point invariant. An invariant
// collision only retains extra candidates. The omitted point is isolated.
inline Word fingerprint(const Row& blocks,int length,int omitted) {
  std::array<int,9> columns{},degree{};
  int surviving=0;
  for (int k=0;k<length;k++) {
    if (blocks[k]>>omitted&1) continue;
    surviving|=1<<k;
    for (int m=blocks[k];m;m&=m-1) columns[first(m)]|=1<<k;
  }
  static const auto salt=[] {
    std::array<Word,128> a{};
    for (int i=0;i<128;i++) a[i]=mix(i+5);
    return a;
  }();
  for (int v=0;v<9;v++) degree[v]=count(columns[v]);
  std::array<Word,9> tag{};
  Word value=0;
  for (int v=0;v<9;v++) if (v!=omitted) {
    Word local=salt[degree[v]];
    for (int u=0;u<9;u++) if (u!=omitted)
      local+=salt[9*degree[u]+count(columns[u]&columns[v])];
    tag[v]=mix(local);
    value+=tag[v];
  }
  for (int k=surviving;k;k&=k-1) {
    Word weight=0;
    for (int m=blocks[first(k)];m;m&=m-1) weight+=tag[first(m)];
    value+=mix(weight);
  }
  return value;
}

struct Totals {
  Word nodes=0;
  Word completions=0;
  Word retained=0;
};

struct Seed {
  int target,cap;
  Row blocks{};
  std::array<int,8> degree{},added{};
  std::array<std::array<int,8>,8> pair{};
  std::vector<std::array<int,3>> triples;

  Seed(int degreeOfNewPoint,int maximumCodegree) : target(degreeOfNewPoint),cap(maximumCodegree) {}

  bool capped() {
    std::array<Word,4> seen{};
    for (int k=0;k<12-target;k++) {
      const int b=blocks[k];
      if (b<0 || b>=256 || count(b)!=4) throw std::runtime_error("invalid seed mask");
      const Word flag=Word(1)<<(b%64);
      if (seen[b/64]&flag) throw std::runtime_error("repeated seed mask");
      seen[b/64]|=flag;
      for (int u=0;u<8;u++) if (b>>u&1) {
        degree[u]++;
        for (int v=u+1;v<8;v++) pair[u][v]+=b>>v&1;
      }
    }
    for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) if (pair[i][j]>cap) return false;
    return true;
  }

  bool eligible() const {
    return *std::min_element(degree.begin(),degree.end())>=target-cap;
  }

  void prepare() {
    for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) for (int k=j+1;k<8;k++)
      if (pair[i][j]<cap && pair[i][k]<cap && pair[j][k]<cap) triples.push_back({i,j,k});
  }

  void extend(int position,int depth,const Allowed& allowed,std::ostream& out,Totals& totals) {
    totals.nodes++;
    int required=0;
    for (int u=0;u<8;u++) {
      if (degree[u]+target-depth<target) return;
      required+=std::max(0,target-degree[u]);
    }
    if (required>3*(target-depth)) return;

    if (depth==target) {
      totals.completions++;
      for (int u=0;u<8;u++)
        if (degree[u]<=5 && !allowed[degree[u]].contains(fingerprint(blocks,12,u))) return;
      totals.retained++;
      out<<12;
      for (int b:blocks) out<<' '<<b;
      out<<'\n';
      return;
    }
    for (int n=position;n+target-depth<=int(triples.size());n++) {
      const auto [i,j,k]=triples[n];
      if (pair[i][j]>=cap || pair[i][k]>=cap || pair[j][k]>=cap) continue;
      if (degree[i]>=8 || degree[j]>=8 || degree[k]>=8) continue;
      if (added[i]>=cap || added[j]>=cap || added[k]>=cap) continue;
      blocks[12-target+depth]=256|(1<<i)|(1<<j)|(1<<k);
      added[i]++; added[j]++; added[k]++;
      degree[i]++; degree[j]++; degree[k]++;
      pair[i][j]++; pair[i][k]++; pair[j][k]++;
      extend(n+1,depth+1,allowed,out,totals);
      added[i]--; added[j]--; added[k]--;
      degree[i]--; degree[j]--; degree[k]--;
      pair[i][j]--; pair[i][k]--; pair[j][k]--;
    }
  }
};

inline std::vector<Seed> load(const std::string& input,int target,int cap,Allowed& allowed) {
  std::ifstream src(input);
  if (!src) throw std::runtime_error("cannot open seed catalogue");
  std::vector<Seed> seeds;
  for (int size;src>>size;) {
    if (size!=12-target) throw std::runtime_error("unexpected seed size");
    Seed seed(target,cap);
    for (int k=0;k<size;k++) if (!(src>>seed.blocks[k])) throw std::runtime_error("truncated seed");
    if (!seed.capped()) continue;
    // At cap four a degree-five vertex of a row with a degree-four vertex
    // can leave a seed of minimum degree zero. Keep it in the deletion table.
    if (cap==4 || seed.eligible()) allowed[target].insert(fingerprint(seed.blocks,size,8));
    if (seed.eligible()) {
      seed.prepare();
      seeds.push_back(std::move(seed));
    }
  }
  return seeds;
}

inline void enumerate(std::vector<Seed>& seeds,int target,const Allowed& allowed,std::ostream& out) {
  Totals totals;
  unsigned processed=0;
  for (auto& seed:seeds) {
    seed.extend(0,0,allowed,out,totals);
    if (++processed%500==0) std::cout<<"degree "<<target<<" seeds "<<processed
                                    <<" kept "<<totals.retained<<std::endl;
  }
  if (!out) throw std::runtime_error("candidate output failed");
  std::cout<<"degree "<<target<<", "<<seeds.size()<<" seeds, "<<allowed[target].size()
           <<" fingerprints, "<<totals.nodes<<" nodes, "<<totals.completions
           <<" completions, "<<totals.retained<<" retained"<<std::endl;
}

} // namespace regular_seed
