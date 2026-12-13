#pragma once

#include <algorithm>
#include <cstdint>
#include <istream>
#include <ostream>
#include <stdexcept>
#include <vector>

// Integers use base 128. A sorted neighbor list stores successive differences.
namespace triangle_certificate {
using Id = std::uint32_t;

inline void put(std::ostream& out, Id v) {
  while (v >= 128) {
    out.put(static_cast<char>(128 | (v & 127)));
    v >>= 7;
  }
  out.put(static_cast<char>(v));
  if (!out) throw std::runtime_error("certificate write failed");
}

inline Id get(std::istream& in) {
  Id value = 0;
  for (unsigned shift = 0; shift <= 28; shift += 7) {
    const int c = in.get();
    if (c < 0 || (shift == 28 && c > 15)) throw std::runtime_error("invalid certificate integer");
    value |= Id(c & 127) << shift;
    if (c < 128) return value;
  }
  throw std::runtime_error("unterminated certificate integer");
}

struct Neighbors {
  bool forbidden = true;
  std::vector<Id> terms;

  bool accepts(Id t) const {
    return std::binary_search(terms.begin(),terms.end(),t) != forbidden;
  }
};

inline bool separates(const Neighbors& a, const Neighbors& b) {
  if (a.forbidden && b.forbidden) return false;
  if (a.forbidden) return separates(b,a);
  if (b.forbidden) return std::includes(b.terms.begin(),b.terms.end(),a.terms.begin(),a.terms.end());
  auto i = a.terms.begin();
  auto j = b.terms.begin();
  while (i != a.terms.end() && j != b.terms.end()) {
    if (*i == *j) return false;
    if (*i < *j) ++i;
    else ++j;
  }
  return true;
}

inline void writeTable(std::ostream& out, const std::vector<Neighbors>& table) {
  Id count = 0;
  for (const auto& n : table) if (!n.forbidden || !n.terms.empty()) ++count;
  put(out,count);
  for (Id i=0; i<table.size(); ++i) {
    const auto& n=table[i];
    if (n.forbidden && n.terms.empty()) continue;
    put(out,i);
    put(out,2*Id(n.terms.size())+n.forbidden);
    Id previous=0;
    for (Id t:n.terms) {
      put(out,t-previous);
      previous=t;
    }
  }
}

inline std::vector<Neighbors> readTable(std::istream& in, Id size) {
  std::vector<Neighbors> table(size);
  const Id count=get(in);
  if (count>size) throw std::runtime_error("too many table rows");
  for (Id k=0; k<count; ++k) {
    const Id i=get(in),tag=get(in),length=tag/2;
    if (i>=size || length>size) throw std::runtime_error("invalid neighborhood");
    auto& n=table[i];
    n.forbidden=tag%2;
    n.terms.resize(length);
    Id previous=0;
    for (Id j=0;j<length;++j) {
      const Id delta=get(in);
      if (delta>=size-previous || (j && delta==0)) throw std::runtime_error("invalid neighbor");
      previous+=delta;
      n.terms[j]=previous;
    }
  }
  return table;
}

} // namespace triangle_certificate
