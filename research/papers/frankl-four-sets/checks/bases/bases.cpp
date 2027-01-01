// Exhaustive minimum-degree augmentation under hereditary deletion constraints.
// The Python driver has checked the supplied pointed-link tables.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
using Fam = vector<int>;
U binom[71][14];
int ord[2048];
vector<Fam> readfile(const string &name, int n) {
  ifstream f(name);
  if (!f)
    throw runtime_error(name);
  vector<Fam> rows;
  int m;
  while (f >> ws && !f.eof()) {
    if (!(f >> m) || m < 1 || m > 19)
      throw runtime_error("bad family size in " + name);
    Fam r(m);
    for (int &e : r)
      if (!(f >> e) || e <= 0 || e >= (1 << n) || popcount((unsigned)e) != 4)
        throw runtime_error("bad input");
    sort(r.begin(), r.end());
    if (adjacent_find(r.begin(), r.end()) != r.end())
      throw runtime_error("duplicate edge");
    rows.push_back(r);
  }
  return rows;
}
// Zero means empty. Full keys, linear probing, no false positives or negatives.
struct Table {
  static constexpr size_t M = (1 << 21) - 1;
  U keys[M + 1]{};
  size_t used = 0;
  U *find(U key) {
    size_t h = (key * 11400714819323198485ULL) >> (64 - 21);
    while (keys[h] && keys[h] != key)
      h = (h + 1) & M;
    return keys + h;
  }
  bool add(U key) {
    U *p = find(key);
    if (*p)
      return false;
    *p = key;
    if (++used > M * 3 / 4)
      throw runtime_error("table full");
    return true;
  }
} tables[2];
U key(U rank, int m) { return (rank << 4) + m; }
vector<Fam> catalog[2];
void init() {
  for (int i = 0, k = 0; i < 2048; i++)
    if (popcount((unsigned)i) == 4)
      ord[i] = k++;
  for (int i = 0; i <= 70; i++) {
    binom[i][0] = 1;
    for (int j = 1; j <= min(i, 13); j++)
      binom[i][j] = binom[i - 1][j - 1] + binom[i - 1][j];
  }
  for (int n : {7, 8}) {
    catalog[n - 7] = readfile("ten_input" + to_string(n) + ".txt", n);
    if (catalog[n - 7].size() != (n == 7 ? 309u : 68u))
      throw runtime_error("incorrect catalogue length");
    for (const auto &row : catalog[n - 7]) {
      if (n == 7 ? row.size() > 9 : row.size() < 9 || row.size() > 11)
        throw runtime_error("incorrect catalogue range");
    }
    auto &table = tables[n - 7];
    vector<int> p(n);
    iota(p.begin(), p.end(), 0);
    array<int, 12> counts{};
    do {
      int perm[256] = {};
      for (int e = 1; e < (1 << n); e++)
        perm[e] = perm[e & (e - 1)] | (1 << p[countr_zero((unsigned)e)]);
      for (auto &f : catalog[n - 7]) {
        int idx[12], m = 0;
        for (int e : f)
          idx[m++] = ord[perm[e]];
        sort(idx, idx + m);
        U r = 0;
        for (int i = 0; i < m; i++)
          r += binom[idx[i]][i + 1];
        counts[m] += table.add(key(r, m));
      }
    } while (next_permutation(p.begin(), p.end()));
    cout << "labelled n=" << n;
    for (int i = 1; i < 12; i++)
      if (counts[i])
        cout << " " << i << "=" << counts[i];
    cout << endl;
    const array<int, 12> sizes7{0,      35,    595,  6545, 52360, 302561,
                                276885, 24465, 1365, 210,  0,     0};
    const array<int, 12> sizes8{0, 0, 0, 0,      0,     0,
                                0, 0, 0, 389480, 68460, 10080};
    if (counts != (n == 7 ? sizes7 : sizes8))
      throw runtime_error("catalog mismatch");
  }
}
// Canonical representative. Group points by sorted rows of the codegree matrix,
// diagonal entries being degrees. Exhaust all permutations of tied points.
Fam canon(const Fam &f, int n) {
  array<array<int, 11>, 11> a{};
  vector<int> p(n);
  iota(p.begin(), p.end(), 0);
  for (int e : f)
    for (int i = 0; i < n; i++)
      if (e >> i & 1)
        for (int j = 0; j < n; j++)
          a[i][j] += (e >> j) & 1;
  for (int i = 0; i < n; i++)
    sort(a[i].begin(), a[i].end());
  stable_sort(p.begin(), p.end(), [&](int x, int y) { return a[x] < a[y]; });
  vector<pair<int, int>> groups;
  for (int i = 0, j; i < n; i = j) {
    j = i + 1;
    while (j < n && a[p[j]] == a[p[i]])
      j++;
    if (j - i >= 2)
      groups.emplace_back(i, j);
  }
  Fam best, trial(f.size());
  auto rec = [&](auto &self, size_t g) -> void {
    if (g < groups.size()) {
      auto [l, h] = groups[g];
      do {
        self(self, g + 1);
      } while (next_permutation(p.begin() + l, p.begin() + h));
    } else {
      int b[11];
      for (int i = 0; i < n; i++)
        b[p[i]] = 1 << i;
      for (size_t i = 0; i < f.size(); i++) {
        int v = 0;
        for (unsigned j = f[i]; j; j &= j - 1)
          v |= b[countr_zero(j)];
        trial[i] = v;
      }
      sort(trial.begin(), trial.end());
      if (best.empty() || trial < best)
        best = trial;
    }
  };
  rec(rec, 0);
  return best;
}
struct Restrict {
  int id, kind, idx;
};
struct State {
  U rank = 0;
  int m = 0;
};
struct Search {
  int n, m, d, upper;
  vector<Restrict> updates[2048];
  int num = 0;
  Fam options, chosen;
  int deg[11]{};
  set<Fam> found;
  U nodes = 0, tries = 0, leaves = 0, bases = 0;
  State st[400]{};
  Search(int n, int m) : n(n), m(m) {
    const int high = 1 << (n - 1);
    // Only restrictions containing the newly added point can change.
    for (int size : {8, 7, 9})
      if (size < n) {
        for (int r = high; r < 2 * high; r++)
          if (popcount((unsigned)r) == size) {
            for (int e = 0; e < 2 * high; e++)
              if (popcount((unsigned)e) == 4 && (e & r) == e) {
                int v = 0, j = 0;
                for (int i = 0; i < n; i++)
                  if (r >> i & 1)
                    v |= ((e >> i) & 1) << j++;
                updates[e].push_back({num, size - 7, ord[v]});
              }
            num++;
          }
      }
    for (int e = high; e < 2 * high; e++)
      if (popcount((unsigned)e) == 4)
        options.push_back(e);
    if (num > 400)
      throw runtime_error("overflow");
  }
  // Every projection of the increasing edge order is increasing. This makes
  // the combinadic rank of each restricted family incremental.
  bool valid(int e) {
    tries++;
    for (auto t : updates[e]) {
      auto a = st[t.id];
      int k = a.m + 1;
      if (t.kind == 2) {
        if (k >= 16)
          return false;
      } else if (t.kind == 1) {
        if (k >= 12 ||
            (k >= 9 && !*tables[1].find(key(a.rank + binom[t.idx][k], k))))
          return false;
      } else {
        if (k >= 10 ||
            (k >= 4 && !*tables[0].find(key(a.rank + binom[t.idx][k], k))))
          return false;
      }
    }
    return true;
  }
  void push(int e) {
    chosen.push_back(e);
    for (auto t : updates[e]) {
      auto &a = st[t.id];
      ++a.m;
      if (t.kind != 2)
        a.rank += binom[t.idx][a.m];
    }
    for (int i = 0; i < n - 1; i++)
      deg[i] += e >> i & 1;
  }
  void pop(int e) {
    chosen.pop_back();
    for (auto t : updates[e]) {
      auto &a = st[t.id];
      if (t.kind != 2)
        a.rank -= binom[t.idx][a.m];
      --a.m;
    }
    for (int i = 0; i < n - 1; i++)
      deg[i] -= e >> i & 1;
  }
  void dfs(const int *src, int len, int left) {
    nodes++;
    int need = 0, mandatory = 0, avoid = 0;
    for (int i = 0; i < n - 1; i++) {
      if (deg[i] + left < d || deg[i] > upper)
        return;
      if (deg[i] + left == d)
        mandatory |= 1 << i;
      if (deg[i] == upper)
        avoid |= 1 << i;
      need += max(0, d - deg[i]);
    }
    if (need > 3 * left)
      return;
    if (!left) {
      leaves++;
      auto row = canon(chosen, n);
      found.emplace(row);
      return;
    }
    int pool[120], k = 0;
    for (int j = 0; j < len; j++) {
      int e = src[j];
      if ((e & mandatory) == mandatory && !(e & avoid) && valid(e))
        pool[k++] = e;
    }
    if (k < left)
      return;
    for (int j = 0; j <= k - left; j++) {
      int e = pool[j];
      push(e);
      dfs(pool + j + 1, k - j - 1, left - 1);
      pop(e);
    }
  }
  void base(const Fam &f) {
    d = m - int(f.size());
    if (d < 0 || d * n > 4 * m)
      return;
    upper = 4 * m - (n - 1) * d;
    ++bases;
    for (int e : f) {
      if (!valid(e))
        throw runtime_error("base already fails a restriction");
      push(e);
    }
    dfs(options.data(), int(options.size()), d);
    for (auto it = f.rbegin(); it != f.rend(); it++)
      pop(*it);
  }
};
int coeff(int x, int y) { return (1 << popcount(unsigned(x & y))) - 1; }
void require(bool good, const char *explanation) {
  if (!good)
    throw runtime_error(explanation);
}
bool use_marked = false;
unordered_set<U> footprint;
U signature(const Fam &f, int omit) {
  unsigned p[9]{}, j = 0;
  for (int e : f)
    if (!(e & omit)) {
      for (unsigned a = e; a; a &= a - 1)
        p[countr_zero(a)] |= 1u << j;
      ++j;
    }
  U h = j;
  for (int i = 0; i < 9; i++)
    if (p[i]) {
      U row = 0;
      for (int k = 0; k < 9; k++)
        row += 1ULL << (4 * popcount(p[i] & p[k]));
      row = (row ^ (row >> 19)) * 0xf10f44d92a9bd1cbULL;
      row = (row ^ (row >> 31)) * 0x818573fbef82d7edULL;
      h += row;
    }
  return h;
}
bool screens(const Fam &f, const int *deg) {
  for (int d = 4; d <= 6; d++)
    for (int i = 0; i < 8; i++)
      if (deg[i] == d && !footprint.count(signature(f, 1 << i)))
        return false;
  return true;
}
struct Pointed : Search {
  using Search::Search;
  struct Pattern {
    Fam rows;
    int occ[10]{};
    int twin[10]{};
  };
  vector<Pattern> shapes;
  U arranged = 0;
  void prepare(int k) {
    const string prefix = n == 10 ? "ten" : use_marked ? "link" : "wide";
    const auto all = readfile(prefix + to_string(k) + ".txt", n);
    for (auto &L : all) {
      require(L.size() == size_t(k), "bad link length");
      for (int e : L)
        require((e >> (n - 1)) == 1, "missing marked point");
      Pattern pat;
      pat.rows = L;
      for (int i = 0; i < n - 1; i++) {
        for (int e : L)
          pat.occ[i] += e >> i & 1;
        pat.twin[i] = -1;
        for (int j = 0; j < i; j++) {
          int pair = (1 << i) | (1 << j);
          Fam test = L;
          for (auto &e : test)
            if (popcount(unsigned(e & pair)) == 1)
              e ^= pair;
          sort(test.begin(), test.end());
          if (test == L)
            pat.twin[i] = j;
        }
      }
      shapes.push_back(pat);
    }
  }
  int pos[10];
  void arrange(const Pattern &p, int j, unsigned used) {
    if (j == n - 1) {
      ++arranged;
      int ext[10], k = 0;
      for (int e : p.rows) {
        int b = 1 << (n - 1);
        for (int i = 0; i < n - 1; i++)
          if (e >> i & 1)
            b |= 1 << pos[i];
        ext[k++] = b;
      }
      sort(ext, ext + k);
      int t = 0;
      for (; t < k && valid(ext[t]); t++)
        push(ext[t]);
      if (t == k && (!use_marked || screens(chosen, deg))) {
        ++leaves;
        found.insert(canon(chosen, n));
      }
      while (t)
        pop(ext[--t]);
      return;
    }
    int lo = p.twin[j] < 0 ? 0 : pos[p.twin[j]] + 1;
    for (int x = lo; x < n - 1; x++)
      if (!(used >> x & 1) && deg[x] + p.occ[j] >= d &&
          deg[x] + p.occ[j] <= upper) {
        pos[j] = x;
        arrange(p, j + 1, used | (1 << x));
      }
  }
  void compute(const vector<Fam> &rows, int mind, int k) {

    d = mind;
    upper = 4 * m - k - (n - 2) * mind;
    prepare(k);
    for (auto &f : rows) {
      if (m - int(f.size()) != k)
        throw runtime_error("wrong size");
      ++bases;
      for (int e : f) {
        if (!valid(e))
          throw runtime_error("bad input row");
        push(e);
      }
      for (const auto &p : shapes)
        arrange(p, 0, 0);
      for (auto it = f.rbegin(); it != f.rend(); it++)
        pop(*it);
    }
    cout << "n=" << n << " m=" << m << " mind=" << d << " k=" << k
         << " bases=" << bases << " patterns=" << shapes.size()
         << " arrangements=" << arranged << " tries=" << tries
         << " leaves=" << leaves << " distinct=" << found.size() << endl;
  }
};
// Sectioned positive certificates with masses in increasing vertex, edge order.
vector<Fam> discard(istream &in, const set<Fam> &rows, int n, int expected) {
  int count;
  require(bool(in >> count) && count == expected, "wrong section count");
  auto remaining = rows;
  auto field = [&](int hi) {
    int a;
    require(bool(in >> a) && a >= 0 && a <= hi, "invalid certificate field");
    return a;
  };
  for (int t = 0; t < count; t++) {
    Fam f(field(19));
    for (int &x : f)
      x = field((1 << n) - 1);
    require(remaining.erase(f) == 1,
            "positive certificate does not match generated family");
    int w[11]{}, cost[2048]{};
    for (int i = 0; i < n; i++) {
      w[i] = field(1000000);
      require(w[i] > 0, "zero point weight");
    }
    for (int s = 1; s < (1 << n); s++)
      cost[s] = cost[s & (s - 1)] + w[countr_zero(unsigned(s))];
    for (int i = 0; i < n; i++) {
      Fam link, p;
      int64_t total = 0;
      for (int x : f)
        if (x >> i & 1) {
          link.push_back(x ^ (1 << i));
          p.push_back(field(1000000));
          total += p.back();
        }
      require(total > 0, "zero mass");
      for (int s = 0; s < (1 << n); s++)
        if (!(s >> i & 1)) {
          int64_t lhs = 0;
          bool allowed = true;
          for (size_t j = 0; j < link.size(); j++) {
            if ((link[j] & s) == link[j] && s != link[j]) {
              allowed = false;
              break;
            }
            lhs += p[j] * coeff(s, link[j]);
          }
          if (allowed)
            require(lhs * w[i] <= total * cost[s], "allocation failed");
        }
    }
  }
  cout << "certified n=" << n << " generated=" << rows.size() << " FC=" << count
       << " retained=" << remaining.size() << endl;
  return vector<Fam>(remaining.begin(), remaining.end());
}
vector<Fam> plain(int n, int m, const vector<Fam> &rows, int expected) {
  Search s(n, m);
  for (auto &f : rows)
    s.base(f);
  cout << "n=" << n << " m=" << m << " bases=" << s.bases
       << " nodes=" << s.nodes << " leaves=" << s.leaves
       << " distinct=" << s.found.size() << endl;
  require(s.found.size() == size_t(expected), "unexpected orbit count");
  return vector<Fam>(s.found.begin(), s.found.end());
}
set<Fam> pointed(int n, int m, const vector<Fam> &rows, int d, int k,
                 int expected) {
  Pointed s(n, m);
  s.compute(rows, d, k);
  require(s.found.size() == size_t(expected), "unexpected pointed orbit count");
  return s.found;
}
set<Fam> as_set(const vector<Fam> &rows) {
  return set<Fam>(rows.begin(), rows.end());
}
void filter13(set<Fam> &keep, const set<Fam> &available, const set<Fam> &raw) {
  for (const auto &f : raw) {
    bool ok = true;
    for (int i = 0; i < 9 && ok; i++) {
      Fam rest;
      int x = 1 << i;
      for (int e : f)
        if (!(e & x))
          rest.push_back((e & (x - 1)) | ((e >> 1) & ~(x - 1)));
      if (rest.size() >= 7 && !available.count(canon(rest, 8)))
        ok = false;
    }
    if (ok)
      keep.insert(f);
  }
  cout << "filtered 13-set bases=" << raw.size()
       << " cumulative distinct=" << keep.size() << endl;
}

bool potential(const Fam &f) {
  for (int i = 0; i < 9; i++) {
    int count[9]{}, d = 0;
    for (int e : f)
      if (e >> i & 1) {
        d++;
        for (int j = 0; j < 9; j++)
          if (j != i)
            count[j] += e >> j & 1;
      }
    // The uncovered links of size four or more have a common neighbor.
    if (d >= 4 && d <= 7 && *max_element(count, count + 9) == d) {
      sort(count, count + 9);
      if (d == 4 || count[7] >= d - 1)
        return true;
    }
  }
  return false;
}

// Identical positive tests, stored in regenerated family order. A zero
// first weight retains that family and consumes no other fields.
vector<Fam> direct(istream &in, const set<Fam> &families, int n, int expected) {
  vector<Fam> left;
  auto next = [&]() {
    int x;
    require(bool(in >> x) && x >= 0 && x <= 1000000, "bad weight or mass");
    return x;
  };
  for (const auto &f : families) {
    int w[11]{}, cost[2048]{};
    w[0] = next();
    if (!w[0]) {
      left.push_back(f);
      continue;
    }
    for (int i = 1; i < n; i++) {
      w[i] = next();
      require(w[i] > 0, "zero point weight");
    }
    for (int x = 1; x < (1 << n); x++)
      cost[x] = cost[x & (x - 1)] + w[countr_zero(unsigned(x))];
    for (int i = 0; i < n; i++) {
      int link[25], mass[25], k = 0;
      int64_t total = 0;
      for (int e : f)
        if (e >> i & 1) {
          link[k] = e ^ (1 << i);
          total += mass[k] = next();
          k++;
        }
      require(total > 0, "zero link mass");
      for (int s = 0; s < (1 << n); s++)
        if (!(s >> i & 1) && cost[s] < 7 * w[i]) {
          // If the set contains a proper link subset it is inadmissible.
          // If not, only a link triple itself can have coefficient above 3.
          if (popcount(unsigned(s)) != 3 && cost[s] >= 3 * w[i])
            continue;
          int64_t lhs = 0;
          bool allowed = true;
          for (int j = 0; j < k; j++) {
            int z = s & link[j];
            if (z == link[j] && s != link[j]) {
              allowed = false;
              break;
            }
            lhs += mass[j] * ((1 << popcount(unsigned(z))) - 1);
          }
          if (allowed)
            require(lhs * w[i] <= total * cost[s], "positive test failed");
        }
    }
  }
  cout << "direct n=" << n << " generated=" << families.size()
       << " FC=" << families.size() - left.size() << " retained=" << left.size()
       << endl;
  require(left.size() == size_t(expected), "wrong survivors");
  return left;
}
void filter12(set<Fam> &keep, const set<Fam> &available, const set<Fam> &raw,
              bool full) {
  for (const auto &f : raw) {
    if (full && !potential(f))
      continue;
    bool ok = true;
    for (int i = 0; i < 9 && ok; i++) {
      Fam rest;
      int x = 1 << i;
      for (int e : f)
        if (!(e & x))
          rest.push_back((e & (x - 1)) | ((e >> 1) & ~(x - 1)));
      if (rest.size() >= 6 && !available.count(canon(rest, 8)))
        ok = false;
    }
    if (ok)
      keep.insert(f);
  }
  cout << "filtered 12-set bases=" << raw.size()
       << " cumulative distinct=" << keep.size() << endl;
}
void exclude6(const vector<Fam> &rows) {
  Search s(10, 18);
  s.d = 6;
  s.upper = 18;
  int matching = 0;
  set<Fam> retained(rows.begin(), rows.end());
  for (auto &f : rows) {
    for (int e : f) {
      if (!s.valid(e))
        throw runtime_error("invalid base");
      s.push(e);
    }
    // A failed point of degree six can be chosen last.
    for (int a = 0; a < 9; a++)
      for (int b = 0; b < 9; b++)
        if (a != b) {
          int pair = (1 << a) | (1 << b);
          for (int extra : s.options) {
            if ((extra & pair) != (1 << a))
              continue;
            Fam allowed;
            for (int t : s.options)
              if ((t & pair) == pair || t == extra)
                allowed.push_back(t);
            s.dfs(allowed.data(), int(allowed.size()), 6);
          }
        }
    // Star point v, ordered pair a,b, deleted leaf w (last label).
    for (int i = 0; i < 9; i++)
      if (5 <= s.deg[i] && s.deg[i] <= 7) {
        int v = 1 << i, common = 511;
        for (int e : f)
          if (e & v)
            common &= e;
        for (int j = 0; j < 9; j++)
          if (j != i && (common >> j & 1))
            for (int l = 0; l < 9; l++)
              if (l != j && l != i) {
                int a = 1 << j, b = 1 << l, t = v | a | b, num = 0;
                for (int e : f)
                  num += ((e & t) == t);
                if (num < 5)
                  continue;
                int oldextra = s.deg[i] - num;
                for (auto [stars, exception] :
                     {pair{7, 0}, pair{7, 1}, pair{6, 1}}) {
                  int newstar = stars - num, newextra = exception - oldextra;
                  if (newstar < 0 || newstar > 1 || newextra < 0 ||
                      newextra > 1)
                    continue;
                  int degv = stars + exception;
                  int dega = degv, degb = stars;
                  s.upper = 18;
                  if (s.deg[j] + 7 < dega || s.deg[l] + 7 < degb)
                    continue;
                  ++matching;
                  Fam allowed;
                  for (int e : s.options)
                    if (!(e & v) || (newstar && (e & t) == t) ||
                        (newextra && (e & t) == (v | a)))
                      allowed.push_back(e);
                  // Lower bounds at v,a,b. Any extra extensions retained here
                  // only enlarge the set requiring individual certification.
                  s.deg[i] -= degv - 6;
                  s.deg[j] -= dega - 6;
                  s.deg[l] -= degb - 6;
                  s.dfs(allowed.data(), int(allowed.size()), 6);
                  s.deg[i] += degv - 6;
                  s.deg[j] += dega - 6;
                  s.deg[l] += degb - 6;
                }
              }
      }
    for (auto it = f.rbegin(); it != f.rend(); it++)
      s.pop(*it);
  }
  cout << "n=10 m=18 d=6 bases=" << rows.size() << " matching=" << matching
       << " nodes=" << s.nodes << " tries=" << s.tries << " leaves=" << s.leaves
       << " distinct=" << s.found.size() << endl;
  int count = 0;
  for (auto &f : s.found) {
    bool ok = true;
    for (int i = 0; i < 10; i++) {
      int x = 1 << i;
      Fam h;
      for (int e : f)
        if (!(e & x))
          h.push_back((e & (x - 1)) | ((e >> 1) & ~(x - 1)));
      if (h.size() == 12 && !retained.count(canon(h, 9))) {
        ok = false;
        break;
      }
    }
    if (ok)
      ++count;
  }
  cout << "retained after deletion=" << count << endl;
  require(!count, "high minimum survivors");
}

// The output is a cover, not a list of negative certificates.
// Equality is tested on the full edge lists in canonical order.
string peer;
set<Fam> canonical_set(const vector<Fam> &rows, int n) {
  set<Fam> s;
  for (const auto &row : rows)
    s.insert(canon(row, n));
  require(s.size() == rows.size(), "isomorphic copies in an orbit table");
  return s;
}
void compare(const string &name, int n, const vector<Fam> &generated) {
  auto actual = canonical_set(generated, n);
  auto check = [&](const string &path) {
    auto supplied = canonical_set(readfile(path, n), n);
    if (supplied != actual)
      throw runtime_error("orbit table mismatch: " + path);
  };
  check(name);
  if (!peer.empty())
    check(peer + "/" + name);
  cout << "matched " << name << " orbits=" << actual.size()
       << " copies=" << (peer.empty() ? 1 : 2) << endl;
}
int main(int argc, char **argv) {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  try {
    require(argc <= 2, "expected at most one sibling directory");
    if (argc == 2)
      peer = argv[1];
    init();
    compare("ten_input7.txt", 7, catalog[0]);
    compare("ten_input8.txt", 8, catalog[1]);
    istream &cert = cin;
    require(bool(cert), "missing certificates");
    auto eight = plain(8, 8, catalog[0], 63608);
    auto seven = plain(8, 7, catalog[0], 21444);
    auto six = plain(8, 6, catalog[0], 4085);
    plain(9, 16, catalog[1], 0);
    auto b15 = plain(9, 15, catalog[1], 14);
    auto b14 = plain(9, 14, catalog[1], 419);
    auto b13 = plain(9, 13, catalog[1], 38541);
    auto b12 = plain(9, 12, catalog[1], 49463);
    auto b11 = plain(9, 11, catalog[1], 12380);
    auto extra = pointed(9, 14, eight, 6, 6, 1389);
    require(discard(cert, extra, 9, 1389).empty(), "nine-point high minimum");
    auto left14 = discard(cert, as_set(b14), 9, 414);
    auto low13 = discard(cert, as_set(b13), 9, 38503);
    auto a8 = discard(cert, as_set(eight), 8, 59286);
    auto a7 = discard(cert, as_set(seven), 8, 12243);
    compare("pre7_need.txt", 8, a7);
    compare("pre8_need.txt", 8, a8);
    auto available = as_set(a8);
    available.insert(a7.begin(), a7.end());
    set<Fam> balanced;
    filter13(balanced, available, pointed(9, 13, a8, 5, 5, 293540));
    filter13(balanced, available, pointed(9, 13, a7, 5, 6, 178548));
    filter13(balanced, available, pointed(9, 13, six, 5, 7, 77));
    require(balanced.size() == 11996, "filtered families");
    auto high13 = discard(cert, balanced, 9, 11994);
    auto all13 = low13;
    all13.insert(all13.end(), high13.begin(), high13.end());
    compare("roots13.txt", 9, all13);
    compare("roots14.txt", 9, left14);
    compare("roots15.txt", 9, b15);
    require(discard(cert, as_set(plain(10, 19, b15, 1514)), 10, 1514).empty(),
            "degree four");
    auto left19 = discard(cert, as_set(plain(10, 19, left14, 120)), 10, 116);
    require(discard(cert, as_set(plain(10, 19, low13, 8193)), 10, 8193).empty(),
            "degree six, first");
    require(
        discard(cert, as_set(plain(10, 19, high13, 1399)), 10, 1399).empty(),
        "degree six, second");
    pointed(10, 19, b12, 7, 7, 0);
    pointed(10, 19, b11, 7, 8, 0);

    compare("c19.rem", 10, left19);
    // Each 19-edge restriction has exactly two points of degree 13 and
    // none higher. On 20 edges their count over single-edge deletions
    // would be 40, yet each degree-13 point would contribute seven.
    for (const auto &row : left19) {
      array<int, 10> degrees{};
      for (int edge : row)
        for (int j = 0; j < 10; ++j)
          degrees[j] += (edge >> j) & 1;
      require(*max_element(degrees.begin(), degrees.end()) == 13 &&
                  count(degrees.begin(), degrees.end(), 13) == 2,
              "size-19 degree profile");
    }
    cout << "all size-19 representatives attain maximum degree 13 twice" << endl;
    auto five = plain(8, 5, catalog[0], 610);
    auto a6 = direct(cert, as_set(six), 8, 3843);
    available.insert(a6.begin(), a6.end());
    for (const auto &f : catalog[1])
      available.insert(canon(f, 8));
    for (const auto &f : available)
      if (f.size() <= 8)
        footprint.insert(signature(f, 0));
    set<Fam> nine12;
    filter12(nine12, available, as_set(b12), false);
    use_marked = true;
    filter12(nine12, available, pointed(9, 12, a8, 4, 4, 303988), true);
    filter12(nine12, available, pointed(9, 12, a7, 4, 5, 161918), true);
    filter12(nine12, available, pointed(9, 12, a6, 4, 6, 29583), true);
    filter12(nine12, available, pointed(9, 12, five, 4, 7, 1292), true);
    use_marked = false;
    require(nine12.size() == 392797, "unexpected nine-point list");
    auto left12 = direct(cert, nine12, 9, 260);
    auto bases9 = b15;
    for (const auto *p : {&left14, &low13, &high13})
      bases9.insert(bases9.end(), p->begin(), p->end());
    require(bases9.size() == 59, "wrong large list");
    auto low18 = direct(cert, as_set(plain(10, 18, bases9, 143111)), 10, 31);
    compare("c18.strict.txt", 10, low18);
    exclude6(left12);
    auto b10 = plain(9, 10, catalog[1], 1162);
    pointed(10, 18, b11, 7, 7, 0);
    pointed(10, 18, b10, 7, 8, 0);
    string trailing;
    require(!(cert >> trailing), "trailing certificate");
    cout << "PASS  Ten-point upper covers have 31 size-18 and 4 size-19 orbits."
         << endl;
  } catch (const exception &ex) {
    cerr << ex.what() << endl;
    return 1;
  }
}
