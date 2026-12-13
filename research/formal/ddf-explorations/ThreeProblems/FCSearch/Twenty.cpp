// Candidate generation for FC(4,10) at 20 blocks.
// Run in FCExact/.build after constructing the input catalogues.
// The output is an overapproximation. Each survivor needs a separate
// positive FC certificate. Twenty.lean proves the degree reduction.
#include "../FCExact/Catalogue.hpp"
#include <memory>
#include <stdexcept>

// Delete a minimum-degree point. In the low-degree branch this leaves
// a nine-point family with 13, 14 or 15 blocks. Each candidate new block
// is the marked point (bit 9) and one of the 84 triples on the old points.
struct NodeSearch {
  W code[128]{}, delta[1024][128]{}, candidates[9]{}, allowed[84]{}, all;
  // Each new block belongs to exactly 20 seven-point and 15 eight-point
  // restrictions.
  int incl[1024][35]{};
  int m[84]{}, deg[9]{}, d = 0;
  U visited = 0, ans = 0, singles = 0, pairs = 0;

  F omits, A;
  set<F> found;
  NodeSearch() {
    for (int s = 0; s < 512; s++)
      if (pc(s) == 3)
        omits.push_back(s);
    for (int s = 0; s < 512; s++)
      if (pc(s) == 2)
        omits.push_back(s);
    assert(omits.size() == 120);
    for (int a = 0; a < 1024; a++)
      if (pc(a) == 4) {
        int np = 0;
        for (int j = 0; j < 120; j++)
          if (!(a & omits[j])) {
            delta[a][j] = W(1) << ix[strip(a, omits[j])];
            incl[a][np++] = j;
          }
        int expected = (a & 512) ? 35 : 20;
        assert(np == expected);
      }
    int k = 0;
    for (int b = 0; b < 512; b++)
      if (pc(b) == 3) {
        m[k] = b | 512;
        for (int j = 0; j < 9; j++)
          if (b >> j & 1)
            candidates[j] |= W(1) << k;
        k++;
      }
  }
  bool tryblock(int a) {
    for (int i = 0; i < 20; i++) {
      int j = incl[a][i];
      W x = code[j] | delta[a][j];
      if (!test7(x))
        return false;
    }
    for (int i = 20; i < 35; i++) {
      int j = incl[a][i];
      W x = code[j] | delta[a][j];
      int k = pc(x);
      if (k == 8) {
        for (W t = x; t; t &= t - 1)
          if (bad8[7].has(rank8(x ^ (t & -t))))
            return false;
      } else if (!test8(x))
        return false;
    }
    return true;
  }
  void flip(int a, int dir) {
    for (int j = 0; j < 35; j++)
      code[incl[a][j]] ^= delta[a][incl[a][j]];
    for (int k = a & 511; k; k &= k - 1)
      deg[__builtin_ctz(k)] += dir;
  }
  // The next point with unfilled degree is a branching heuristic. Every
  // completion contains an eligible triple through it. The least such triple
  // picks exactly one child, since earlier candidates through this point
  // are removed, while candidates avoiding it remain in the child.
  void rec(int rem, W av) {
    visited++;
    if (!rem) {
      for (int i = 0; i < 9; i++)
        if (deg[i] < d)
          return;
      for (int j = 84; j < 120; j++) {
        int k = pc(code[j]);
        if (k <= 8 && !small(code[j], k, 70))
          return;
      }
      ans++;
      F x = canon(10, A);
      found.insert(x);
      return;
    }
    int best = 1000;
    W choice = av;
    int need = 0;
    for (int i = 0; i < 9; i++) {
      int t = d - deg[i];
      if (t > 0) {
        int k = pc(candidates[i] & av);
        if (k < t || rem < t)
          return;
        need += t;
        if (k - 4 * t < best) {
          best = k - 4 * t;
          choice = candidates[i] & av;
        }
      }
      // Every other point must eventually contribute at least d to the degree
      // sum.
      if (deg[i] >= 80 - 9 * d)
        av &= ~candidates[i];
    }
    if (need > 3 * rem || pc(av) < rem)
      return;
    choice &= av;
    for (W r = choice; r; r &= r - 1) {
      int k = lsb(r), a = m[k];
      av ^= W(1) << k;
      W next = av & allowed[k];
      if (pc(next) < rem - 1)
        continue;
      if (rem + 2 <= d && !tryblock(a))
        continue;
      flip(a, 1);
      A.push_back(a);
      rec(rem - 1, next);
      flip(a, -1);
      A.pop_back();
    }
  }
  // Precompute all legal singletons and compatible pairs. Larger partial
  // selections must still pass the incremental restriction tests.
  void base(F const &B) {
    A = B;
    d = 20 - int(A.size());
    fill(code, code + 120, W(0));
    fill(deg, deg + 9, 0);
    for (int a : A) {
      for (int j = 0; j < 120; j++)
        code[j] |= delta[a][j];
      for (int k = a; k; k &= k - 1)
        deg[__builtin_ctz(k)]++;
    }
    all = 0;
    fill(allowed, allowed + 84, W(0));
    for (int k = 0; k < 84; k++) {
      int a = m[k];
      if (!tryblock(a))
        continue;
      flip(a, 1);
      for (W r = all; r; r &= r - 1) {
        int j = lsb(r);
        if (tryblock(m[j])) {
          allowed[k] |= W(1) << j;
          allowed[j] |= W(1) << k;
          pairs++;
        }
      }
      all |= W(1) << k;
      singles++;
      flip(a, -1);
    }
    rec(d, all);
  }
};

// Fix a pair of maximum codegree c in an 8-regular family. Bits 8 and 9
// represent the two marked points. The unmarked core has 4+c blocks.
// A side consists of 8-c triples tagged by exactly one marked point.
// The final c blocks consist of the two marked points and a graph edge.
struct Regular {
  struct Projection {
    int k;
    W delta;
  };
  struct Side {
    U ts;
    U degrees;
    unsigned edges[5];
    W code[84];
    Side(U t, const int *d, const int *e, const W *ch) : ts(t), degrees(0) {
      for (int i = 0; i < 8; i++)
        degrees |= U(d[i]) << (i * 5);
      for (int k = 0; k < 5; k++) {
        unsigned a = 0;
        for (int j = 0; j < 28; j++)
          if (e[j] >= k + 1)
            a |= 1u << j;
        edges[k] = a;
      }
      for (int j = 0; j < 84; j++)
        code[j] = ch[j];
    }
  };
  // sideproj indexes the restrictions containing one chosen marker.
  // cross indexes those containing both. The restrictions avoiding both
  // markers are already checked in the input core.
  array<vector<Projection>, 1024> sideproj, cross;
  int pairmask[28] = {}, pairid[256] = {}, trip[56] = {};
  vector<int> pids[256];
  W sc[36]{}, c0[84]{}, c1[84]{}, c2[84]{};
  U nside = 0, nmatch = 0, nvalid = 0, nleaf = 0, ngraph = 0, npass = 0,
    nproc = 0, nraw = 0, ncombo = 0, nfeasible = 0;
  int d0[8]{}, d1[8]{}, dp[8]{}, e0[28]{}, e1[28]{}, ep[28]{}, resid[8]{},
      c = 0;

  vector<Side> sides;
  F A, H;
  set<F> found;
  Regular() {
    int q = 0;
    for (int a = 0; a < 256; a++)
      if (pc(a) == 2) {
        pairmask[q] = a;
        pairid[a] = q++;
      }
    q = 0;
    for (int a = 0; a < 256; a++)
      if (pc(a) == 3)
        trip[q++] = a;
    for (int a = 0; a < 256; a++)
      for (int j = 0; j < 28; j++)
        if ((a & pairmask[j]) == pairmask[j])
          pids[a].push_back(j);
    for (int a = 0; a < 1024; a++)
      if (pc(a) == 4) {
        int j = 0;
        if (a < 512)
          for (int sz : {2, 1})
            for (int b = 0; b < 256; b++)
              if (pc(b) == sz) {
                if (!(a & b))
                  sideproj[a].push_back({j, W(1) << ix[strip(a, b)]});
                j++;
              }
        j = 0;
        for (int sz : {3, 2})
          for (int b = 0; b < 256; b++)
            if (pc(b) == sz) {
              if (!(a & b))
                cross[a].push_back({j, W(1) << ix[strip(a, b)]});
              j++;
            }
      }
  }
  inline bool check8(W x) const {
    int t = pc(x);
    if (t < 5)
      return true;
    if (t == 8) {
      for (W z = x; z; z &= z - 1)
        if (bad8[7].has(rank8(x ^ (z & -z))))
          return false;
      return true;
    }
    return test8(x);
  }
  inline bool step(int b) const {
    for (auto [j, u] : sideproj[b]) {
      W r = sc[j] | u;
      if (j < 28 ? !test7(r) : !check8(r))
        return false;
    }
    return true;
  }
  inline void toggle(int b) {
    for (auto [j, u] : sideproj[b])
      sc[j] ^= u;
  }
  // An old vertex has degree at least 8-c after deleting either marker.
  // No pair of old vertices, or of one old vertex and a marker, may
  // already exceed the chosen maximum codegree.
  void side(int k, int m, U ts) {
    ++nraw;
    int z = 0;
    for (int i = 0; i < 8; i++) {
      int a = 8 - c - d1[i];
      if (a > m)
        return;
      z += max(a, 0);
    }
    if (z > 3 * m)
      return;
    if (!m) {
      for (int j = 28; j < 36; j++) {
        int t = pc(sc[j]);
        if (t <= 8 && !small(sc[j], t, 70))
          return;
      }
      sides.emplace_back(ts, dp, ep, c1);
      ++nside;
      return;
    }
    int must = 0, forbid = 0;
    for (int i = 0; i < 8; i++) {
      if (8 - c - d1[i] == m)
        must |= 1 << i;
      if (d1[i] >= 8 || dp[i] >= c)
        forbid |= 1 << i;
    }
    for (int j = k; j <= 56 - m; j++) {
      int a = trip[j], b = a | 256;
      if ((a & must) != must || (a & forbid))
        continue;
      auto &v = pids[a];
      if (e1[v[0]] >= c || e1[v[1]] >= c || e1[v[2]] >= c || !step(b))
        continue;
      toggle(b);
      for (auto [l, u] : cross[a | 512])
        c1[l] ^= u;
      for (int t = a; t; t &= t - 1) {
        int i = __builtin_ctz(t);
        d1[i]++;
        dp[i]++;
      }
      for (int i : v) {
        e1[i]++;
        ep[i]++;
      }
      side(j + 1, m - 1, ts | (1ULL << j));
      for (int i : v) {
        e1[i]--;
        ep[i]--;
      }
      for (int t = a; t; t &= t - 1) {
        int i = __builtin_ctz(t);
        d1[i]--;
        dp[i]--;
      }
      toggle(b);
      for (auto [l, u] : cross[a | 512])
        c1[l] ^= u;
    }
  }
  inline bool okCross(int a) {
    for (auto [j, u] : cross[a]) {
      W w = c2[j] | u;
      if (j < 56 ? !test7(w) : !check8(w))
        return false;
    }
    return true;
  }
  inline void flipCross(int a) {
    for (auto [j, u] : cross[a])
      c2[j] ^= u;
  }
  // Choose a maximum residual degree, then choose its neighbours in
  // increasing order. Each simple graph with these degrees occurs once.
  void graph(int left, int required, int first, unsigned avail) {
    ngraph++;
    if (left == 0) {
      nleaf++;
      for (int j = 56; j < 84; j++) {
        int k = pc(c2[j]);
        if (k <= 8 && !small(c2[j], k, 70))
          return;
      }
      npass++;
      F val = canon(10, A);
      found.insert(val);
      return;
    }
    if (required < 0) {
      int v = -1, r = 0;
      for (int i = 0; i < 8; i++)
        if (resid[i] > r) {
          r = resid[i];
          v = i;
        }
      if (r > left || !r)
        return;
      required = v;
      first = 0;
    }
    int v = required;
    for (int i = first; i < 8; i++)
      if (i != v && resid[i] > 0) {
        int b = (1 << i) | (1 << v);
        unsigned bit = 1u << pairid[b];
        if (!(avail & bit))
          continue;
        int a = b | 768;
        if (!okCross(a))
          continue;
        flipCross(a);
        A.push_back(a);
        resid[i]--;
        resid[v]--;
        graph(left - 1, resid[v] ? v : -1, i + 1, avail ^ bit);
        resid[i]++;
        resid[v]++;
        A.pop_back();
        flipCross(a);
      }
  }
  // The two markers are interchangeable. Join unordered pairs of sides,
  // permitting two equal lists of triples. Each of eight five-bit fields
  // stores 16 plus a residual degree. At most ten units are subtracted
  // from any field, so a borrow never crosses a field boundary.
  void join() {
    U limits = 0, hi = 0;
    for (int i = 0; i < 8; i++) {
      limits |= U(8 - d0[i] + 16) << (5 * i);
      hi |= U(16) << (5 * i);
    }

    for (int ip = 0; ip < (int)sides.size(); ip++) {
      auto &P = sides[ip];
      U lim = limits - P.degrees;
      // low[k] stores old pairs able to accept k more incidences.
      unsigned low[8] = {};
      for (int j = 0; j < 28; j++) {
        int cp = c - e0[j];
        for (int k = 0; k < 5; k++)
          if (P.edges[k] >> j & 1)
            cp--;
        low[cp] |= 1u << j;
      }
      W x[84];
      copy(c0, c0 + 84, x);
      A = H;
      for (auto t = P.ts; t; t &= t - 1) {
        int a = trip[__builtin_ctzll(t)] | 256;
        A.push_back(a);
        for (auto [j, u] : cross[a])
          x[j] |= u;
      }
      int end = A.size();
      for (int iq = ip; iq < (int)sides.size(); iq++) {
        auto &Q = sides[iq];
        ncombo++;
        U r = lim - Q.degrees;
        if ((r & hi) != hi)
          continue;
        unsigned block = low[0];
        bool legal = true;
        for (int i = 0; i < 5; i++) {
          if (Q.edges[i] & low[i]) {
            legal = false;
            break;
          }
          block |= Q.edges[i] & low[i + 1];
        }
        if (!legal)
          continue;
        nmatch++;
        int support = 0, mmax = 0;
        for (int i = 0; i < 8; i++) {
          int k = int((r >> (5 * i)) & 15);
          resid[i] = k;
          support += k > 0;
          mmax = max(mmax, k);
        }
        if (mmax >= support || mmax > c)
          continue;
        nfeasible++;
        bool ok = true;
        for (int j = 0; j < 84; j++) {
          W w = c2[j] = x[j] | Q.code[j];
          if (j < 56 ? !test7(w) : !check8(w)) {
            ok = false;
            break;
          }
        }
        if (!ok)
          continue;
        nvalid++;
        A.resize(end);
        for (auto t = Q.ts; t; t &= t - 1)
          A.push_back(trip[__builtin_ctzll(t)] | 512);
        graph(c, -1, 0, ~block);
      }
    }
  }
  void run(const F &core) {
    H = core;
    c = int(H.size()) - 4;
    fill(d0, d0 + 8, 0);
    fill(e0, e0 + 28, 0);
    fill(sc, sc + 36, W(0));
    fill(c0, c0 + 84, W(0));
    for (int a : H) {
      for (int t = a; t; t &= t - 1)
        d0[__builtin_ctz(t)]++;
      for (int j : pids[a])
        e0[j]++;
      for (auto [j, u] : sideproj[a])
        sc[j] |= u;
      for (auto [j, u] : cross[a])
        c0[j] |= u;
    }
    // Deleting the two marked points removes at most 2c blocks at each
    // remaining point. This gives a necessary lower bound on core degrees.
    for (int i : d0)
      if (i > 8 || i < 8 - 2 * c)
        return;
    for (int i : e0)
      if (i > c)
        return;
    copy(d0, d0 + 8, d1);
    copy(e0, e0 + 28, e1);
    sides.clear();
    side(0, 8 - c, 0);
    ++nproc;
    join();
  }
  void report(int n) const {
    cerr << n << " proc " << nproc << " raw " << nraw << " sides " << nside
         << " pairs " << ncombo << " deg " << nmatch << " feasible "
         << nfeasible << " valid " << nvalid << " graph " << ngraph << " leaf "
         << nleaf << " pass " << npass << " types " << found.size() << endl;
  }
};

static vector<F> checked_input(const string &name, size_t count, int n, int lo,
                               int hi) {
  auto rows = read(name);
  if (rows.size() != count)
    throw runtime_error("unexpected number of rows in " + name);
  for (auto const &a : rows) {
    if ((int)a.size() < lo || (int)a.size() > hi ||
        set<int>(a.begin(), a.end()).size() != a.size())
      throw runtime_error("bad family size or duplicate block in " + name);
    for (int x : a)
      if (x < 0 || x >= (1 << n) || pc(x) != 4)
        throw runtime_error("bad block in " + name);
  }
  return rows;
}

static void save(const string &path, const set<F> &survivors) {
  for (const F &a : survivors)
    if (a.size() != 20 || set<int>(a.begin(), a.end()).size() != 20)
      throw runtime_error("invalid survivor");
  write(path, survivors);
  auto copy = read(path);
  if (copy.size() != survivors.size() ||
      !equal(copy.begin(), copy.end(), survivors.begin()))
    throw runtime_error("output failed readback");
}

int main(int argc, char **argv) {
  try {
    if (argc != 3)
      throw runtime_error("usage: Twenty.exe low|regular OUTPUT");
    string branch = argv[1];
    if (branch != "low" && branch != "regular")
      throw runtime_error("invalid branch");
    init(10);
    if (branch == "low") {
      auto s = make_unique<NodeSearch>();
      for (auto [file, count, m] :
           {tuple{"o9_15.txt", 14, 15}, tuple{"o9_14.txt", 243, 14},
            tuple{"o9newA.txt", 3803, 13}}) {
        auto rows = checked_input(file, count, 9, m, m);
        size_t before = s->found.size();
        for (auto const &b : rows)
          s->base(b);
        cerr << file << " bases " << rows.size() << " new types "
             << s->found.size() - before << " cumulative nodes " << s->visited
             << " cumulative passes " << s->ans << endl;
      }
      save(argv[2], s->found);
    } else {
      auto s = make_unique<Regular>();
      int t = 0;
      for (auto [file, count, lo, hi] :
           {tuple{"n8.txt", 68, 9, 11}, tuple{"o8_8.txt", 9002, 8, 8},
            tuple{"o8_7.txt", 10924, 7, 7}}) {
        auto rows = checked_input(file, count, 8, lo, hi);
        for (auto const &a : rows) {
          s->run(a);
          ++t;
        }
        s->report(t);
      }
      save(argv[2], s->found);
    }
    return 0;
  } catch (const exception &e) {
    cerr << e.what() << endl;
    return 2;
  }
}
