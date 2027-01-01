// Pair deletion for 29 four-sets on twelve points, with integer allocations.
// Run from the directory containing data/. Only the C++20 library is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Row = vector<int>;
using I = int64_t;

void require(bool value, const string &why) {
    if (!value)
        throw runtime_error(why);
}
int pc(int x) { return popcount(unsigned(x)); }
const string path_prefix = "data/";

template <class F> void read(const string &path, int n, int size, F consume) {
    ifstream source(path);
    require(source.good(), "missing file " + path);
    string line;
    int count = 0;
    while (getline(source, line)) {
        if (!count && line.starts_with("\xef\xbb\xbf"))
            line.erase(0, 3);
        istringstream s(line);
        int m = 0;
        require(bool(s >> m) && m >= 1 && m <= 29 && (!size || m == size), "bad length");
        Row a(m);
        for (auto &e : a)
            require(bool(s >> e) && e > 0 && e < (1 << n) && pc(e) == 4, "bad mask");
        require(is_sorted(a.begin(), a.end()) && adjacent_find(a.begin(), a.end()) == a.end(),
                "unordered or repeated block");
        consume(a, s);
        s >> ws;
        require(s.eof(), "unused data on line " + to_string(count + 1));
        ++count;
    }
    require(source.eof(), "stream failure");
}

I nat(istream &s) {
    I x = 0;
    if (!(s >> x) || x < 0 || x > 1000000)
        throw runtime_error("mass range");
    return x;
}

I verify(int n, const Row &f, istream &s) {
    // <=29 edges, n<=12 and every amount<=10^6 keep every product below 2^49.
    require(n <= 12, "dimension");
    I w[12]{}, sums[4096]{}, count = 0;
    for (int i = 0; i < n; i++) {
        w[i] = nat(s);
        require(w[i] > 0, "zero weight");
    }
    for (int x = 1; x < (1 << n); x++)
        sums[x] = sums[x & (x - 1)] + w[countr_zero(unsigned(x))];
    for (int i = 0; i < n; i++) {
        int bit = 1 << i, k = 0, link[29];
        I price[29], cost = 0;
        for (int e : f)
            if (e & bit) {
                link[k] = e - bit;
                price[k] = nat(s);
                cost += price[k++];
            }
        require(cost > 0, "empty positive link allocation");
        for (int x = 0; x < (1 << n); x++)
            if (!(x & bit)) {
                bool valid = true;
                I expense = 0;
                for (int j = 0; j < k; j++) {
                    int overlap = link[j] & x;
                    if (overlap == link[j] && x != link[j]) {
                        valid = false;
                        break;
                    }
                    expense += price[j] * ((1 << pc(overlap)) - 1);
                }
                if (!valid)
                    continue;
                if (w[i] * expense > sums[x] * cost)
                    throw runtime_error("violated subset inequality");
                ++count;
            }
    }
    return count;
}

using U = uint64_t;
struct Big {
    U lo = 0, hi = 0;
    static Big unit(int i) { return i < 64 ? Big{U(1) << i, 0} : Big{0, U(1) << (i - 64)}; }
    bool has(int i) const { return i < 64 ? (lo >> i) & 1 : (hi >> (i - 64)) & 1; }
    bool operator==(const Big &) const = default;
    explicit operator bool() const { return lo || hi; }
    Big operator|(Big b) const { return {lo | b.lo, hi | b.hi}; }
    Big &operator|=(Big b) {
        lo |= b.lo;
        hi |= b.hi;
        return *this;
    }
    Big &operator^=(Big b) {
        lo ^= b.lo;
        hi ^= b.hi;
        return *this;
    }
};
using Rows = vector<Row>;

int pos(int x) { return countr_zero(unsigned(x)); }
Rows listrows(const string &path, int n, int m = 0) {
    Rows out;
    read(path, n, m, [&](auto &f, auto &) { out.push_back(f); });
    return out;
}

// A necessary invariant of a family under all label permutations. Here
// unsigned wraparound is intentional. A collision can only retain more rows.
U invariant(const int *a, int n) {
    U h = U(n);
    for (int i = 0; i < n; i++) {
        U x = 0;
        for (int j = 0; j < n; j++)
            x += U(1) << (6 * pc(a[i] & a[j]));
        x = (x ^ (x >> 17)) * 0xbdd52e802f157413ULL;
        h += x * (x ^ (x >> 27));
    }
    return h;
}
struct Index {
    vector<Big> entries;
    size_t limit;
    void init(int n) {
        entries.resize(1u << (n == 9 ? 22 : 20));
        limit = entries.size() - 1;
    }
    Big &find(Big x) {
        U h = x.lo ^ (x.hi * 0x98287390d0ae213fULL);
        h = (h ^ (h >> 21)) * 0x211df6d3942a5731ULL;
        h ^= h >> 17;
        size_t p = h & limit;
        while (entries[p] && entries[p] != x)
            p = (p + 1) & limit;
        return entries[p];
    }
} catalog[10];

int sizekey(Big k) { return popcount(k.lo) + popcount(k.hi); }
int match(int e, int s) { return (e & s) == s; }
struct Move {
    Big bitmask;
    int mask, len;
};
unordered_set<U> eligible8[9];
void load() {
    for (int n : {7, 8, 9}) {
        catalog[n].init(n);
        Row p(n);
        iota(p.begin(), p.end(), 0);
        int index[512] = {}, count = 0;
        for (int i = 0; i < (1 << n); i++)
            if (pc(i) == 4)
                index[i] = count++;
        Rows roots;
        if (n < 9)
            roots = listrows(path_prefix + "ten_input" + to_string(n) + ".txt", n);
        else
            for (int m : {13, 14, 15}) {
                auto r = listrows("data/roots" + to_string(m) + ".txt", 9, m);
                require(r.size() == (m == 13 ? 40 : m == 14 ? 5 : 14), "nine-label row count");
                roots.insert(roots.end(), r.begin(), r.end());
            }
        require(roots.size() == (n == 7 ? 309 : n == 8 ? 68 : 59), "catalogue row count");
        int added = 0;
        do {
            Big value[512];
            for (int i = 0; i < 1 << n; i++)
                if (pc(i) == 4) {
                    int image = 0;
                    for (int j = i; j; j &= j - 1)
                        image |= 1 << p[pos(j)];
                    value[i] = Big::unit(index[image]);
                }
            for (auto &f : roots) {
                Big code{};
                for (int g : f)
                    code |= value[g];
                auto &slot = catalog[n].find(code);
                if (!slot) {
                    slot = code;
                    if (size_t(++added) >= catalog[n].limit)
                        throw runtime_error("table overflow");
                }
            }
        } while (next_permutation(p.begin(), p.end()));
        require(added == (n == 7 ? 665021 : n == 8 ? 468020 : 2618280), "coverage input changed");
        cout << "labels " << n << " rows " << added << endl;
    }
    for (int n : {7, 8}) {
        auto rows = listrows("data/pre" + to_string(n) + "_need.txt", 8, n);
        require(rows.size() == (n == 7 ? 9201 : 4322), "precount");
        for (auto &r : rows)
            eligible8[n].insert(invariant(r.data(), n));
    }
}
struct CertificateTable {
    string file;
    set<Row> tests, seen;
    U count = 0;
    void loadFile(const string &name, int n, int m = 0) {
        file = name;
        read("data/" + name, n, m, [&](const Row &g, istream &src) {
            count += verify(n, g, src);
            require(tests.insert(g).second, "duplicate certificate");
        });
        cout << file << " checked=" << tests.size() << " inequalities=" << count << endl;
    }
    bool proves(const Row &g) {
        if (!tests.contains(g))
            return false;
        seen.insert(g);
        return true;
    }
    void finish() {
        cout << file << " used=" << seen.size() << " available=" << tests.size() << endl;
        require(seen == tests, "unused certificates");
    }
} singles, common, finalRows;
// Refinement uses the full multiset of incident edge color lists. Individualize
// every vertex of a tied cell in turn, then compare the resulting block lists.
template <int N> Row refine(const Row &G, array<int, N> c) {
    while (true) {
        array<vector<U>, N> sig{};
        for (int i = 0; i < N; i++)
            sig[i].push_back(c[i]);
        for (int e : G) {
            U color = 0;
            for (int u = e; u; u &= u - 1)
                color += 1ULL << (3 * c[pos(u)]);
            for (int u = e; u; u &= u - 1)
                sig[pos(u)].push_back(color);
        }
        for (auto &s : sig)
            sort(s.begin() + 1, s.end());
        array<int, N> ord{};
        iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int i, int j) { return sig[i] < sig[j]; });
        array<int, N> d{};
        for (int i = 1; i < N; i++)
            d[ord[i]] = d[ord[i - 1]] + (sig[ord[i - 1]] != sig[ord[i]]);
        if (c == d)
            break;
        c = d;
    }
    int mask[N] = {};
    for (int i = 0; i < N; i++)
        mask[c[i]] |= 1 << i;
    int cell = 0;
    for (int u : mask)
        if (pc(u) > 1 && (!cell || pc(u) < pc(cell)))
            cell = u;
    if (!cell) {
        Row out;
        for (int e : G) {
            int a = 0;
            for (int u = e; u; u &= u - 1)
                a |= 1 << c[pos(u)];
            out.push_back(a);
        }
        sort(out.begin(), out.end());
        return out;
    }
    Row best;
    for (int u = cell; u; u &= u - 1) {
        array<int, N> a = c;
        a[pos(u)] = N - 1;
        auto child = refine<N>(G, a);
        if (best.empty() || child < best)
            best = child;
    }
    return best;
}

struct Eleven {
    vector<Move> delta[2048];
    Big state[2048]{};
    int deg[11]{};
    Row partial, pool;
    Rows ten[20];
    set<Row> keys[20];
    set<array<int, 10>> profiles[20];
    Eleven() {
        ten[18] = listrows("data/c18.strict.txt", 10);
        ten[19] = listrows("data/c19.rem", 10);
        require(ten[18].size() == 31 && ten[19].size() == 4, "unexpected root list");
        for (int s : {18, 19})
            for (auto &r : ten[s]) {
                require(int(r.size()) == s, "size mismatch");
                keys[s].insert(refine<10>(r, {}));
                array<int, 10> profile{};
                for (int e : r)
                    for (int u = e; u; u &= u - 1)
                        profile[pos(u)]++;
                sort(profile.begin(), profile.end());
                profiles[s].insert(profile);
            }
        for (int n : {9, 8, 7})
            for (int mask = 1024; mask < 2048; mask++)
                if (pc(mask) == n) {
                    int j = 0;
                    for (int e = 0; e < 2048; e++)
                        if (pc(e) == 4 && match(mask, e))
                            delta[e].push_back({Big::unit(j++), mask, n});
                    require(j == (n == 9 ? 126 : n == 8 ? 70 : 35), "wrong projection");
                }
        for (int x = 1024; x < 2048; x++)
            if (pc(x) == 4)
                pool.push_back(x);
    }
    bool valid11(int e) {
        for (const auto &t : delta[e]) {
            auto k = state[t.mask] | t.bitmask;
            if (sizekey(k) >= (t.len == 9 ? 13 : t.len == 8 ? 9 : 5) && !catalog[t.len].find(k))
                return false;
        }
        return true;
    }
    void put(int e) {
        partial.push_back(e);
        for (const auto &t : delta[e])
            state[t.mask] |= t.bitmask;
        for (int u = e; u; u &= u - 1)
            deg[pos(u)]++;
    }
    void back() {
        int e = partial.back();
        for (const auto &t : delta[e])
            state[t.mask] ^= t.bitmask;
        for (int u = e; u; u &= u - 1)
            deg[pos(u)]--;
        partial.pop_back();
    }
    bool project(int omit, int s) {
        if (s > 19)
            return false;
        Row r;
        array<int, 10> p{};
        for (int e : partial)
            if (!(e & omit)) {
                int x = e < 1024 ? e : (e ^ 1024) | omit;
                r.push_back(x);
                for (int u = x; u; u &= u - 1)
                    p[pos(u)]++;
            }
        require(int(r.size()) == s, "bad deletion");
        sort(p.begin(), p.end());
        if (!profiles[s].contains(p))
            return false;
        return keys[s].contains(refine<10>(r, {}));
    }
};
constexpr int z = 1024, y = 2048;
struct Side : Eleven {
    Rows kept[7];
    U visited = 0;
    int nbase = 0;
    bool testSmall(int e) {
        for (const Move &t : delta[e])
            if (t.len == 8) {
                int k = sizekey(state[t.mask]);
                if (k != 6 && k != 7)
                    continue;
                int list[8], j = 0;
                for (int x : partial)
                    if (match(t.mask, x))
                        list[j++] = x;
                list[j++] = e;
                require(j == k + 1, "projection count");
                if (!eligible8[j].contains(invariant(list, j)))
                    return false;
            }
        return true;
    }
    bool accept(int e, int a) {
        for (int i = 0; i < 10; i++)
            if (!(e >> i & 1) && deg[i] < a)
                return false;
        if (!valid11(e) || !testSmall(e))
            return false;
        put(e);
        for (int i = 0; i < 10; i++)
            if (!(e >> i & 1)) {
                int k = int(partial.size()) - deg[i];
                if (k >= 18 && !project(1 << i, k)) {
                    back();
                    return false;
                }
            }
        back();
        return true;
    }
    void grow(int a, const Row &choices) {
        visited++;
        kept[a].emplace_back(partial.begin() + nbase, partial.end());
        if (a == 24 - nbase)
            return;
        require(a < int(size(kept)) - 1, "side too large");
        Row filtered;
        // Every test for a candidate e also applies to any subchoice of
        // the previously selected markers with e. A failed test is permanent.
        for (int e : choices)
            if (accept(e, a + 1))
                filtered.push_back(e);
        while (!filtered.empty()) {
            int e = filtered.back();
            filtered.pop_back();
            put(e);
            grow(a + 1, filtered);
            back();
        }
    }
    void sides(const Row &root) {
        visited = 0;
        nbase = int(root.size());
        for (auto &r : kept)
            r.clear();
        require(nbase == 18 || nbase == 19, "base size");
        for (int e : root) {
            require(valid11(e) && testSmall(e), "base test");
            put(e);
        }
        grow(0, pool);
        while (!partial.empty())
            back();
    }
};

Rows allSides[36];
U neighbors[36][45]{}, initMask[36]{};
Rows roots;
void buildSides() {
    Side s;
    int index = 0;
    map<Row, bool> solved;
    for (int n : {19, 18})
        for (auto &r : s.ten[n]) {
            roots.push_back(r);
            s.sides(r);
            cout << ++index << " m=" << n << " survivors";
            set<Row> live;
            allSides[index].emplace_back();
            live.insert(Row{});
            for (int a = 1; a <= 24 - n; a++) {
                set<Row> next;
                for (const Row &h : s.kept[a]) {
                    bool ok = true;
                    for (int i = 0; i < a; i++) {
                        Row sub(h);
                        sub.erase(sub.begin() + i);
                        if (!live.contains(sub)) {
                            ok = false;
                            break;
                        }
                    }
                    if (!ok)
                        continue;
                    Row g(r);
                    g.insert(g.end(), h.begin(), h.end());
                    Row rep = refine<11>(g, {});
                    if (!solved.contains(rep)) {
                        bool fc = singles.proves(rep);
                        solved[rep] = fc;
                    }
                    if (!solved.at(rep)) {
                        next.insert(h);
                        allSides[index].emplace_back(h.rbegin(), h.rend());
                    }
                }
                live = std::move(next);
                cout << " " << live.size();
            }

            cout << endl;
        }
    cout << "Sides classified=" << solved.size() << endl;
}
constexpr int both = 3072;
using Action = array<U, 45>;
Row pairEdges;
int pairIds[1024];

void initialize() {
    for (int x = 1; x < 1024; x++)
        if (pc(x) == 2) {
            pairIds[x] = int(pairEdges.size());
            pairEdges.push_back(x);
        }
    require(pairEdges.size() == 45, "pairs");
}
vector<Action> automorphisms(const Row &g) {
    bool in[1024]{};
    int d[10][10]{};
    for (int e : g) {
        in[e] = true;
        for (int x = e; x; x &= x - 1)
            for (int u = e; u; u &= u - 1)
                d[pos(x)][pos(u)]++;
    }
    int perm[10]{};
    vector<Action> out;
    auto rec = [&](auto &self, int j, int available) -> void {
        if (j == 10) {
            auto permute = [&](int x) {
                int ans = 0;
                for (int u = x; u; u &= u - 1)
                    ans |= 1 << perm[pos(u)];
                return ans;
            };
            for (int e : g)
                if (!in[permute(e)])
                    return;
            Action a{};
            for (int k = 0; k < 45; k++)
                a[k] = U(1) << pairIds[permute(pairEdges[k])];
            out.push_back(a);
            return;
        }
        for (int u = available; u; u &= u - 1) {
            perm[j] = pos(u);
            bool ok = true;
            for (int t = 0; t <= j; t++)
                if (d[t][j] != d[perm[t]][perm[j]]) {
                    ok = false;
                    break;
                }
            if (ok)
                self(self, j + 1, available ^ (u & -u));
        }
    };
    rec(rec, 0, 1023);
    require(!out.empty(), "identity");
    return out;
}
U applyPerm(U subset, const Action &a) {
    U ans = 0;
    for (U w = subset; w; w &= w - 1)
        ans |= a[countr_zero(w)];
    return ans;
}
Row blocks(const Row &g, U x) {
    Row row(g);
    for (U u = x; u; u &= u - 1)
        row.push_back(both | pairEdges[countr_zero(u)]);
    return row;
}

U testedCommon = 0;
void buildCommon(const Row &base, int id) {
    auto aut = automorphisms(base);
    vector<U> current{0};
    for (int k = 1; k <= 2 && !current.empty(); k++) {
        unordered_set<U> previous(current.begin(), current.end());
        vector<U> next;

        for (U a : current) {
            for (int j = bit_width(a); j < 45; j++) {
                U b = a | (U(1) << j);
                bool possible = true;
                for (U u = a; u; u &= u - 1)
                    if (!previous.contains(b ^ (u & -u))) {
                        possible = false;
                        break;
                    }
                if (!possible)
                    continue;
                for (const auto &perm : aut)
                    if (applyPerm(b, perm) < b) {
                        possible = false;
                        break;
                    }
                if (!possible)
                    continue;
                auto g = blocks(base, b);
                ++testedCommon;
                if (common.proves(g))
                    continue;
                for (const auto &perm : aut)
                    next.push_back(applyPerm(b, perm));
                require(next.size() <= 4000000, "memory guard");
            }
        }
        sort(next.begin(), next.end());
        next.erase(unique(next.begin(), next.end()), next.end());

        for (U a : next) {
            if (k == 1)
                initMask[id] |= a;
            else
                for (U u = a; u; u &= u - 1)
                    neighbors[id][countr_zero(u)] |= a ^ (u & -u);
        }
        current = std::move(next);
    }
}
constexpr int minDegree = 5, firstTen = 18;
struct Restore12 {
    vector<Move> moves[4096];
    Row omitted[4096], present;
    Big local[4096]{};
    int sz[4096]{}, deg[12]{};
    unordered_set<U> ten[20];
    int rootSize, tag;

    U choices = 0, survive = 0, search = 0, leaves = 0, attempts = 0;
    void prepare() {
        for (auto &g : roots)
            ten[g.size()].insert(invariant(g.data(), int(g.size())));
        for (int n : {8, 9, 7, 10})
            for (int w = both; w < 4096; w++)
                if (pc(w) == n) {
                    int id = 0;
                    for (int e = 0; e < 4096; e++)
                        if (pc(e) == 4 && match(w, e)) {
                            if (n == 10)
                                omitted[e].push_back(w);
                            else
                                moves[e].push_back({Big::unit(id++), w, n});
                        }
                }
        for (int p : pairEdges)
            require(moves[both | p].size() == 182 && omitted[both | p].size() == 28, "updates");
    }
    bool checkfp(int mask, int n, int e) {
        int list[19], j = 0;
        for (int f : present)
            if (match(mask, f))
                list[j++] = f;
        list[j++] = e;
        require(n == j, "projection mismatch");
        U fp = invariant(list, j);
        return n <= 8 ? eligible8[n].contains(fp) : ten[n].contains(fp);
    }
    bool allow(int e) {
        attempts++;
        for (auto &t : moves[e]) {
            auto k = local[t.mask] | t.bitmask;
            int n = sizekey(k);
            if (n >= (t.len == 8 ? 9 : t.len == 9 ? 13 : 5) && !catalog[t.len].find(k))
                return false;
            if (t.len == 8 && (n == 7 || n == 8) && !checkfp(t.mask, n, e))
                return false;
        }
        for (int w : omitted[e]) {
            int n = sz[w] + 1;
            if (n > rootSize)
                return false;
            if (n >= firstTen && !checkfp(w, n, e))
                return false;
        }
        return true;
    }
    void push(int e) {
        present.push_back(e);
        for (auto &t : moves[e])
            local[t.mask] |= t.bitmask;
        for (int w : omitted[e])
            sz[w]++;
        for (int u = e; u; u &= u - 1)
            deg[pos(u)]++;
    }
    void pop() {
        int e = present.back();
        for (auto &t : moves[e])
            local[t.mask] ^= t.bitmask;
        for (int w : omitted[e])
            sz[w]--;
        for (int u = e; u; u &= u - 1)
            deg[pos(u)]--;
        present.pop_back();
    }
    void dfs(U avail, int left) {
        ++search;
        int required = 0, total = 0;
        for (int i = 0; i < 10; i++) {
            if (deg[i] + left < minDegree)
                return;
            total += max(0, minDegree - deg[i]);
            if (deg[i] + left == minDegree)
                required |= 1 << i;
        }
        if (total > left * 2 || popcount(avail) < left)
            return;
        if (left == 0) {
            require(present.size() == 29 && deg[10] >= minDegree && deg[11] >= minDegree,
                    "terminal");
            leaves++;
            require(leaves < 50000, "cap");
            require(finalRows.proves(present), "unproved terminal");
            return;
        }
        U valid = 0;
        for (U u = avail; u; u &= u - 1) {
            int i = countr_zero(u), p = pairEdges[i];
            if (match(p, required) && popcount(avail & neighbors[tag][i]) >= left - 1 &&
                allow(both | p))
                valid |= u & -u;
        }
        while (popcount(valid) >= left) {
            int i = countr_zero(valid);
            valid &= valid - 1;
            U nxt = valid & neighbors[tag][i];
            if (popcount(nxt) < left - 1)
                continue;
            push(both | pairEdges[i]);
            dfs(nxt, left - 1);
            pop();
        }
    }
    void solve(int id, const Row &root) {
        tag = id;
        rootSize = int(root.size());
        for (int e : root) {
            require(allow(e), "invalid core");
            push(e);
        }
        const auto &pool = allSides[id];
        for (size_t i = 0; i < pool.size(); i++) {
            auto &a = pool[i];
            bool good = true;
            for (int e : a) {
                if (!allow(e)) {
                    good = false;
                    break;
                }
                push(e);
            }
            if (good)
                for (size_t j = i; j < pool.size(); j++) {
                    choices++;
                    const auto &b = pool[j];
                    int need = 29 - rootSize - int(a.size()) - int(b.size());
                    if (need < 0 || need + int(min(a.size(), b.size())) < minDegree)
                        continue;
                    for (int e : b) {
                        int f = e - z + y;
                        if (!allow(f))
                            break;
                        push(f);
                    }
                    if (present.size() == root.size() + a.size() + b.size()) {
                        ++survive;
                        dfs(initMask[id], need);
                    }
                    while (present.size() > root.size() + a.size())
                        pop();
                }
            while (present.size() > root.size())
                pop();
        }
        while (!present.empty())
            pop();
        cout << id << " pairs=" << choices << " viable=" << survive << " nodes=" << search
             << " tries=" << attempts << " leaves=" << leaves << endl;
    }
};

int main() {
    try {
        load();
        singles.loadFile("side.proofs", 11);
        common.loadFile("c2.proofs", 12);
        finalRows.loadFile("hits12.proofs", 12, 29);
        buildSides();
        initialize();
        static Restore12 r;
        r.prepare();
        require(roots.size() == 35, "ten-point root count");
        for (int j = 1; j <= 35; j++) {
            buildCommon(roots[j - 1], j);
            r.solve(j, roots[j - 1]);
        }
        cout << "Common choices classified=" << testedCommon << endl;
        singles.finish();
        common.finish();
        finalRows.finish();
        cout << "PASS every pair meets at least 12 sets" << endl;
        return 0;
    } catch (exception &ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
