// Exhaustive 24-edge classification on eleven points.
// No solver or external library is used. See README.md for input contracts.
// Standalone exact allocation replay. Each source row must be used exactly once.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <numeric>
#include <map>
#include <unordered_set>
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
        require(bool(s >> m) && m >= 1 && m <= 24 && (!size || m == size), "bad length");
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
    // <=24 edges, n<=11 and every amount<=10^6 keep every product below 2^49.
    require(n <= 11, "dimension");
    I w[11]{}, sums[2048]{}, count = 0;
    for (int i = 0; i < n; i++) {
        w[i] = nat(s);
        require(w[i] > 0, "zero weight");
    }
    for (int x = 1; x < (1 << n); x++)
        sums[x] = sums[x & (x - 1)] + w[countr_zero(unsigned(x))];
    for (int i = 0; i < n; i++) {
        int bit = 1 << i, k = 0, link[24];
        I price[24], cost = 0;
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

// A key is a relabeling on the original labels. For a positive match we
// always compare the entire family, never just an invariant. Marked=true
// fixes labels 0,1,2 in that order.
Row orbit(const Row &f, bool marked = false) {
    array<array<int, 11>, 11> table{};
    for (int x : f)
        for (int a = x; a; a &= a - 1)
            for (int b = x; b; b &= b - 1)
                table[pos(a)][pos(b)]++;
    int label[11], image[11];
    for (int j = 0; j < 11; j++)
        label[j] = table[j][j] + (marked && j < 3 ? (j + 1) * 40 : 0);
    for (int i = 0; i < 11; i++) {
        for (int j = 0; j < 11; j++)
            table[i][j] += 32 * label[j];
        sort(table[i].begin(), table[i].end());
    }
    array<int, 11> order;
    iota(order.begin(), order.end(), 0);
    int fixed = marked ? 3 : 0;
    stable_sort(order.begin() + fixed, order.end(), [&](int i, int j) {
        return label[i] == label[j] ? table[i] < table[j] : label[i] < label[j];
    });
    Row best, trial(f.size());
    auto permute = [&](auto &&self, int i) -> void {
        if (i == 11) {
            for (int j = 0; j < 11; j++)
                image[order[j]] = 1 << j;
            for (size_t j = 0; j < f.size(); j++) {
                int out = 0;
                for (int bits = f[j]; bits; bits &= bits - 1)
                    out += image[pos(bits)];
                trial[j] = out;
            }
            sort(trial.begin(), trial.end());
            if (best.empty() || trial < best)
                best = trial;
            return;
        }
        int j = i + 1;
        while (j < 11 && label[order[i]] == label[order[j]] && table[order[i]] == table[order[j]])
            j++;
        if (!label[order[i]]) {
            self(self, j);
            return;
        }
        do {
            self(self, j);
        } while (next_permutation(order.begin() + i, order.begin() + j));
    };
    permute(permute, fixed);
    return best;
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
Rows bases[20];
unordered_set<U> allowed[20];
struct Effect {
    Big coord;
    unsigned short mask;
    unsigned char n;
};
vector<Effect> changes[2048];
Big state[2048];
int length[2048], deg[11];
Row chosen;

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
        for (int mask = 0; mask < 2048; mask++)
            if (pc(mask) == n) {
                int j = 0;
                for (int x = 0; x < 2048; x++)
                    if ((x & mask) == x && pc(x) == 4) {
                        changes[x].push_back({Big::unit(j++), static_cast<unsigned short>(mask),
                                              static_cast<unsigned char>(n)});
                    }
                require(j == count, "projection indexing");
            }
    }
    bases[18] = listrows("data/c18.strict.txt", 10, 18);
    bases[19] = listrows("data/c19.rem", 10, 19);
    for (int m : {7, 8, 18, 19}) {
        if (m < 9)
            bases[m] = listrows(path_prefix + "pre" + to_string(m) + "_need.txt", 8, m);
        require(bases[m].size() == (m == 7    ? 9201
                                    : m == 8  ? 4322
                                    : m == 18 ? 31
                                              : 4),
                "pruning list changed");
        for (auto &f : bases[m])
            allowed[m].insert(invariant(f.data(), m));
    }
}
bool look(int mask, int x, int k) {
    int a[20], n = 0;
    for (int y : chosen)
        if ((mask & y) == y)
            a[n++] = y;
    if (x)
        a[n++] = x;
    if (n != k)
        throw runtime_error("wrong size");
    return allowed[k].contains(invariant(a, k));
}
bool ok(int e) {
    for (auto &t : changes[e]) {
        int k = length[t.mask] + 1;
        if (k >= (t.n == 7 ? 5 : t.n == 8 ? 9 : 13)) {
            if (!catalog[t.n].find(state[t.mask] | t.coord))
                return false;
        } else if (t.n == 8 && k >= 7 && !look(t.mask, e, k))
            return false;
    }
    return true;
}
void add(int e) {
    for (auto &t : changes[e]) {
        length[t.mask]++;
        state[t.mask] |= t.coord;
    }
    for (int x = e; x; x &= x - 1)
        deg[pos(x)]++;
    chosen.push_back(e);
}
void undo() {
    int e = chosen.back();
    chosen.pop_back();
    for (auto &t : changes[e]) {
        length[t.mask]--;
        state[t.mask] ^= t.coord;
    }
    for (int x = e; x; x &= x - 1)
        deg[pos(x)]--;
}

namespace Low {

set<Row> need, found;
I nodes = 0, tests = 0, closures = 0, passed = 0;
int d;
void generate(int *pool, int count, int left) {
    ++nodes;
    int compulsory = 0, deficits = 0, pivot = 0, largest = 0;
    for (int i = 0; i < 10; i++) {
        int deficit = max(0, d - deg[i]);
        if (deficit > left)
            return;
        if (deficit == left)
            compulsory |= 1 << i;
        deficits += deficit;
        if (deficit > largest) {
            largest = deficit;
            pivot = 1 << i;
        }
    }
    if (deficits > 3 * left)
        return;
    if (!left) {
        closures++;
        for (int i = 0; i < 10; i++) {
            int k = 24 - deg[i];
            if (k >= 18 && !look(2047 ^ (1 << i), 0, k))
                return;
        }
        passed++;
        Row r = orbit(chosen);
        if (!need.contains(r)) {
            for (int x : chosen)
                cout << x << " ";
            cout << endl;
            throw runtime_error("missing low-minimum family");
        }
        found.insert(r);
        return;
    }
    // The first retained block meeting the pivot in a proposed completion
    // is forced to be one of these choices. Nonincident choices stay free.
    int next[120], n = 0;
    for (int i = 0; i < count; i++) {
        int e = pool[i];
        if ((e & compulsory) != compulsory)
            continue;
        ++tests;
        if (ok(e))
            next[n++] = e;
    }
    if (n < left)
        return;
    int *first =
        pivot ? stable_partition(next, next + n, [&](int e) { return e & pivot; }) : next + n;
    for (int i = 0; next + i < first && i + left <= n; i++) {
        add(next[i]);
        generate(next + i + 1, n - i - 1, left - 1);
        undo();
    }
}
void run(int minimum) {
    tests = nodes = closures = passed = 0;
    need.clear();
    found.clear();
    d = minimum;
    if (d == 6) {
        I inequalities = 0;
        read("data/positive.txt", 11, 24, [&](auto &f, auto &s) {
            require(need.insert(orbit(f)).second, "duplicate certificate orbit");
            inequalities += verify(11, f, s);
        });
        require(need.size() == 760, "incomplete positive coverage");
        cout << "verified 760 certificates, inequalities " << inequalities << endl;
    } else {
        auto lift = listrows("data/lift11.txt", 11, 24);
        require(lift.size() == 1, "lift mismatch");
        need.insert(orbit(lift.front()));
    }
    int pool[120], count = 0;
    for (int e = 2047; e >= 1024; e--)
        if (pc(e) == 4)
            pool[count++] = e;
    int j = 0;
    for (auto &b : bases[24 - d]) {
        for (int e : b)
            add(e);
        generate(pool, count, d);
        while (!chosen.empty())
            undo();
        ++j;
        if (j % 5 == 0)
            cout << "minimum " << d << " bases " << j << " nodes " << nodes << " orbits "
                 << found.size() << endl;
    }
    require(found == need && passed == (d == 5 ? 4 : 3838), "independent totals changed");
    cout << "PASS minimum " << d << " bases " << j << " nodes " << nodes << " tests " << tests
         << " full " << closures << " pass " << passed << " accounted orbits " << found.size()
         << endl;
}

} // namespace Low

namespace Rich {

constexpr int a = 512, x = 1024;
I attempted = 0, admitted = 0, nodes = 0, passed = 0;

void fill(int *pool, int n, int left) {
    ++nodes;
    int need = 0, sum = 0, pivot = 0, highest = 0;
    for (int i = 0; i < 9; i++) {
        int d = max(0, 7 - deg[i]);
        if (d > left)
            return;
        if (d == left)
            need |= 1 << i;
        if (d > highest) {
            pivot = 1 << i;
            highest = d;
        }
        sum += d;
    }
    if (sum > 3 * left)
        return;
    if (!left) {
        ++passed;
        return;
    }
    int local[84], k = 0;
    for (int j = 0; j < n; j++) {
        int e = pool[j];
        if ((e & need) == need && ok(e))
            local[k++] = e;
    }
    if (k < left)
        return;
    int *stop =
        pivot ? stable_partition(local, local + k, [&](int e) { return e & pivot; }) : local + k;
    for (int j = 0; j + left <= k && local + j < stop; j++) {
        add(local[j]);
        fill(local + j + 1, k - j - 1, left - 1);
        undo();
    }
}
void search(int s) {
    attempted = admitted = nodes = passed = 0;
    for (int m = 13; m <= 15; m++) {
        for (auto &f : listrows("data/roots" + to_string(m) + ".txt", 9, m)) {
            for (int e : f)
                add(e);
            int pool[84], n = 0;
            for (int e = 0; e < a; e++)
                if (pc(e) == 3 && ok(a | e))
                    pool[n++] = a | e;
            for (int b = 1; b < a; b *= 2)
                for (int leaves = 0; leaves < a; leaves++) {
                    int t = s - pc(leaves);
                    if ((leaves & b) || t < 0 || t > 1)
                        continue;
                    attempted += t ? 56 : 1;
                    for (int z = leaves; z; z &= z - 1) {
                        int e = a | b | x | (z & -z);
                        if (!ok(e))
                            break;
                        add(e);
                    }
                    if (chosen.size() == m + s - t) {
                        auto test = [&]() {
                            ++admitted;
                            fill(pool, n, 24 - m - s);
                        };
                        if (!t)
                            test();
                        else
                            for (int y = 1; y < a; y *= 2)
                                for (int z = 1; z < y; z *= 2)
                                    if (y != b && z != b)
                                        for (int p : {a, b}) {
                                            int e = x | p | y | z;
                                            if (!ok(e))
                                                continue;
                                            add(e);
                                            test();
                                            undo();
                                        }
                    }
                    while (chosen.size() > m)
                        undo();
                }
            while (!chosen.empty())
                undo();
        }
    }
    cout << "star degree " << s << " placements " << attempted << " admitted " << admitted
         << " nodes " << nodes << " surviving " << passed << endl;
    require(!passed, "uncovered rich deletion");
}

} // namespace Rich

namespace High {

using W = array<int, 3>;
map<Row, Row> memo;
Row canonical_marked(Row f) {
    sort(f.begin(), f.end());
    auto [it, inserted] = memo.try_emplace(f);
    if (inserted)
        it->second = orbit(f, true);
    return it->second;
}
Row at(const Row &f, int i) {
    Row link;
    for (int x : f)
        if (x >> i & 1)
            link.push_back(x);
    return canonical_marked(link);
}
map<Row, set<W>> proven[3];
void receipts() {
    ifstream in("data/local.txt");
    require(bool(in), "missing local receipts");
    string line;
    I checks = 0, number = 0;
    while (getline(in, line)) {
        istringstream z(line);
        int i, n;
        W w;
        require(bool(z >> i) && i >= 0 && i < 3, "invalid center");
        int cost[11];
        for (int j = 0; j < 11; j++) {
            require(bool(z >> cost[j]) && cost[j] > 0 && cost[j] <= 360, "bad local price");
            if (j < 3)
                w[j] = cost[j];
            else
                require(cost[j] == w[2], "nonuniform leaf");
        }
        require(w[0] >= w[2] && w[1] >= w[2], "unexpected decreased weight");
        int common = gcd(w[0], gcd(w[1], w[2]));
        for (auto &y : w)
            y /= common;
        require(bool(z >> n) && n > 0 && n <= 24, "invalid row");
        Row f(n), triples;
        for (int &e : f) {
            require(bool(z >> e) && e > 0 && e < 2048 && pc(e) == 4, "bad 4-set");
            if (e >> i & 1)
                triples.push_back(e ^ (1 << i));
        }
        require(set<int>(f.begin(), f.end()).size() == n, "repeated block");
        I total = 0, mass[24]{};
        int m = int(triples.size());
        for (int j = 0; j < m; j++) {
            require(bool(z >> mass[j]) && mass[j] >= 0 && mass[j] <= 100000000, "bad local mass");
            total += mass[j];
        }
        z >> ws;
        require(total > 0 && z.eof(), "extra certificate data");
        for (int set = 0; set < 2048; set++)
            if (!(set >> i & 1)) {
                I score = 0, budget = 0;
                bool admissible = true;
                for (int j = 0; j < m; j++) {
                    int shared = set & triples[j];
                    if (triples[j] == shared && set != shared) {
                        admissible = false;
                        break;
                    }
                    score += mass[j] * ((1 << pc(shared)) - 1);
                }
                if (!admissible)
                    continue;
                for (int x = set; x; x &= x - 1)
                    budget += cost[pos(x)];
                if (cost[i] * score > budget * total)
                    throw runtime_error("invalid local inequality");
                checks++;
            }
        ++number;
        proven[i][at(f, i)].insert(w);
    }
    require(in.eof(), "receipt stream failed");
    require(number == 4602 && checks == 2669336, "local totals");
    cout << "PASS local weights " << number << " admissible subsets " << checks << endl;
}
bool prune(const Row &f, bool pure) {
    auto &x = proven[2][at(f, 2)];
    require(!x.empty(), "missing star support");
    auto &a = proven[0][at(f, 0)];
    // Choose the orientation of a pure tip so that a fails at price 3/2.
    W balanced{3, 3, 2};
    if (pure && a.contains(balanced) && x.contains(balanced))
        return true;
    auto &b = proven[1][at(f, 1)];
    for (auto &w : x)
        if ((w[0] == w[2] || a.contains(w)) && (w[1] == w[2] || b.contains(w)))
            return true;
    return false;
}
set<Row> seeds(int s, bool pure) {
    Row f;
    for (int i = 0; i < s - int(!pure); i++)
        f.push_back(7 | (8 << i));
    if (pure)
        return {canonical_marked(f)};
    set<Row> out;
    for (int x = 1; x < 256; x++)
        if (pc(x) == 2) {
            f.push_back(5 | (x << 3));
            out.insert(canonical_marked(f));
            f.pop_back();
        }
    return out;
}
bool capacity(bool pure) {
    int shortage = 0, worst = 0;
    for (int i = 0; i < 11; i++) {
        int target = i == 0 ? 12 : i == 1 ? 11 + pure : 7;
        int d = max(0, target - deg[i]);
        shortage += d;
        worst = max(worst, d);
    }
    int left = 24 - int(chosen.size());
    return shortage <= 4 * left && worst <= left;
}
set<Row> walk(const set<Row> &start, int which, bool pure) {
    // Breadth by size. The second walk adds only b-edges avoiding a,x.
    array<set<Row>, 25> layer;
    for (auto &f : start)
        layer[f.size()].insert(f);
    I nodes = 0, closed = 0;
    set<Row> result;
    for (int j = 7; j <= 24; j++)
        for (auto &f : layer[j]) {
            ++nodes;
            if (prune(f, pure)) {
                ++closed;
                continue;
            }
            for (int e : f)
                add(e);
            if (capacity(pure)) {
                if (deg[which] >= (which == 0 ? 12 : 11 + pure) && (which == 0 || j >= 13))
                    result.insert(f);
                if (j < 24)
                    for (int e = 1; e < 2048; e++) {
                        if (pc(e) != 4 || (which == 0 ? ((e & 5) != 1) : ((e & 7) != 2)) ||
                            binary_search(f.begin(), f.end(), e) || !ok(e))
                            continue;
                        chosen.push_back(e);
                        layer[j + 1].insert(canonical_marked(chosen));
                        chosen.pop_back();
                    }
            }
            while (!chosen.empty())
                undo();
        }
    cout << "anchor " << which << " generated " << nodes << " repaired " << closed << " passed "
         << result.size() << endl;
    return result;
}
struct Record {
    unsigned char row[11]{}, degree[8]{};
};
vector<Record> older[12];
void tables() {
    for (Big k : catalog[8].entries)
        if (k) {
            Record r;
            int n = 0, i = 0;
            for (int z = 1; z < 256; z++)
                if (pc(z) == 4) {
                    if (k.has(i)) {
                        require(n < 11, "too many eight-label edges");
                        r.row[n++] = static_cast<unsigned char>(z);
                        for (int u = z; u; u &= u - 1)
                            r.degree[pos(u)]++;
                    }
                    i++;
                }
            require(n >= 9, "bad eight-label seed");
            older[n].push_back(r);
        }
}
I tried, fit, nodes;
void fill(int *pool, int n, int left) {
    nodes++;
    if (!left)
        throw runtime_error("uncovered short completion");
    int mandatory = 0, pivot = 0, maximum = 0, sum = 0;
    for (int i = 3; i < 11; i++) {
        int d = max(0, 7 - deg[i]);
        if (d > left)
            return;
        if (d == left)
            mandatory |= 1 << i;
        if (d > maximum) {
            maximum = d;
            pivot = 1 << i;
        }
        sum += d;
    }
    if (sum > 4 * left)
        return;
    int next[70], k = 0;
    for (int j = 0; j < n; j++)
        if ((pool[j] & mandatory) == mandatory && ok(pool[j]))
            next[k++] = pool[j];
    if (k < left)
        return;
    int *end =
        pivot ? stable_partition(next, next + k, [&](int e) { return e & pivot; }) : next + k;
    for (int j = 0; j + left <= k && next + j < end; j++) {
        add(next[j]);
        fill(next + j + 1, k - j - 1, left - 1);
        undo();
    }
}
void finish(const set<Row> &list) {
    int pool[70], count = 0;
    for (int z = 1; z < 256; z++)
        if (pc(z) == 4)
            pool[count++] = z << 3;
    for (auto &f : list) {
        for (int e : f)
            add(e);
        int h = 24 - int(f.size());
        if (h >= 9) {
            require(h <= 11, "bad leaf size");
            tried += older[h].size();
            for (auto &r : older[h]) {
                int i = 0;
                while (i < 8 && r.degree[i] + deg[3 + i] >= 7)
                    i++;
                if (i != 8)
                    continue;
                fit++;
                for (int j = 0; j < h; j++) {
                    int e = r.row[j] << 3;
                    if (!ok(e))
                        break;
                    add(e);
                }
                if (chosen.size() == 24)
                    throw runtime_error("uncovered long completion");
                while (chosen.size() > f.size())
                    undo();
            }
        } else
            fill(pool, count, h);
        while (!chosen.empty())
            undo();
    }
}
void high(bool pure) {
    string file = pure ? "pure" : "exception";
    tried = fit = nodes = 0;
    size_t nfirst = 0, nsecond = 0;
    for (int s = 7; s <= 8 + int(!pure); s++) {
        cout << file << " degree " << s << endl;
        auto first = walk(seeds(s, pure), 0, pure);
        auto second = walk(first, 1, pure);
        nfirst += first.size();
        nsecond += second.size();
        finish(second);
    }
    cout << "PASS " << file << " total anchor counts " << nfirst << " " << nsecond
         << " long assignments " << tried << " degree fit " << fit << " short assignment nodes "
         << nodes << " surviving 0" << endl;
}
} // namespace High

// The lower witness. A test at i consists of the half-cube avoiding i
// and the up-set of the listed bases. All counts are on original labels.
namespace Negative {
using Cube = array<bool, 2048>;
using Counts = array<int, 11>;
Counts degree(const Row &f) {
    Counts result{};
    for (int e : f)
        for (int x = e; x; x &= x - 1)
            result[pos(x)]++;
    sort(result.begin(), result.end());
    return result;
}
int add_slice(const Cube &layer, Counts &balance, int multiplicity) {
    int count = 0;
    for (int a = 0; a < 2048; a++)
        if (layer[a]) {
            ++count;
            for (int i = 0; i < 11; i++)
                balance[i] += multiplicity * ((a >> i & 1) ? 1 : -1);
            for (int b = 0; b < 2048; b++)
                if (layer[b] && !layer[a | b])
                    throw runtime_error("slice fails union closure");
        }
    return count * multiplicity;
}
void check() {
    const auto lift = listrows("data/lift11.txt", 11, 24);
    require(lift.size() == 1, "expected a single lift");
    const Row &f = lift.front();
    const Rows bases = {{7, 11},
                        {7, 11},
                        {7},
                        {11},
                        {23, 27, 1616, 1680, 1808},
                        {39, 43, 1632, 1696, 1824},
                        {71, 75, 1616, 1632, 1728, 1856},
                        {135, 139, 1680, 1696, 1728, 1920},
                        {263, 267, 1808, 1824, 1856, 1920},
                        {519, 523, 1616, 1632, 1680, 1696, 1728, 1808, 1824, 1856, 1920},
                        {1031, 1035, 1616, 1632, 1680, 1696, 1728, 1808, 1824, 1856, 1920}};
    const Counts multiplicity = {484, 484, 176, 176, 12, 12, 20, 20, 20, 89, 89};
    Cube generated{};
    generated[0] = true;
    for (int e : f)
        for (int s = 0; s < 2048; s++)
            if (generated[s])
                generated[s | e] = true;
    Counts balance{};
    int size = add_slice(generated, balance, 1);
    require(size == 408, "untagged count");
    int available = 0, full = 0;
    for (int tag = 0; tag < 8192; tag++) {
        available += pc(tag) == 7;
        full += pc(tag) > 7;
    }
    int copies = accumulate(multiplicity.begin(), multiplicity.end(), 0);
    require(copies <= available, "insufficient seven-element tags");
    for (int i = 0; i < 11; i++) {
        require(multiplicity[i] > 0, "invalid slice multiplicity");
        Cube test{};
        for (int s = 0; s < 2048; s++) {
            test[s] = !(s >> i & 1);
            for (int g : bases[i])
                if ((s & g) == g)
                    test[s] = true;
            if (generated[s] && !test[s])
                throw runtime_error("untagged slice not contained");
        }
        size += add_slice(test, balance, multiplicity[i]);
    }
    // All larger tags carry the full 11-cube, of balance zero.
    size += 2048 * full;
    require(size == 7080662 && *max_element(balance.begin(), balance.end()) < 0, "witness failure");
    cout << "PASS witness tags " << copies << " of " << available << " full cubes " << full
         << " rows " << size << " balances";
    for (int x : balance)
        cout << " " << x;
    cout << endl;
    // Once uniqueness is proved, each 25th edge must allow every deletion
    // to have the same degree multiset. An incompatible deletion rules it out.
    int excluded = 0;
    auto expected = degree(f);
    for (int e = 0; e < 2048; e++)
        if (pc(e) == 4 && !binary_search(f.begin(), f.end(), e)) {
            bool rejected = false;
            Row g = f;
            for (size_t i = 0; i < g.size(); i++) {
                g[i] = e;
                if (degree(g) != expected) {
                    rejected = true;
                    break;
                }
                g[i] = f[i];
            }
            require(rejected, "uncovered one-edge extension");
            ++excluded;
        }
    require(excluded == 306, "wrong extension count");
    cout << "PASS incompatible one-edge extensions " << excluded << endl;
}
} // namespace Negative
int main() {
    try {
        load();
        Low::run(5);
        Low::run(6);
        for (int s = 7; s <= 9; s++)
            Rich::search(s);
        High::receipts();
        High::tables();
        High::high(true);
        High::high(false);
        Negative::check();
        cout << "PASS unique 24-edge non-FC orbit on 11 labels, F(11) = 25" << endl;
    } catch (const exception &e) {
        cerr << "FAILED: " << e.what() << endl;
        return 1;
    }
}
