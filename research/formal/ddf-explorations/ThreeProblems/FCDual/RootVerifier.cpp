// Integer proof search for stable Poonen tests on at most ten points.
// Each run verifies one weight vector from scratch. No numerical solver is trusted.
// Input: n, n nonnegative weights, m, m block masks. Each mask must have four bits.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int D = 1024;
using Sets = bitset<D>;

// An included mask lies on the source side. Its cut costs the sum of all
// negative magnitudes plus the total signed share of the included masks.
// Implications and forced decisions cost more than that threshold. Thus a
// flow reaching the threshold rules out negative share without needing to
// solve the remaining binary union constraints. Each child only adds arcs.
// Save the residual capacities so both children start with the parent flow.
struct Edge {
    int v, cap, next;
};
struct Network {
    int n, source, sink;
    array<int, D + 2> head, level, next, queue;
    vector<Edge> arcs;
    vector<pair<int, int>> undo;
    explicit Network(int count) : n(count + 2), source(count), sink(count + 1) {
        head.fill(-1);
        arcs.reserve(100000);
        undo.reserve(100000);
    }
    void add(int u, int v, int cap) {
        if (u == v || !cap)
            return;
        arcs.push_back({v, cap, head[u]});
        head[u] = int(arcs.size()) - 1;
        arcs.push_back({u, 0, head[v]});
        head[v] = int(arcs.size()) - 1;
    }
    bool bfs() {
        fill_n(level.data(), n, -1);
        int tail = 1;
        queue[0] = source;
        level[source] = 0;
        for (int p = 0; p < tail; p++) {
            const int u = queue[p];
            if (level[sink] != -1 && level[u] >= level[sink])
                break;
            for (int j = head[u]; j != -1; j = arcs[j].next) {
                const auto &a = arcs[j];
                if (!a.cap || level[a.v] != -1)
                    continue;
                queue[tail++] = a.v;
                level[a.v] = level[u] + 1;
            }
        }
        return level[sink] != -1;
    }
    int push(int u, int bound) {
        if (u == sink)
            return bound;
        int pushed = 0;
        for (int &j = next[u]; j != -1; j = arcs[j].next) {
            auto &a = arcs[j];
            if (!a.cap || level[a.v] != level[u] + 1)
                continue;
            int z = push(a.v, min(bound - pushed, a.cap));
            if (z) {
                a.cap -= z;
                arcs[j ^ 1].cap += z;
                undo.emplace_back(j, z);
                pushed += z;
                if (pushed == bound)
                    break;
            }
        }
        return pushed;
    }
    int augment(int needed) {
        while (needed > 0 && bfs()) {
            copy_n(head.data(), n, next.data());
            int delta = push(source, needed);
            if (!delta)
                throw logic_error("broken blocking flow");
            needed -= delta;
        }
        return needed;
    }
    struct Mark {
        size_t edges, changes;
    };
    Mark mark() const {
        return {arcs.size(), undo.size()};
    }
    void restore(Mark s) {
        while (undo.size() > s.changes) {
            auto [j, z] = undo.back();
            undo.pop_back();
            arcs[j].cap += z;
            arcs[j ^ 1].cap -= z;
        }
        while (arcs.size() > s.edges) {
            int j = int(arcs.size()) - 1;
            head[arcs[j ^ 1].v] = arcs[j].next;
            arcs.pop_back();
        }
    }
};

struct Test {
    int n, N, inf = 0, threshold = 0, mode;
    vector<int> w, A, cost;
    array<int, D> roots{}, count{}, uni{};
    Network net;
    vector<vector<int>> maps;
    long long nodes = 0, leaves = 0, limit;
    int maxDepth = 0;
    vector<int> counter;
    chrono::steady_clock::time_point start = chrono::steady_clock::now();
    Test(int dim, istream &in, long long bound, int method)
        : n(dim), N(1 << dim), mode(method), w(n), cost(N), net(N), limit(bound) {
        int total = 0, m, support = 0;
        for (int &x : w) {
            if (!(in >> x) || x < 0 || x > 10000)
                throw runtime_error("invalid weight");
            total += x;
        }
        if (total == 0 || !(in >> m) || m <= 0 || m > 210)
            throw runtime_error("invalid header");
        A.resize(m);
        for (int &a : A) {
            if (!(in >> a) || a < 0 || a >= N || popcount((unsigned)a) != 4)
                throw runtime_error("invalid mask");
            support |= a;
        }
        sort(A.begin(), A.end());
        if (adjacent_find(A.begin(), A.end()) != A.end())
            throw runtime_error("repeated mask");
        string extra;
        if (in >> extra)
            throw runtime_error("trailing data");
        for (int i = 0; i < n; i++)
            if (w[i] && !(support >> i & 1))
                throw runtime_error("weight outside support");
        for (int s = 0; s < N; s++) {
            int q = -total;
            for (int i = 0; i < n; i++)
                if (s >> i & 1)
                    q += 2 * w[i];
            cost[s] = q;
            if (q < 0) {
                threshold -= q;
                net.add(N, s, -q);
            }
            if (q > 0)
                net.add(s, N + 1, q);
        }
        inf = threshold + 1;
        for (int s = 0; s < N; s++) {
            roots[s] = s;
            vector<int> up;
            for (int a : A) {
                if ((s & a) == a)
                    roots[s] &= ~a;
                else
                    up.push_back(s | a);
            }
            sort(up.begin(), up.end());
            up.erase(unique(up.begin(), up.end()), up.end());
            // Retain the smallest distinct strict successors. If a larger
            // successor t = s | a was skipped, a retained successor u below
            // t satisfies u | a = t. Induction recovers the omitted paths.
            for (int u : up) {
                bool needed = true;
                for (int t : up)
                    if (t != u && (t & u) == t) {
                        needed = false;
                        break;
                    }
                if (needed)
                    net.add(s, u, inf);
            }
        }
        if (support == N - 1)
            net.add(N, N - 1, inf);
        vector<int> p(n), degree(n);
        for (int a : A)
            for (int i = 0; i < n; i++)
                degree[i] += (a >> i) & 1;
        iota(p.begin(), p.end(), 0);
        do {
            bool ok = true;
            for (int i = 0; i < n; i++)
                if (w[p[i]] != w[i] || degree[p[i]] != degree[i]) {
                    ok = false;
                    break;
                }
            if (!ok)
                continue;
            vector<int> image(N);
            for (int s = 1; s < N; s++)
                image[s] = image[s & (s - 1)] | (1 << p[countr_zero((unsigned)s)]);
            for (int a : A)
                if (!binary_search(A.begin(), A.end(), image[a])) {
                    ok = false;
                    break;
                }
            if (ok)
                maps.push_back(std::move(image));
        } while (next_permutation(p.begin(), p.end()));
    }
    vector<int> stabilize(const vector<int> &group, int s) const {
        vector<int> r;
        for (int k : group)
            if (maps[k][s] == s)
                r.push_back(k);
        return r;
    }
    void include(int s) {
        net.add(N, s, inf);
        for (int t = 0; t < N; t++)
            if ((t | s) != t)
                net.add(t, t | s, inf);
    }
    void exclude(int s) {
        net.add(s, N + 1, inf);
    }
    int search(int need, const vector<int> &group, int dep = 0) {
        if (++nodes > limit)
            return -1;
        maxDepth = max(dep, maxDepth);
        if ((nodes % 50000) == 0)
            cerr << nodes << " nodes in " << seconds() << " s\n";
        need = net.augment(need);
        if (!need) {
            leaves++;
            return 1;
        }
        int chosen = -1;
        // The final residual source side is a minimum cut. Subset sums
        // count its members below each set and compute their union.
        for (int s = 0; s < N; s++) {
            count[s] = net.level[s] >= 0;
            uni[s] = count[s] ? s : 0;
        }
        for (int i = 1; i < N; i *= 2)
            for (int h = 0; h < N; h += i + i)
                for (int s = h + i; s < h + i + i; s++) {
                    count[s] += count[s - i];
                    uni[s] |= uni[s - i];
                }
        // In a union-closed family, the union of all its subsets of s, if any,
        // must belong. A missing s with union s therefore witnesses a violation.
        int best = 0;
        for (int s = 1; s < N; s++)
            if (net.level[s] < 0 && uni[s] == s) {
                int elig = roots[s], lo = count[s], hi = 0;
                if (!elig)
                    throw logic_error("implication failure");
                for (int b = elig; b; b &= b - 1) {
                    int y = count[s] - count[s ^ (b & -b)];
                    lo = min(lo, y);
                    hi = max(hi, y);
                }
                int score = (lo * 32 + hi) * 16 / (1 + popcount((unsigned)elig));
                if (score > best) {
                    best = score;
                    chosen = s;
                }
            }
        if (chosen < 0) {
            int score = 0;
            for (int s = 0; s < N; s++)
                if (net.level[s] >= 0) {
                    counter.push_back(s);
                    score += cost[s];
                    for (int a : A)
                        if (net.level[s | a] < 0)
                            throw logic_error("omitted implication");
                    for (int t = 0; t < N; t++)
                        if (net.level[t] >= 0 && net.level[s | t] < 0)
                            throw logic_error("union");
                }
            if (score >= 0)
                throw logic_error("invalid witness");
            return 0;
        }
        auto mark = net.mark();
        if (mode == 0 || (mode == 2 && popcount((unsigned)roots[chosen]) > 2)) {
            vector<int> members;
            for (int s = 0; s < N; s++)
                if (net.level[s] >= 0)
                    members.push_back(s);
            int maxBad = 0;
            for (int s : members) {
                int bad = 0;
                for (int t : members)
                    bad += (net.level[s | t] < 0);
                if (bad > maxBad) {
                    maxBad = bad;
                    chosen = s;
                }
            }
            if (!maxBad)
                throw logic_error("no violation");
            include(chosen);
            int plus = search(need, stabilize(group, chosen), dep + 1);
            if (plus != 1)
                return plus;
            net.restore(mark);
            for (int k : group)
                exclude(maps[k][chosen]);
            int minus = search(need, group, dep + 1);
            net.restore(mark);
            return minus;
        }
        // Group elements preserve the generator set, the weights and all
        // prior decisions. Every completion either contains this whole
        // orbit or can be relabeled so that the chosen set is absent.
        Sets seen;
        for (int k : group) {
            int s = maps[k][chosen];
            if (!seen[s])
                include(s);
            seen.set(s);
        }
        int yes = search(need, group, dep + 1);
        if (yes != 1)
            return yes;
        net.restore(mark);
        // If some translate of chosen is absent, relabel it to chosen.
        // Unless no member of B is below chosen, at least one missing root
        // is uncovered by the generators below chosen. Every smaller set
        // containing that root must also be absent. With no member below
        // chosen any of the eligible roots suffices.
        auto fix = stabilize(group, chosen);
        int remain = roots[chosen];
        while (remain) {
            int b = remain & -remain;
            for (int k : fix)
                remain &= ~maps[k][b];
            for (int sub = chosen ^ b;; sub = (sub - 1) & (chosen ^ b)) {
                exclude(sub | b);
                if (sub == 0)
                    break;
            }
            int no = search(need, stabilize(fix, b), dep + 1);
            if (no != 1)
                return no;
            net.restore(mark);
        }
        return 1;
    }
    double seconds() const {
        return chrono::duration<double>(chrono::steady_clock::now() - start).count();
    }
    int run() {
        vector<int> group(maps.size());
        iota(group.begin(), group.end(), 0);
        int status = search(threshold, group);
        cout << (status == 1 ? "PASS" : (status == 0 ? "FAIL" : "LIMIT")) << " nodes " << nodes
             << " leaves " << leaves << " depth " << maxDepth << " seconds " << seconds() << '\n';
        if (!counter.empty()) {
            for (int x : counter)
                cout << x << ' ';
            cout << '\n';
        }
        return status == 1 ? 0 : (status == 0 ? 1 : 2);
    }
};

int main(int argc, char **argv) {
    if (argc != 4)
        throw runtime_error("Usage: verifier input.txt nodeLimit mode");
    ifstream in(argv[1]);
    int n;
    if (!(in >> n) || n < 4 || n > 10)
        throw runtime_error("invalid dimension");
    int mode = stoi(argv[3]);
    if (mode < 0 || mode > 2)
        throw runtime_error("expected mode 0, 1, or 2");
    Test task(n, in, stoll(argv[2]), mode);
    return task.run();
}
