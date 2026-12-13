#include "Catalogue.hpp"
// Join marked deletions at two neighbours of a minimum-degree point.
static int tripleCode[512], tripleMask[84];
static W avoid[9];
static U pairsTested = 0, completions = 0, unionPairs = 0, consistent = 0, rawLeaves = 0;
struct alignas(16) Mark {
    int d = 0;
    W key = 0;
    Vert rev{};
};
struct alignas(16) Case {
    // Keep the 128-bit masks aligned on the Windows ABI.
    array<Mark, 9> mark{};
    F A;
    Vert d{};
};
unordered_map<W, vector<U>, Hash> atlas;
void index(Case &h, int z) {
    F B, T;
    auto &m = h.mark[z];
    for (int a : h.A)
        if ((a >> z) & 1)
            T.push_back(a ^ (1 << z));
        else
            B.push_back(a);
    if (T.size() > 6)
        return;
    m.d = T.size();
    // Signature classes only eliminate permutations between unlike vertices.
    Vert deg{};
    int co[9][9]{};
    for (int a : B)
        for (int i = 0; i < 9; i++)
            if ((a >> i) & 1) {
                deg[i]++;
                for (int j = 0; j < 9; j++)
                    co[i][j] += a >> j & 1;
            }
    array<array<int, 9>, 9> sig{};
    F p;
    for (int i = 0; i < 9; i++)
        if (i != z) {
            p.push_back(i);
            int k = 1;
            sig[i][0] = deg[i];
            for (int j = 0; j < 9; j++)
                if (j != z)
                    sig[i][k++] = 32 * co[i][j] + deg[j];
            sort(sig[i].begin() + 1, sig[i].end());
        }
    sort(p.begin(), p.end(), [&](int i, int j) { return sig[i] < sig[j]; });
    Vert same{}, q, rev;
    for (int i = 0; i < 8; i++)
        for (int j : p)
            if (sig[p[i]] == sig[j])
                same[i] |= 1 << j;
    // Keep every possible image of the incident triples under permutations
    // attaining the minimum key. Omitting automorphisms here would lose joins.
    vector<U> forms;
    W best = ~W(0);
    auto visit = [&](auto &&self, int k, int used) -> void {
        if (k < 8) {
            for (int x = same[k] & ~used; x; x &= x - 1) {
                int j = __builtin_ctz(x);
                q[j] = 1 << k;
                rev[k] = 1 << j;
                self(self, k + 1, used | (1 << j));
            }
            return;
        }
        auto image = [&](int a) {
            int b = 0;
            for (; a; a &= a - 1)
                b |= q[__builtin_ctz(a)];
            return b;
        };
        W code = 0;
        for (int a : B)
            code |= W(1) << ix[image(a)];
        if (code > best)
            return;
        if (code < best) {
            forms.clear();
            best = code;
            m.rev = rev;
        }
        U val = 0;
        for (int a : T)
            val |= U(1) << tripleCode[image(a)];
        forms.push_back(val);
    };
    visit(visit, 0, 0);
    m.key = best;
    auto &v = atlas[best];
    v.insert(v.end(), forms.begin(), forms.end());
}
bool screens(const F &A) {
    for (int k = 7; k <= 8; k++)
        for (int mask = 1; mask < 1024; mask++)
            if (pc(mask) == 10 - k) {
                W t = 0;
                for (int a : A)
                    if (!(a & mask))
                        t |= W(1) << ix[strip(a, mask)];
                if (k == 7) {
                    if (!test7(t))
                        return false;
                } else if (!test8(t) || (pc(t) <= 8 && !small(t, pc(t), 70)))
                    return false;
            }
    return true;
}
struct Join {
    Case &h;
    array<vector<W>, 9> domains;
    set<F> &found;
    int order[9];
    Join(Case &h, set<F> &found) : h(h), found(found) {
        for (int i = 0; i < 9; i++) {
            order[i] = i;
            auto &m = h.mark[i];
            if (!m.d)
                continue;
            auto &dom = domains[i];
            for (auto f : atlas.at(m.key)) {
                W fit = 0;
                while (f) {
                    int t = tripleMask[__builtin_ctzll(f)], s = 0;
                    f &= f - 1;
                    for (; t; t &= t - 1)
                        s |= m.rev[__builtin_ctz(t)];
                    fit |= W(1) << tripleCode[s];
                }
                dom.push_back(fit);
            }
            sort(dom.begin(), dom.end());
        }
        sort(order, order + 9, [&](int i, int j) { return domains[i].size() < domains[j].size(); });
    }
    // Outside the two marked vertices, an as-yet missing triple must be
    // {y,z,i}. Each other vertex i can therefore gain at most one more unit.
    void inspect(W choices, Vert d, int y, int z, int higher) {
        int k = 8 - pc(choices);
        if (k < 0 || k > 7)
            return;
        int req = 0, opt = 0;
        for (int i = 0; i < 9; i++) {
            if (i == y || i == z)
                continue;
            d[i] += pc(choices & ~avoid[i]);
            int goal = 8 + ((higher >> i) & 1);
            if (d[i] + 1 < goal)
                return;
            if (d[i] < goal)
                req |= 1 << i;
            else
                opt |= 1 << i;
        }
        if (pc(req) > k)
            return;
        unionPairs++;
        auto test = [&](int extra) {
            W C = choices;
            for (int a = extra; a; a &= a - 1)
                C |= W(1) << tripleCode[(1 << y) | (1 << z) | (a & -a)];
            completions++;
            for (int i : order)
                if (i != y && i != z && d[i] + ((extra >> i) & 1) == 8 && h.mark[i].d) {
                    auto &dom = domains[i];
                    if (!binary_search(dom.begin(), dom.end(), C & avoid[i]))
                        return;
                }
            consistent++;
            F out = h.A;
            for (W a = C; a; a &= a - 1)
                out.push_back(512 | tripleMask[lsb(a)]);
            if (!screens(out))
                return;
            rawLeaves++;
            found.insert(canon(10, out));
        };
        if (k == pc(req)) {
            test(req);
            return;
        }
        for (int s = opt; s; s = (s - 1) & opt)
            if (pc(s | req) == k)
                test(s | req);
    }
    void run() {
        // Select the first eligible degree-eight y, then the first eligible
        // degree-eight z. Every earlier eligible point must have degree >= 9.
        // The total excess above eight is four, so at most four can be skipped.
        int highY = 0;
        for (int y : order) {
            auto &a = domains[y];
            if (a.empty() || h.mark[y].d > 5)
                continue;
            int highZ = highY;
            for (int z : order) {
                if (z == y || ((highY >> z) & 1))
                    continue;
                auto &b = domains[z];
                if (b.empty())
                    continue;
                if (pc(highZ) > 4)
                    break;
                // The two boundaries agree on every triple avoiding both points.
                unordered_multimap<W, W, Hash> idx;
                idx.reserve(b.size() * 2);
                for (W u : b)
                    idx.emplace(u & avoid[y], u);
                for (W t : a) {
                    auto [it, end] = idx.equal_range(t & avoid[z]);
                    for (; it != end; it++) {
                        pairsTested++;
                        inspect(t | it->second, h.d, y, z, highZ);
                    }
                }
                highZ |= 1 << z;
            }
            highY |= 1 << y;
            if (pc(highY) > 4)
                break;
        }
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        throw runtime_error("expected the nine-point 13-block sources");
    init(10);
    int next = 0;
    for (int a = 1; a < 512; a++)
        if (pc(a) == 3) {
            tripleMask[next] = a;
            tripleCode[a] = next;
            for (int i = 0; i < 9; i++)
                if (!(a >> i & 1))
                    avoid[i] |= W(1) << next;
            next++;
        }
    auto files = read(argv[1]);
    vector<Case> v;
    v.reserve(files.size());
    set<F> found;
    for (auto &A : files) {
        if (A.size() != 13 || *max_element(A.begin(), A.end()) >= 512)
            throw runtime_error("invalid source");
        v.emplace_back();
        v.back().A = A;
        auto &h = v.back();
        for (int i = 0; i < 9; i++) {
            for (int a : A)
                h.d[i] += a >> i & 1;
            if (h.d[i] <= 6)
                index(h, i);
        }
        if (v.size() % 10000 == 0)
            cerr << "indexed " << v.size() << " cores " << atlas.size() << endl;
    }
    U total = 0, mx = 0;
    for (auto &[k, f] : atlas) {
        sort(f.begin(), f.end());
        f.erase(unique(f.begin(), f.end()), f.end());
        total += f.size();
        mx = max<U>(mx, f.size());
    }
    cerr << "sources=" << files.size() << " cores=" << atlas.size() << " oriented sides=" << total
         << " largest domain=" << mx << endl;
    int count = 0;
    for (auto &h : v) {
        Join j(h, found);
        j.run();
        if (++count % 5000 == 0)
            cerr << "processed " << count << " matched " << pairsTested << " valid " << consistent
                 << " found " << found.size() << endl;
    }
    cerr << "m=21 min8, matches=" << pairsTested << " feasible=" << unionPairs
         << " completions=" << completions << " compatible=" << consistent
         << " passed=" << rawLeaves << " types=" << found.size() << endl;
    write("join21.txt", found);
}
