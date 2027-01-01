// Build beside verify.cpp. Run from its directory with hits28.proofs.
#include <filesystem>
#define main check_twenty_nine
#include "verify.cpp"
#undef main

int first_block(const Row &g) {
    map<int,int> leaves;
    for (int e : g)
        for (int x = e; x; x &= x-1)
            ++leaves[e ^ (1 << pos(x))];
    for (auto [a,i] : leaves) if (i == 9)
        for (auto [b,j] : leaves) if (j == 9 && pc(a|b) == 4) {
            bool exact = true;
            for (int e : g)
                if ((e & (a|b)) && (e&a) != a && (e&b) != b) exact = false;
            if (exact) return a|b;
        }
    return 0;
}

struct Equality : Restore12 {
    static constexpr int minDegree = 4;
    set<Row> proven, observed, ordered;
    U inequalities = 0;
    void initialize_proofs() {
        read("hits28.proofs", 12, 28, [&](const Row &g, istream &src) {
            inequalities += verify(12, g, src);
            require(proven.insert(refine<12>(g, {})).second, "repeated final certificate");
        });
        require(proven.size() == 124, "unexpected certificate count");
        cout << "Integer inequalities at final certificates=" << inequalities << endl;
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
            require(present.size() == 28 && deg[10] >= minDegree && deg[11] >= minDegree,
                    "terminal");
            leaves++;
            require(leaves < 50000, "cap");
            const Row key = refine<12>(present, {});
            if (first_block(present)) {
                ordered.insert(key);
            } else {
                require(proven.contains(key), "not ordered and not certified");
                observed.insert(key);
            }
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
                    int need = 28 - rootSize - int(a.size()) - int(b.size());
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

int main(int argc, char **argv) {
    try {
        static Equality r;
        r.initialize_proofs();
        if (argc == 2) filesystem::current_path(argv[1]);
        load();
        singles.loadFile("side.proofs", 11);
        common.loadFile("c2.proofs", 12);
        buildSides();
        initialize();
        r.prepare();
        require(roots.size() == 35, "ten-point root count");
        for (int j = 1; j <= 35; j++) {
            buildCommon(roots[j - 1], j);
            r.solve(j, roots[j - 1]);
        }
        cout << "Common choices classified=" << testedCommon << endl;
        singles.finish();
        common.finish();
        require(r.leaves == 3586 && r.ordered.size() == 3 && r.proven == r.observed,
                "unexpected final counts");
        cout << "PASS " << r.leaves << " terminals, " << r.observed.size()
             << " certified FC classes and " << r.ordered.size() << " ordered classes" << endl;
        return 0;
    } catch (exception &ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
