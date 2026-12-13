#include "Catalogue.hpp"
// Add a new minimum-degree vertex to a smaller family. A block containing
// it is specified by one triple. Each seven- or eight-point restriction
// containing it is updated by deleting an appropriate subset of old points.
template <bool (*allowEight)(W) = test8, bool sevenOnly = false>
struct Augment {
    int n, target, d;
    F candidates, A, omits;
    int n7, n8;
    W delta[84][122]{};
    U visits = 0, leaves = 0, checked = 0, cuts[12]{};
    set<F> found;
    struct Restriction {
        W key[122];
        Vert deg;
    };
    Augment(int n, int t) : n(n), target(t) {
        for (int s = 0; s < (1 << (n - 1)); s++)
            if (pc(s) == 3)
                candidates.push_back(s | (1 << (n - 1)));
        for (int k = 7; k <= 8; k++) {
            for (int mask = 0; mask < (1 << (n - 1)); mask++)
                if (pc(mask) == n - k)
                    omits.push_back(mask);
            if (k == 7)
                n7 = omits.size();
            else
                n8 = omits.size();
        }
        for (int i = 0; i < candidates.size(); i++)
            for (int k = 0; k < n8; k++)
                if (!(candidates[i] & omits[k]))
                    delta[i][k] = W(1) << ix[strip(candidates[i], omits[k])];
    }
    void dfs(int pos, int left, const Restriction &r) {
        visits++;
        int need = 0;
        for (int i = 0; i < n - 1; i++) {
            if (r.deg[i] + left < d)
                return;
            need += max(0, d - r.deg[i]);
        }
        // A new triple can make up at most three units of degree deficit.
        if (need > 3 * left)
            return;
        if (!left) {
            leaves++;
            for (int k = n7; k < n8; k++)
                if (!sevenOnly && (n == 8 || pc(r.key[k]) <= 8) && !small(r.key[k], pc(r.key[k]), 70))
                    return;
            checked++;
            found.insert(canon(n, A));
            return;
        }
        for (int i = pos; i + left <= candidates.size(); i++) {
            int a = candidates[i];
            Restriction child;
            bool ok = true;
            for (int j = 0; j < n - 1; j++) {
                int v = r.deg[j] + ((a >> j) & 1);
                if (v + left - 1 < d || v > 4 * target - d * (n - 1)) {
                    ok = false;
                    break;
                }
                child.deg[j] = v;
            }
            if (!ok)
                continue;
            for (int k = 0; k < n7; k++) {
                W u = child.key[k] = r.key[k] | delta[i][k];
                if (delta[i][k] && !test7(u)) {
                    cuts[7]++;
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            for (int k = n7; k < n8; k++) {
                W u = child.key[k] =
                    r.key[k] |
                    delta[i][k]; // When generating eight points, never invoke the eight-point
                // boundary list itself. Only the small positive patterns apply.
                if (!sevenOnly && delta[i][k] && (n != 8 || pc(u) <= 7) && !allowEight(u)) {
                    cuts[8]++;
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            A.push_back(a);
            dfs(i + 1, left - 1, child);
            A.pop_back();
        }
    }
    void run(vector<F> const &bases, const string &output = {}) {
        int count = 0;
        for (const F &b : bases) {
            d = target - int(b.size());
            if (d < 0 || d * n > 4 * target)
                continue;
            Restriction r{};
            A = b;
            for (int a : A) {
                for (int j = 0; j < n - 1; j++)
                    r.deg[j] += (a >> j) & 1;
                for (int k = 0; k < n8; k++)
                    if (!(a & omits[k]))
                        r.key[k] |= W(1) << ix[strip(a, omits[k])];
            }
            dfs(0, d, r);
            if (++count % 1000 == 0)
                cerr << count << " " << visits << " " << found.size() << endl;
        }
        cerr << "n=" << n << " m=" << target << " bases=" << count << " visits=" << visits
             << " leaves=" << leaves << " passed=" << checked << " types=" << found.size()
             << " cuts7=" << cuts[7] << " cuts8=" << cuts[8] << endl;
        write(output.empty() ? "o" + to_string(n) + "_" + to_string(target) + ".txt" : output, found);
    }
};
#ifndef FC_AUGMENT_LIBRARY
int main(int argc, char **argv) {
    if (argc < 3)
        throw runtime_error("expected n, target and optional additional bases");
    int n = stoi(argv[1]), t = stoi(argv[2]);
    if (n < 8 || n > 10 || t < 1 || t > 24)
        throw runtime_error("invalid dimension");
    init(n);
    auto sources = n == 8 ? bases7 : n == 9 ? bases8 : vector<F>{};
    for (int i = 3; i < argc; i++)
        for (auto &F : read(argv[i]))
            sources.push_back(F);
    for (auto &b : sources)
        for (int g : b)
            if (g >= (1 << (n - 1)))
                throw runtime_error("base outside ground set");
    Augment a(n, t);
    a.run(sources);
}

#endif
