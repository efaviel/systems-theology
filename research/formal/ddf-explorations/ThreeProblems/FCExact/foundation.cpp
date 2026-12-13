#define FC_AUGMENT_LIBRARY
#include "augment.cpp"

// Rebuild the possible classes using only confirmed positive exclusions.
// At each one-block augmentation, all its immediate deletions must survive.
using Classes = set<F>;
map<F, F> positives[9];
set<F> used[9];
bool excluded(int n, const F &a) {
    auto it = positives[n].find(a);
    if (it == positives[n].end())
        return false;
    used[n].insert(it->second);
    return true;
}
Classes nextLayer(int n, int m, const Classes &prev) {
    Classes next, seen;
    for (auto &p : prev)
        for (int g = 1; g < (1 << n); g++)
            if (pc(g) == 4 && !binary_search(p.begin(), p.end(), g)) {
                F a = p;
                a.push_back(g);
                a = canon(n, a);
                if (!seen.insert(a).second)
                    continue;
                bool ok = true;
                if (m > 1)
                    for (int i = 0; i < m; i++) {
                        F b = a;
                        b.erase(b.begin() + i);
                        if (!prev.count(canon(n, b))) {
                            ok = false;
                            break;
                        }
                    }
                if (ok && n == 8)
                    for (int i = 0; i < 8; i++) {
                        W t = 0;
                        for (int b : a)
                            if (!(b >> i & 1))
                                t |= W(1) << ix[strip(b, 1 << i)];
                        if (!test7(t)) {
                            ok = false;
                            break;
                        }
                    }
                if (ok && !excluded(n, a))
                    next.insert(a);
            }
    return next;
}
void verify(int n, int m, const Classes &actual, const vector<F> &declared) {
    Classes expected;
    for (const F &a : declared)
        if (a.size() == m)
            expected.insert(canon(n, a));
    if (actual != expected)
        throw runtime_error("coverage mismatch for " + to_string(n) + " points, " + to_string(m) +
                            " blocks, got " + to_string(actual.size()) + " expected " +
                            to_string(expected.size()));
    cerr << n << " points " << m << " blocks " << actual.size()
         << " types, cumulative exact positives " << used[n].size() << endl;
}
int runFoundation() {
    init(8);
    for (int n : {7, 8})
        for (auto &a : read("p" + to_string(n) + ".txt"))
            positives[n][canon(n, a)] = a;
    Classes seven{{}};
    for (int m = 1; m <= 10; m++) {
        seven = nextLayer(7, m, seven);
        verify(7, m, seven, bases7);
    }
    // The nine-block seed follows from seven-point restrictions and the small
    // positives, without using the proposed eight-point catalogue for pruning.
    for (auto &a : read("c8.txt"))
        used[8].insert(a);
    Augment seed(8, 9);
    seed.run(bases7);
    Classes eight;
    for (auto &a : seed.found)
        if (!excluded(8, a))
            eight.insert(a);
    verify(8, 9, eight, bases8);
    for (int m = 10; m <= 12; m++) {
        eight = nextLayer(8, m, eight);
        verify(8, m, eight, bases8);
    }
    for (int n : {7, 8})
        write("used" + to_string(n) + ".txt", used[n]);

    return 0;
}
#ifndef FC_FOUNDATION_LIBRARY
int main() {
    try {
        return runFoundation();
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 2;
    }
}
#endif
