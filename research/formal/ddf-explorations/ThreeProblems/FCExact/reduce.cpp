#include "Catalogue.hpp"
// Each excluded nine-point family has a confirmed eight-point restriction.
int main() {
    set<F> good, out;
    for (auto &a : read("knownA.txt")) {
        if (a.size() != 8 || *max_element(a.begin(), a.end()) >= 256)
            throw runtime_error("bad input");
        good.insert(canon(8, a));
    }
    for (const F &a : read("o9_13.txt")) {
        bool keep = true;
        for (int i = 0; i < 9; i++) {
            F b;
            for (int g : a)
                if (!(g >> i & 1))
                    b.push_back(strip(g, 1 << i));
            if (b.size() == 8 && good.count(canon(8, b))) {
                keep = false;
                break;
            }
        }
        if (keep)
            out.insert(a);
    }
    write("o9newA.txt", out);
    cerr << "Local positive exclusions: " << good.size()
         << ". Remaining 13-block sources: " << out.size() << endl;
}
