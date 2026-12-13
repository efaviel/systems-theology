// Count canonical subfamilies shared by the two nine-point anchor catalogues.
#include <functional>
#include "../FCExact/Catalogue.hpp"

struct Hits {
    vector<int> fourteen;
    vector<int> thirteen;
};

void collect(const F& input, int target, int pos, F& current, set<F>& seen) {
    if (int(current.size()) == target) {
        if (accumulate(current.begin(),current.end(),0,bit_or<int>()) == 511)
            seen.insert(canon(9,current));
        return;
    }
    for (int i = pos; i <= int(input.size()) - target + int(current.size()); ++i) {
        current.push_back(input[i]);
        collect(input,target,i+1,current,seen);
        current.pop_back();
    }
}

int main(int argc,char** argv) {
    if (argc == 4 && string(argv[1]) == "--canonical") {
        ofstream out(argv[3]);
        for (const F& f:read(argv[2])) {
            F key=canon(9,f);
            out << key.size(); for(int a:key) out << ' ' << a; out << '\n';
        }
        return 0;
    }
    if (argc != 6) throw runtime_error("expected 14-list 13-list size patterns coverage");
    int size = stoi(argv[3]);
    map<F,Hits> counts;
    for (int kind = 0; kind < 2; ++kind) {
        vector<F> inputs = read(argv[kind+1]);
        for (size_t i = 0; i < inputs.size(); ++i) {
            set<F> seen;
            F current;
            collect(inputs[i],size,0,current,seen);
            for (const F& pattern: seen) {
                auto& h=counts[pattern];
                (kind==0 ? h.fourteen : h.thirteen).push_back(int(i+1));
            }
        }
    }
    vector<pair<F,Hits>> results(counts.begin(),counts.end());
    sort(results.begin(),results.end(),[](const auto& x,const auto& y) {
        auto a = x.second.fourteen.size()+x.second.thirteen.size();
        auto b = y.second.fourteen.size()+y.second.thirteen.size();
        return a>b || (a==b && x.first<y.first);
    });
    ofstream patterns(argv[4]),coverage(argv[5]);
    for (const auto& [f,h]: results) {
        patterns << f.size(); for (int a:f) patterns << ' ' << a; patterns << '\n';
        coverage << h.fourteen.size(); for (int id:h.fourteen) coverage << ' ' << id;
        coverage << ' ' << h.thirteen.size(); for (int id:h.thirteen) coverage << ' ' << id;
        coverage << '\n';
    }
    cout << results.size() << " distinct patterns\n";
}



