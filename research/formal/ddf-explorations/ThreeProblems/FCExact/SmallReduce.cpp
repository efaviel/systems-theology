#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Word = std::uint64_t;

// Preserve a covering clause for every choice of marked triples. This only
// reduces the proposed input. The Lean scan verifies the cover independently.
int main(int argc, char **argv) {
    if (argc != 4) return 2;
    std::ifstream input(argv[1]);
    std::ofstream output(argv[2]);
    if (!input || !output) throw std::runtime_error("Cannot open coverage file");
    int m = std::stoi(argv[3]);
    int k, b, n;
    long long total = 0;
    while (input >> k >> b >> n) {
        std::vector<Word> keys(n), words(n);
        std::unordered_map<Word,int> ids;
        for (int i=0; i<n; ++i) {
            input >> keys[i] >> words[i];
            ids.emplace(keys[i],i);
        }
        std::vector<std::vector<int>> clauses(n), choices;
        auto enumerate = [&](auto&& recur, int start, int remaining, Word mask) -> void {
            if (remaining == 0) {
                int j = int(choices.size());
                choices.emplace_back();
                for (Word s = mask;; s = (s-1)&mask) {
                    auto it = ids.find(s);
                    if (it != ids.end()) {
                        choices.back().push_back(it->second);
                        clauses[it->second].push_back(j);
                    }
                    if (!s) break;
                }
                if (choices.back().empty()) throw std::runtime_error("Uncovered choice");
                return;
            }
            for (int i = start; i+remaining <= 35; ++i)
                recur(recur,i+1,remaining-1,mask | (Word(1) << i));
        };
        enumerate(enumerate,0,m-k,0);
        std::vector<int> count(n);
        std::vector<bool> covered(choices.size()), used(n);
        std::priority_queue<std::pair<int,int>> ranking;
        for (int i=0;i<n;++i) {
            count[i]=int(clauses[i].size());
            ranking.emplace(count[i],i);
        }
        auto take = [&](int c) {
            if (used[c]) return;
            used[c]=true;
            for (int j: clauses[c]) if (!covered[j]) {
                covered[j]=true;
                for (int t: choices[j]) --count[t];
            }
        };
        for (const auto &c: choices) if (c.size()==1) take(c[0]);
        while (!ranking.empty()) {
            auto [score,c]=ranking.top();
            ranking.pop();
            if (count[c] && count[c]!=score) ranking.emplace(count[c],c);
            else if (count[c]) take(c);
        }
        auto survivors = std::count(used.begin(),used.end(),true);
        output << k << ' ' << b << ' ' << survivors << '\n';
        for (int i=0;i<n;++i) if (used[i])
            output << keys[i] << ' ' << words[i] << '\n';
        total += survivors;
    }
    if (!input.eof() || !output) throw std::runtime_error("Coverage I/O failed");
    std::cout << total << " retained clauses\n";
}
