#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <random>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint64_t;
struct Rule { Mask subset, word; };

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) throw std::runtime_error("expected input, output, and optional remaining-case budget");
    int budget = argc==4 ? std::stoi(argv[3]) : 60000;
    std::ifstream in(argv[1]);
    std::ofstream out(argv[2]);
    if (!in || !out) throw std::runtime_error("cannot access certificate paths");
    int k, j, count;
    while (in >> k >> j >> count) {
        std::vector<Rule> rules(count);
        std::unordered_map<Mask,int> index;
        std::vector<unsigned char> used(count);
        std::array<Mask,56> neighbors{};
        std::vector<int> edges;
        Mask available = (Mask(1)<<56)-1;
        for (int i=0; i<count; ++i) {
            auto& [s,w] = rules[i];
            in >> s >> w;
            index[s] = i;
            int n = std::popcount(s);
            if (n < 2) used[i] = true;
            if (n == 1) available &= ~s;
            if (n == 2) edges.push_back(i);
        }
        std::mt19937_64 random(239);
        std::shuffle(edges.begin(),edges.end(),random);
        auto prefixes = [&](int n) {
            neighbors.fill(0);
            for (int i=0; i<n; ++i) {
                Mask s=rules[edges[i]].subset;
                for (Mask x=s; x; x &= x-1)
                    neighbors[std::countr_zero(x)] |= s;
            }
        };
        auto tally = [&](auto&& self, int d, Mask room, int limit) -> int {
            if (!d) return 1;
            if (d==1) return std::popcount(room);
            int total=0;
            while (std::popcount(room)>=d && total<=limit) {
                int b=std::countr_zero(room);
                room &= room-1;
                total += self(self,d-1,room & ~neighbors[b],limit-total);
            }
            return total;
        };
        int lo=0, hi=edges.size();
        while (lo<hi) {
            int mid=(lo+hi)/2;
            prefixes(mid);
            if(tally(tally,13-k,available,budget)>budget) lo=mid+1;
            else hi=mid;
        }
        prefixes(lo);
        for(int i=0;i<lo;++i) used[edges[i]]=true;
        std::vector<std::vector<int>> options;
        std::vector<std::vector<int>> hits(count);
        auto enumerate = [&](auto&& self, int remaining, Mask room, Mask sel) -> void {
            if (remaining==0) {
                int id=options.size();
                std::vector<int> row;
                for (Mask s=sel; s; s=(s-1)&sel) {
                    auto it=index.find(s);
                    if (it!=index.end()) {
                        row.push_back(it->second);
                        hits[it->second].push_back(id);
                    }
                }
                if (row.empty()) throw std::runtime_error("candidate lacks a certificate");
                options.push_back(std::move(row));
                return;
            }
            while (std::popcount(room) >= remaining) {
                int b=std::countr_zero(room);
                room &= room-1;
                self(self,remaining-1,room & ~neighbors[b],sel | (Mask(1)<<b));
            }
        };
        if (!index.contains(0)) enumerate(enumerate,13-k,available,0);
        std::priority_queue<std::pair<int,int>> scores;
        std::vector<int> live(count);
        for (int i=0;i<count;++i)
            if ((live[i]=hits[i].size())) scores.emplace(live[i],i);
        std::vector<unsigned char> closed(options.size());
        int unresolved=options.size();
        while (unresolved) {
            if (scores.empty()) throw std::runtime_error("incomplete set cover");
            auto [score,i]=scores.top(); scores.pop();
            if (score!=live[i]) {
                if (live[i]) scores.emplace(live[i],i);
                continue;
            }
            used[i]=true;
            for (int h: hits[i]) if (!closed[h]) {
                closed[h]=true; --unresolved;
                for (int other:options[h]) --live[other];
            }
        }
        int kept=std::count(used.begin(),used.end(),1);
        out << k << ' ' << j << ' ' << kept << '\n';
        for (int i=0;i<count;++i) if (used[i])
            out << rules[i].subset << ' ' << rules[i].word << '\n';
        std::cout << k << ' ' << j << " independent=" << options.size()
                  << " rules=" << count << " compressed=" << kept << std::endl;
    }
}
