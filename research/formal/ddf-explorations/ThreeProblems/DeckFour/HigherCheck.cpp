// Check the nonrigid eight-class quotients through size 15.
// Python supplies representatives and their automorphism permutations.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Row = std::array<int, 8>;
using Hist = std::vector<int>;
struct Key {
    Row sums{};
    std::array<int, 16> degrees{};
    int product = 1;
    auto operator<=>(const Key&) const = default;
};

struct Pattern {
    Row count{};
    int type;
};

struct Stats {
    long long quotients = 0, orbits = 0, tied = 0, unresolved = 0;
    std::array<int,7> lastLevel{};
};

void compositions(int size, int pos, int left, int minimum, Row& x, std::vector<Row>& out) {
    if (pos == size - 1) {
        x[pos] = left;
        out.push_back(x);
        return;
    }
    for (int i = minimum; i <= left - (size - pos - 1)*minimum; ++i) {
        x[pos] = i;
        compositions(size, pos + 1, left-i, minimum, x, out);
    }
}

int choose(int n, int k) {
    if (k > n) return 0;
    int out = 1;
    for (int j=1; j<=k; ++j) out = out*(n-j+1)/j;
    return out;
}

struct Quotient {
    Row past{}, future{}, orbit{};
    std::vector<Row> group;
    std::array<std::vector<Pattern>,7> patterns;
    std::array<int,7> numTypes{};

    int weight(int mask, const Row& w) const {
        int result=0;
        while (mask) {
            int bit = std::countr_zero(static_cast<unsigned>(mask));
            result += w[bit];
            mask &= mask - 1;
        }
        return result;
    }

    std::array<int,16> degreeList(const Row& w) const {
        std::array<int,16> result{};
        int end=0;
        for(int i=0; i<8; ++i) {
            int code=16*weight(past[i],w) + weight(future[i],w);
            for (int j=0; j<w[i]; ++j) result[end++]=code;
        }
        std::sort(result.begin(),result.begin()+end);
        return result;
    }

    void init() {
        for (int i=0; i<8; ++i) {
            for (int j=0; j<8; ++j)
                if (past[j] & (1<<i)) future[i] |= (1<<j);
            orbit[i]=i;
            for (auto p : group) orbit[i]=std::min(orbit[i],p[i]);
        }
    }

    void prepare(int cardSize) {
        if(numTypes[cardSize]) return;
        std::map<std::array<int,16>,int> types;
        Row buf{};
        std::vector<Row> configs;
        compositions(8,0,cardSize,0,buf,configs);
        for (const auto& x:configs) {
            auto code=degreeList(x);
            auto [it, inserted]=types.emplace(code,static_cast<int>(types.size()));
            patterns[cardSize].push_back({x,it->second});
        }
        numTypes[cardSize]=static_cast<int>(types.size());
    }

    Hist histogram(const Row& w,int cardSize) const {
        Hist result(numTypes[cardSize],0);
        for (const Pattern& shape:patterns[cardSize]) {
            int count=1;
            for (int i=0; i<8; ++i) count*=choose(w[i],shape.count[i]);
            result[shape.type]+=count;
        }
        return result;
    }

    void check(const std::vector<Row>& weights, Stats& stats) {
        ++stats.quotients;
        std::map<Key,std::vector<Row>> groups;
        for (const auto& w:weights) {
            bool canonical=true;
            for (const auto& perm:group) {
                Row image{};
                for(int i=0; i<8; ++i) image[i]=w[perm[i]];
                if(image<w) {canonical=false;break;}
            }
            if(!canonical) continue;
            ++stats.orbits;
            Key key;
            for(int i=0; i<8; ++i) {
                key.sums[orbit[i]]+=w[i];
                key.product*=w[i];
            }
            key.degrees=degreeList(w);
            groups[key].push_back(w);
        }
        for(const auto& [key,items]:groups) {
            if(items.size()<2) continue;
            ++stats.tied;
            std::map<Row,Hist> prefix;
            for(int j=4; j<=6; ++j) {
                prepare(j);
                std::map<Hist,Row> seen;
                for(const auto& w:items) {
                    auto part=histogram(w,j);
                    auto& key=prefix[w];
                    key.insert(key.end(),part.begin(),part.end());
                    seen.emplace(key,w);
                }
                if(seen.size()==items.size()) {
                    ++stats.lastLevel[j];
                    break;
                }
                if(j==6) stats.unresolved+=items.size()-seen.size();
            }
        }
    }
};

int main() {
    constexpr int sizes = 8;
    std::array<std::vector<Row>,sizes> weights;
    Row tmp{};
    for(int i=0;i<sizes;++i) compositions(8,0,8+i,1,tmp,weights[i]);
    std::array<Stats,sizes> stats{};
    while(true) {
        Quotient q;
        if(!(std::cin>>q.past[0])) break;
        for(int i=1;i<8;++i) std::cin>>q.past[i];
        int n; std::cin>>n;
        if(n<2 || n>40320) return 1;
        q.group.resize(n);
        for(auto& p:q.group) for(auto& v:p) std::cin>>v;
        if(!std::cin) return 1;
        q.init();
        for(int i=0;i<sizes;++i) q.check(weights[i],stats[i]);
    }
    for(int i=0;i<sizes;++i) {
        const auto& t=stats[i];
        std::cout<<"m "<<8+i<<" quotients "<<t.quotients<<" orbits "<<t.orbits
                 <<" tied groups "<<t.tied<<" resolved4 "<<t.lastLevel[4]
                 <<" resolved5 "<<t.lastLevel[5]<<" resolved6 "<<t.lastLevel[6]
                 <<" unresolved entries "<<t.unresolved<<'\n';
        if(t.quotients!=949 || t.unresolved) return 1;
    }
}
