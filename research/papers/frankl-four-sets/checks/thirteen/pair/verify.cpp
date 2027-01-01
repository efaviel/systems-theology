// Exact replay of the tip and anchor deletion lemma on thirteen labels.
// The only input is allocations.txt. All marked families are generated here.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Row = vector<int>;
using Count = int64_t;
using Action = array<int, 11>;
constexpr int n = 13, x = 1 << 11, a = 1 << 12;
constexpr int old = x - 1;
const array<int, 5> classes = {272, 68, 33, 1538, 136}; // P,Q,R,S,T

void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

int size_of(int s) { return popcount(static_cast<unsigned>(s)); }

Row bits(int s) {
    Row r;
    for (; s; s &= s - 1) r.push_back(s & -s);
    return r;
}

Row base() {
    const auto [P,Q,R,S,T] = classes;
    int W = R | S | T;
    Row H{P | Q};
    for (int q : bits(Q))
        for (int w : bits(W)) H.push_back(P | q | w);
    for (int d = 1; d <= old; ++d)
        if (!(d & ~(R|S)) && d != R && size_of(d) == 2)
            H.push_back(T | d);
    sort(H.begin(), H.end());
    require(H.size() == 24 && adjacent_find(H.begin(), H.end()) == H.end(),
            "bad base");
    return H;
}

int image(int s, const Action& z) {
    int result = 0;
    for (; s; s &= s - 1) result |= z[countr_zero(static_cast<unsigned>(s))];
    return result;
}

void permutations_of_classes(int j, Action z, const Row& H, vector<Action>& group) {
    if (j == int(classes.size())) {
        Row moved;
        for (int e : H) moved.push_back(image(e, z));
        sort(moved.begin(), moved.end());
        require(moved == H, "invalid symmetry");
        group.push_back(z);
        return;
    }
    Row source = bits(classes[j]), target = source;
    do {
        for (size_t i = 0; i < source.size(); ++i)
            z[countr_zero(static_cast<unsigned>(source[i]))] = target[i];
        permutations_of_classes(j + 1, z, H, group);
    } while (next_permutation(target.begin(), target.end()));
}

map<Row,Row> data_rows;
void read_proofs() {
    ifstream in("allocations.txt");
    require(bool(in), "cannot open allocations.txt");
    string line;
    while (getline(in, line)) {
        istringstream r(line);
        int m;
        require(bool(r >> m) && 30 <= m && m <= 35, "invalid size");
        Row G(m), p(n + 4*m);
        for (int& e : G)
            require(bool(r >> e) && 0 < e && e < (1<<n) && size_of(e) == 4,
                    "invalid block");
        for (int& v : p)
            require(bool(r >> v) && 0 <= v && v <= 1000000, "invalid integer");
        r >> ws;
        require(r.eof(), "trailing data");
        require(data_rows.emplace(G,p).second, "duplicate proof");
    }
    require(in.eof(), "read failed");
}

// For each link test all admissible subsets. Multiply by the mass sum,
// so even the normalized test is checked using integers throughout.
bool supported(const Row& G, Count& tests) {
    auto found = data_rows.find(G);
    if (found == data_rows.end()) return false;
    const Row& p = found->second;
    size_t offset = n;
    array<Count,1<<n> w{};
    for (int s = 1; s < (1<<n); ++s)
        w[s] = w[s & (s-1)] + p[countr_zero(static_cast<unsigned>(s))];
    for (int i = 0; i < n; ++i) {
        Row link;
        int b = 1 << i;
        for (int e : G) if (e & b) link.push_back(e ^ b);
        Count total = 0;
        for (size_t j = 0; j < link.size(); ++j) total += p.at(offset+j);
        require(p[i] > 0 && total > 0, "zero weight or empty link");
        for (int s = 0; s < (1<<n); ++s) if (!(s & b)) {
            bool permitted = true;
            Count bill = 0;
            for (size_t j = 0; j < link.size(); ++j) {
                int t = link[j], q = s & t;
                if (q == t && t != s) {
                    permitted = false;
                    break;
                }
                bill += Count(p[offset+j]) * ((1 << size_of(q)) - 1);
            }
            if (permitted) {
                require(bill * p[i] <= total * w[s], "failed support test");
                ++tests;
            }
        }
        offset += link.size();
    }
    require(offset == p.size(), "mass count");
    data_rows.erase(found);
    return true;
}

struct Totals {
    int first = 0, first_fc = 0, restricted = 0, additions = 0;
    int tests = 0, second_fc = 0, remaining = 0;
    Count first_cost = 0, second_cost = 0;
    map<pair<int,int>, int> histogram;
} counts;

void additions(const Row& G, int b, int leaves, const vector<Action>& group) {
    vector<Action> stabilizer;
    for (const Action& z : group)
        if (image(b,z) == b && image(leaves,z) == leaves)
            stabilizer.push_back(z);
    require(!stabilizer.empty(), "empty stabilizer");

    // Deleting four old labels leaves nine labels including x and a.
    Row forbidden;
    for (int d = 1; d <= old; ++d) if (size_of(d) == 4) {
        int kept = 0;
        for (int e : G) kept += !(d & e);
        if (kept >= 15) forbidden.push_back(d);
    }
    map<int,int> orbit_sizes;
    for (int u = 1; u <= old; ++u) if (size_of(u) == 3) {
        ++counts.additions;
        if (any_of(forbidden.begin(), forbidden.end(), [u](int d){return !(d&u);})) {
            ++counts.restricted;
            continue;
        }
        int label = u;
        for (const Action& z : stabilizer) label = min(label, image(u,z));
        ++orbit_sizes[label];
    }
    int available = 0;
    for (auto [label,multiplicity] : orbit_sizes) {
        ++counts.tests;
        Row J = G;
        J.push_back(a | label);
        if (supported(J, counts.second_cost)) ++counts.second_fc;
        else available += multiplicity;
    }
    int k = size_of(leaves);
    ++counts.histogram[{k,available}];
    counts.remaining += available;
    require(available < 10-k, "enough possible additions remain");
}

// Visit leaf sets in lexicographic order, retaining the first marking
// for each orbit. The joint key records both the partner and the leaves.
void visit(int b, int start, int left, int leaves, const Row& H,
           const vector<Action>& group, set<pair<int,int>>& seen) {
    if (left) {
        for (int i = start; i < 11; ++i)
            if ((1<<i) != b)
                visit(b, i+1, left-1, leaves | (1<<i), H, group, seen);
        return;
    }
    pair<int,int> key{b, leaves};
    for (const Action& z : group)
        key = min(key, make_pair(image(b,z),image(leaves,z)));
    if (!seen.insert(key).second) return;
    ++counts.first;
    Row G = H;
    for (int t : bits(leaves)) G.push_back(x | a | b | t);
    if (supported(G, counts.first_cost)) ++counts.first_fc;
    else additions(G, b, leaves, group);
}

int main() {
    try {
        Row H = base();
        vector<Action> group;
        permutations_of_classes(0, {}, H, group);
        require(group.size() == 96, "group order");
        read_proofs();
        for (int k = 6; k <= 10; ++k) {
            set<pair<int,int>> seen;
            int before = counts.first_fc;
            for (int b : bits(old)) visit(b, 0, k, 0, H, group, seen);
            cout << "arms " << k << " marked " << seen.size() << " FC "
                 << counts.first_fc-before << '\n';
        }
        require(data_rows.empty(), "unused certificates");
        cout << "first " << counts.first << " FC " << counts.first_fc
             << " inequalities " << counts.first_cost << '\n';
        cout << "additions " << counts.additions << " nine-label exclusions "
             << counts.restricted << " orbits " << counts.tests << " FC "
             << counts.second_fc << " inequalities " << counts.second_cost << '\n';
        cout << "remaining labelled additions " << counts.remaining << '\n';
        for (auto [key,num] : counts.histogram)
            cout << "arms " << key.first << " possible additions " << key.second
                 << " markings " << num << '\n';
        require(counts.first == 440 && counts.first_fc == 409 &&
                counts.additions == 5115 && counts.restricted == 105 &&
                counts.tests == 1833 && counts.second_fc == 1822 &&
                counts.remaining == 14, "unexpected totals");
        cout << "PASS\n";
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 1;
    }
}
