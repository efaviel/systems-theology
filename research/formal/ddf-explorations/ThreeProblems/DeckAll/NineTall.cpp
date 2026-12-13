// Targeted high-height calculation for Nine.tex. Native C++20, one thread.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>

using Mask = std::uint16_t;
using Word = std::uint64_t;
using Relation = std::array<Mask,15>;

int points, outside_count, height;
int part_count=1, part_index=0;
Mask all_mask;
struct Interval { int low, high; Mask mask; };
std::vector<Interval> intervals;
std::array<Interval,4> selected;
std::vector<std::array<Mask,4>> small_orders;

struct BucketKey {
    Word degree_hash, pair_sum, tree_sum;
    bool operator==(const BucketKey&) const = default;
};
struct Hash {
    std::size_t operator()(const BucketKey& k) const {
        return k.degree_hash ^ std::rotl(k.pair_sum,19) ^ std::rotl(k.tree_sum,37);
    }
};
struct Type {
    Relation ordered_rows;
};
std::unordered_map<BucketKey,std::vector<Type>,Hash> buckets;
Word multiset_count, cover_count, ordered_records, types, noniso_pairs;

Mask bit(int vertex) { return static_cast<Mask>(1U << vertex); }
int pop(Mask set) { return std::popcount(set); }
int first(Mask set) { return std::countr_zero(set); }

void make_small_orders() {
    const int n = outside_count;
    for (int encoded=0; encoded<(1 << (n*(n-1)/2)); ++encoded) {
        std::array<Mask,4> rows{};
        int slot=0;
        for (int a=0;a<n;++a) for (int b=a+1;b<n;++b)
            if ((encoded >> slot++) & 1) rows[a] |= bit(b);
        bool transitive=true;
        for (int a=0;a<n;++a) for (int b=a+1;b<n;++b)
            if ((rows[a] & bit(b)) && (rows[b] & ~rows[a])) transitive=false;
        if (transitive) small_orders.push_back(rows);
    }
}

Relation canonical(const Relation& rows, const std::array<int,15>& degrees) {
    std::array<int,15> order{};
    for (int i=0;i<points;++i) order[i]=i;
    std::sort(order.begin(),order.begin()+points,[&](int a,int b) {
        return std::pair(degrees[a],a) < std::pair(degrees[b],b);
    });
    std::vector<std::pair<int,int>> blocks;
    for (int low=0;low<points;) {
        int high=low+1;
        while (high<points && degrees[order[high]]==degrees[order[low]]) ++high;
        if (high-low>1) blocks.emplace_back(low,high);
        low=high;
    }
    Relation best{};
    best.fill(UINT16_MAX);
    while (true) {
        std::array<Mask,15> images{};
        for (int i=0;i<points;++i) images[order[i]]=bit(i);
        Relation candidate{};
        for (int i=0;i<points;++i) {
            Mask set=rows[order[i]], moved=0;
            while (set) {
                int j=first(set);
                moved |= images[j];
                set &= set-1;
            }
            candidate[i]=moved;
        }
        if (candidate<best) best=candidate;
        bool advance=false;
        for (auto [lo,hi] : blocks) {
            if (std::next_permutation(order.begin()+lo,order.begin()+hi)) {
                advance=true;
                break;
            }
        }
        if (!advance) return best;
    }
}

bool ordinally_indecomposable(const Relation& rows,const Relation& down) {
    Mask visited=1, fringe=1;
    while (fringe) {
        const int i=first(fringe);
        const Mask new_points=all_mask & ~(visited | rows[i] | down[i]);
        fringe=(fringe & (fringe-1)) | new_points;
        visited |= new_points;
    }
    return visited == all_mask;
}

void record(const Relation& rows) {
    Relation down{};
    for (int i=0;i<points;++i) for (Mask set=rows[i];set;set &= set-1)
        down[first(set)] |= bit(i);
    if (!ordinally_indecomposable(rows,down)) return;
    ++ordered_records;
    std::array<int,15> degrees{};
    std::array<Word,15> f1{}, f2{}, f3{}, f4{};
    for (int i=0;i<points;++i) {
        degrees[i]=16*pop(down[i])+pop(rows[i]);
        f1[i]=97*pop(down[i])+211*pop(rows[i]);
    }
    auto link_sum = [&](int v, const auto& f, Word a,Word b) {
        Word sum=0;
        for (Mask s=down[v];s;s &= s-1) sum+=a*f[first(s)];
        for (Mask s=rows[v];s;s &= s-1) sum+=b*f[first(s)];
        return sum;
    };
    for (int i=0;i<points;++i)
        f2[i]=13*f1[i]*f1[i]+link_sum(i,f1,29,47);
    for (int i=0;i<points;++i)
        f3[i]=73*f1[i]*f2[i]+link_sum(i,f2,109,151);
    Word tree=0,pair=0;
    for (int i=0;i<points;++i) {
        f4[i]=101*f1[i]*f3[i]+197*f2[i]*f2[i]+link_sum(i,f3,233,317);
        tree+=f4[i]*f4[i];
        for (Mask s=rows[i];s;s &= s-1) {
            const int j=first(s);
            const Word t=f1[i]+41ULL*pop(down[j])+181ULL*pop(rows[j]);
            const Word v=t*t*t;
            pair+=v*v*t;
        }
    }
    auto sorted=degrees;
    std::sort(sorted.begin(),sorted.begin()+points);
    Word deg=0;
    for (int i=0;i<points;++i) deg=deg*257+sorted[i];
    const BucketKey key{deg,pair,tree};
    if (Hash{}(key)%part_count!=static_cast<unsigned>(part_index)) return;
    const auto form=canonical(rows,degrees);
    auto& representatives=buckets[key];
    for (const auto& t : representatives)
        if (t.ordered_rows == form) return;
    if (!representatives.empty()) {
        noniso_pairs+=representatives.size();
        if (noniso_pairs<=8) {
            std::cout << "unresolved key at m=" << points << " h=" << height << " ";
            for (auto v:form) std::cout << v << ",";
            std::cout << "\n";
        }
    }
    representatives.push_back({form});
    ++types;
}

void fill() {
    std::array<Mask,4> forced{},allowed{};
    for (int i=0;i<outside_count;++i) for (int j=i+1;j<outside_count;++j) {
        if (selected[i].high<selected[j].low) forced[i] |= bit(j);
        if (selected[i].high<=selected[j].high) allowed[i] |= bit(j);
    }
    for (const auto& small:small_orders) {
        bool fits=true;
        for (int i=0;i<outside_count;++i) {
            if ((forced[i] & ~small[i]) || (small[i] & ~allowed[i])) fits=false;
        }
        if (!fits) continue;
        for (int chosen=1;chosen<(1 << outside_count);++chosen) {
            Mask lost=0;
            bool chain=true;
            for (int i=0;i<outside_count;++i) if (chosen & bit(i)) {
                const Mask later=static_cast<Mask>(chosen & ~((1 << (i+1))-1));
                if (later & ~small[i]) {chain=false;break;}
                lost |= selected[i].mask;
            }
            if (chain && pop(lost)<std::popcount(static_cast<unsigned>(chosen))) {
                fits=false;
                break;
            }
        }
        if (!fits) continue;
        Relation rows{};
        for (int i=0;i<height;++i)
            rows[i]=static_cast<Mask>((1U << height)-(1U << (i+1)));
        for (int j=0;j<outside_count;++j) {
            const int v=height+j;
            for (int i=0;i<selected[j].low;++i) rows[i] |= bit(v);
            rows[v]=static_cast<Mask>(((1U << height)-(1U << selected[j].high)) |
                                      (small[j] << height));
        }
        record(rows);
    }
}

void choose(int depth,int start,Mask covered) {
    if (depth==outside_count) {
        ++multiset_count;
        if (covered==(1U << height)-1) { ++cover_count; fill(); }
        return;
    }
    for (int i=start;i<static_cast<int>(intervals.size());++i) {
        selected[depth]=intervals[i];
        choose(depth+1,i,covered | intervals[i].mask);
    }
}

int main(int argc,char** argv) {
    if (argc!=3 && argc!=5) return 2;
    points=std::atoi(argv[1]);
    outside_count=std::atoi(argv[2]);
    if (argc==5) {
        part_count=std::atoi(argv[3]);
        part_index=std::atoi(argv[4]);
        if (part_count<1 || part_index<0 || part_index>=part_count) return 2;
    }
    if (points<4 || points>15 || outside_count<1 || outside_count>4 ||
        outside_count>=points-1) return 2;
    height=points-outside_count;
    all_mask=static_cast<Mask>((1U << points)-1);
    for (int a=0;a<height;++a) for (int b=a+1;b<=height;++b)
        intervals.push_back({a,b,static_cast<Mask>((1U << b)-(1U << a))});
    make_small_orders();
    choose(0,0,0);
    std::cout << points << " " << height << " " << outside_count << " "
              << multiset_count << " " << cover_count << " " << ordered_records
              << " " << types << " " << noniso_pairs << " part="
              << part_index << "/" << part_count << "\n";
    return 0;
}
