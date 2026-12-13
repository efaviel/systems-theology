#define FC_FOUNDATION_LIBRARY
#include "foundation.cpp"

// The larger list allows every nine-block family left before the individual
// nine-block positivity tests. Every smaller positive cut is identical.
std::array<std::unordered_set<W,Hash>,14> weakBySize;

bool allowedWeakEight(W family) {
    int size = pc(family);
    return size <= 8 ? test8(family) :
        size < weakBySize.size() && weakBySize[size].contains(family);
}

// Map selected eight-point subjects injectively into the candidate. The
// written inverse permutation is checked independently by Catalogue.matchesRow.
void writeContainments(int n, const std::vector<F> &candidates, const F &indices,
                       const std::vector<F> &positives, const std::string &name) {
    std::vector<W> targets;
    for (const F &r : candidates) {
        W bits = 0;
        for (int a : r) bits |= W(1) << ix[a];
        targets.push_back(bits);
    }
    F choice(candidates.size(), -1), labels;
    std::vector<U> witness(candidates.size());
    for (int i=0; i<n; ++i) labels.push_back(i);
    do {
        std::array<int,256> image{};
        for (int a=1; a<256; ++a)
            image[a] = image[a & (a-1)] | (1 << labels[__builtin_ctz(a)]);
        U inverse = 0;
        for (int i=0; i<n; ++i) inverse |= U(i) << (4*labels[i]);
        for (int id : indices) {
            W sub = 0;
            for (int a : positives.at(id)) sub |= W(1) << ix[image[a]];
            for (size_t j=0; j<targets.size(); ++j) {
                if (choice[j]<0 && (sub & targets[j])==sub) {
                    choice[j] = id;
                    witness[j] = inverse;
                }
            }
        }
    } while (std::next_permutation(labels.begin(),labels.end()));
    std::ofstream out(name);
    if (!out) throw std::runtime_error("Unable to write containment data");
    for (size_t j=0; j<candidates.size(); ++j) {
        if (choice[j]<0) throw std::runtime_error("Missing positive containment");
        out << candidates[j].size();
        for (int a : candidates[j]) out << " " << a;
        out << " " << choice[j] << " " << witness[j] << "\n";
    }
    if (!out) throw std::runtime_error("Writing containment data failed");
}

int main() {
    init(8);
    auto positiveRows = read("used8.txt");
    std::sort(positiveRows.begin(), positiveRows.end());
    for (const auto &r : positiveRows)
        if (r.size()==12) positives[8][canon(8,r)] = r;

    Augment<> seed(8,9);
    seed.run(bases7, "weak8-9.txt");
    Classes current = seed.found;
    if (current.size()!=360) throw std::runtime_error("Nine-block seed mismatch");
    std::vector<F> sources(current.begin(),current.end()), twelve;
    const std::array<size_t,5> expected{37,11,4,1,0};
    for (int m=10; m<=14; ++m) {
        current = nextLayer(8,m,current);
        if (current.size()!=expected[m-10]) throw std::runtime_error("Eight-point layer mismatch");
        write("weak8-"+std::to_string(m)+".txt",current);
        sources.insert(sources.end(),current.begin(),current.end());
        if (m==12) twelve.assign(current.begin(),current.end());
    }
    writeContainments(8,twelve,{600,934},positiveRows,"weakhits8.txt");
    relabel(8,sources,[](W row,int m) { weakBySize[m].insert(row); });
    Augment<allowedWeakEight> sixteen(9,16);
    sixteen.run(sources, "weak9-16.txt");
    if (sixteen.found.size()!=50) throw std::runtime_error("Nine-point survivors mismatch");
    std::vector<F> residual(sixteen.found.begin(),sixteen.found.end());
    writeContainments(9,residual,{1,9,293,306,934},positiveRows,"weakhits9.txt");
    std::cout << "Certified placements proposed for all four twelve-block and fifty sixteen-block families.\n";
}
