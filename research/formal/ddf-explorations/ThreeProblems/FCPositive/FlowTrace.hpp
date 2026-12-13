#ifndef FC_POSITIVE_FLOW_TRACE_HPP
#define FC_POSITIVE_FLOW_TRACE_HPP

// Each augmentation is encoded by its integral value followed by signed
// one-based arc references. Families and coordinate permutations use bit zero
// for vertex zero. The node order is depth-first, include child first.
struct FlowTrace {
    std::ofstream out;
    std::vector<int> path;
    std::vector<std::vector<int>> paths;
    bool first = true;
    long long augmentations = 0, references = 0;

    explicit FlowTrace(const std::string& name) : out(name, std::ios::binary) {
        if (!out) throw std::runtime_error("cannot create flow trace");
    }
    template<class T> void list(const T& xs) {
        out << '[';
        bool comma = false;
        for (auto x : xs) {
            if (comma) out << ',';
            out << x;
            comma = true;
        }
        out << ']';
    }
    void header(int n, const V& generators, const V& weights, const std::vector<V>& perms) {
        out << "{\"n\":" << n << ",\"family\":";
        list(generators);
        out << ",\"weights\":";
        list(weights);
        out << ",\"permutations\":[";
        for (std::size_t j = 0; j < perms.size(); ++j) {
            if (j) out << ',';
            V coordinates(n);
            for (int i = 0; i < n; ++i)
                coordinates[i] = std::countr_zero(static_cast<unsigned>(perms[j][1<<i]));
            list(coordinates);
        }
        out << "],\"nodes\":[\n";
    }
    void accept(I quantity) {
        if (quantity <= 0 || quantity > INT32_MAX) throw std::runtime_error("bad augmentation");
        paths.emplace_back(1, static_cast<int>(quantity));
        paths.back().insert(paths.back().end(), path.begin(), path.end());
        ++augmentations;
        references += path.size();
    }
    void node(int token) {
        if (!first) out << ",\n";
        first = false;
        out << '[' << token << ",[";
        for (std::size_t j = 0; j < paths.size(); ++j) {
            if (j) out << ',';
            list(paths[j]);
        }
        out << "]]";
        paths.clear();
    }
    void finish() {
        out << "\n]}\n";
        out.close();
        if (!out) throw std::runtime_error("could not finish flow trace");
    }
};

#endif
