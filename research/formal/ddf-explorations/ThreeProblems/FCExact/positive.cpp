// Validate each proposed positive certificate by an independent exhaustive
// run of the exact integer Poonen test, starting only from the weights.
#define main proof_cli_main
#include "../FCPositive/proof.cpp"
#undef main
#include <sstream>
int main(int argc, char **argv) {
    try {
        if (argc != 2)
            throw runtime_error("expected a list of weights");
        ifstream jobs(argv[1]);
        if (!jobs)
            throw runtime_error("unavailable jobs");
        int count = 0;
        long long nodes = 0;
        string row;
        while (getline(jobs, row)) {
            istringstream fields(row);
            int n, m;
            if (!(fields >> n >> m) || n < 7 || n > 8 || m < 1 || m > 12)
                throw runtime_error("malformed job");
            V a(m), w(n);
            for (int &x : a)
                if (!(fields >> x) || x < 0 || x >= (1 << n) || popcount(unsigned(x)) != 4)
                    throw runtime_error("invalid block");
            for (int &x : w)
                if (!(fields >> x) || x < 0 || x > 1000000)
                    throw runtime_error("invalid weight");
            if (*max_element(w.begin(), w.end()) == 0)
                throw runtime_error("zero weight");
            fields >> ws;
            if (!fields.eof())
                throw runtime_error("trailing input");
            Solver check(n, a, w, false, INT64_MAX);
            V group(check.perm.size());
            iota(group.begin(), group.end(), 0);
            if (!check.visit(group, 0))
                throw runtime_error("negative share");
            nodes += check.nodes;
            cout << ++count << " PASS " << check.nodes << " " << nodes << endl;
        }
        if (!jobs.eof() || !count)
            throw runtime_error("reading weights");
        cerr << "Verified " << count << " positive weights, visiting " << nodes << " nodes" << endl;
        return 0;
    } catch (const exception &e) {
        cerr << e.what() << endl;
        return 1;
    }
}
