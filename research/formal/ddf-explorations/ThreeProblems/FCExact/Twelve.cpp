#define FC_AUGMENT_LIBRARY
#include "augment.cpp"

// Determine the twelve-block boundary using the seven-point deletions alone.
// The eleven selected positive rows certify every remaining eight-point type.
int main() {
    init(8);
    Augment<test8,true> search(8,12);
    search.run(bases7,"sole7-old8-12.txt");
    auto rows = read("sole7-old8-12.txt");
    auto patterns = read("used8.txt");
    sort(patterns.begin(),patterns.end());
    F selected{42,129,278,293,306,406,480,590,607,936,938};
    vector<W> targets;
    for (const F &r : rows) {
        W s=0;
        for (int a : r) s |= W(1)<<ix[a];
        targets.push_back(s);
    }
    vector<int> which(rows.size(),-1);
    vector<U> labels(rows.size());
    F p{0,1,2,3,4,5,6,7};
    do {
        int f[256]{};
        for (int j=1;j<256;j++) f[j]=f[j&(j-1)] | (1<<p[__builtin_ctz(j)]);
        U inverse=0;
        for (int i=0;i<8;i++) inverse |= U(i)<<(4*p[i]);
        for (int j:selected) {
            W s=0;
            for (int a:patterns[j]) s |= W(1)<<ix[f[a]];
            for (int i=0;i<int(rows.size());i++)
                if ((which[i]<0 || which[i]>=j) && (s & targets[i])==s) {
                    which[i]=j;
                    labels[i]=inverse;
                }
        }
    } while(next_permutation(p.begin(),p.end()));
    ofstream out("sole7-map12.txt");
    out.exceptions(ios::badbit|ios::failbit);
    for (int i=0;i<int(rows.size());i++) {
        if (which[i]<0) throw runtime_error("an unproved twelve-block family");
        out<<i<<' '<<which[i]<<' '<<labels[i]<<'\n';
    }
    if (rows.size()!=100) throw runtime_error("unexpected twelve-block count");
}
