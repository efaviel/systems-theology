// Compare all unordered incomparable-middle insertions on distinct six-deck bases.
#define DDF_FIXED_MIDDLE_LIBRARY
#include "MarkCensus.cpp"
#include <fstream>
#include <sstream>
#include <unordered_map>

namespace incomparable {
using middle::Mask;
using middle::Word;
struct Rectangle { Mask lower,upper; };
struct Pair { Rectangle first,second; };

middle::Host inserted(Pair p) {
    middle::Host h({0,0});
    const int z=a+b,w=z+1; h.n=w+1;
    h.down[z]=p.first.lower; h.down[w]=p.second.lower;
    h.up[z]=p.first.upper<<a; h.up[w]=p.second.upper<<a;
    for (int i=0;i<a;++i) {
        if (p.first.lower&(1U<<i)) h.up[i]|=1U<<z;
        if (p.second.lower&(1U<<i)) h.up[i]|=1U<<w;
    }
    for (int j=0;j<b;++j) {
        if (p.first.upper&(1U<<j)) h.down[a+j]|=1U<<z;
        if (p.second.upper&(1U<<j)) h.down[a+j]|=1U<<w;
    }
    return h;
}
void set_base(const Matrix& base) {
    row=base; middle::cols=transpose(row,a);
}
vector<Rectangle> rectangles() {
    vector<Rectangle> result;
    for (Mask x=1;x<(1U<<a);++x) {
        Mask allowed=(1U<<b)-1;
        for (Mask r=x;r;r&=r-1) allowed&=row[countr_zero(r)];
        for (Mask y=allowed;y;y=(y-1)&allowed) result.push_back({x,y});
    }
    return result;
}
Word degree_tag(Pair p) {
    static const auto table=[]{
        array<Word,256> q{};
        for (unsigned i=0;i<256;++i) q[i]=middle::mix(0xf23ddaccU+i);
        return q;
    }();
    Word total=0;
    for (auto r:{p.first,p.second}) total+=table[16*popcount(r.lower)+popcount(r.upper)];
    for (int i=0;i<a;++i) total+=table[popcount(row[i])+((p.first.lower>>i)&1)+((p.second.lower>>i)&1)];
    for (int j=0;j<b;++j) total+=table[16*(popcount(middle::cols[j])+((p.first.upper>>j)&1)+((p.second.upper>>j)&1))];
    return total;
}
struct DegreeTree {
    Word degrees,tree;
    bool operator==(const DegreeTree&) const=default;
};
struct KeyHash {
    size_t operator()(DegreeTree key) const { return key.degrees ^ rotl(key.tree,23); }
};
using Group=unordered_map<DegreeTree,vector<Pair>,KeyHash>;
Word base_pairs,insertions,hard,residual;
bool tracing=false;
Group types(const Matrix& base) {
    set_base(base);
    auto rect=rectangles();
    Group result;
    for (size_t i=0;i<rect.size();++i) for (size_t j=0;j<=i;++j) {
        ++insertions;
        Pair p{rect[i],rect[j]};
        const DegreeTree key{degree_tag(p),inserted(p).tree()};
        // True twins or symmetric insertions can be repeated. For distinct bases,
        // a duplicate identical card signature can only repeat an exact check.
        result[key].push_back(p);
    }
    return result;
}
void compare(const Matrix& left,const Matrix& right) {
    ++base_pairs;
    auto x=types(left),y=types(right);
    for (const auto& [key,pairs]:x) {
        const auto it=y.find(key);
        if (it==y.end()) continue;
        unordered_map<Word,Pair> cached;
        set_base(left);
        for (auto p:pairs) cached.emplace(inserted(p).local_cards(),p);
        set_base(right);
        for (auto q:it->second) {
            hard+=pairs.size();
            if (tracing) for (auto p:pairs) {
                cout<<"CROSS";
                for (auto item:{pair(left,p),pair(right,q)}) {
                    cout<<" |";
                    for (int i=0;i<a;++i) cout<<" "<<item.first[i];
                    auto [x,y]=item.second;
                    cout<<" : "<<x.lower<<" "<<x.upper<<" "<<y.lower<<" "<<y.upper;
                }
                cout<<'\n';
            }
            if (auto hit=cached.find(inserted(q).local_cards());hit!=cached.end()) {
                ++residual;
                cout<<"TIE";
                for (auto item:{pair(left,hit->second),pair(right,q)}) {
                    cout<<" |";
                    for (int i=0;i<a;++i) cout<<" "<<item.first[i];
                    const auto p=item.second;
                    cout<<" : "<<p.first.lower<<" "<<p.first.upper<<" "<<p.second.lower<<" "<<p.second.upper;
                }
                cout<<endl;
            }
        }
    }
}
}
#ifndef TWO_MIDDLE_SHARED
int main(int argc,char** argv) {
    if (argc<2) return 2;
    using namespace incomparable;
    if (string(argv[argc-1])=="trace") {tracing=true;--argc;}
    for (int arg=1;arg<argc;++arg) {
        ifstream input(argv[arg]); string line;
        if (!input) return 2;
        base_pairs=insertions=hard=residual=0;
        while (getline(input,line)) if (line.starts_with("PAIR ")) {
            replace(line.begin(),line.end(),'|',' ');
            istringstream fields(line.substr(5));
            fields>>a>>b;
            Matrix left{},right{};
            for (int i=0;i<a;++i) fields>>left[i];
            for (int i=0;i<a;++i) fields>>right[i];
            if (!fields) return 2;
            compare(left,right);
        }
        cout<<argv[arg]<<" base pairs "<<base_pairs<<" unordered placements "<<insertions
            <<" final comparisons "<<hard<<" residual "<<residual<<endl;
    }
}
#endif
