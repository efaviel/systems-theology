// Comparing a fork, single edge, or common-ratio antichain on distinct six-deck bases.
#define DDF_INCOMPARABLE_MIDDLE_LIBRARY
#include "AntichainPairCensus.cpp"

namespace fork_cross {
using middle::Mask;
using middle::Word;
using incomparable::Rectangle;
struct Marks {Rectangle bottom,left,right;};
bool isolated_third=false,flat=false;
middle::Host host(Marks m) {
    auto h=incomparable::inserted({m.bottom,m.left});
    const int z=a+b,x=z+1,y=z+2;h.n=y+1;
    if (!flat) { h.up[z]|=1U<<x; h.down[x]|=1U<<z; }
    if (!flat && !isolated_third) h.up[z]|=1U<<y;
    h.down[y]=(isolated_third || flat?0U:1U<<z)|m.right.lower;
    h.up[y]=m.right.upper<<a;
    for (Mask s=m.right.lower;s;s&=s-1) h.up[std::countr_zero(s)]|=1U<<y;
    for (Mask s=m.right.upper;s;s&=s-1) h.down[a+std::countr_zero(s)]|=1U<<y;
    return h;
}
Word degree(Marks p) {
    static const auto table=[]{
        std::array<Word,256> t{};for (unsigned i=0;i<t.size();++i) t[i]=middle::mix(0xcc584179U+i);
        return t;
    }();
    const auto& z=p.bottom;const auto& x=p.left;const auto& y=p.right;
    Word d=table[16*std::popcount(z.lower)+std::popcount(z.upper)+(flat?0:isolated_third?1:2)];
    d+=table[16*(std::popcount(x.lower)+(flat?0:1))+std::popcount(x.upper)];
    d+=table[16*(std::popcount(y.lower)+(isolated_third || flat?0:1))+std::popcount(y.upper)];
    for (int i=0;i<a;++i) d+=table[std::popcount(row[i])+((z.lower>>i)&1)+((x.lower>>i)&1)+((y.lower>>i)&1)];
    for (int j=0;j<b;++j) d+=table[16*(std::popcount(middle::cols[j])+((z.upper>>j)&1)+((x.upper>>j)&1)+((y.upper>>j)&1))];
    return d;
}
using Group=std::unordered_map<Word,std::vector<Marks>>;
Word placements,degree_pairs,tree_pairs,hard,residual;
bool trace;
Group groups(const Matrix& base) {
    incomparable::set_base(base);
    middle::lower.init(row,a,b);middle::upper.init(middle::cols,b,a);
    std::array<Mask,middle::max_masks> nl{},nu{};
    for (Mask s=0;s<(1U<<a);++s) nl[s]=middle::normalize(s,middle::lower);
    for (Mask s=0;s<(1U<<b);++s) nu[s]=middle::normalize(s,middle::upper);
    const auto rect=incomparable::rectangles();Group result;
    if (flat) {
        std::map<std::pair<int,int>,std::vector<Rectangle>> slopes;
        for (auto r:rect) {
            int p=std::popcount(r.lower),q=std::popcount(r.upper),d=std::gcd(p,q);
            slopes[{p/d,q/d}].push_back(r);
        }
        for (const auto& [ratio,v]:slopes)
            for (size_t i=0;i<v.size();++i) for (size_t j=0;j<=i;++j) for (size_t h=0;h<=j;++h) {
                Marks p{v[i],v[j],v[h]};result[degree(p)].push_back(p);++placements;
            }
        return result;
    }
    for (auto z:rect) {
        if (nl[z.lower]!=z.lower || nu[z.upper]!=z.upper) continue;
        std::vector<Rectangle> branches;
        for (auto h:rect) if (!(z.lower&~h.lower) && !(h.upper&~z.upper)) branches.push_back(h);
        const auto& other=isolated_third?rect:branches;
        for (size_t j=0;j<branches.size();++j) for (size_t i=0;i<(isolated_third?other.size():j+1);++i) {
            Marks p{z,branches[j],other[i]};
            result[degree(p)].push_back(p);
            ++placements;
        }
    }
    return result;
}
void print_side(const Matrix& base,Marks p) {
    std::cout<<" |";
    for (int i=0;i<a;++i) std::cout<<" "<<base[i];
    std::cout<<" :";
    for (auto z:{p.bottom,p.left,p.right}) std::cout<<" "<<z.lower<<" "<<z.upper;
}
void one(const Matrix& x,const Matrix& y) {
    auto g=groups(x),h=groups(y);
    for (const auto& [d,left]:g) {
        auto it=h.find(d);
        if (it==h.end()) continue;
        const auto& right=it->second;
        degree_pairs+=Word(left.size())*right.size();
        incomparable::set_base(x);
        std::unordered_map<Word,std::vector<Marks>> by_tree;
        for (auto p:left) by_tree[host(p).tree()].push_back(p);
        incomparable::set_base(y);
        for (auto q:right) {
            auto j=host(q);
            auto where=by_tree.find(j.tree());
            if (where==by_tree.end()) continue;
            const Word pair_score=anti_fixed::two_vertex_score(j);
            bool tested=false;Word jcards=0;
            incomparable::set_base(x);
            for (auto p:where->second) {
                ++tree_pairs;auto t=host(p);
                if (anti_fixed::two_vertex_score(t)!=pair_score) continue;
                ++hard;
                if (trace) {std::cout<<"CROSS";print_side(x,p);print_side(y,q);std::cout<<"\n";}
                if (!tested) {jcards=j.local_cards();tested=true;}
                if (jcards==t.local_cards()) {++residual;std::cout<<"TIE\n";}
            }
            incomparable::set_base(y);
        }
    }
}
}
int main(int argc,char** argv) {
    if (argc<2 || argc>4) return 2;
    using namespace fork_cross;
    for (int i=2;i<argc;++i) {
        const std::string mode=argv[i];
        if (mode=="trace") trace=true;
        else if (mode=="edge") isolated_third=true;
        else if (mode=="ray") flat=true;
        else return 2;
    }
    std::ifstream in(argv[1]);if (!in) return 2;
    std::string line;int pairs=0;
    while (std::getline(in,line)) if (line.starts_with("PAIR ")) {
        std::replace(line.begin(),line.end(),'|',' ');std::istringstream s(line.substr(5));s>>a>>b;
        Matrix x{},y{};for (int i=0;i<a;++i) s>>x[i];for (int i=0;i<a;++i) s>>y[i];
        if (!s) return 2;
        ++pairs;one(x,y);
        if (a<b && !isolated_third && !flat) {
            auto t=transpose(x,a),u=transpose(y,a);std::swap(a,b);one(t,u);std::swap(a,b);
        }
    }
    std::cout<<"TOTAL "<<pairs<<" "<<placements<<" "<<degree_pairs<<" "<<tree_pairs<<" "<<hard<<" "<<residual<<"\n";
}
