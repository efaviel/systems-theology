// Find explicit permutations for all minimal marked-vertex clauses at one base.
// Each nonterminal clause exhibits a certified positive subfamily. A full
// clause may instead exhibit a thirteen-block representative.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Row = std::vector<int>;
using Word = std::uint64_t;
using Perm = std::array<int, 8>;

std::vector<Row> rows(const std::filesystem::path& path, bool weighted = false) {
    std::ifstream stream(path);
    if (!stream) throw std::runtime_error("could not read " + path.string());
    std::vector<Row> out;
    int k;
    while (stream >> k) {
        if (weighted && (!(stream >> k) || k != 8)) throw std::runtime_error("bad supplemental record");
        Row a(k);
        for (int& x : a) if (!(stream >> x)) throw std::runtime_error("short row");
        if (weighted) for (int i = 0, discard; i < 8; ++i) stream >> discard;
        out.push_back(a);
    }
    return out;
}

Word key(const Row& a) {
    Word v = 0;
    for (unsigned b : a) {
        Word s = 0;
        for (unsigned x : a) s += Word(1) << (5*std::popcount(b & x));
        v += s*s;
    }
    return v;
}

int image(unsigned b, const Perm& p) {
    int r = 0;
    while (b) {
        r |= 1 << p[std::countr_zero(b)];
        b &= b-1;
    }
    return r;
}

struct Shape {
    Row core, marked;
    int swapped, family, type;
};

struct Engine {
    std::array<int, 256> rank{};
    std::vector<Shape> shapes;
    std::map<std::pair<int,Word>,std::vector<int>> bucket;
    std::unordered_map<Word,Word> words;
    int d;

    Engine(int degree, const std::filesystem::path& work) : d(degree) {
        int j=0;
        for (unsigned b=0;b<256;++b) if (std::popcount(b)==3) rank[b]=j++;
        std::array<std::vector<Row>,4> source{rows(work/"used7.txt"),rows(work/"used8.txt"),
            rows(work.parent_path()/"Weights8.txt",true),rows(work/"o9newA.txt")};
        for (int t=0;t<4;++t) for (int k=0;k<int(source[t].size());++k) for (int x=0;x<9;++x) {
            Shape s{{},{},x,k,t};
            for (unsigned a : source[t][k]) {
                if (((a>>x)^(a>>8))&1) a^=(1u<<x)|256u;
                (a&256 ? s.marked:s.core).push_back(a&255);
            }
            if (s.marked.size()>d || s.core.size()>13-d || (t==3 && s.marked.size()!=d)) continue;
            bucket[{int(s.core.size()),key(s.core)}].push_back(shapes.size());
            shapes.push_back(std::move(s));
        }
    }
    bool covered(Word m) const {
        for (Word b=m;;b=(b-1)&m) {
            if (words.contains(b)) return true;
            if (b==0) return false;
        }
    }
    void store(const Shape& s, const Perm& p) {
        Word u=0;
        for (int a:s.marked) u |= Word(1)<<rank[image(a,p)];
        if (covered(u)) return;
        // The stored labels carry a vertex of the extended base back to
        // its source label, undoing the preliminary swap with vertex eight.
        Word perm=0;
        auto swapOld=[&](int y){return y==s.swapped?8:y==8?s.swapped:y;};
        for(int y=0;y<8;++y) perm |= Word(swapOld(y))<<(4*p[y]);
        perm |= Word(s.swapped)<<32;
        words[u]=(perm<<16)|(Word(s.family)<<2)|s.type;
    }
    void embeddings(const Row& dst, const Shape& s) {
        Perm srcdeg{},dstdeg{},p{},order{};
        std::array<Word,8> sl{},dl{};
        for (int b:s.core) for(int j=0;j<8;++j) srcdeg[j]+=b>>j&1;
        for (int b:dst) for(int j=0;j<8;++j) dstdeg[j]+=b>>j&1;
        for(int i=0;i<8;++i){
            for (int b:s.core) if(b>>i&1) for(int j=0;j<8;++j) if(b>>j&1) sl[i]+=Word(1)<<(4*srcdeg[j]);
            for (int b:dst) if(b>>i&1) for(int j=0;j<8;++j) if(b>>j&1) dl[i]+=Word(1)<<(4*dstdeg[j]);
        }
        std::array<int,8> avail{};
        for(int i=0;i<8;++i) for(int j=0;j<8;++j) if(srcdeg[i]==dstdeg[j]&&sl[i]==dl[j]) avail[i]|=1<<j;
        for(int a:avail)if(!a)return;
        std::iota(order.begin(),order.end(),0);
        std::sort(order.begin(),order.end(),[&](int i,int j){return std::popcount(unsigned(avail[i]))<std::popcount(unsigned(avail[j]));});
        std::array<bool,256> has{};for(int b:dst)has[b]=true;
        auto go=[&](auto&& self,int t,unsigned used)->void{
            if(t==8){
                for(int b:s.core)if(!has[image(b,p)])return;
                store(s,p);return;
            }
            int i=order[t];
            for(unsigned js=avail[i]&~used;js;js&=js-1){
                p[i]=std::countr_zero(js);
                self(self,t+1,used|(1<<p[i]));
            }
        };
        go(go,0,0);
    }
    void run(const Row& base) {
        struct Entry {Row a;const std::vector<int>* patterns;};
        std::vector<Entry> subs;
        for(unsigned z=0;z<(1u<<base.size());++z) {
            Row a;
            for(unsigned i=0;i<base.size();++i)if(z>>i&1)a.push_back(base[i]);
            auto it=bucket.find({int(a.size()),key(a)});
            if(it!=bucket.end())subs.push_back({a,&it->second});
        }
        for(int m=0;m<=d && !words.contains(0);++m) for(const auto& e:subs) {
            for(int sid:*e.patterns) if(shapes[sid].marked.size()==m) embeddings(e.a,shapes[sid]);
        }
    }
};

int main(int argc,char** argv){
    if(argc!=6)throw std::runtime_error("expected data directory, base size, first, count and output");
    std::filesystem::path work=argv[1];int k=std::stoi(argv[2]),lo=std::stoi(argv[3]),count=std::stoi(argv[4]);
    auto all=rows(work/(k==8?"o8_8.txt":"n8.txt"));
    std::vector<Row> base;
    for(auto a:all)if(int(a.size())==k)base.push_back(a);
    std::sort(base.begin(),base.end());
    Engine eng(13-k,work);
    std::ofstream out(argv[5]);if(!out||lo<0||lo+count>int(base.size()))throw std::runtime_error("invalid range or output");
    for(int i=lo;i<lo+count;++i){
        eng.words.clear();eng.run(base[i]);
        std::map<Word,Word> order(eng.words.begin(),eng.words.end());
        out<<k<<' '<<i<<' '<<order.size()<<'\n';
        for(auto [sel,word]:order)out<<sel<<' '<<word<<'\n';
        std::array<Word,7> counts{};for(auto [sel,word]:order)counts[std::popcount(sel)]++;
        Word node=0,fail=0;
        auto verify=[&](auto&& self,int ix,int rem,Word sel)->void{
            if(eng.covered(sel))return;
            if(!rem){if(!fail)std::cerr<<"uncovered "<<k<<' '<<i<<' '<<sel<<'\n';++fail;return;}
            ++node;for(int u=ix;u+rem<=56;++u)self(self,u+1,rem-1,sel|(Word(1)<<u));
        };
        verify(verify,0,13-k,0);
        if(fail)throw std::runtime_error("missing clauses");
        std::cout<<"base "<<k<<' '<<i<<" nodes "<<node<<" clauses";for(auto z:counts)std::cout<<' '<<z;std::cout<<std::endl;
    }
}
