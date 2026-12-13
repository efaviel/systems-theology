#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <tuple>
#include <vector>

using Row = std::vector<int>;
using U = std::uint64_t;
using Labels = std::array<int,7>;

struct Perm {
    Labels digits;
    std::array<int,128> image{};
    explicit Perm(Labels x) : digits(x) {
        for (int i=1;i<128;++i)
            image[i]=image[i&(i-1)] | (1<<digits[std::countr_zero(unsigned(i))]);
    }
    Row operator()(const Row& a) const {
        Row r;
        for (int b:a) r.push_back(image[b]);
        std::sort(r.begin(),r.end());
        return r;
    }
    U code() const {
        U n=0;
        for(int i=0;i<7;++i) n |= U(digits[i]) << (4*i);
        return n;
    }
};

int strip(int q,int y) { return (q% (1<<y)) + ((q>>(y+1))<<y); }
std::pair<Row,Row> split(const Row& a,int y) {
    Row c,m;
    for(int q:a) ((q>>y&1)?m:c).push_back(strip(q,y));
    std::sort(c.begin(),c.end());std::sort(m.begin(),m.end());
    return {c,m};
}

template<class T> int id(std::map<T,int>& cells,const T& value) {
    auto [p,fresh]=cells.try_emplace(value,int(cells.size()));return p->second;
}
template<class T> auto by_index(const std::map<T,int>& cells) {
    std::vector<T> keys(cells.size());for(const auto&[r,j]:cells)keys[j]=r;return keys;
}

void writeRow(std::ostream& out,const Row& r) {
    out<<r.size();
    for(int b:r)out<<' '<<b;
}

U degree(const Row& a) {
    U s=0;
    for(int i=0;i<8;++i){
        int d=0;for(int b:a)d+=b>>i&1;s+=U(1)<<(5*d);
    }
    return s;
}
U spectrum(const Row&a) {
    U value=0;
    for(int b:a){U s=0;for(int c:a)s+=U(1)<<(5*std::popcount(unsigned(b&c)));value+=s*s;}
    return value;
}

int main(int argc,char** argv) {
    if(argc!=3)throw std::runtime_error("expected eight-point rows and output directory");
    const std::filesystem::path dir(argv[2]);std::filesystem::create_directories(dir);
    std::ifstream input(argv[1]); if(!input)throw std::runtime_error("missing eight-point rows");
    std::vector<std::pair<int,Row>> bases;std::array<int,12> at{};int n;
    std::array<std::set<U>,12> degrees,spectra;
    while(input>>n){
        Row a(n);for(auto&b:a)input>>b;
        if(n>=9&&n<=11){
            bases.emplace_back(at[n]++,a);degrees[n].insert(degree(a));spectra[n].insert(spectrum(a));
        }
    }
    std::vector<Perm> perms;Labels digits{0,1,2,3,4,5,6};
    do{perms.emplace_back(digits);}while(std::next_permutation(digits.begin(),digits.end()));
    using Mark = std::pair<int,Row>;
    std::map<Row,int> coreIDs;std::map<Mark,int> markIDs;
    std::ofstream presentations(dir/"marks.txt");
    for(const auto&[j,a]:bases)for(int y=0;y<8;++y) {
        auto [raw,other]=split(a,y);
        // An empty common core has at least nine triples at each mark.
        // It cannot fit two such links among sixteen blocks.
        int choice = raw.empty() ? int(perms.size())-1 : 0;
        auto best = std::pair(perms[choice](raw),perms[choice](other));
        if (!raw.empty()) for(int z=1;z<int(perms.size());++z){
            Row c=perms[z](raw);if(best.first<c)continue;
            auto pair=std::pair(c,perms[z](other));
            if(pair<best){best=pair;choice=z;}
        }
        int c=id(coreIDs,best.first);int m=id(markIDs,Mark(c,best.second));
        // This permutation sends the distinguished old point to seven.
        U p=0;
        for(int i=0;i<8;++i) p|=U(i==y?7:perms[choice].digits[i-int(i>y)])<<(4*i);
        presentations<<a.size()<<' '<<j<<' '<<y<<' '<<m<<' '<<p<<'\n';
    }
    auto cores=by_index(coreIDs);auto marks=by_index(markIDs);
    std::vector<std::vector<int>> aut(cores.size()),stab(marks.size());
    std::ofstream groupFile(dir/"cores.txt"),markFile(dir/"normalized.txt");
    for(int i=0;i<int(cores.size());++i){
        for(int j=0;j<int(perms.size());++j)if(perms[j](cores[i])==cores[i])aut[i].push_back(j);
        writeRow(groupFile,cores[i]);groupFile<<' '<<aut[i].size();
        for(int j:aut[i])groupFile<<' '<<perms[j].code();
        groupFile<<'\n';
    }
    for(int i=0;i<int(marks.size());++i){auto&[c,y]=marks[i];
        for(int j:aut[c])if(perms[j](y)==y)stab[i].push_back(j);
        markFile<<c<<' ';writeRow(markFile,y);markFile<<'\n';
    }
    // For a fixed first normalized marked row, quotient the second row
    // by the remaining label symmetries of the first one.
    std::map<std::pair<int,Row>,int> pairIDs;std::ofstream joinFile(dir/"joins.txt");
    for(int i=0;i<int(marks.size());++i)for(int j=0;j<int(marks.size());++j){
        auto&[ci,y]=marks[i];auto&[cj,v]=marks[j];
        if(ci!=cj||v.size()>y.size())continue;
        if(int(cores[ci].size()+y.size()+v.size())>16)continue;
        joinFile<<i<<' '<<j<<' '<<aut[ci].size();
        for(int p:aut[ci]){
            Row x=perms[p](v),best=x;int k=0;
            for(int q:stab[i]){Row now=perms[q](x);if(now<best){best=now;k=q;}}
            int m=id(pairIDs,std::pair(i,best));joinFile<<' '<<m<<' '<<perms[k].code();
        }
        joinFile<<'\n';
    }
    std::vector<std::map<Row,int>> orbitIDs(cores.size());
    std::ofstream actionFile(dir/"actions.txt"),orbitFile(dir/"orbits.txt"),witnessFile(dir/"transports.txt");
    for (int j=0;j<int(marks.size());++j) {
        auto& [cj,v]=marks[j];
        if (cores[cj].size()+2*v.size()>16) {actionFile<<0<<std::endl;continue;}
        actionFile<<aut[cj].size();
        for (int p: aut[cj]) actionFile<<' '<<id(orbitIDs[cj],perms[p](v));
        actionFile<<std::endl;
    }
    for (const auto& table:orbitIDs) {
        auto orbits=by_index(table);
        orbitFile<<orbits.size();
        for (const auto& x:orbits){orbitFile<<' ';writeRow(orbitFile,x);}
        orbitFile<<std::endl;
    }
    for(int i=0;i<int(marks.size());++i) {
        auto&[ci,y]=marks[i];auto& core=cores[ci];
        auto xs=by_index(orbitIDs[ci]);witnessFile<<xs.size();
        for(const auto& x:xs) {
            if(x.size()>y.size()||core.size()+x.size()+y.size()>16){witnessFile<<" 0"; continue;}
            Row best=x;int q=0;
            for(int j:stab[i]){auto b=perms[j](x);if(b<best){best=b;q=j;}}
            U w=1+pairIDs.at({i,best})+8192*perms[q].code();
            witnessFile<<' '<<w;
        }
        witnessFile<<std::endl;
    }
    auto joined=by_index(pairIDs);
    std::ofstream families(dir/"pairs.txt"),final(dir/"cuts.txt");
    Row edges;for(int a=0;a<128;++a)if(std::popcount(unsigned(a))==2)edges.push_back(a);
    U live=0,nodes=0,leaves=0,spectral=0;
    for(int index=0;index<int(joined.size());++index){
        auto&[m,x]=joined[index];auto&[ci,y]=marks[m];auto&c=cores[ci];
        families<<m<<' ';writeRow(families,x);families<<'\n';
        Row a=c;for(int q:y)a.push_back(q|128);for(int q:x)a.push_back(q|256);
        int floor=16-int(c.size()+x.size()),t=16-int(a.size());
        Labels deg{};for(int q:a)for(int i=0;i<7;++i)deg[i]+=q>>i&1;
        std::vector<std::pair<U,int>> words;
        auto go=[&](auto&& self,int lo,int left,U selected)->void {
            int sum=0;
            for(int i=0;i<7;++i){
                int gap=std::max(0,floor-deg[i]);sum+=gap;
                if(gap>left)return;
                int cap=0;for(int j=lo;j<21;++j)cap+=edges[j]>>i&1;
                if(gap>cap)return;
            }
            if(sum>2*left)return;
            if(left==t)++live;
            ++nodes;
            if(left){
                for(int j=lo;j+left<=21;++j){
                    int q=edges[j];a.push_back(q|384);for(int i=0;i<7;++i)deg[i]+=q>>i&1;
                    self(self,j+1,left-1,selected|(U(1)<<j));
                    for(int i=0;i<7;++i)deg[i]-=q>>i&1;a.pop_back();
                }
                return;
            }
            ++leaves;
            for(int stage=0;stage<2;++stage)for(int i=0;i<7;++i){
                auto h=split(a,i).first;int k=h.size();
                if(k<9||k>11)continue;
                if((stage? spectra[k].contains(spectrum(h)):degrees[k].contains(degree(h))))continue;
                words.emplace_back(selected,8*stage+i);spectral+=stage;return;
            }
            throw std::runtime_error("uncovered double-deletion completion");
        };
        go(go,0,t,0);
        final<<words.size();
        for(auto [u,w]:words)final<<' '<<u<<' '<<w;
        final<<'\n';
    }
    std::cout<<"initial "<<bases.size()*8<<" core types "<<cores.size()<<" normalized marks "<<marks.size()
      <<" ordered pairs "<<joined.size()<<" viable "<<live<<" nodes "<<nodes<<" leaves "<<leaves
      <<" spectral "<<spectral<<std::endl;
}
