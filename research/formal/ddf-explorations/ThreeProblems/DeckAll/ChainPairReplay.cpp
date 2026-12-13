// Independent integer replay for the two comparable middle points.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask=unsigned;
struct Mark { Mask a,e,b,f; };
int value(int low,int high) {
    int v=(1+7*low+11*high+13*low*high+17*low*low+19*high*high)%251;
    return (v*v*v)%251;
}
struct Subset {
    Mask lower,upper;
    int n,base;
    std::array<int,13> one{},two{};
};
class Base {
    std::vector<Mask> rows;
    std::vector<Subset> subsets;
    int l=0;
public:
    void set(const std::vector<Mask>& source) {
        if (source==rows) return;
        rows=source;l=static_cast<int>(rows.size());
        Mask all=0;
        for (auto r:rows) all|=r;
        int u=std::bit_width(all);
        std::vector<Mask> cols(u);
        for (int i=0;i<l;++i)
            for (Mask w=rows[i];w;w&=w-1) cols[std::countr_zero(w)]|=1U<<i;
        subsets.clear();
        for (Mask x=0;x<(1U<<l);++x) for (Mask y=0;y<=all;++y) {
            int n=std::popcount(x)+std::popcount(y);
            if (n!=7 && n!=8) continue;
            Subset card{x,y,n,0};
            for (Mask w=x;w;w&=w-1) {
                int i=std::countr_zero(w),d=std::popcount(y&rows[i]),s=value(0,d);
                card.base+=s;
                card.one[i]=value(0,d+1)-s; card.two[i]=value(0,d+2)-value(0,d+1);
            }
            for (Mask w=y;w;w&=w-1) {
                int j=std::countr_zero(w),d=std::popcount(x&cols[j]),s=value(d,0);
                card.base+=s;
                card.one[l+j]=value(d+1,0)-s; card.two[l+j]=value(d+2,0)-value(d+1,0);
            }
            subsets.push_back(card);
        }
    }
    bool separate(Mark first,Mark second) const {
        std::array<int,2251> diff{};
        for (const auto& s:subsets) {
            int sign=1;
            for (auto m:{first,second}) {
                Mask a=s.lower&m.a,e=s.lower&m.e,b=s.upper&m.b,f=s.upper&m.f;
                const int i=std::popcount(a),j=std::popcount(e),t=std::popcount(b),v=std::popcount(f);
                auto gain=[](Mask chosen,const auto& deltas) {
                    int result=0;
                    for (Mask w=chosen;w;w&=w-1) result+=deltas[std::countr_zero(w)];
                    return result;
                };
                if (s.n==8) {
                    diff[s.base+value(i,v)+gain(a|(f<<l),s.one)]+=sign;
                    diff[s.base+value(j,t)+gain(e|(b<<l),s.one)]+=sign;
                } else {
                    int total=s.base+value(i,v+1)+value(j+1,t)
                        +gain(e|(f<<l),s.one)+gain(a|(b<<l),s.two);
                    diff[total]+=sign;
                }
                sign=-1;
            }
        }
        return std::any_of(diff.begin(),diff.end(),[](int v){return v!=0;});
    }
};
int main(int argc,char** argv) {
    if (argc<2) return 2;
    Base base;
    for (int i=1;i<argc;++i) {
        std::ifstream stream(argv[i]);
        if (!stream) throw std::runtime_error("missing trace");
        std::string line; int tested=0,required=-1;
        while (std::getline(stream,line)) {
            if (line.starts_with("TIE ")) throw std::runtime_error("native residual");
            if (line.starts_with("HARD ")) {
                auto bar=line.find('|');
                std::istringstream left(line.substr(5,bar-5)), right(line.substr(bar+1));
                std::vector<Mask> rows; Mask r; Mark p,q;
                while (left>>r) rows.push_back(r);
                if (!(right>>p.a>>p.e>>p.b>>p.f>>q.a>>q.e>>q.b>>q.f)) throw std::runtime_error("bad tuple");
                base.set(rows);
                if (!base.separate(p,q)) { std::cerr<<line<<"\n"; return 1; }
                ++tested;
            } else if (!line.empty() && line[0]>='0' && line[0]<='9') {
                std::istringstream input(line);
                uint64_t v;
                for (int j=0;j<=16;++j) {
                    if (!(input>>v)) throw std::runtime_error("bad census total");
                    if (j==11 && v) throw std::runtime_error("nonzero residual");
                }
                required=static_cast<int>(v);
            }
        }
        if (tested!=required) throw std::runtime_error("incomplete trace");
        std::cout<<argv[i]<<" integer histograms "<<tested<<"\n";
    }
}
