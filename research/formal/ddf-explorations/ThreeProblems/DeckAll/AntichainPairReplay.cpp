// Exact integer card histograms for incomparable middle-pair traces.
// This code uses the row masks in the trace and no census code.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask=unsigned;
using Histogram=std::array<int,2251>;
struct Mark {Mask a,b,c,d;};
struct Input {std::vector<Mask> rows; Mark m{};};
static int value(unsigned i,unsigned j) {
    static const auto scores=[]{
        std::array<std::array<int,16>,16> t{};
        for (int i=0;i<16;++i) for (int j=0;j<16;++j) {
            int v=(1+7*i+11*j+13*i*j+17*i*i+19*j*j)%251;
            t[i][j]=v*v*v%251;
        }
        return t;
    }();
    return scores[i][j];
}
struct Sample {
    Mask rows,cols; int size,base;
    std::array<short,13> one{},two{};
};
class Base {
    std::vector<Mask> rows;
    std::vector<Sample> samples;
    int nr=0;
    Histogram baseline{};
    static int gain(Mask chosen,const std::array<short,13>& delta) {
        int v=0;
        for (;chosen;chosen&=chosen-1) v+=delta[std::countr_zero(chosen)];
        return v;
    }
public:
    void set(const std::vector<Mask>& fresh) {
        if (rows==fresh) return;
        rows=fresh; nr=static_cast<int>(rows.size()); Mask all=0;
        for (auto r:rows) all|=r;
        std::vector<Mask> cols(std::bit_width(all));
        for (int i=0;i<nr;++i) for (Mask x=rows[i];x;x&=x-1) cols[std::countr_zero(x)]|=1U<<i;
        samples.clear(); baseline.fill(0);
        for (Mask x=0;x<(1U<<nr);++x) for (Mask y=0;y<=all;++y) {
            int n=std::popcount(x)+std::popcount(y);
            if (n<7 || n>9) continue;
            Sample s{x,y,n,0};
            for (Mask r=x;r;r&=r-1) {
                int i=std::countr_zero(r),d=std::popcount(y&rows[i]),v=value(0,d);
                s.base+=v;
                s.one[i]=static_cast<short>(value(0,d+1)-v);
                s.two[i]=static_cast<short>(value(0,d+2)-value(0,d+1));
            }
            for (Mask c=y;c;c&=c-1) {
                int j=std::countr_zero(c),d=std::popcount(x&cols[j]),v=value(d,0);
                s.base+=v;
                s.one[nr+j]=static_cast<short>(value(d+1,0)-v);
                s.two[nr+j]=static_cast<short>(value(d+2,0)-value(d+1,0));
            }
            if (n==9) ++baseline[s.base]; else samples.push_back(s);
        }
    }
    void contribute(Mark m,int sign,Histogram& table,bool include_base) const {
        if (include_base) for (std::size_t i=0;i<table.size();++i) table[i]+=sign*baseline[i];
        for (const auto& s:samples) {
            const Mask a=s.rows&m.a,b=s.cols&m.b,c=s.rows&m.c,d=s.cols&m.d;
            const int one=value(std::popcount(a),std::popcount(b));
            const int two=value(std::popcount(c),std::popcount(d));
            Mask f=a|(b<<nr),g=c|(d<<nr);
            if (s.size==8) {
                table[s.base+one+gain(f,s.one)]+=sign;
                table[s.base+two+gain(g,s.one)]+=sign;
            } else {
                table[s.base+one+two+gain(f|g,s.one)+gain(f&g,s.two)]+=sign;
            }
        }
    }
    auto full_profiles(Mark m) const {
        std::array<Mask,16> up{},down{};
        Mask all=0;
        for (auto r:rows) all|=r;
        int z=nr+std::bit_width(all),w=z+1;
        for (int i=0;i<nr;++i)
            up[i]=(rows[i]<<nr)|(((m.a>>i)&1U)<<z)|(((m.c>>i)&1U)<<w);
        up[z]=m.b<<nr;up[w]=m.d<<nr;
        for (int i=0;i<=w;++i) for (Mask s=up[i];s;s&=s-1) down[std::countr_zero(s)]|=1U<<i;
        std::vector<std::array<unsigned char,9>> result;
        for (Mask s=0;s<(1U<<(w+1));++s) if (std::popcount(s)==9) {
            std::array<unsigned char,9> d{};int index=0;
            for (Mask r=s;r;r&=r-1) {
                int i=std::countr_zero(r);
                d[index++]=static_cast<unsigned char>(16*std::popcount(down[i]&s)+std::popcount(up[i]&s));
            }
            std::sort(d.begin(),d.end());result.push_back(d);
        }
        std::sort(result.begin(),result.end());return result;
    }
};
static std::vector<Mask> read_rows(const std::string& src) {
    std::istringstream s(src);std::vector<Mask> result;Mask r;
    while (s>>r) result.push_back(r);
    if (result.empty()) throw std::runtime_error("missing matrix");
    return result;
}
static Mark read_mark(std::istream& s) {
    Mark m;
    if (!(s>>m.a>>m.b>>m.c>>m.d)) throw std::runtime_error("bad rectangle pair");
    return m;
}
static Input side(const std::string& raw) {
    auto loc=raw.find(':'); if (loc==std::string::npos) throw std::runtime_error("missing marks");
    std::istringstream marks(raw.substr(loc+1));
    return {read_rows(raw.substr(0,loc)),read_mark(marks)};
}
int main(int argc,char** argv) {
    if (argc<2) return 2;
    Base left,right;
    for (int arg=1;arg<argc;++arg) {
        std::ifstream src(argv[arg]); if (!src) throw std::runtime_error("missing trace");
        std::string line; int count=0,expected=0,totals=0,full=0;
        while (std::getline(src,line)) {
            if (line.starts_with("TIE ")) throw std::runtime_error("native residual");
            Histogram diff{};Mark first{},second{};bool cross=false;
            if (line.starts_with("HARD ")) {
                auto bar=line.find('|');
                left.set(read_rows(line.substr(5,bar-5)));
                std::istringstream s(line.substr(bar+1));
                first=read_mark(s);second=read_mark(s);
                left.contribute(first,1,diff,false);left.contribute(second,-1,diff,false);
            } else if (line.starts_with("CROSS ")) {
                auto a=line.find('|'),b=line.find('|',a+1);
                auto p=side(line.substr(a+1,b-a-1)),q=side(line.substr(b+1));
                left.set(p.rows);right.set(q.rows);first=p.m;second=q.m;cross=true;
                left.contribute(p.m,1,diff,true);right.contribute(q.m,-1,diff,true);
            } else {
                if (!line.empty() && line[0]>='0' && line[0]<='9') {
                    std::istringstream s(line); std::uint64_t v;
                    for (int i=0;i<=15;++i) {
                        if (!(s>>v)) throw std::runtime_error("bad fixed-base totals");
                        if (i==10 && v) throw std::runtime_error("unresolved fixed-base comparison");
                    }
                    expected+=static_cast<int>(v);++totals;
                } else if (auto where=line.find(" final comparisons ");where!=std::string::npos) {
                    std::istringstream s(line.substr(where+19)); int more,res; std::string label;
                    if (!(s>>more>>label>>res) || label!="residual" || res) throw std::runtime_error("bad cross totals");
                    expected+=more;++totals;
                }
                continue;
            }
            if (std::none_of(diff.begin(),diff.end(),[](int x){return x!=0;})) {
                if (left.full_profiles(first)==(cross?right:left).full_profiles(second)) {
                    std::cerr<<"Joint degree histogram tie "<<line<<"\n";return 1;
                }
                ++full;
            }
            ++count;
        }
        if (!totals || count!=expected) throw std::runtime_error("incomplete trace");
        std::cout<<argv[arg]<<" integer histograms "<<count-full<<" full joint profiles "<<full<<std::endl;
    }
}
