// Independent integer replay of final pairs printed by MarkCensus in trace mode.
// It compares only nine-cards containing the added point. The common base
// accounts for every other card.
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
using DegreeKey=std::array<unsigned char,9>;

struct Sample {
    Mask lower,upper;
    int base;
    std::array<int,14> delta{};
    std::array<int,14> degree{};
};

int score(int past,int future) {
    const int v=(1+7*past+11*future+13*past*future+17*past*past+19*future*future)%251;
    return (v*v*v)%251;
}

class Base {
    std::vector<Mask> rows;
    std::vector<Sample> cards;
    int l=0;
    static int past(Mask mask,Mask marked) { return std::popcount(mask&marked); }
    int card_score(const Sample& sample,Mask a,Mask b) const {
        int value=sample.base+score(past(sample.lower,a),past(sample.upper,b));
        const Mask active=(a&sample.lower)|((b&sample.upper)<<l);
        for (Mask rest=active;rest;rest&=rest-1) value+=sample.delta[std::countr_zero(rest)];
        return value;
    }
    DegreeKey key(const Sample& sample,Mask a,Mask b) const {
        DegreeKey result{};
        int count=0;
        for (Mask rest=sample.lower;rest;rest&=rest-1) {
            int i=std::countr_zero(rest);
            result[count++]=static_cast<unsigned char>(sample.degree[i]+((a>>i)&1U));
        }
        for (Mask rest=sample.upper;rest;rest&=rest-1) {
            int j=std::countr_zero(rest);
            result[count++]=static_cast<unsigned char>(16*(sample.degree[l+j]+((b>>j)&1U)));
        }
        result[8]=static_cast<unsigned char>(16*past(sample.lower,a)+past(sample.upper,b));
        std::sort(result.begin(),result.end());
        return result;
    }
public:
    void set(const std::vector<Mask>& new_rows) {
        if (rows==new_rows) return;
        rows=new_rows;
        l=static_cast<int>(rows.size());
        Mask all=0;
        for (Mask r:rows) all|=r;
        const int u=std::bit_width(all);
        std::vector<Mask> cols(u,0);
        for (int i=0;i<l;++i) for (Mask x=rows[i];x;x&=x-1) cols[std::countr_zero(x)]|=1U<<i;
        cards.clear();
        for (Mask left=0;left<(1U<<l);++left) for (Mask right=0;right<=all;++right)
            if (std::popcount(left)+std::popcount(right)==8) {
                Sample sample{left,right,0};
                for (Mask w=left;w;w&=w-1) {
                    int i=std::countr_zero(w),d=std::popcount(rows[i]&right);
                    sample.base+=score(0,d);
                    sample.delta[i]=score(0,d+1)-score(0,d);
                    sample.degree[i]=d;
                }
                for (Mask w=right;w;w&=w-1) {
                    int j=std::countr_zero(w),d=std::popcount(cols[j]&left);
                    sample.base+=score(d,0);
                    sample.delta[l+j]=score(d+1,0)-score(d,0);
                    sample.degree[l+j]=d;
                }
                cards.push_back(sample);
            }
    }
    int replay(Mask a,Mask b,Mask c,Mask d) const {
        std::array<int,2251> histogram{};
        for (const auto& sample:cards) {
            ++histogram[card_score(sample,a,b)];
            --histogram[card_score(sample,c,d)];
        }
        if (std::any_of(histogram.begin(),histogram.end(),[](int v){return v!=0;})) return 1;
        std::vector<DegreeKey> first,second;
        for (const auto& sample:cards) {
            first.push_back(key(sample,a,b));
            second.push_back(key(sample,c,d));
        }
        std::sort(first.begin(),first.end());
        std::sort(second.begin(),second.end());
        return first!=second ? 2 : 0;
    }
};

int main(int argc,char** argv) {
    if (argc<2) return 2;
    Base base;
    for (int f=1;f<argc;++f) {
        std::ifstream stream(argv[f]);
        if (!stream) throw std::runtime_error("missing trace file");
        std::string line;
        int first=0,second=0,required=-1;
        while (std::getline(stream,line)) {
            if (line.starts_with("TIE ")) throw std::runtime_error("unresolved native pair");
            if (line.starts_with("HARD ")) {
                auto bar=line.find('|');
                std::istringstream left(line.substr(5,bar-5)), right(line.substr(bar+1));
                std::vector<Mask> rows;
                Mask v,a,b,c,d;
                while (left>>v) rows.push_back(v);
                if (!(right>>a>>b>>c>>d)) throw std::runtime_error("invalid marks");
                base.set(rows);
                const int result=base.replay(a,b,c,d);
                if (!result) { std::cerr<<line<<"\n"; return 1; }
                first+=result==1;
                second+=result==2;
            } else if (!line.empty() && line[0]>='0' && line[0]<='9') {
                std::istringstream input(line);
                uint64_t v;
                for (int i=0;i<=15;++i) {
                    if (!(input>>v)) throw std::runtime_error("invalid census total");
                    if (i==11 && v) throw std::runtime_error("nonzero residual");
                }
                required=static_cast<int>(v);
            }
        }
        if (first+second!=required) throw std::runtime_error("incomplete trace");
        std::cout<<argv[f]<<" integer score "<<first<<" full degree table "<<second<<"\n";
    }
}
