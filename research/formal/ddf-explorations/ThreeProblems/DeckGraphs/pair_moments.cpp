// Exact cubic pair moments on the bounded five-deck catalogue.
#include <cassert>
#include <string>
#include <tuple>
#include <utility>
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wreturn-type"
#define main deckFiveMomentOriginalMain
#include "../Core/DeckFiveMoment.cpp"
#undef main
#pragma clang diagnostic pop

using Coeff = std::array<unsigned,9>;
using PairKind = std::array<unsigned,3>;
struct Form { std::string name; Coeff h; PairKind alpha; };
static constexpr size_t frozenForm = 20;
static const auto forms = [] {
    std::vector<Form> trials = {
    {"past common", {0,0,0,0,0,1,0,0,0}, {1,1,1}},
    {"future common", {0,0,0,0,1,0,0,0,0}, {1,1,1}},
    {"open interval", {0,0,0,0,0,0,1,0,0}, {0,1,0}},
    {"past only", {0,1,0,2,0,3,0,0,0}, {1,1,1}},
    {"future only", {1,0,2,0,3,0,0,0,0}, {1,1,1}},
    {"past directed", {0,1,0,2,0,3,0,0,0}, {1,2,0}},
    {"both common", {0,0,0,0,1,2,0,0,0}, {1,1,1}},
    {"both common directed", {0,0,0,0,1,2,0,0,0}, {1,2,0}},
    {"one mask intersection", {1,2,3,5,0,7,0,0,0}, {1,2,0}},
    {"two mask intersections", {1,2,3,5,7,11,0,0,0}, {1,2,0}},
    {"three mask intersections", {1,2,3,5,7,11,13,0,0}, {1,2,0}},
    {"all coefficients", {2,3,5,7,11,13,17,19,23}, {1,29,31}},
    {"unit coefficients", {1,1,1,1,1,1,1,1,1}, {1,1,1}},
    {"common past unweighted pairs", {1,2,3,5,0,7,0,0,0}, {1,1,1}},
    {"common future unweighted pairs", {1,2,3,5,7,0,0,0,0}, {1,1,1}},
    {"common past on incomparable", {1,2,3,5,0,7,0,0,0}, {1,0,0}},
    {"common both on incomparable", {1,2,3,5,7,11,0,0,0}, {1,0,0}},
    {"interval on comparable", {1,2,3,5,0,0,7,0,0}, {0,1,0}},
    {"symmetric three intersections", {0,0,0,0,1,2,3,3,0}, {1,1,1}},
    {"symmetric three, 1 degree sum", {1,0,1,0,2,3,5,5,0}, {1,1,1}},
    {"symmetric three, 2 degree sums", {1,2,1,2,3,5,7,7,0}, {1,1,1}},
    {"two common plus one mixed", {0,0,0,0,1,2,3,0,0}, {1,1,1}},
    {"symmetric three, all unit", {0,0,0,0,1,1,1,1,0}, {1,1,1}},
    {"all weighted intersections only", {0,0,0,0,2,3,5,7,0}, {1,11,13}},
    {"interval and common, degree sum", {1,1,1,1,2,3,5,5,0}, {1,1,1}},
    {"incomparability neighborhood", {1,1,2,2,3,3,3,3,0}, {1,1,1}},
    {"all signed distances with unit weights", {1,1,1,1,2,2,2,2,0}, {1,1,1}},
    {"symmetric three, comparable-specific", {0,0,0,0,1,2,3,3,0}, {1,5,0}},
    {"past+future swaps, no interval joint", {0,1,1,0,2,3,5,0,0}, {1,1,1}},
    {"all undirected comparability degrees", {1,1,1,1,1,2,3,3,0}, {1,1,1}},
    {"symmetric intersections 1,3,7", {0,0,0,0,1,3,7,7,0}, {1,1,1}},
    {"symmetric degree sums 1,3,1,2,4", {1,3,1,3,1,2,4,4,0}, {1,1,1}},
    {"symmetric unit out, 1,2,3", {1,0,1,0,1,2,3,3,0}, {1,1,1}},
    {"all unit plus coefficient two past", {1,1,1,1,1,2,1,1,0}, {1,1,1}},
    {"symmetric intersections 1,2,4", {0,0,0,0,1,2,4,4,0}, {1,1,1}},
    {"symmetric intersections 1,4,16", {0,0,0,0,1,4,16,16,0}, {1,1,1}},
    {"symmetric outgoing missing", {0,0,0,0,1,2,1,1,0}, {1,1,1}},
    {"three intersections distinct by degree", {0,0,0,0,1,3,9,9,0}, {1,1,1}}
    };
    using Factors = std::pair<unsigned,unsigned>;
    constexpr Factors degrees[] = {{1,2},{1,3},{2,5},{1,5}};
    constexpr Factors intersections[] = {{1,1},{2,2},{3,3},{5,5},{1,2},{2,1},{1,3},{3,1},{2,3},{3,2}};
    for (auto [out,in]:degrees) for (auto [total,past]:intersections) {
        auto name="cheap_"+std::to_string(out)+"_"+std::to_string(in)+"_"+
                  std::to_string(total)+"_"+std::to_string(past);
        trials.push_back({name,{out,in,out,in,total,past,total,total,0},{1,1,1}});
    }
    return trials;
}();
struct Sample { Coeff counts; unsigned kind; };
struct Candidate {
    Word code;
    std::vector<Sample> samples;
    std::vector<Word> scores;
    explicit Candidate(const Order& q, Word code) : code(code) {
        for(int i=0;i<q.m;++i) for(int j=0;j<q.m;++j) {
            auto fi=q.future[i], pi=q.past[i], fj=q.future[j], pj=q.past[j];
            auto pc=[](unsigned v){return static_cast<unsigned>(std::popcount(v));};
            unsigned kind=(fi>>j&1u) ? 1 : (fj>>i&1u) ? 2 : 0;
            samples.push_back({{pc(fi),pc(pi),pc(fj),pc(pj),pc(fi&fj),pc(pi&pj),
                                pc(fi&pj),pc(pi&fj),static_cast<unsigned>(q.m)},kind});
        }
        for(const auto& f:forms) scores.push_back(moment(f));
        assert(scores[frozenForm]==q.pairForm());
    }
    Word moment(const Form& f) const {
        Word ans=0;
        for(const auto& sample:samples) {
            Word x=0;
            for(size_t t=0;t<f.h.size();++t) x+=f.h[t]*sample.counts[t];
            ans+=f.alpha[sample.kind]*x*x*x;
        }
        return ans;
    }
};
using Pair=std::pair<int,int>;
static void test(const char* path,int n) {
    std::ifstream in(path,std::ios::binary);
    if(!in)throw std::runtime_error("Missing representative file");
    std::map<std::pair<Word,Word>,std::vector<Word>> groups;
    Word code;
    size_t read=0;
    while(in.read(reinterpret_cast<char*>(&code),sizeof(code))){
        auto q=Order(n,code).bounded();
        groups[{q.degree(),q.edgeForm()}].push_back(code);
        ++read;
    }
    assert(read==(n==8?16999u:183231u));
    std::vector<Candidate> candidates;
    std::vector<Pair> ties;
    for(const auto& [key,codes]:groups)if(codes.size()>1) {
        auto begin=candidates.size();
        for(Word c:codes){
            const int curr=static_cast<int>(candidates.size());
            for(int a=static_cast<int>(begin);a<curr;++a)ties.emplace_back(a,curr);
            candidates.emplace_back(Order(n,c).bounded(),c);
        }
    }
    std::cout<<"catalogue "<<n<<" representatives "<<read<<" tied_records "<<candidates.size()
             <<" degree_edge_tied_pairs "<<ties.size()<<"\n";
    assert(candidates.size()==(n==8?330u:8406u));
    assert(ties.size()==(n==8?171u:4968u));
    auto isDual=[&](const Pair& p){
        return Order(n,candidates[p.first].code).isDualTo(Order(n,candidates[p.second].code));
    };
    for(size_t f=0;f<std::size(forms);++f){
        unsigned count=0,dual=0;
        for(auto p:ties)if(candidates[p.first].scores[f]==candidates[p.second].scores[f]){
            ++count;dual+=isDual(p);
        }
        std::cout<<n<<" form "<<f<<" "<<forms[f].name<<" tied "<<count<<" nondual "<<count-dual<<"\n";
        if(f==frozenForm)assert(count==(n==8?0u:10u) && dual==0);
    }
    std::vector<Pair> residual;
    for(auto p:ties)if(candidates[p.first].scores==candidates[p.second].scores)residual.push_back(p);
    unsigned remaining=0,dual=0;
    for(auto [a,b]:residual){
        bool separated=false;
        for(unsigned i=0;i<9&&!separated;++i)for(unsigned j=0;j<=i&&!separated;++j)
        for(unsigned k=0;k<=j&&!separated;++k){
            auto coefficient=[&](const Candidate& c){
                std::array<int,3> result{};
                for(const auto& z:c.samples)
                    result[z.kind]+=z.counts[i]*z.counts[j]*z.counts[k];
                return result;
            };
            separated=coefficient(candidates[a])!=coefficient(candidates[b]);
        }
        if(!separated){
            bool d=isDual({a,b});++remaining;dual+=d;
            if(!d){
                auto q=Order(n,candidates[a].code).bounded(),s=Order(n,candidates[b].code).bounded();
                auto w=cardWeights(3);
                auto distribution=[](const Candidate& c){
                    std::vector<std::pair<unsigned,Coeff>> values;
                    for(const auto& z:c.samples)values.emplace_back(z.kind,z.counts);
                    std::sort(values.begin(),values.end());return values;
                };
                auto equal=distribution(candidates[a])==distribution(candidates[b]);
                assert(equal);
                std::cout<<"pair_distribution "<<n<<" "<<equal<<" cubic_value "<<candidates[a].scores[frozenForm]<<"\n";
                std::cout<<"residual "<<n<<" "<<candidates[a].code<<" "<<candidates[b].code
                         <<" five_card_weights "<<q.deck(w)<<" "<<s.deck(w)<<"\n";
                assert(q.deck(w)!=s.deck(w));
            }
        }
    }
    std::cout<<n<<" all evaluated tied "<<residual.size()<<" universal remaining "<<remaining
             <<" nondual "<<remaining-dual<<"\n";
    assert(remaining==(n==8?0u:10u) && dual==0);
}
int main(int argc,char** argv) {
    if(argc!=3)return 1;
    test(argv[1],8);test(argv[2],9);
}
