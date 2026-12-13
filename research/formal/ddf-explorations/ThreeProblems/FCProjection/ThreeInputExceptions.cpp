// For each triple of roots, compute the cheapest valid triple of output masks.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <limits>
#include <random>
#include <vector>

namespace {
std::vector<int> reach[512];
int upward[8]{};
constexpr int types[]={64,68,80,84,85,96,100,102,112,116,117,118,119,120,124,125,126,127};
constexpr int minimum[][3]={{64,116,127},{64,117,126},{64,118,125},{64,119,124},{68,112,127},
    {68,119,120},{80,100,127},{80,102,125},{84,96,127},{85,96,126},{85,102,120}};
std::vector<int> supers[128];
}
extern "C" __declspec(dllexport) void prepare(int nf,const int* family) {
    bool closure[512]{}; closure[0]=true;
    for(int i=0;i<nf;++i)for(int x=0;x<512;++x)if(closure[x])closure[x|family[i]]=true;
    for(int a=0;a<512;++a){
        bool image[512]{};
        for(int x=0;x<512;++x)if(closure[x])image[a|x]=true;
        reach[a].clear();
        for(int y=0;y<512;++y)if(image[y])reach[a].push_back(y);
    }
    for(int s=1;s<8;++s)for(int t=1;t<8;++t)if((t&s)==s)upward[s]|=1<<(t-1);
    for(auto t:types){
        supers[t].clear();
        for(auto v:types)if((v&t)==t)supers[t].push_back(v);
    }
}
extern "C" __declspec(dllexport) int price(const double* value,int samples,unsigned seed,
                                            int limit,int* rows,double tolerance){
    std::mt19937 rng(seed);
    std::uniform_int_distribution<int> mask(0,511);
    int count=0;
    std::array<std::uint8_t,512> sig{};
    auto inspect=[&](int a,int b,int c){
        double source=value[a]+value[b]+value[c];
        if(source<=tolerance)return;
        int masks[8]={0,a,b,a|b,c,a|c,b|c,a|b|c};
        int seen[512],sz=0;
        for(int s=1;s<8;++s)for(int y:reach[masks[s]]){
            if(!sig[y])seen[sz++]=y;
            sig[y]|=upward[s];
        }
        double exact[128],cost[128]; int exactMask[128]{},best[128]{};
        for(auto t:types)exact[t]=std::numeric_limits<double>::infinity();
        for(int i=0;i<sz;++i){
            int y=seen[i],t=sig[y];
            if(value[y]<exact[t]){exact[t]=value[y];exactMask[t]=y;}
            sig[y]=0;
        }
        for(auto t:types){
            double low=std::numeric_limits<double>::infinity();
            int arg=0;
            for(auto u:supers[t])if(exact[u]<low){low=exact[u];arg=exactMask[u];}
            cost[t]=low;best[t]=arg;
        }
        double score=source-tolerance;
        const int *choice=nullptr;
        for(auto& t:minimum){
            double v=cost[t[0]]+cost[t[1]]+cost[t[2]];
            if(v<score){score=v;choice=t;}
        }
        if(choice){
            int out[]={a,b,c,best[choice[0]],best[choice[1]],best[choice[2]]};
            std::copy(out,out+6,rows+6*count++);
        }
    };
    if(samples>0){
        for(int t=0;t<samples && count<limit;++t){
            std::array<int,3> abc{mask(rng),mask(rng),mask(rng)};
            std::sort(abc.begin(),abc.end());
            inspect(abc[0],abc[1],abc[2]);
        }
    }else for(int a=0;a<512 && count<limit;++a)
        for(int b=a;b<512 && count<limit;++b)for(int c=b;c<512 && count<limit;++c)inspect(a,b,c);
    return count;
}
