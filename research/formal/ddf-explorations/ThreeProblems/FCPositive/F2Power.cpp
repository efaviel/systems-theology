// Exact interval verification for the power redistribution inequality on one block.
// Only nonnegative integer arithmetic is used in the numerical bounds.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <utility>
using namespace std;

namespace {
using U = uint64_t;
using V = array<int,6>;
using Box = array<U,6>;
constexpr int DMAX=8, PREC=22;
constexpr U R=U(1)<<PREC;
struct Term { int i,j,k,a,b; U w; };
vector<Term> terms;
int ind[4][4], side[6][4], d;
int pairs[6][2], opp[6][2];
U target, calls=0, leaves=0, maxdepth=0, budget;
int classes=0, seen=0;

int split(const V& a,int e,int v) { return side[e][v]?a[e]:d-a[e]; }
void init() {
    int k=0;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++) {
        ind[i][j]=ind[j][i]=k;
        pairs[k][0]=i; pairs[k][1]=j;
        int q=0;
        for(int v=0;v<4;v++)if(v!=i&&v!=j) {
            opp[k][q]=v;
            side[k][v]=q++;
        }
        k++;
    }
}
bool representative(const V& a) {
    array<int,4> p={0,1,2,3};
    do {
        V b{};
        for(int e=0;e<6;e++) {
            int f=ind[p[pairs[e][0]]][p[pairs[e][1]]];
            b[f]=p[opp[e][0]]<p[opp[e][1]]?a[e]:d-a[e];
        }
        if(b<a)return false;
    } while(next_permutation(p.begin(),p.end()));
    return true;
}

void build(const V& a) {
    terms.clear();
    array<int,4> p={0,1,2,3};
    do {
        auto [i,j,k,l]=p;
        int x=ind[i][j], y=ind[j][k], z=ind[i][k];
        int wx=split(a,x,k),wy=split(a,y,i),wz=split(a,z,j),wo=d-wz;
        if(wx && wo)terms.push_back({x,y,z,wy,wz,U(wx*wo)});
    }while(next_permutation(p.begin(),p.end()));
}

// Every row total t is in [L/R,H/R]. Precompute directed bounds for
// (1-t)^j and for t(1-t)^j, whose minimum occurs at an endpoint.
U lower(const Box& L,const Box& H) {
    U up[6][DMAX+1], tail[6][DMAX+1];
    for(int i=0;i<6;i++) {
        U l=R,h=R,u=R;
        up[i][0]=R;tail[i][0]=L[i]*R;
        for(int j=1;j<=d;j++) {
            l=l*(R-L[i])>>PREC;
            h=h*(R-H[i])>>PREC;
            u=(u*(R-L[i])+R-1)>>PREC;
            up[i][j]=u;
            tail[i][j]=min(L[i]*l,H[i]*h);
        }
    }
    U sum=0;
    for(auto [x,y,z,by,bz,w]:terms) {
        U v=L[z]*(R-up[y][by])+tail[z][bz];
        sum+=w*((v>>PREC)*L[x]);
    }
    return sum;
}
bool tighten(Box& L,const Box& H) {
    for(int i=0;i<6;i++) {
        L[i]=max(L[i],R*R/(9*H[5-i]));
        if(L[i]>H[i] || 9*H[i]*H[5-i]<R*R)return false;
    }
    return true;
}
bool verify(Box L,Box H,int depth) {
    if(++calls>budget)throw runtime_error("node cap reached");
    maxdepth=max(maxdepth,U(depth));
    if(!tighten(L,H) || lower(L,H)>target) {++leaves;return true;}
    if(depth>=110) {
        cerr<<"failure at"; for(U a:L)cerr<<' '<<double(a)/R;
        cerr<<" through";for(U a:H)cerr<<' '<<double(a)/R;cerr<<'\n';
        return false;
    }
    int best=-1;
    U score=0;
    for(int j=0;j<6;j++)if(L[j]+1<H[j]) {
        U m=(L[j]+H[j])/2;
        Box w=H,v=L,u=L;
        w[j]=m;u[j]=m;
        U lo=tighten(v,w)?lower(v,w):target+1, hi=lower(u,H);
        U s=lo+hi+min(lo,hi);
        if(best<0||s>score){score=s;best=j;}
    }
    if(best<0)return false;
    Box w=H,u=L;
    w[best]=u[best]=(H[best]+L[best])/2;
    return verify(L,w,depth+1)&&verify(u,H,depth+1);
}
void enumerate(V a,int j) {
    if(j!=6){for(int b=0;b<=d;b++){a[j]=b;enumerate(a,j+1);}return;}
    ++seen;
    if(!representative(a))return;
    ++classes;build(a);
    Box L,H;L.fill(R/9);H.fill(R);
    if(!verify(L,H,0))throw runtime_error("uncertified cell");
}
}

int main(int argc,char** argv) {
    try {
        if(argc!=5)throw runtime_error("expected degree numerator denominator nodeLimit");
        d=stoi(argv[1]);U n=stoull(argv[2]),m=stoull(argv[3]);budget=stoull(argv[4]);
        if(d<2||d>DMAX||!n||!m||n>10000||m>10000)throw runtime_error("bad parameters");
        target=U((static_cast<unsigned __int128>(n)*d*d*R*R)/(9*m));
        init();
        enumerate({},0);
        cout<<"PASS degree "<<d<<" cost > "<<n<<'/'<<m<<", controls "<<seen<<", orbits "<<classes
            <<", cells "<<leaves<<", nodes "<<calls<<", max depth "<<maxdepth<<'\n';
        return 0;
    }catch(const exception& e){
        cerr<<e.what()<<" after "<<classes<<" orbits, "<<calls<<" nodes\n";return 1;
    }
}
