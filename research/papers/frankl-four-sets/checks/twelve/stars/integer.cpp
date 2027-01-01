// Independent integer verifier for static point allocations in input order.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using List=vector<int>;
using I=int64_t;
using U=unsigned;
void require(bool yes,const char* what){if(!yes)throw runtime_error(what);}
List row(istream& src){
    string line;
    if(!getline(src,line)){require(src.eof(),"read");return {};}
    istringstream r(line);
    List a;
    int x;
    while(r>>x)a.push_back(x);
    require(r.eof() && !a.empty(),"invalid record");
    return a;
}
I verify(int n,const List& f,const List& a){
    int m=f.at(0);
    require(m>=1 && m<=32 && f.size()==1+m,"size");
    require(a.size()==1+n+5*m,"proof size");
    require(equal(f.begin(),f.end(),a.begin()),"edge mismatch");
    for(int i=1;i<=m;i++){
        require(f[i]>0 && f[i]<(1<<n) && popcount(U(f[i]))==4,"edge");
        for(int j=1;j<i;j++)require(f[i]!=f[j],"repeat");
    }
    for(int j=1+m;j<a.size();j++)
        require(a[j]>=0 && a[j]<=1000000,"mass out of integer budget");
    const int* w=a.data()+m+1;
    int k=m+1+n;
    I checks=0;
    I cost[4096]={};
    for(int s=1;s<1<<n;s++)cost[s]=cost[s&(s-1)]+w[countr_zero(U(s))];
    for(int j=0;j<n;j++){
        int b=1<<j;
        List link;
        for(int i=1;i<=m;i++)if(f[i]&b)link.push_back(f[i]-b);
        I total=0;
        for(int t=0;t<link.size();t++)total+=a.at(k+t);
        require(total>0 && w[j]>0,"empty allocation");
        for(int s=0;s<1<<n;s++)if(!(s&b)){
            I left=0;
            bool permitted=true;
            for(int t=0;t<link.size();t++){
                int q=link[t]&s;
                if(q==link[t] && q!=s){
                    permitted=false;
                    break;
                }
                left+=I(a[k+t])*((I(1)<<popcount(U(q)))-1);
            }
            if(permitted){
                require(left*w[j]<=total*cost[s],"allocation violation");
                checks++;
            }
        }
        k+=int(link.size());
    }
    require(k==a.size(),"unused data");
    return checks;
}
int main(){
    try {
        I checks = 0;
        int count = 0;
        for(auto f = row(cin); !f.empty(); f = row(cin)){
            auto p = row(cin);
            require(f[0]==28 || f[0]==29, "invalid family size");
            checks += verify(12, f, p);
            ++count;
        }
        require(count==21232 && checks==298104041, "unexpected totals");
        cout << "PASS  " << count << " positive records, " << checks << " integer tests\n";
    } catch(const exception& ex) {
        cerr << ex.what() << endl;
        return 1;
    }
}
