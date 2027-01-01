// Exact closure-and-union test for mixed families on at most eight labels.
// Native C++20. Inputs are supplied by mixed.py after orbit checks.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using namespace std;
using Z = int64_t;
using V = vector<int>;
void need(bool p) { if(!p) throw runtime_error("invalid input or certificate"); }

struct Network {
    int N, source, sink;
    struct Arc {int from,to; Z residual;};
    struct Undo {size_t arcs,steps; Z flow;};
    vector<Arc> edges;
    vector<V> adj;
    vector<pair<int,Z>> history;
    Z goal=0, flow=0, visits=0;
    V cost,depth,cursor,queue;
    Network(const V& G,const V& w):
        N(1<<w.size()),source(N),sink(N+1),adj(N+2),
        cost(N),depth(N+2),cursor(N+2),queue(N+2) {
        for(int s=0;s<N;++s) {
            for(int i=0;i<(int)w.size();++i)
                cost[s]+=(s>>i&1)?w[i]:-w[i];
            if(cost[s]<0) add(source,s,-cost[s]), goal-=cost[s];
            if(cost[s]>0) add(s,sink,cost[s]);
        }
        need(goal>0);
        for(int e:G) close(e);
    }
    void add(int u,int v,Z cap) {
        if(u==v) return;
        adj[u].push_back((int)edges.size());
        edges.push_back({u,v,cap});
        adj[v].push_back((int)edges.size());
        edges.push_back({v,u,0});
    }
    void close(int e) {
        for(int s=0;s<N;++s) add(s,s|e,goal);
    }
    Undo mark() const {return {edges.size(),history.size(),flow};}
    void reset(Undo a) {
        while(history.size()>a.steps){
            auto [k,z]=history.back();history.pop_back();
            edges[k].residual+=z;
            edges[k^1].residual-=z;
        }
        while(edges.size()>a.arcs){
            adj[edges.back().from].pop_back();
            edges.pop_back();
        }
        flow=a.flow;
    }
    bool levels() {
        fill(depth.begin(),depth.end(),-1);
        int len=1;
        queue[0]=source;depth[source]=0;
        for(int p=0;p<len;++p){
            int u=queue[p];
            for(int k:adj[u]){
                auto e=edges[k];
                if(e.residual<=0||depth[e.to]>=0) continue;
                depth[e.to]=depth[u]+1;
                if(e.to==sink) return true;
                queue[len++]=e.to;
            }
        }
        return false;
    }
    Z push(int u,Z cap) {
        if(u==sink) return cap;
        Z sent=0;
        for(int& j=cursor[u];j<(int)adj[u].size();++j){
            int k=adj[u][j];
            auto& e=edges[k];
            if(e.residual<=0||depth[e.to]!=depth[u]+1) continue;
            Z z=push(e.to,min(e.residual,cap-sent));
            if(!z) continue;
            history.emplace_back(k,z);
            e.residual-=z;
            edges[k^1].residual+=z;
            sent+=z;
            if(sent==cap) break;
        }
        return sent;
    }
    void check(int count=0) {
        need(count<=N);
        ++visits;
        while(flow<goal&&levels()){
            fill(cursor.begin(),cursor.end(),0);
            Z z=push(source,goal-flow);
            need(z>0);
            flow+=z;
        }
        if(flow==goal) return;
        // A negative residual cut must violate a union. Branch on one endpoint.
        V cut;
        for(int a=0;a<N;++a)if(depth[a]>=0) cut.push_back(a);
        int x=-1;
        Z best=0;
        for(int a:cut) {
            Z score=0;
            for(int b:cut) if(depth[a|b]<0) score+=1+max(0,cost[a|b]);
            score*=1+max(0,-cost[a]);
            if(score>best) best=score,x=a;
        }
        need(x>=0);
        auto saved=mark();
        add(source,x,goal);
        close(x);
        check(count+1);
        reset(saved);
        add(x,sink,goal);
        check(count+1);
        reset(saved);
    }
};
int main() {
    int n,m,cases=0;
    Z total=0;
    while(cin>>n>>m) {
        need(4<=n && n<=8 && m>=1 && m<=15);
        V G(m), w(n);
        for(int& e:G) need(bool(cin>>e)&&e>0&&e<(1<<n));
        for(int& x:w) need(bool(cin>>x)&&x>=0&&x<=2000);
        Network task(G,w);
        task.check();
        total+=task.visits;
        ++cases;
    }
    need(cin.eof()&&cases>0);
    cout<<"positive "<<cases<<" branches "<<total<<endl;
}
