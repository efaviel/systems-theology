// Exact Poonen-weight certificate search and replay on at most ten points.
// Mathematical basis: Liu, Frankl-complete sunflowers and extremal families
// of four-sets, v1, section 5.2. This implementation stores an incremental
// residual network and undoes the augmentations when returning from a branch.
//
// For q(x) = 2 w(x) - w(total), put H = sum of the negative parts.
// A stable family B respecting the branch decisions defines a source cut
// of capacity H + sum_{x in B} q(x). All implication edges point inward
// or remain on one side. Thus an integral flow of value H certifies the
// leaf, even if some implications have been dropped. At a branch, every
// B meeting the split orbit can be relabeled by an inverse automorphism
// into the left child. Every other B satisfies the right child's exclusions.
//
// Input on stdin: n, m, m masks of generators, n nonnegative weights.
// proof.exe search TREE LIMIT  produces a certificate if successful.
// proof.exe check TREE         replays it for the same input.
// proof.exe trace TREE OUTPUT  replays it and exports every augmenting path.
// Preorder tokens: 0 is a flow leaf, 1+s branches on subset s. The left
// child includes s, the right child excludes its orbit under the subgroup
// fixing all earlier decisions. Replay recomputes all flows and orbits.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using namespace std;

namespace {
using I = int64_t;
using V = vector<int>;
constexpr int maxN = 10, capN = (1 << maxN) + 2;
#include "FlowTrace.hpp"
struct Edge { int to; I rem; };
struct Mark { size_t edges, edits; I value; };
struct Flow {
    int src, dst, count;
    FlowTrace* trace;
    V codes;
    I goal, value = 0;
    vector<Edge> edges;
    array<V, capN> adj;
    vector<pair<int,I>> edits;
    int level[capN], cur[capN], q[capN];
    explicit Flow(int n, FlowTrace* output=nullptr) : src(n), dst(n+1), count(n+2), trace(output), goal(0) {
        edges.reserve(200000);
    }
    void add(int u, int v, I c, int witness=-1) {
        if (u == v || !c) return;
        int e = int(edges.size());
        adj[u].push_back(e);
        adj[v].push_back(e+1);
        edges.push_back({v,c});
        edges.push_back({u,0});
        if (trace) {
            int key;
            if (witness >= 0) key = 4*src + src*u + witness;
            else if (u == src) key = (witness == -2 ? 2*src : 0) + v;
            else if (v == dst) key = (witness == -2 ? 3*src : src) + u;
            else throw logic_error("missing implication witness");
            codes.push_back(key+1);
            codes.push_back(-key-1);
        }
    }
    Mark mark() const { return {edges.size(), edits.size(), value}; }
    void undo(Mark m) {
        while(edits.size() > m.edits) {
            auto [k,f] = edits.back();
            edits.pop_back();
            edges[k].rem += f;
            edges[k^1].rem -= f;
        }
        while(edges.size() > m.edges) {
            adj[edges.back().to].pop_back();
            edges.pop_back();
            if (trace) codes.pop_back();
        }
        value = m.value;
    }
    bool levels() {
        fill_n(level,count,-1);
        int len=1;
        level[src]=0;
        q[0]=src;
        for(int k=0;k<len;k++) {
            int x=q[k];
            for(int i:adj[x]) {
                auto e=edges[i];
                if(e.rem>0 && level[e.to]<0) {
                    level[e.to]=level[x]+1;
                    if(e.to==dst) return true;
                    q[len++]=e.to;
                }
            }
        }
        return false;
    }
    I send(int x,I limit) {
        if(x==dst) {
            if(trace) trace->accept(limit);
            return limit;
        }
        I total=0;
        for(int &j=cur[x];j<int(adj[x].size());j++) {
            int i=adj[x][j];
            Edge &e=edges[i];
            if(!e.rem || level[e.to]!=level[x]+1) continue;
            if(trace) trace->path.push_back(codes[i]);
            I f=send(e.to,min(limit-total,e.rem));
            if(trace) trace->path.pop_back();
            if(!f) continue;
            edits.emplace_back(i,f);
            e.rem-=f;
            edges[i^1].rem+=f;
            total+=f;
            if(total==limit) return total;
        }
        level[x]=-1;
        return total;
    }
    bool bound() {
        while(value<goal && levels()) {
            fill_n(cur,count,0);
            I delta=send(src,goal-value);
            if(!delta) throw logic_error("empty blocking flow");
            value+=delta;
        }
        return value>=goal;
    }
};

struct Solver {
    int n, N;
    V family, weight, cost, covered;
    Flow graph;
    vector<V> perm;
    vector<int> tree;
    bool replay;
    ifstream input;
    I limit, nodes = 0;
    int mode=0, deepest=0;
    Solver(int n, V g, V w, bool check, I budget, FlowTrace* trace=nullptr) :
        n(n), N(1<<n), family(g), weight(w), cost(N), covered(N), graph(N,trace), replay(check), limit(budget) {
        int total=accumulate(w.begin(),w.end(),0);
        for(int a=0;a<N;a++) {
            int t=-total;
            for(int b=a;b;b&=b-1) t+=2*w[countr_zero(unsigned(b))];
            cost[a]=t;
            if(t<0) graph.goal-=t;
            if(t>0) graph.add(a,graph.dst,t);
            if(t<0) graph.add(graph.src,a,-t);
        }
        // Keep only the minimal strict successors under adjoining a generator.
        // If a < a|h < a|g, the edge to a|g follows via a|h. Omitting
        // implications is also safe for replay, since it weakens the bound.
        V seen(N,-1);
        for(int a=0;a<N;a++) for(int g:family) {
            if((a|g)==a) { covered[a]|=g; continue; }
            int b=a|g;
            if(seen[b]==a) continue;
            seen[b]=a;
            bool minimal=true;
            for(int h:family) {
                int c=a|h;
                if(c!=a && c!=b && (c|b)==b) { minimal=false; break; }
            }
            if(minimal) graph.add(a,b,graph.goal,g);
        }
        automorphisms();
    }
    void automorphisms() {
        // Verify every accepted permutation explicitly. The cap only weakens
        // symmetry reduction, as every individual map is valid on its own.
        vector<V> d(n,V(n));
        V has(N), pick(n);
        for(int g:family) {
            has[g]=1;
            for(int i=0;i<n;i++) if(g>>i&1) for(int j=0;j<n;j++) d[i][j]+=g>>j&1;
        }
        auto go=[&](auto&& go,int i,int used)->void {
            if(perm.size()>=4096) return;
            if(i==n) {
                V tr(N);
                for(int a=1;a<N;a++) tr[a]=tr[a&(a-1)] | (1<<pick[countr_zero(unsigned(a))]);
                for(int g:family) if(!has[tr[g]]) return;
                perm.push_back(std::move(tr));
                return;
            }
            for(int j=0;j<n;j++) if(!(used>>j&1) && weight[i]==weight[j] && d[i][i]==d[j][j]) {
                bool ok=true;
                for(int k=0;k<i;k++) if(d[i][k]!=d[j][pick[k]]) { ok=false; break; }
                if(ok) { pick[i]=j; go(go,i+1,used|(1<<j)); }
            }
        };
        go(go,0,0);
        if(perm.empty()) throw runtime_error("missing identity");
    }
    V orbit(int s,const V& group) const {
        V o;
        for(int h:group) o.push_back(perm[h][s]);
        sort(o.begin(),o.end());
        o.erase(unique(o.begin(),o.end()),o.end());
        return o;
    }
    void include_mask(int s) {
        graph.add(graph.src,s,graph.goal,-2);
        for(int a=0;a<N;a++) if((a&s)!=s && !(covered[a|s]&~a))
            graph.add(a,a|s,graph.goal,s);
    }
    void exclude_orbit(const V& o) {
        for(int a:o) graph.add(a,graph.dst,graph.goal,-2);
    }
    int choose(const V& group) {
        // A minimum cut that violates union closure gives a split candidate.
        V cut;
        for(int a=0;a<N;a++) if(graph.level[a]>=0) cut.push_back(a);
        int best=-1;
        // Compute the weighted number of violated unions for every split
        // via subset sums and upper Mobius inversion. If D(x) charges an
        // uncovered union, write D(x) = sum_{t containing x} E(t). The
        // score at a is sum_{t containing a} E(t) * |cut intersect 2^t|.
        // n <= 10 and each weight <= 100000. Even after multiplying
        // by a bias and an orbit bonus, the score is below 1.1e18.
        I counts[capN], gains[capN];
        for(int i=0;i<N;i++) {
            counts[i]=graph.level[i]>=0;
            gains[i]=counts[i]?0:1+(mode==1?0:max(0,cost[i]));
        }
        for(int step=1;step<N;step*=2) {
            for(int u=0;u<N;u+=2*step) for(int a=u;a<u+step;a++) {
                counts[a+step]+=counts[a];
                gains[a]-=gains[a+step];
            }
        }
        for(int a=0;a<N;a++) gains[a]*=counts[a];
        for(int step=1;step<N;step*=2)
            for(int u=0;u<N;u+=2*step) for(int a=u;a<u+step;a++) gains[a]+=gains[a+step];
        I score=-1;
        vector<pair<I,int>> candidates;
        bool used[capN]{};
        for(int a:cut) {
            if(used[a]) continue;
            if(!gains[a]) continue;
            int scale=2;
            if(group.size()>1) {
                V o=orbit(a,group);
                for(int v:o) used[v]=true;
                scale=1+int(o.size());
            }
            I val=gains[a];
            if(mode!=1) val*=1+max(0,-cost[a]);
            if(mode<2) val*=scale;
            if(mode>=3) candidates.emplace_back(val,a);
            if(score<val) { score=val; best=a; }
        }
        if(mode>=3 && !candidates.empty()) {
            // Strong branching scores the actual flow gains on both children.
            // Only construction uses this heuristic. Replay sees the same
            // membership decisions independently of the search policy.
            stable_sort(candidates.begin(),candidates.end(),
                [](auto a,auto b){return a.first>b.first;});
            std::size_t limit = mode==3 ? 12 : mode==4 ? 32 : mode==5 ? 64 : 128;
            if(candidates.size() > limit) candidates.resize(limit);
            auto base=graph.mark();
            I best_gain=-1;
            for(const auto& candidate:candidates) {
                int s=candidate.second;
                include_mask(s);
                bool left=graph.bound();
                I delta_left=graph.value-base.value;
                graph.undo(base);
                auto o=orbit(s,group);
                exclude_orbit(o);
                bool right=graph.bound();
                I delta_right=graph.value-base.value;
                graph.undo(base);
                if(left && right) return s;
                // At ten points H is at most 1024*10*100000.
                // The product of the two gains fits in a signed 64-bit integer.
                I gain = (1+delta_left)*(1+delta_right);
                if(gain>best_gain) { best_gain=gain; best=s; }
            }
        }
        if(best<0) {
            I sum=0;
            for(int a:cut) sum+=cost[a];
            if(sum>=0) throw runtime_error("cut/flow disagreement");
            for(int a:cut) {
                for(int b:cut) if(graph.level[a|b]<0) throw runtime_error("cut not closed");
                for(int b:family) if(graph.level[a|b]<0) throw runtime_error("cut not stable");
            }
            cout<<"COUNTEREXAMPLE "<<sum<<' '<<cut.size();
            for(int a:cut) cout<<' '<<a;
            cout<<'\n';
        }
        return best;
    }
    bool visit(const V& group,int depth) {
        if(depth>N) throw runtime_error("tree too deep");
        if(++nodes>limit) throw runtime_error("node budget");
        deepest=max(depth,deepest);
        int token=-1;
        if(replay && (!(input>>token) || token<0 || token>N)) throw runtime_error("bad or missing token");
        bool safe=graph.bound();
        if(!replay || token==0) {
            if(safe) {
                if(graph.trace) graph.trace->node(0);
                if(!replay) tree.push_back(0);
                return true;
            }
            if(replay) throw runtime_error("invalid flow leaf");
            token=choose(group)+1;
            if(!token) return false;
            tree.push_back(token);
        }
        if(graph.trace) graph.trace->node(token);
        int s=token-1;
        V o=orbit(s,group), sub;
        for(int h:group) if(perm[h][s]==s) sub.push_back(h);
        auto m=graph.mark();
        include_mask(s);
        if(!visit(sub,depth+1)) return false;
        graph.undo(m);
        exclude_orbit(o);
        // Require preservation of this whole excluded set. This check also
        // handles a truncated list of automorphisms that is not a group.
        sub.clear();
        for(int h:group) {
            bool keep=true;
            for(int a:o) if(!binary_search(o.begin(),o.end(),perm[h][a])) {keep=false;break;}
            if(keep) sub.push_back(h);
        }
        if(!visit(sub,depth+1)) return false;
        graph.undo(m);
        return true;
    }
    bool run(const string& path) {
        if(graph.trace) graph.trace->header(n,family,weight,perm);
        if(replay) {
            input.open(path);
            if(!input) throw runtime_error("tree open failed");
        }
        V all(perm.size()); iota(all.begin(),all.end(),0);
        if(!visit(all,0)) return false;
        if(replay) {
            input>>ws;
            if(!input.eof()) throw runtime_error("trailing tokens");
        } else {
            ofstream out(path);
            if(!out) throw runtime_error("tree write failed");
            for(int x:tree) out<<x<<'\n';
            out.close();
            if(!out) throw runtime_error("write error");
        }
        if(graph.trace) graph.trace->finish();
        return true;
    }
};
}
int main(int argc,char **argv) {
    auto then=chrono::steady_clock::now();
    try {
        if(argc<3) throw runtime_error("expected search TREE LIMIT [MODE] or check TREE");
        bool tracing=string(argv[1])=="trace";
        if(tracing && argc!=4) throw runtime_error("expected trace TREE OUTPUT");
        bool check=tracing || string(argv[1])=="check";
        if(!check && (string(argv[1])!="search" || argc<4)) throw runtime_error("invalid mode");
        int n=0,m=0;
        if(!(cin>>n>>m) || n<1 || n>maxN || m<1 || m>(1<<n)) throw runtime_error("invalid n or m");
        V g(m),w(n);
        for(int& a:g) if(!(cin>>a) || a<0 || a>=(1<<n)) throw runtime_error("bad mask");
        sort(g.begin(),g.end());
        if(adjacent_find(g.begin(),g.end())!=g.end()) throw runtime_error("repeated generator");
        for(int& a:w) if(!(cin>>a) || a<0 || a>100000) throw runtime_error("bad weight");
        if(*max_element(w.begin(),w.end())==0) throw runtime_error("zero weight");
        cin>>ws;
        if(!cin.eof()) throw runtime_error("trailing input");
        std::unique_ptr<FlowTrace> trace;
        if(tracing) trace = std::make_unique<FlowTrace>(argv[3]);
        Solver solver(n,g,w,check,check?INT64_MAX:stoll(argv[3]),trace.get());
        if(argc>4) solver.mode=stoi(argv[4]);
        bool ok=false;
        try {
            ok=solver.run(argv[2]);
            cout<<(ok?"PASS":"FAIL");
        } catch(const exception& e) {
            cout<<"UNRESOLVED "<<e.what();
        }
        cout<<" nodes "<<solver.nodes<<" depth "<<solver.deepest<<" sym "<<solver.perm.size()
            <<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-then).count()<<'\n';
        if(trace) cout<<"AUGMENTATIONS "<<trace->augmentations<<" REFERENCES "<<trace->references<<'\n';
        return ok ? 0 : 1;
    } catch(const exception& e) {
        cerr<<"ERROR "<<e.what()<<'\n';
        return 1;
    }
}
