// Certify a terminal signed score directly on each small old support.
#define main positive_command
#include "proof.cpp"
#undef main

namespace {
struct Model { V sets, weights; };
Model source(int k) {
    if (k==0) return {{7,11,19},{3,3,2,2,2}};
    if (k==1) return {{7,25,97},{2,1,1,1,1,1,1}};
    if (k==2) return {{7,28,35,88},{3,3,4,3,3,2,2}};
    throw runtime_error("unknown model");
}
void install(Solver& solver, FlowTrace* trace) {
    solver.cost[0]++;
    solver.cost.back()--;
    solver.graph=Flow(solver.N,trace);
    for (int v:solver.cost) solver.graph.goal+=max(0,-v);
    for (int s=0;s<solver.N;s++) {
        int q=solver.cost[s];
        if(q<0) solver.graph.add(solver.graph.src,s,-q);
        if(q>0) solver.graph.add(s,solver.graph.dst,q);
        for(int g:solver.family) if((s|g)!=s)
            solver.graph.add(s,s|g,solver.graph.goal,g);
    }
}
}

int main(int argc,char** argv) {
    try {
        if(argc!=4)throw runtime_error("expected CASE TREE TRACE");
        auto m=source(stoi(argv[1]));
        int n=int(m.weights.size());
        Solver solver(n,m.sets,m.weights,false,5000);
        install(solver,nullptr);
        solver.mode=6;
        if(!solver.run(argv[2]))return 1;
        FlowTrace trace(argv[3]);
        Solver replay(n,m.sets,m.weights,true,5000,&trace);
        install(replay,&trace);
        if(!replay.run(argv[2]))return 2;
        cout<<"PASS model "<<argv[1]<<" nodes "<<replay.nodes<<" paths "
            <<trace.augmentations<<" arcs "<<trace.references<<'\n';
    } catch(const exception& e) {
        cerr<<e.what()<<'\n'; return 3;
    }
}
