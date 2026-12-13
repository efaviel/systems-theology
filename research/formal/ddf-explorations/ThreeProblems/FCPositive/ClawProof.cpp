// The nine-point claw has three center points and six peripheral points.
#define main positive_command
#include "proof.cpp"
#undef main

namespace {
V claw_edges() { return {7,25,98,388}; }
V claw_weights() { return {2,2,2,1,1,1,1,1,1}; }

void configure_claw(Solver& solver, FlowTrace* trace) {
    const int N = solver.N;
    solver.cost[0] += 1;
    solver.cost[N-1] -= 1;
    solver.graph = Flow(N,trace);
    for (int v : solver.cost) solver.graph.goal += max(0,-v);
    for (int a=0; a<N; ++a) {
        int v = solver.cost[a];
        if (v<0) solver.graph.add(solver.graph.src,a,-v);
        if (v>0) solver.graph.add(a,solver.graph.dst,v);
        for (int g : solver.family) {
            if ((a|g)!=a) solver.graph.add(a,a|g,solver.graph.goal,g);
        }
    }
}
}

int main(int argc,char** argv) {
    try {
        if (argc!=4) throw runtime_error("expected MODE TREE JSON");
        int mode = stoi(argv[1]);
        auto t = chrono::steady_clock::now();
        Solver search(9,claw_edges(),claw_weights(),false,1000000);
        configure_claw(search,nullptr);
        search.mode=mode;
        if (!search.run(argv[2])) return 1;
        FlowTrace trace(argv[3]);
        Solver replay(9,claw_edges(),claw_weights(),true,1000000,&trace);
        configure_claw(replay,&trace);
        if (!replay.run(argv[2])) return 1;
        cout<<"PASS claw signed criterion, nodes "<<replay.nodes<<" depth "<<replay.deepest
            <<" sym "<<replay.perm.size()<<" paths "<<trace.augmentations
            <<" arcs "<<trace.references<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<'\n';
    } catch(const exception& e) {
        cerr<<e.what()<<'\n'; return 1;
    }
}

