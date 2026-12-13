// Bound the compatible masks lost at a positive upper slice of the claw.
#define main positive_command
#include "proof.cpp"
#undef main

namespace {
V family(bool singleton) {
    if (singleton) return {519,537,610,900};
    return {7,25,98,388,519,537,610,900};
}
V colors() { return {2,2,2,1,1,1,1,1,1,23}; }

void configure(Solver& solver, int num, int den, int satellites, FlowTrace* trace) {
    solver.mode = 6;
    solver.graph = Flow(solver.N,trace);
    for (int s=0;s<512;s++) {
        int share = -12;
        for (int i=0;i<9;i++) if (s & (1<<i)) share += 2*solver.weight[i];
        solver.cost[s] = satellites ? num*share-den : -den;
        solver.cost[s+512] = den+(satellites ? satellites : 1)*num*share;
    }
    for (int q:solver.cost) solver.graph.goal += max(0,-q);
    for (int s=0;s<solver.N;s++) {
        int q = solver.cost[s];
        if (q<0) solver.graph.add(solver.graph.src,s,-q);
        if (q>0) solver.graph.add(s,solver.graph.dst,q);
        for (int g:solver.family) if ((s|g)!=s)
            solver.graph.add(s,s|g,solver.graph.goal,g);
    }
}
}

int main(int argc, char** argv) {
    try {
        if (argc != 6 && argc != 7) throw runtime_error("expected NUM DEN SATELLITES NODE_LIMIT OUTPUT_TREE [TRACE]");
        int num=stoi(argv[1]), den=stoi(argv[2]), satellites=stoi(argv[3]), limit=stoi(argv[4]);
        if (num<0 || num>1000 || den<=0 || den>1000 || satellites<0 || satellites>1000 || limit<=0)
            throw runtime_error("coefficient or budget outside range");
        auto start=chrono::steady_clock::now();
        Solver solver(10,family(satellites!=0),colors(),false,limit);
        configure(solver,num,den,satellites,nullptr);
        bool ok=solver.run(argv[5]);
        cout<<"satellites "<<satellites<<" ratio "<<num<<'/'<<den<<" success "<<ok<<" nodes "<<solver.nodes
            <<" depth "<<solver.deepest<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<'\n';
        if (ok && argc==7) {
            FlowTrace trace(argv[6]);
            Solver replay(10,family(satellites!=0),colors(),true,limit,&trace);
            configure(replay,num,den,satellites,&trace);
            if (!replay.run(argv[5])) return 1;
            cout<<"replay paths "<<trace.augmentations<<" arc references "<<trace.references<<'\n';
        }
        return ok?0:1;
    } catch(const exception& e) {
        cerr<<e.what()<<'\n'; return 2;
    }
}
