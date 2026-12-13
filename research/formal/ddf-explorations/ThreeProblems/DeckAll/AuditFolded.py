"""Independent t=8 audit for the folded family used in Cutoff.tex.

Build both complete signed covers, then identify complementary vertices.
The card tests check entire restricted graphs, so all their subcards are covered.
Uses only the Python standard library.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from functools import lru_cache

I = tuple(range(8))


def require(claim, detail):
    if not claim:
        raise AssertionError(detail)


def parity(x):
    return sum(a>b for a,b in combinations(x,2)) % 2


def mate(e, x):
    S,b = x
    return tuple(i for i in I if i not in S), (b+e+sum(S))%2


def fold(e,x):
    a,b=min((x,mate(e,x)),key=lambda z:(len(z[0]),z))
    return ('f',a,b)


def depth(v):
    return len(v[1]) if v[0]=='f' else 0


def port(i):
    return ('f',(i,),0)


def slot(i,s):
    return ('t',i,s) if s else port(i)


def hub(j):
    return ('h',j)


def graph(e,L):
    adj = defaultdict(set)
    colour = {}
    def edge(x,y):
        require(x!=y and colour[x]!=colour[y],'bipartite edge')
        adj[x].add(y)
        adj[y].add(x)
    # Enumerate every signed representative, including the noncanonical half.
    reps = {}
    for h in range(1,8):
        for S in combinations(I,h):
            for b in (0,1):
                x=S,b
                require(mate(e,mate(e,x))==x,'involution')
                v=fold(e,x)
                if depth(v)==1 and v[2]:
                    continue
                reps[x]=v
                colour[v]=h%2
    require(set(Counter(reps.values()).values())=={2}, 'cover fibres')
    for (S,b),v in reps.items():
        for i in range(len(S)):
            w=reps.get((S[:i]+S[i+1:],b^(i%2)))
            if w is not None:
                edge(v,w)
    require(Counter(map(depth,adj))=={1:8,2:56,3:112,4:70},'rank sizes')
    for j in range(3):
        colour[hub(j)]=1-L%2
    for i in I:
        for s in range(1,L):
            colour[slot(i,s)]=(s+1)%2
            edge(slot(i,s-1),slot(i,s))
        for j in range(3):
            if i>>j & 1:
                edge(slot(i,L-1),hub(j))
    require(len(adj)+2==243+8*L,'total points')
    require(all((len(ys)>=7)==(x[0]=='f') for x,ys in adj.items()),'degree split')
    require(min(Counter(colour.values()).values())>2*max(map(len,adj.values())),
            'connected complement')
    tips={slot(i,L-1) for i in I}|{hub(j) for j in range(3)}
    for x,y in combinations(adj,2):
        z=adj[x]&adj[y]
        if len(z)>1:
            require({x,y}|z<=tips,'nonterminal square')
    # Intrinsic ports and ranks can be recovered without using orientation.
    core={x for x in adj if len(adj[x])>=7}
    ports={x for x in core if adj[x]-core or
           (L==1 and len(adj[x])==7 and all(len(adj[y])==7 for y in adj[x]))}
    require(ports=={port(i) for i in I},'port recovery')
    marked=ports.copy()
    seen=ports.copy()
    for rank in (2,3,4):
        marked=(set.union(*(adj[x] for x in marked)) & core)-seen
        require(marked=={x for x in core if depth(x)==rank}, 'intrinsic rank')
        seen |= marked
    for x in core:
        if depth(x)==3:
            ran={p[1][0] for y in adj[x] for p in adj[y] if p in ports}
            require(ran==set(x[1]),'triple support')
        if depth(x)==2:
            triples=[set(y[1]) for y in adj[x] if depth(y)==3]
            require(set.intersection(*triples)==set(x[1]) and len(adj[x]&ports)==1,
                    'directed pair')
        if depth(x)==4:
            # Recover the two blocks from co-occurrence of labels in triples.
            S=set.union(*(set(y[1]) for y in adj[x] if 0 in y[1]))
            T=set(I)-S
            require(len(S)==len(T)==4,'four-set split')
            signs=[]
            for A in (S,T):
                children=[y for y in adj[x] if set(y[1])<=A]
                bits={y[2]^(sorted(A).index(next(iter(A-set(y[1]))))%2)
                      for y in children}
                require(len(children)==4 and len(bits)==1,'representative sign')
                signs.append(bits.pop())
            require((sum(S)+sum(signs))%2==e,'sign obstruction')
    return adj,colour


@lru_cache(None)
def swap_face(v,a,b):
    perm=tuple(b if i==a else a if i==b else i for i in I)
    X=tuple(perm[i] for i in v[1])
    return fold(1,(tuple(sorted(X)),v[2]^parity(X)))


def trials(L):
    A,ca=graph(0,L)
    B,cb=graph(1,L)
    require(Counter((ca[x],len(A[x])) for x in A)==Counter((cb[x],len(B[x])) for x in B),
            'coloured profile')
    counts=Counter()
    def check(which,omit,f):
        src=set(A)-omit
        dst=set(B)-omit
        require({f[x] for x in src}==dst and len(src)==len(dst),'restricted bijection')
        for x in src:
            require(ca[x]==cb[f[x]] and {f[y] for y in A[x]-omit}==B[f[x]]-omit,
                    ('neighbourhood',which,L,x))
        counts[which]+=1
    # The names of all vertices agree for e=0 and e=1.
    ident={x:x for x in A}
    check('middle',{x for x in A if depth(x)==4},ident)
    for a,b in combinations(I,2):
        odd={x:swap_face(x,a,b) if depth(x) else x for x in A}
        # For each pair remove just the hubs on which its words differ.
        # Every smaller hub selection then satisfies the test as well.
        def through(g):
            F=odd.copy()
            for s in range(1,g):
                u,v=slot(a,s),slot(b,s)
                F[u],F[v]=v,u
            return F
        check('hubs',{hub(j) for j in range(3) if (a^b)>>j & 1},through(L))
        for g in range(L):
            check('level',{slot(a,g),slot(b,g)},through(g))
        omit={x for x in A if depth(x)==2 and A[x]&{port(a),port(b)}}
        check('pair',omit,{x:odd[x] if depth(x)>=2 else x for x in A})
        omit={x for x in A if depth(x)==3 and {a,b}&set(x[1])}
        check('triple',omit,{x:odd[x] if depth(x)==4 else x for x in A})
    print('PASS L',L,'n',len(A)+2,dict(counts))


if __name__=='__main__':
    for p in permutations(range(3)):
        perm=[sum(((i>>j)&1)<<p[j] for j in range(3)) for i in I]
        require(parity(perm)==0, 'hub parity')
    for L in (1,2,3,8):
        trials(L)

