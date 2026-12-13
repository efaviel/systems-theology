"""Independent counts and small exhaustive checks for the incomparable middle pair."""
from collections import Counter
from functools import cache
from itertools import permutations, product
from math import factorial, gcd, prod
from pathlib import Path
from fractions import Fraction
import argparse
from CheckNine import active_base_count
from SecondTrial import allorders, reverse


def require(ok, why):
    if not ok:
        raise AssertionError(why)


@cache
def partitions(n, start=1):
    if n == 0:
        return ((),)
    return tuple((a,) + rest for a in range(start, n+1) for rest in partitions(n-a, a))


@cache
def centralizer(p):
    return prod(i**v * factorial(v) for i, v in Counter(p).items())


@cache
def side_types(n, swap):
    result = []
    for fixed in range(n+1):
        for both in range(n-fixed+1):
            rest = n-fixed-both
            for single in range(rest+1):
                other = rest-single
                if not (both+single and both+other) or (swap and single != other):
                    continue
                sizes = ((0,fixed),(3,both),(4,single)) if swap else ((0,fixed),(3,both),(1,single),(2,other))
                for p in product(*(partitions(s) for _,s in sizes)):
                    divisor = prod(centralizer(q) for q in p)
                    count, rem = divmod(factorial(n),divisor)
                    require(rem == 0,"nonintegral side weight")
                    cycles = tuple((c, i*(2 if c==4 else 1), v)
                                   for (c,_),q in zip(sizes,p) for i,v in Counter(q).items())
                    result.append((cycles,count))
    return tuple(result)


@cache
def extended(r,u,swap):
    if r>u:
        return extended(u,r,swap)
    upper = side_types(u,swap)
    total = 0
    for row_t,weight in side_types(r,swap):
        table = {}
        for length in range(1,u+1):
            for c in ((0,3,4) if swap else (0,1,2,3)):
                free = 0
                for d,i,n in row_t:
                    multiplicity = n*gcd(i,length)
                    if swap:
                        free += (multiplicity if 0 in (c,d) else multiplicity//2 if c==d==4 else 0)
                    elif not c&d:
                        free += multiplicity
                table[c,length] = free
        subtotal = 0
        for blocks,w in upper:
            free = sum(table[c,i]*n for c,i,n in blocks)
            subtotal += w << free
        total += weight*subtotal
    value, rem = divmod(total, factorial(r)*factorial(u))
    require(not rem,"nonintegral orbit count")
    return value


@cache
def unrestricted(r,u):
    if min(r,u) < 1:
        return 0
    count, rem = divmod(extended(r,u,False)+extended(r,u,True),2)
    require(not rem,"nonintegral total")
    return count


def active(r,u):
    return unrestricted(r,u)-unrestricted(r-1,u)-unrestricted(r,u-1)+unrestricted(r-1,u-1)


def subsets(mask):
    s = mask
    while s:
        yield s
        s = (s-1)&mask


def direct(r,u):
    """Labelled tables and rectangles, with explicit permutations including reversal of the two marks."""
    output = set()
    col_full = (1<<u)-1
    def renamed(mask,order):
        return sum(((mask>>i)&1)<<j for i,j in enumerate(order))
    row_maps, col_maps = [], []
    for n, bag in ((r,row_maps),(u,col_maps)):
        for perm in permutations(range(n)):
            bag.append((perm,[renamed(s,perm) for s in range(1<<n)]))
    for rows in product(range(1,1<<u),repeat=r):
        used = 0
        for row in rows:
            used |= row
        if used!=col_full:
            continue
        matrices = []
        for p, px in row_maps:
            for _, qx in col_maps:
                m = tuple(qx[rows[p.index(i)]] for i in range(r))
                matrices.append((m,px,qx))
        first = min(m for m,_,_ in matrices)
        if first!=rows:
            continue
        autos = [(px,qx) for m,px,qx in matrices if m==first]
        rects = []
        for x in range(1,1<<r):
            common = col_full
            for i in range(r):
                if x&(1<<i):
                    common &= rows[i]
            rects.extend((x,y) for y in subsets(common))
        for j,p in enumerate(rects):
            for q in rects[:j+1]:
                marks = min(tuple(sorted(((px[p[0]],qx[p[1]]),(px[q[0]],qx[q[1]])))) for px,qx in autos)
                output.add((first,marks))
    return len(output)


def check_logs(root):
    for r,u in ((3,9),(4,8),(5,7),(6,6),(3,10),(4,9),(5,8),(6,7)):
        file=root/f"antifinal-{r}-{u}.log"
        with file.open() as stream:
            count=0
            for line in stream:
                if line.startswith("HARD "):
                    count+=1
                elif line.startswith("TIE "):
                    raise AssertionError("unresolved pair")
                last=line
        fields=list(map(int,last.split()[:-1]))
        require(fields[:4]==[r,u,1,0],"wrong rank split")
        require(fields[4]==fields[5]==active_base_count(r,u)==sum(fields[6:10]),"incomplete base census")
        require(fields[10]==0 and fields[15]==count,"incomplete residual trace")
        print(f"Checked {r}+{u} with {fields[4]:,} bases and {count:,} final pairs",flush=True)


def selector_audit():
    hosts = wedges = products = 0
    for group in allorders(7):
        for order in group:
            original_down=reverse(order)
            mids=[i for i in range(len(order)) if order[i] and original_down[i]]
            if (len(mids)!=2 or any(order[i]&(1<<j) for i in mids for j in mids)
                    or any(not a and not b for a,b in zip(order,original_down))):
                continue
            hosts+=1
            for up,down in ((order,original_down),(original_down,order)):
                n=len(up)
                a,b=[x.bit_count() for x in down],[x.bit_count() for x in up]
                def edge(i,j):
                    return bool(up[i]&(1<<j))
                flags=[(x,y,u) for x in range(n) for y in range(n) for u in range(n)
                       if x!=u and edge(x,y) and edge(u,y)]
                exact=[sum(edge(x,z) and all(v not in mids for v in (x,y,u)) for x,y,u in flags)
                       for z in mids]
                if (a[mids[0]],b[mids[0]]) != (a[mids[1]],b[mids[1]]):
                    labels=a if a[mids[0]]!=a[mids[1]] else b
                    sums=[]
                    for i,z in enumerate(mids):
                        w=mids[1-i]
                        value=0
                        for h in range(n):
                            v=Fraction(b[h]*(labels[h]-labels[w]),b[z]*(labels[z]-labels[w]))
                            if not v:
                                continue
                            for x,y,u in flags:
                                if edge(x,h) and h not in (x,y,u):
                                    value+=v*(1-Fraction(a[x]+a[u],a[w])-Fraction(b[y],b[w]))
                        sums.append(value)
                    require(sums==exact,"separate five-vertex marked moments")
                else:
                    z,w=mids
                    total=0
                    for h in range(n):
                        if not b[h]:
                            continue
                        for x,y,u in flags:
                            if edge(x,h) and h not in (x,y,u):
                                total+=Fraction(b[h],b[z])*(1-Fraction(a[x]+a[u],a[w])-Fraction(b[y],b[w]))
                    require(total==sum(exact),"anonymous marked moments")
                    edges=[(x,y) for x in range(n) for y in range(n) if edge(x,y)]
                    direct=0
                    for h in mids:
                        one=sum(edge(x,h) and x not in mids and y not in mids for x,y in edges)
                        two=sum(edge(h,y) and x not in mids and y not in mids for x,y in edges)
                        direct+=one*two
                    total=0
                    for h in range(n):
                        if not b[h]:
                            continue
                        for x,y in edges:
                            if h in (x,y) or not edge(x,h):
                                continue
                            for u,v in edges:
                                if h in (u,v) or not edge(h,v) or x==v or u==y:
                                    continue
                                value=1-sum(Fraction(a[i],a[z]) for i in {x,u})
                                value-=sum(Fraction(b[j],b[z]) for j in {y,v})
                                total+=Fraction(b[h],b[z])*value
                    require(total==direct,"mixed product with one middle anchor")
                    products+=1
                inter=sum(all(edge(x,z) for z in mids) and all(v not in mids for v in (x,y,u)) for x,y,u in flags)
                total=0
                z,w=mids
                for h in range(n):
                    for j in range(n):
                        if h==j or not b[h]*b[j]:
                            continue
                        for x,y,u in flags:
                            if (h not in (x,y,u) and j not in (x,y,u) and edge(x,h) and edge(x,j)):
                                total+=b[h]*b[j]
                require(total==2*b[z]*b[w]*inter,"two-anchor marked intersection")
                wedges+=len(flags)
    print(f"Marked wedge and intersection selectors on {hosts} orders, {wedges} wedges, {products} mixed product tests",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--logs",action="store_true")
    p.add_argument("--sizes",nargs="+",type=int,default=[14,15])
    args=p.parse_args()
    if args.logs:
        check_logs(Path(__file__).resolve().parent/".build")
    else:
        selector_audit()
        for r,u in ((1,1),(1,2),(1,3),(2,2),(2,3),(3,2),(3,3)):
            exact=direct(r,u)
            require(exact==active(r,u),f"direct audit failed at {r}x{u}: {exact}, {active(r,u)}")
            print(f"Direct {r}+{u}: {exact} active orders",flush=True)
        for m in args.sizes:
            ranks=[active(r,m-2-r) for r in range(1,m-2)]
            print(f"Active order types with two incomparable middle points at {m}: {sum(ranks):,}",flush=True)
            print("Directed rank splits",ranks,flush=True)
