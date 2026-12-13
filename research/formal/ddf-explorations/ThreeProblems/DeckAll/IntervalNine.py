"""Integer interval-profile certificate for two equal nine-decks."""
import argparse
from math import comb


def differences(n):
    hmax=n-2
    d=[0]*(n-1)
    coefficients=[[comb(j,i) if i<=j else 0 for j in range(hmax+1)] for i in range(8)]
    counts=[0]*9
    def rec(h,plus,minus,have):
        if h==7:
            if not have:
                return
            counts[0]+=1
            for i in reversed(range(8)):
                d[i]=-sum(a*b for a,b in zip(coefficients[i][i+1:],d[i+1:]))
                plus+=max(0,d[i]);minus+=max(0,-d[i])
                cap=comb(n-i,2)
                if max(plus,minus)>cap:
                    return
                counts[8-i]+=1
            yield tuple(d)
            return
        cap=comb(n-h,2)
        for v in range(0 if not have else minus-cap,cap-plus+1):
            d[h]=v
            yield from rec(h-1,plus+max(0,v),minus+max(0,-v),have or v!=0)
    yield from rec(hmax,0,0,False)
    print(f"Effective size {n}: {counts[0]:,} admissible nonzero high tails up to sign")
    print("Remaining after each descending low bin:",counts[1:])


def check_small():
    from SecondTrial import allorders,reverse
    tested=0
    for layer in allorders(8):
        for p in layer:
            n=len(p);q=reverse(p);all_bits=(1<<n)-1
            links=[all_bits & ~(p[x]|q[x]|(1<<x)) for x in range(n)]
            comp=[None]*n
            for x in range(n):
                if comp[x] is not None:
                    continue
                seen=0;more=1<<x
                while more:
                    v=(more&-more).bit_length()-1
                    more&=more-1;seen|=1<<v
                    comp[v]=x;more|=links[v]&~seen
            local=[0]*n
            for i in range(n):
                for j in range(n):
                    if comp[i]==comp[j] and p[i]&(1<<j):
                        local[(p[i]&q[j]).bit_count()]+=1
            assert all(sum(local[h:])<=comb(max(0,n-1-h),2) for h in range(n))
            tested+=1
    print(f"Residual tail bound checked on {tested:,} directed orders through eight points.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--raw",action="store_true",help="also show the seven candidates without the strengthened bound")
    parser.add_argument("--check-small",action="store_true",help="verify the structural bound through eight points")
    args=parser.parse_args()
    for n in ((14,15) if args.raw else (14,)):
        data=list(differences(n))
        print(n,"surviving discrepancies",len(data))
        if n==14 and data:
            raise AssertionError("the effective fourteen-point certificate failed")
        for i,d in enumerate(data):
            print(i,d, "mass",sum(max(v,0) for v in d))
    if args.check_small:
        check_small()
