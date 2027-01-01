"""Independent integer check of the deletion and lifting arithmetic."""
from itertools import combinations

# Terms in four times the excess X.
E = (4,6,6,8)
LENGTHS = (1,3,4,5,6,7,8,9)
def B(t):
    return t*(t-3)

def loss(a,t):
    if a%2:
        return 2*t - (60 if a%4==1 else 62)
    return {4:0,6:10,8:36}[a]


def local():
    for j,m,r,c in ((0,13,0,52),(1,15,0,62),(1,16,1,62),(1,17,2,62),
                    (2,16,4,60),(2,15,3,60),(2,14,2,60),(2,12,1,56),
                    (2,12,0,60),(3,16,10,54),(4,7,10,44)):
        a=2*j+1
        assert a*(a+3)-12*j-4*r+4*m-4==c
        for n in (9,10):
            assert B(n)-B(n-a)-4*(j*(n-3)-r+m-1)>=loss(a,n)
    for a,v in ((4,1),(6,2),(8,1)):
        assert B(a)-4*v==loss(a,9)
    for t in range(31,35):
        slacks=[E[t%4]-E[(t-a)%4]+loss(a,t) for a in LENGTHS]
        print('First failure checks', t, min(slacks))
        assert min(slacks)>=0
    for b,ts,ins,m,bal in ((3,(7,),(),(1,1,1),-1),
                           (4,(7,11),(15,),(5,5,2,2),-2),
                           (6,(7,11,52),(15,60),(156,156,136,60,63,63),-12)):
        q = [0]*b
        for i,u in enumerate(m):
            rows={s for s in range(1<<b) if not s>>i&1
                  or any(e>>i&1 and s&e==e for e in ts+ins)}
            assert all((x|y) in rows for x,y in combinations(rows,2))
            assert all((x|e) in rows for x in rows for e in ts+ins)
            for j in range(b):
                q[j]+=u*sum(2*((x>>j)&1)-1 for x in rows)
        print('Lift', b, q)
        assert q == [bal]*b
        for t in (0,1):
            assert B(t+b)-B(t)-4*(len(ins)+t*len(ts))=={3:2*t,4:0,6:10}[b]


def transfer(n):
    m=n-4
    q=(0,34,10,36)
    for t in range(n+1):
        r=(m-t)%4
        if r==0 and t<=m or r==2 and t<=m-6:
            continue
        if r%2 and t<=18:
            assert (2*(t-1) if r==1 else 2*t)<=q[r]
            continue
        assert t>=9
        assert all(q[(r+a)%4]-loss(a,t)<=q[r]+(2 if a%2 and r%2==0 else 0) for a in LENGTHS)
        if r%2==0:
            assert (B(m)-B(t)-q[r])%4==0
        assert max(q[(r+a)%4]-loss(a,t) for a in range(1,10,2))==(
            98-2*t,70-2*t,96-2*t,72-2*t)[r]
        if n>=50 and t in (n,n-6):
            assert all(q[(r+a)%4]-loss(a,t)<q[r] for a in LENGTHS if a%2)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    local()
    for n in range(48,257):
        transfer(n)
    print('All comparisons through 256 passed')
