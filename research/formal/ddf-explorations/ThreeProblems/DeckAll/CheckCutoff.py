"""Check every integer inequality in the finite part of Cutoff.tex.

No numerical linear algebra is needed. The node search was heuristic.
Positive hex gaps in CutoffNodes.dat specify exact integer abscissas.
"""

from itertools import accumulate
from math import comb, prod
from pathlib import Path


def require(claim, msg):
    if not claim:
        raise AssertionError(msg)


def mass(k0, D, nodes):
    """Upper bound in multiples of 2^(-60), rounded up separately per term."""
    h = D-1
    M = k0+1
    m = h+M
    require(len(nodes) == D and 1 <= nodes[0] and nodes[-1] <= M, 'node range')
    require(all(a < b for a, b in zip(nodes, nodes[1:])), 'strictly increasing')
    numerator = (1 << 60)*comb(m,h)*prod(nodes)
    # Precompute consecutive binomial coefficients by exact integer division.
    row = [1]
    for j in range(m-1):
        row.append(row[-1]*(m-1-j)//(j+1))
    total = 0
    for b in nodes:
        denominator = b*row[h+b-1]*prod(abs(b-x) for x in nodes if b != x)
        total += (numerator+denominator-1)//denominator
    return total


def run():
    next_k = 2213
    peak = 0
    for line in Path(__file__).with_name('CutoffNodes.dat').read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        lo,hi,D,x,s = line.split()
        lo,hi,D,x = map(int,(lo,hi,D,x))
        require(lo==next_k and hi>=lo,'disjoint ordered cover')
        for k in range(lo,hi+1):
            L = k//7-1
            m = 2**8+8*(L-2)+3-2
            require(L>=1 and k<7*L+14,'folded construction')
            require(m<2*k and 1<=m-k<=D and D<=k, 'block bound')
        nodes = list(accumulate([x]+[int(g,16) for g in s]))
        upper = mass(lo,D,nodes)
        require(upper < 1 << 60, 'interpolation sum')
        peak = max(peak,upper)
        print(lo,hi,D,upper,flush=True)
        next_k = hi+1
    require(next_k==4186 and next_k==598*7, 'analytic continuation')
    require(2*598-5*233>=30 and next_k>=504, 'uniform bound')
    require(100*peak<97*(1<<60),'peak below 97/100')
    print('PASS k=2213..4185. Largest upper numerator',peak,'over',1<<60)
    print('PASS analytic continuation from k=4186')


if __name__=='__main__':
    run()

