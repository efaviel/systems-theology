"""Bounded pair-moment relaxation on the three-legged claw with t satellites."""

import argparse
from itertools import combinations_with_replacement
from math import comb
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack


class Claw:
    def __init__(self, t):
        self.t = t
        self.size = 1 << (9 + t)
        self.family = [s | (1 << (9 + j)) for s in (7, 25, 98, 388) for j in range(t)]
        S = 1 << t
        sat_types = list(combinations_with_replacement(range(4), t))
        sat_ids = {key: i for i, key in enumerate(sat_types)}
        self.sat = np.array([[sat_ids[tuple(sorted(2*((a >> i)&1) + ((b >> i)&1)
                            for i in range(t)))] for b in range(S)] for a in range(S)], dtype=np.int32)
        self.S = len(sat_types)
        self.ord_count = 11480 * self.S
        self.pair_ids = np.arange(self.ord_count, dtype=np.int32)
        self.choose3 = np.array([comb(x+2, 3) for x in range(40)], dtype=np.int32)
        masks = np.arange(self.size, dtype=np.int32)
        diagonal = self.ordered(masks, masks)
        _, reps = np.unique(diagonal, return_index=True)
        self.q = np.empty(self.ord_count, dtype=np.int32)
        self.a = np.empty(self.ord_count, dtype=np.int32)
        for q in reps:
            orbit, first = np.unique(self.ordered(q, masks), return_index=True)
            self.q[orbit] = q
            self.a[orbit] = first
        assert np.array_equal(self.ordered(self.q, self.a), np.arange(self.ord_count))
        swap = self.ordered(self.a, self.q)
        _, self.pair_ids = np.unique(np.minimum(swap, np.arange(self.ord_count)), return_inverse=True)
        self.pair_ids = self.pair_ids.astype(np.int32)
        self.dim = int(self.pair_ids.max()) + 1
        self.diag = self.pair_ids[diagonal]
        self.z = self.dim

    def ordered(self, a, b):
        codes = []
        for i in range(3):
            c = ((a >> i) & 1) * 2 + ((b >> i) & 1)
            u = ((a >> (3+2*i)) & 1) * 2 + ((b >> (3+2*i)) & 1)
            v = ((a >> (4+2*i)) & 1) * 2 + ((b >> (4+2*i)) & 1)
            hi = np.maximum(u,v)
            codes.append(10*c + hi*(hi+1)//2 + np.minimum(u,v))
        lo = np.minimum(np.minimum(codes[0],codes[1]),codes[2])
        hi = np.maximum(np.maximum(codes[0],codes[1]),codes[2])
        mid = sum(codes)-lo-hi
        return (self.choose3[hi] + mid*(mid+1)//2 + lo) * self.S + self.sat[a>>9, b>>9]

    def key(self, a, b):
        return self.pair_ids[self.ordered(a,b)]

    def inequalities(self):
        q, a = self.q, self.a
        y = self.pair_ids
        xq, xa = self.diag[q], self.diag[a]
        zero = np.full_like(y, self.z)
        top = np.full_like(y, self.diag[-1])
        def pack(x, y, u, v):
            r = np.column_stack((np.minimum(x,y),np.maximum(x,y),np.minimum(u,v),np.maximum(u,v)))
            keep = np.any(r[:,:2] != r[:,2:], axis=1)
            return np.unique(r[keep], axis=0)
        yield pack(y,zero,xa,zero)
        yield pack(xq,xa,y,top)
        yield pack(y,zero,self.key(q,q|a),zero)
        for g in self.family:
            b = a | g
            v = self.key(q,b)
            yield pack(y,zero,v,zero)
            yield pack(xa,v,self.diag[b],y)

    def scores(self):
        costs = np.zeros((3, self.dim+1))
        classes = (7, 504, self.size-512)
        for s in range(self.size):
            for i, m in enumerate(classes):
                costs[i,self.diag[s]] += (2*(s&m).bit_count()-m.bit_count()) / m.bit_count()
        return costs

    def solve(self, cap, method, active, slices=False):
        rows = np.unique(np.concatenate(list(self.inequalities())), axis=0)
        num = len(rows)
        # The sentinel z has zero coefficient in every combinatorial row.
        data = np.tile(np.array([1.,1.,-1.,-1.]),num)
        data[rows.ravel()==self.z]=0
        M = coo_matrix((data,(np.repeat(np.arange(num,dtype=np.int32),4),rows.ravel())),
                       shape=(num,self.dim+1)).tocsr()
        M.eliminate_zeros()
        raw = self.scores()
        scores = raw.copy()
        scores[:,-1]=-1.
        if slices:
            extra = np.zeros((self.t,self.dim+1))
            for k in range(1,self.t+1):
                sat = ((1 << k)-1) << 9
                for a in range(512):
                    value = 2*(2*(a&7).bit_count()+(a&504).bit_count())-12+(a==0)-(a==511)
                    extra[k-1,self.diag[sat|a]] -= value
            scores = np.vstack([scores,extra])
        cost = np.zeros(self.dim+1); cost[-1]=1.
        lo = np.zeros(self.dim+1); hi = np.ones(self.dim+1)
        lo[-1]=-self.size; hi[-1]=self.size
        lo[self.diag[-1]]=1
        limits = np.column_stack([lo,hi])
        print(f"t={self.t} {self.dim} unordered moment variables, {num} distinct inequalities",flush=True)
        if not active:
            Mfull = vstack([M,scores],format='csr')
            opt=linprog(cost,A_ub=Mfull,b_ub=np.zeros(num+len(scores)),bounds=limits,method=method,
                         options={'time_limit':cap,'threads':1})
            print('status',opt.status,opt.message,'bound',opt.fun,flush=True)
            if opt.success:
                print('candidate orbit weight multipliers',[-x for x in opt.ineqlin.marginals[-len(scores):][:3]],flush=True)
            return
        keep=np.zeros(num,dtype=bool)
        start=time.perf_counter()
        while True:
            if time.perf_counter()-start>=cap:
                print('active separation reached its bounded time limit',flush=True); break
            busy=np.flatnonzero(keep)
            L=vstack([M[busy],scores],format='csr')
            opt=linprog(cost,A_ub=L,b_ub=np.zeros(len(busy)+len(scores)),bounds=limits,method=method,
                         options={'time_limit':max(1,cap-(time.perf_counter()-start)),'threads':1})
            if not opt.success:
                print(opt.message,flush=True);break
            violation=M @ opt.x
            bad=np.flatnonzero(violation>1e-7)
            print('round',len(busy),'objective',opt.fun,'violations',len(bad),flush=True)
            if not len(bad) or opt.fun>=-1e-9:
                print('candidate multipliers',-opt.ineqlin.marginals[-len(scores):][:3],flush=True);break
            k=min(len(bad),10000)
            worst=bad[np.argpartition(violation[bad],-k)[-k:]]
            keep[worst]=True
        

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('t',type=int,choices=[2,3,4])
    parser.add_argument('--seconds',type=int,default=180)
    parser.add_argument('--active',action='store_true')
    parser.add_argument('--slices',action='store_true',help='add the proven margin on each nonempty satellite trace')
    parser.add_argument('--method',choices=['highs-ipm','highs-ds'],default='highs-ds')
    options=parser.parse_args()
    Claw(options.t).solve(options.seconds,options.method,options.active,options.slices)

