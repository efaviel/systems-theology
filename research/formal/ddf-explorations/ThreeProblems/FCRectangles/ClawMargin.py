"""Test the nine-point perturbed claw weight using exact pair-moment row types."""
from math import lcm
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from Claw import Claw

claw=Claw(0)
claw.family=[7,25,98,388]
R=np.unique(np.concatenate(list(claw.inequalities())),axis=0)
V=np.tile(np.array([1.,1.,-1.,-1.]),len(R))
V[R.ravel()==claw.z]=0
M=coo_matrix((V,(np.repeat(np.arange(len(R)),4),R.ravel())),shape=(len(R),claw.dim+1)).tocsr()
M.eliminate_zeros()
cost=np.zeros(claw.dim+1)
for s in range(512):
    val=2*(2*(s&7).bit_count()+(s&504).bit_count())-12
    cost[claw.diag[s]]+=val+(s==0)-(s==511)
lo=np.zeros(claw.dim+1);hi=np.ones(claw.dim+1)
lo[claw.diag[-1]]=1
print('perturbed claw',M.shape,flush=True)
o=linprog(cost,A_ub=M,b_ub=np.zeros(len(R)), bounds=np.column_stack([lo,hi]),method='highs-ds',
          options={'time_limit':150,'threads':1})
print(o.status,o.message,'objective',o.fun,flush=True)
if o.success:
    import pickle
    scratch=Path(__file__).resolve().parent/'.build'
    scratch.mkdir(exist_ok=True)
    with (scratch/'margin.pickle').open('wb') as stream:pickle.dump((R,cost,o),stream)
    fs=[(j,Fraction(-float(v)).limit_denominator(1000000)) for j,v in enumerate(o.ineqlin.marginals) if v< -1.e-8]
    den=lcm(*(v.denominator for _,v in fs))
    print('terms',len(fs),'denominator',den,'active variable bounds',
          np.sum(abs(o.lower.marginals)>1e-8)+np.sum(abs(o.upper.marginals)>1e-8),flush=True)

