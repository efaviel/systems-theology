"""Recover the ten-point orbit witness with the checkout's native SciPy and FLINT."""
from collections import Counter
from math import lcm
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path[:0] = [str(BASE/".build"/"py"),str(BASE/"FCAnchors"),str(BASE/"FCAnchors"/".build"/"exactlib")]
import numpy as np
from scipy.sparse import csc_matrix
from flint import fmpz_mat,nmod_mat
from ConeSearch import program
from LongPathCone import FAMILY,WEIGHTS,N,image,score,expand


def search():
    reps = [min(image(s,a,b) for a in (False,True) for b in (False,True)) for s in range(N)]
    keys = {r:i for i,r in enumerate(sorted(set(reps)))}
    ids = [keys[r] for r in reps]
    target = np.zeros(len(keys),dtype=np.int32)
    for s,i in enumerate(ids):
        target[i] += score(s)
    distinct = {}
    for rule in program(FAMILY,len(WEIGHTS))[0]:
        half = len(rule)//2
        counts = Counter(ids[a] for a in rule[half:])
        counts.subtract(ids[a] for a in rule[:half])
        key = tuple(sorted((a,k) for a,k in counts.items() if k))
        if key and key not in distinct:
            distinct[key] = rule
    rules = list(distinct.values())
    row = []
    col = []
    val = []
    for j,terms in enumerate(distinct):
        for i,v in terms:
            row.append(i)
            col.append(j)
            val.append(v)
    A = csc_matrix((val,(row,col)),shape=(len(keys),len(rules)))
    from scipy.optimize import linprog
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        res = linprog(np.zeros(len(rules)),A_eq=A,b_eq=target,method="highs-ds",
                      options={"threads":1,"time_limit":120})
    if not res.success:
        raise RuntimeError(res.message)
    keep = np.flatnonzero(res.x>1e-9)
    rows = A[:,keep].T.toarray().astype(int).tolist()
    reduced,rank = nmod_mat(rows,65521).rref()
    assert rank == len(rows)
    pivots = []
    j = 0
    for i in range(rank):
        while not reduced[i,j]:
            j += 1
        pivots.append(j)
        j += 1
    matrix = fmpz_mat([[r[k] for r in rows] for k in pivots])
    solution = matrix.solve(fmpz_mat([[int(target[k])] for k in pivots]))
    scale = lcm(*(int(solution[i,0].denominator) for i in range(rank)))
    coeffs = [int(solution[i,0].numerator)*(scale//int(solution[i,0].denominator)) for i in range(rank)]
    assert min(coeffs)>=0
    proof = {"family":FAMILY,"weights":WEIGHTS,"scale":scale,
             "terms":[[*rules[j],k] for j,k in zip(keep,coeffs) if k]}
    expand(proof)
    return proof


if __name__ == "__main__":
    import json
    work = HERE/".build"/"LongPathScore"
    work.mkdir(parents=True,exist_ok=True)
    dest = work/"recovered-long-path.json"
    result = search()
    dest.write_text(json.dumps(result,separators=(",",":")),encoding="ascii")
    print("verified",len(result["terms"]),"rules for",N,"subset scores in",dest)
