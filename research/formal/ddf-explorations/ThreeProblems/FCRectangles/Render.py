"""Emit and independently verify the Lean pair-orbit examples."""

import argparse
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path

from Dual import Rectangle
import VerifyClaw


HERE = Path(__file__).resolve().parent
KINDS = ["subset", "frechet", "join", "excluded", "present", "absent", "top", "upper"]


def sweep(items):
    return [items[j] for end in reversed(range(len(items))) for j in range(end+1)]


def perm_code(n, axes):
    p = list(range(n))
    for i, j in axes:
        p[i], p[j] = p[j], p[i]
    return sum(x << (4*i) for i, x in enumerate(p))


def switch(axes, a):
    for i, j in axes:
        if (a >> i ^ a >> j) & 1:
            a ^= (1 << i) | (1 << j)
    return a


def nat_pair(a, b):
    return b*b+a if a<b else a*a+a+b


def checked_terms(name):
    if name == "ClawMargin":
        n, gens, weights, delta = 9, VerifyClaw.GEN, [2]*3+[1]*6, 1
        moves = [((3,4),),((5,6),),((7,8),)]
        legs = [((0,1),(3,5),(4,6)), ((1,2),(5,7),(6,8))]
        moves += sweep(legs)
        terms = VerifyClaw.terms
    else:
        rect = Rectangle(name[1:])
        n, gens, weights, delta = rect.n, rect.family, rect.weights, 0
        moves = []
        for part in rect.parts:
            moves += sweep([((i,i+1),) for i in list(part)[:-1]])
        terms = lambda k,q,a,g:rect.terms([k,q,a,g])
    cert = json.loads((HERE / (name+".json")).read_bytes())
    @lru_cache(None)
    def canonical(a,b):
        def order(x,y):
            for move in moves:
                x,y = min((x,y),(switch(move,x),switch(move,y)))
            return nat_pair(x,y)+1
        return min(order(a,b),order(b,a))
    one = 1 << n
    def name_ref(a,b):
        return 0 if a==one else canonical(a,b)
    all_atoms, total = [], Counter()
    for r,k,q,a,g in cert["proof"]:
        plus,minus=terms(k,q,a,g)
        atoms=[(name_ref(x,y),r) for x,y in plus] + [(name_ref(x,y),-r) for x,y in minus]
        for j,v in atoms:total[j]+=v
        all_atoms.append(atoms)
    objective=[]
    for a in range(1 << n):
        score = sum(w if a >> i & 1 else -w for i,w in enumerate(weights))
        objective.append((canonical(a,a),score))
    objective += [(canonical(0,0),delta), (canonical(one-1,one-1),-delta)]
    for j,v in objective:total[j]-=cert["scale"]*v
    if any(total.values()):
        raise ValueError("the Lean sorting network did not identify the required pair orbits")
    return n,gens,weights,moves,delta,cert,all_atoms,objective


def expanded(name):
    """Expand every orbit to labeled subset pairs and sum integer coefficients."""
    n,gens,weights,moves,delta,cert,_,_ = checked_terms(name)
    size = 1 << n
    if name == "ClawMargin":
        rule_terms = VerifyClaw.terms
    else:
        rect = Rectangle(name[1:])
        rule_terms = lambda k,q,a,g: rect.terms([k,q,a,g])
    raw, constant = Counter(), 0
    for amount, *rule in cert["proof"]:
        plus,minus = rule_terms(*rule)
        for sign, pairs in [(1,plus),(-1,minus)]:
            for a,b in pairs:
                if a == size:
                    constant += sign*amount
                else:
                    raw[tuple(sorted((a,b)))] += sign*amount
    if constant:
        raise ValueError("nonzero constant")
    raw = [(a,b,c) for (a,b),c in raw.items() if c]
    actions = {tuple(range(n))}
    pending = list(actions)
    generators = list(dict.fromkeys(moves))
    while pending:
        perm = pending.pop()
        for move in generators:
            other = list(perm)
            for i,j in move:
                other[i], other[j] = other[j], other[i]
            q = tuple(other)
            if q not in actions:
                actions.add(q)
                pending.append(q)
    masks = range(size)
    acc = Counter()
    index = [(s^(s&-s),(s&-s).bit_length()-1) for s in masks]
    for p in actions:
        images = [0]*size
        for s in range(1,size):
            prior,j=index[s]
            images[s] = images[prior] | (1<<p[j])
        for a,b,c in raw:
            u,v=images[a],images[b]
            pair=(u*size+v) if u<=v else (v*size+u)
            acc[pair]+=c
    for a in masks:
        score = sum(w if a >> i & 1 else -w for i,w in enumerate(weights))
        score += delta*((a==0)-(a==size-1))
        acc[a*size+a] -= len(actions)*cert["scale"]*score
    if any(acc.values()):
        raise ValueError("nonzero labeled subset-pair residual")
    return len(actions),len(acc)


def lean(name):
    n,gens,weights,moves,d,cert,_,_ = checked_terms(name)
    intlist = lambda xs:"["+",".join(map(str,xs))+"]"
    mvs = ",\n  ".join("⟨["+ ",".join(f"({i},{j})" for i,j in axes) +
                      f"],{perm_code(n,axes):#x}⟩" for axes in moves)
    rows = ",\n  ".join(f"⟨{r},.{KINDS[k]},{q},{a},{g}⟩" for r,k,q,a,g in cert["proof"])
    goal = f"""theorem positive : ¬HasDeficientExtension (maskFamily {n} generators) :=
  dual_forces (scale := {cert['scale']}) (w := weights) (ss := switches) (rs := rows)
    (by decide +kernel) geometric numeric

#print axioms positive""" if not d else f"""theorem margin (x : Test {n} generators) : 0 ≤ corrected weights 1 x :=
  dual_sound geometric numeric x

#print axioms margin"""
    imports = "FCRectangles.Certificate" if name == "ClawMargin" else "FCRectangles.FastSwitch"
    geometry_proof = "by decide +kernel" if name == "ClawMargin" else "geometry_of_small (by decide +kernel)"
    return f"""import {imports}

namespace ThreeProblems.FCRectangles.{name}

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def generators : List Nat := {intlist(gens)}
def weights : List Nat := {intlist(weights)}

private def switches : List Switch := [
  {mvs}]

private def rows : List Row := [
  {rows}]

private theorem geometric : geometryOK {n} generators weights switches = true := {geometry_proof}

private theorem numeric : dualOK {n} generators weights switches {d} {cert['scale']} rows = true :=
  by decide +kernel

{goal}

end ThreeProblems.FCRectangles.{name}
"""


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases",nargs="*",default=["ClawMargin","K35","K44"])
    parser.add_argument("--expanded",action="store_true",help="also verify each labeled subset-pair coefficient")
    options=parser.parse_args()
    for name in options.cases:
        code=lean(name)
        (HERE/(name+".lean")).write_text(code,encoding="utf-8")
        print(name,len(code),"characters; normalized identity exact")
        if options.expanded:
            print(name,"coordinate permutations and labeled coefficients:",expanded(name),flush=True)

