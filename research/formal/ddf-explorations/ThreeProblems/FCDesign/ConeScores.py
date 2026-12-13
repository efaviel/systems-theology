"""Find and verify homogeneous two-input proofs of the fixed robust scores.

The floating-point solver selects generators. Rational reconstruction and
the final coordinate-by-coordinate integer checks certify every saved row.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import permutations, product
from math import gcd, lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.dont_write_bytecode = True
sys.path[:0] = [str(BASE / "FCProjection"), str(BASE / ".build" / "py")]
from ThreeInputExceptions import ConstraintSpace, lp, orbit_ids
from ConeSearch import program
from flint import fmpz_mat, nmod_mat
import numpy as np
from ScoreProofs import MODELS, raw_score


def group(family, weights):
    n = len(weights)
    cells = defaultdict(list)
    for i, w in enumerate(weights):
        cells[w, sum(g >> i & 1 for g in family)].append(i)
    blocks = list(cells.values())
    for images in product(*(permutations(c) for c in blocks)):
        p = dict(zip((i for c in blocks for i in c), (i for c in images for i in c)))
        def act(s):
            return sum(1 << p[i] for i in range(n) if s >> i & 1)
        if {act(g) for g in family} == set(family):
            yield list(map(act, range(1 << n)))


def exact(model, objective, transforms, q):
    coeff = model.matrix()
    result = lp(objective, A_eq=coeff, b_eq=model.total)
    if not result.success:
        return None
    for eps in (1e-9, 1e-11, 1e-7):
        keep = np.flatnonzero(result.x > eps)
        cols = coeff[:,keep].T.toarray().astype(int).tolist()
        if not cols:
            continue
        red, rank = nmod_mat(cols, 65521).rref()
        if rank != len(cols):
            continue
        piv, j = [], 0
        for i in range(rank):
            while not red[i,j]:
                j += 1
            piv.append(j)
            j += 1
        m = fmpz_mat([[col[k] for col in cols] for k in piv])
        solution = m.solve(fmpz_mat([[int(model.total[k])] for k in piv]))
        den = lcm(*(int(solution[i,0].denominator) for i in range(rank)))
        values = [int(solution[i,0].numerator)*(den // int(solution[i,0].denominator))
                  for i in range(rank)]
        if min(values) < 0:
            continue
        scale = den * len(transforms)
        terms = Counter()
        orbits = []
        for idx, val in zip(keep, values):
            if val == 0:
                continue
            t = model.terms[idx]
            orbits.append([*t,val])
            a,b,v = (t[0],t[1],t[1]) if len(t)==2 else (t[0],t[1],t[3])
            if len(t)==4 and t[2] != (a|b):
                raise ValueError("Union target mismatch")
            for p in transforms:
                terms[p[a],p[b],p[v]] += val
        div = gcd(scale, *terms.values())
        out = [[*term,val//div] for term,val in sorted(terms.items()) if val]
        scale //= div
        total = [0] * len(q)
        for a,b,v,val in out:
            total[a] -= val
            total[b] -= val
            total[a|b] += val
            total[v] += val
        if total == [scale*y for y in q]:
            return scale, out, den, orbits
    raise ValueError("Exact rational reconstruction failed")


def build(index, directory):
    n, family, weights = MODELS[index]
    transforms = list(group(family, weights))
    q = [raw_score(s, family, weights) for s in range(1<<n)]
    model = object.__new__(ConstraintSpace)
    model.ids = orbit_ids(np.asarray(transforms, dtype=np.int32).min(axis=0))
    model.dim = 1+max(model.ids)
    model.total = np.bincount(model.ids, weights=q).astype(np.int32)
    model.columns, model.terms, model.sources = [], [], {}
    for rule in program(family,n)[0]:
        model.add(rule)
    cert = exact(model, np.zeros(len(model.terms)),transforms,q)
    if cert is None:
        print(index, "no fixed-score decomposition returned by the LP", flush=True)
        return
    scale, terms, orbit_scale, orbits = cert
    for a,b,v,val in terms:
        extra = 0
        for g in family:
            if g|v == v:
                extra |= g
        if val <= 0 or a|extra != v or b|extra != v:
            raise ValueError("Unlicensed pair rule")
    data = {"family":family, "weights":weights, "scale":scale, "terms":terms,
            "orbit_scale":orbit_scale, "orbits":orbits}
    (directory/f"Cone{index:02d}.json").write_text(json.dumps(data,separators=(",",":")), encoding="ascii")
    print(index, len(orbits), "orbit rules", len(terms), "expanded rules", scale.bit_length(), "scale bits", flush=True)


def emit(indices, directory, destination):
    header = """import DeckGraphs.SignedCone
import FCStructure.RobustScore

/-! Exact homogeneous pair-union proofs for the signed robust rows in the
degree-two source classification. -/

namespace FCDesign.ConeRows

open ThreeProblems ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open ThreeProblems.FCAnchors
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    chunks = [header]
    for index in indices:
        obj = json.loads((directory/f"Cone{index:02d}.json").read_bytes())
        n = len(obj["weights"])
        terms, scale = obj["terms"], obj["scale"]
        q = [raw_score(s,obj["family"],obj["weights"]) for s in range(1 << n)]
        bits = max(k.bit_length() for _,_,_,k in terms)
        word = sum((a + (b<<n) + (v<<(2*n)) + (k<<(3*n))) << ((3*n+bits)*i)
                   for i,(a,b,v,k) in enumerate(terms))
        score_width = max(abs(x) for x in q).bit_length()
        pos = sum(max(0,x) << (score_width*i) for i,x in enumerate(q))
        neg = sum(max(0,-x) << (score_width*i) for i,x in enumerate(q))
        bound = scale * max(abs(x) for x in q)
        width = (4*sum(k for _,_,_,k in terms)+bound).bit_length()
        chunks.append(f"""namespace Row{index:02d}

abbrev generators : List ℕ := {obj["family"]}
abbrev weights : List ℕ := {obj["weights"]}
private def terms : List UnionCone.Term :=
  coneTerms% {n} {bits} {len(terms)} {word:#x}

private def raw (i : ℕ) : ℤ :=
  Int.ofNat (({pos:#x} >>> ({score_width}*i)) % {1<<score_width}) -
    Int.ofNat (({neg:#x} >>> ({score_width}*i)) % {1<<score_width})

abbrev signed := FCStructure.RobustLift.signedCost (maskFamily {n} generators)
  (fun i : Fin {n} => (pointWeight weights i.val : ℤ)) 1

theorem certified : ∀ B, StableTest (maskFamily {n} generators) B → 0 ≤ ∑ s ∈ B, signed s :=
  DeckGraphs.SignedCone.checked (width:={width}) (scale:={scale}) (bound:={bound})
    (ts:=terms) signed raw (by decide) (by decide +kernel) (by decide +kernel)

#print axioms certified

end Row{index:02d}
""")
    chunks.append("end FCDesign.ConeRows\n")
    destination.write_text("\n".join(chunks), encoding="utf-8")
    print(destination.name, destination.stat().st_size, "bytes", flush=True)



if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("models", type=int, nargs="+")
    parser.add_argument("--out", type=Path, default=HERE/".build"/"ScoreCones")
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--existing", action="store_true")
    options = parser.parse_args()
    options.out.mkdir(parents=True, exist_ok=True)
    if not options.existing:
        for index in options.models:
            build(index, options.out)
    if options.emit:
        emit(options.models, options.out, options.emit)
