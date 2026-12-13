"""Verify the orbit certificate for the original ten-point robust score and emit its Lean proof."""
import argparse
from collections import Counter
from functools import reduce
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
FAMILY = [7,35,76,152,784]
WEIGHTS = [24,24,34,33,25,15,22,19,12,12]
N = 1 << len(WEIGHTS)
ARCHIVE = HERE / "LongPathCone.json.gz"


def score(s):
    point = sum(w if s >> i & 1 else -w for i,w in enumerate(WEIGHTS))
    correction = sum(int((g & s) == g) - int((g & s) == 0) for g in FAMILY)
    return point - correction


def image(s, swap_low, swap_high):
    if swap_low and (s & 3) in (1,2):
        s ^= 3
    if swap_high and ((s >> 8) & 3) in (1,2):
        s ^= 3 << 8
    return s


def expand(proof):
    assert proof["family"] == FAMILY and proof["weights"] == WEIGHTS
    assert type(proof["scale"]) is int and proof["scale"] > 0
    perms = [[image(s,l,h) for s in range(N)] for l in (False,True) for h in (False,True)]
    for p in perms:
        assert sorted(p) == list(range(N))
        assert {p[g] for g in FAMILY} == set(FAMILY)
        assert all(score(s) == score(p[s]) for s in range(N))
    amounts = Counter()
    for *rule,k in proof["terms"]:
        assert type(k) is int and k > 0
        assert all(type(x) is int and 0 <= x < N for x in rule)
        if len(rule) == 2:
            a,v = rule
            b = v
            assert a | v == v
        else:
            assert len(rule) == 4
            a,b,u,v = rule
            assert a | b == u
        upper = reduce(int.__or__, (g for g in FAMILY if (g | v) == v), 0)
        assert a | upper == v and b | upper == v
        for p in perms:
            x,y = sorted((p[a],p[b]))
            amounts[x,y,p[v]] += k
    scale = len(perms)*proof["scale"]
    factor = reduce(gcd,amounts.values(),scale)
    scale //= factor
    terms = [(*key,k//factor) for key,k in sorted(amounts.items())]
    vec = [0]*N
    for a,b,v,k in terms:
        vec[a] -= k
        vec[b] -= k
        vec[a|b] += k
        vec[v] += k
    assert vec == [scale*score(s) for s in range(N)]
    return scale,terms


def pack(terms):
    bits = max(t[-1].bit_length() for t in terms)
    raw = 0
    for a,b,v,k in reversed(terms):
        raw = (raw << (30+bits)) | (k<<30) | (v<<20) | (b<<10) | a
    return f"10 {bits} {len(terms)} {raw:#x}"


def emit(scale,terms):
    values = [score(i) for i in range(N)]
    bits = max(map(abs,values)).bit_length()
    pos = sum(max(q,0) << (bits*i) for i,q in enumerate(values))
    neg = sum(max(-q,0) << (bits*i) for i,q in enumerate(values))
    bound = scale*max(map(abs,values))
    width = (4*sum(t[-1] for t in terms)+bound).bit_length()
    family = str(FAMILY).replace(" ","")
    weights = str(WEIGHTS).replace(" ","")
    out = f"""import DeckGraphs.SignedCone
import FCStructure.RobustScore

/-! The ten-point long-path score has an unconditional pair-union certificate. -/

namespace DeckGraphs

open ThreeProblems ThreeProblems.FCDual ThreeProblems.FCDual.Residual
open ThreeProblems.FCAnchors.UnionCone ThreeProblems.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def longRaw (i : ℕ) : ℤ :=
  Int.ofNat (({pos:#x} >>> ({bits}*i)) % {1<<bits}) -
    Int.ofNat (({neg:#x} >>> ({bits}*i)) % {1<<bits})

private def longTerms : List ThreeProblems.FCAnchors.UnionCone.Term := coneTerms% {pack(terms)}

theorem longPathScore : ∀ B, StableTest (maskFamily 10 {family}) B →
    0 ≤ ∑ s ∈ B, FCStructure.RobustLift.signedCost (maskFamily 10 {family})
      (fun i : Fin 10 => (pointWeight {weights} i.val : ℤ)) 1 s :=
  SignedCone.checked (width := {width}) (scale := {scale}) (bound := {bound})
    (ts := longTerms) _ longRaw (by decide) (by decide +kernel) (by decide +kernel)

#print axioms longPathScore

end DeckGraphs
"""
    path = HERE / "LongPathScore.lean"
    path.write_text(out,encoding="utf-8")
    print("wrote",path.name,"width",width,"bytes",path.stat().st_size)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--pack",type=Path,help="compress an exact orbit witness produced by the native LP")
    args.add_argument("--emit",action="store_true")
    arg = args.parse_args()
    if arg.pack:
        proof = json.loads(arg.pack.read_bytes())
        expand(proof)
        raw = json.dumps(proof,separators=(",",":")).encode("ascii")
        ARCHIVE.write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))
    blob = ARCHIVE.read_bytes()
    proof = json.loads(gzip.decompress(blob))
    scale,terms = expand(proof)
    print("archive",len(blob),"bytes sha256",sha256(blob).hexdigest())
    print("orbit rules",len(proof["terms"]),"expanded rules",len(terms),"scale",scale,
          "verified",N,"signed coefficients")
    if arg.emit:
        emit(scale,terms)


if __name__ == "__main__":
    main()
