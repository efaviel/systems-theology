"""Exact simultaneous disagreement tests for a common quantum instrument.

The library uses the cut representation proved in JointRecordCuts.lean.
Inputs are rational phase rates in lexicographic pair order. A negative
answer carries a separating inequality valid for every cut. A positive
one carries a mixture that can be lifted to a qubit instrument.
"""
from fractions import Fraction as F
from itertools import combinations
import argparse
import json


def rational(x):
    if isinstance(x, float):
        raise TypeError("Use a fraction or decimal string for exact inputs")
    return F(x)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def problem(n, error, rates):
    if not 2 <= n <= 10:
        raise ValueError("Use 2 to 10 readers for this exponential enumeration")
    a = rational(error)
    pairs = list(combinations(range(n), 2))
    b = [rational(q) for q in rates] + [4*a*(1-a)]
    if len(b) != len(pairs)+1 or not 0 <= a <= 1 or any(not 0 <= q <= 1 for q in b):
        raise ValueError("Supply one probability per unordered pair and a common error in [0,1]")
    # Reader n-1 is fixed to zero. Complementary colors induce the same cut.
    cuts = [[F(((mask >> i) ^ (mask >> j)) & 1) for i, j in pairs] + [F(1)]
            for mask in range(1 << (n-1))]
    return cuts, b


def solve(n, error, rates):
    """Bland's phase I simplex with an explicit artificial identity basis."""
    cuts, rhs = problem(n, error, rates)
    count, m = len(cuts), len(rhs)
    units = [[F(i == j) for i in range(m)] for j in range(m)]
    rows = [list(row) for row in zip(*(cuts + units), strict=True)]
    basis = list(range(count, count+m))
    while True:
        artificial = [i for i, k in enumerate(basis) if k >= count]
        entering = next((j for j in range(count + m)
                         if sum(rows[i][j] for i in artificial) > int(j >= count)), None)
        if entering is None:
            if sum(rhs[i] for i in artificial) == 0:
                return {"mixture": {str(k): str(rhs[i]) for i, k in enumerate(basis)
                                    if k < count and rhs[i]}}
            # The artificial columns now contain B^-1. The row sum gives y.
            return {"separator": [str(sum(rows[i][count+j] for i in artificial)) for j in range(m)]}
        _, _, leaving = min((rhs[i]/row[entering], basis[i], i)
                            for i, row in enumerate(rows) if row[entering] > 0)
        pivot = rows[leaving][entering]
        rows[leaving] = [q/pivot for q in rows[leaving]]
        rhs[leaving] /= pivot
        for i, row in enumerate(rows):
            if i == leaving or not row[entering]:
                continue
            factor = row[entering]
            rows[i] = [p-factor*q for p, q in zip(row, rows[leaving], strict=True)]
            rhs[i] -= factor*rhs[leaving]
        basis[leaving] = entering


def verify(n, error, rates, answer):
    """Check either kind of certificate independently of all simplex steps."""
    cuts, b = problem(n, error, rates)
    try:
        if set(answer) == {"mixture"}:
            w = {int(k): rational(v) for k, v in answer["mixture"].items()}
            return (len(w) == len(answer["mixture"])
                    and all(0 <= k < len(cuts) and q >= 0 for k, q in w.items())
                    and all(sum(cuts[k][i]*v for k, v in w.items()) == q for i, q in enumerate(b)))
        if set(answer) == {"separator"}:
            y = [rational(q) for q in answer["separator"]]
            return len(y) == len(b) and dot(y, b) > 0 and all(dot(y, cut) <= 0 for cut in cuts)
    except (AttributeError, ValueError, ZeroDivisionError, TypeError):
        return False
    return False


def compatible_perimeter(error, ordinary, phase):
    """Necessary three-reader test with arbitrary nonzero disagreements.

    The two intervals for b overlap iff |1-2a| <= sqrt(pq)+sqrt((1-p)(1-q)).
    Compare squared rational numbers, accounting for the sign before squaring.
    """
    a = rational(error)
    ds, rs = [list(map(rational, rates)) for rates in (ordinary, phase)]
    if len(ds) != 3 or len(rs) != 3 or any(not 0 <= q <= 1 for q in [a, *ds, *rs]):
        raise ValueError("Expected one error rate and two triples of probabilities")
    p, q = sum(ds)/2, sum(rs)/2
    if p > 1 or q > 1:
        return False
    x, y = p*q, (1-p)*(1-q)
    gap = (1-2*a)**2-x-y
    return gap <= 0 or gap**2 <= 4*x*y


def _probabilities(values, size):
    xs = list(map(rational, values))
    if len(xs) != size or any(not 0 <= x <= 1 for x in xs):
        raise ValueError(f"Expected {size} probabilities")
    return xs


def verify_cells(errors, ordinary, phase, cells):
    """Verify a rational signed cut decomposition for arbitrary arm rates.

    Keys are integer masks with the last reader zero. Values are (p,q,u).
    The lift may have irrational amplitudes even for rational certificates.
    """
    n = len(errors)
    if n < 1:
        raise ValueError("Supply at least one reader")
    pairs = list(combinations(range(n), 2))
    a = _probabilities(errors, n)
    d = _probabilities(ordinary, len(pairs))
    r = _probabilities(phase, len(pairs))
    try:
        table = [(mask, *map(rational, triple)) for mask, triple in cells.items()]
        if any(type(m) is not int or not 0 <= m < 1 << (n-1) or p < 0 or q < 0 or u*u > p*q
               for m, p, q, u in table):
            return False
        if sum(p for _, p, _, _ in table) != 1 or sum(q for _, _, q, _ in table) != 1:
            return False
        for (i, j), x, y in zip(pairs, d, r, strict=True):
            split = [(p, q) for m, p, q, _ in table if ((m >> i) ^ (m >> j)) & 1]
            if sum(p for p, _ in split) != x or sum(q for _, q in split) != y:
                return False
        return all(sum(-u if m >> i & 1 else u for m, _, _, u in table) == 1-2*t
                   for i, t in enumerate(a))
    except (TypeError, AttributeError, ZeroDivisionError, ValueError):
        return False


def triple(errors, ordinary, phase):
    """Exact noisy three-reader decision, with a rational obstruction if infeasible.

    Pair order is 01, 02, 12. Cells are unanimity then each singleton.
    Cell 3 is oriented with the last reader set to one, so negate its signed
    mass when converting to the canonical masks used by verify_cells.
    """
    t = [1-2*a for a in _probabilities(errors, 3)]
    centers = [sum(t), *t]

    def masses(rates):
        x, y, z = _probabilities(rates, 3)
        s = (x+y+z)/2
        return [1-s, s-z, s-y, s-x]

    p, q = masses(ordinary), masses(phase)
    for arm, weights in [("ordinary", p), ("phase", q)]:
        for j, value in enumerate(weights):
            if value < 0:
                return dict(feasible=False, arm=arm, cell=j, mass=str(value))
    radii_sq = [4*x*y for x, y in zip(p, q, strict=True)]
    for i, j in combinations(range(4), 2):
        x, y = radii_sq[i], radii_sq[j]
        gap = (centers[i] - centers[j])**2 - x - y
        if gap > 0 and gap**2 > 4*x*y:
            return dict(feasible=False, disjoint=[i, j], gap=str(gap), margin=str(gap**2-4*x*y))
    return dict(feasible=True, centers=list(map(str, centers)), squaredRadii=list(map(str, radii_sq)))


def lean_triple(errors, ordinary, phase):
    """Emit a Lean proof of the answer for exactly these rational inputs.

    Only normalized fractions are interpolated. Lean verifies the arithmetic
    and applies three_iff to the existential device statement, so an incorrect
    Python decision cannot produce a successful check.
    """
    a, d, r = (_probabilities(v, 3) for v in (errors, ordinary, phase))
    feasible = triple(a, d, r)["feasible"]
    vectors = ["![" + ", ".join(map(str, v)) + "]" for v in (a, d, r)]
    target = "Realizable" if feasible else "¬ Realizable"
    rule = "(three_iff a d r).mpr" if feasible else "mt (three_iff a d r).mp"
    return f"""import DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion

open DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (phased)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)

private def Realizable (a d r : Fin 3 → ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : Fin 3 → W → Bool),
    (∀ i, M.errorRate (qubitState false) Z (f i) = a i) ∧
    (∀ i k, M.disagreement (qubitState false) (f i) (f k) = distance d i k) ∧
    (∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = distance r i k)

example :
    let a : Fin 3 → ℝ := {vectors[0]}
    let d : Fin 3 → ℝ := {vectors[1]}
    let r : Fin 3 → ℝ := {vectors[2]}
    {target} a d r := by
  intro a d r
  apply {rule}
  norm_num [a, d, r, Test, Fin.forall_fin_succ, pairTest, centers, weights]"""


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--triple", nargs=9, help="a0 a1 a2 d01 d02 d12 r01 r02 r12")
    proof = args.add_mutually_exclusive_group()
    proof.add_argument("--lean", action="store_true", help="Emit a proof for --triple")
    proof.add_argument("--lean-check", action="store_true", help="Run the proof in the local Lean project")
    args.add_argument("readers", type=int, nargs="?")
    args.add_argument("error", nargs="?")
    args.add_argument("rates", nargs="*", help="One common rate or a rate for every pair")
    opt = args.parse_args()
    n, rates = opt.readers, opt.rates
    if opt.triple:
        if n is not None:
            args.error("Use --triple separately")
        v = opt.triple
        try:
            data = (v[:3], v[3:6], v[6:])
            if opt.lean_check:
                import subprocess
                from pathlib import Path
                project = Path(__file__).resolve().parents[2] / "formal/ddf-lean"
                check = subprocess.run(["lake", "--no-cache", "env", "lean", "--stdin"], cwd=project,
                                       input=lean_triple(*data).encode("utf-8"))
                if check.returncode:
                    raise SystemExit(check.returncode)
                print("Lean verified the decision.")
            print(lean_triple(*data) if opt.lean else json.dumps(triple(*data), indent=2))
        except (ValueError, ZeroDivisionError) as exc:
            args.error(str(exc))
        return
    if opt.lean or opt.lean_check:
        args.error("Proof options need --triple")
    if not rates or opt.error is None or n not in range(2, 11):
        args.error("Choose between 2 and 10 readers")
    if len(rates) == 1:
        rates *= n*(n-1)//2
    answer = solve(n, opt.error, rates)
    if not verify(n, opt.error, rates, answer):
        raise ArithmeticError("Certificate did not replay")
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
