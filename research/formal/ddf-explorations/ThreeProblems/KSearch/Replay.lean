import KSearch.Preserving

/-!
# Exhaustive small-volume checks in one-position coordinates

The numerator and denominator retain the recursive telescoping expression
as integers. A leaf tries insertion at the first gap and deletion of each
later nonterminal one.
-/

namespace ThreeProblems.KSearch.Replay

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open ThreeProblems.KLocal

set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

/-- Four times the recursive telescoping sum. -/
def parts (S : ℕ) : List ℕ → ℕ → ℕ → ℤ × ℕ
  | [], _, _ => (0, 1)
  | [_], _, _ => (0, 1)
  | p :: t :: ts, k, s =>
    let g := k * (k - 1)
    let den := g * (p + k)
    let d : ℤ := 2 * (s : ℤ) - (2 * p * k + g : ℕ)
    let v := 2 * d * (2 * (S : ℤ) - d) - (4 * S * g : ℕ)
    let tail := parts S (t :: ts) (k - 1) (s - p)
    (v * tail.2 + tail.1 * den, den * tail.2)

/-- Four times the difference between the Kemeny constant and the
order-dependent term n - 3/2. -/
def score (ps : List ℕ) : ℤ × ℕ :=
  let k := ps.length
  let S := ps.sum
  let u := parts S ps k S
  (u.1 + (k * (k - 1) * u.2 : ℕ), u.2 * S)

def beats (old newer : ℤ × ℕ) : Bool := decide (old.1 * newer.2 < newer.1 * old.2)

def leaf (a : ℕ) (rest : List ℕ) : Bool :=
  let left := List.range' 1 a
  let old := score (left ++ rest)
  beats old (score (left ++ (a+1) :: rest)) ||
    rest.dropLast.any fun j => beats old (score (left ++ rest.erase j))

/-- Explore the next one or skip the next position. A skipped
position costs one unit of excess for every remaining one. -/
def fill (a : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, k, _, _, rev => if k = 0 then leaf a rev.reverse else true
  | fuel+1, k, p, b, rev =>
    if k = 0 then leaf a rev.reverse else
      fill a fuel (k-1) (p+1) b (p :: rev) &&
        (decide (b < k) || fill a fuel k (p+1) (b-k) rev)

def budget (R : ℕ) : ℕ :=
  R * (R + (if 8 ≤ R then 1 else 2)) - 1 - R * (R + 1) / 2

def row (R a : ℕ) : Bool :=
  let k := R-a
  let b := budget R - k
  decide (budget R < k) || fill a (b+k) k (a+2) b []

end ThreeProblems.KSearch.Replay
