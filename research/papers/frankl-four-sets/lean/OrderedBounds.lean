import OrderedCount
import UniversalThreshold

/-! The incidence table at equality. The formula is used as a numerical
    definition until applying the bounds to actual extremal families. -/
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Paper7Threshold.Universal
open Paper7Threshold.Deletion
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 1400000

def diff (n i : ℕ) : ℤ := (formula n : ℤ) - (formula (n-i) : ℤ)
def row (n : ℕ) : List ℤ := [diff n 1,diff n 2,diff n 3,diff n 4]

theorem rows :
    row 12 = [4,9,13,17] ∧ row 13 = [6,10,15,19] ∧
    row 14 = [6,12,16,21] ∧ row 15 = [7,13,19,23] ∧
    row 16 = [6,13,19,25] ∧ row 17 = [8,14,21,27] ∧
    row 18 = [8,16,22,29] ∧ row 19 = [9,17,25,31] ∧
    row 20 = [8,17,25,33] ∧ row 21 = [10,18,27,35] := by decide

theorem plusFour {n : ℕ} (hn : 5 ≤ n) :
    formula (n+4) = formula n + 2*n + 1 := by
  have prod : (n+4)*(n+4-3) = n*(n-3) + 8*n + 4 := by
    have eq : n*n = n*(n-3)+3*n := by
      calc
        _ = n*(n-3+3) := by rw [Nat.sub_add_cancel (show 3 ≤ n by omega)]
        _ = _ := by ring
    rw [show n+4-3=n+1 by omega]
    linarith
  unfold formula
  rw [show (n+4)%4=n%4 by omega,prod]
  omega

theorem diffStep {n i : ℕ} (hn : i+5 ≤ n) :
    diff (n+4) i = diff n i + 2*(i:ℤ) := by
  unfold diff
  rw [show n+4-i = n-i+4 by omega,plusFour (by omega),plusFour (by omega)]
  omega

theorem smallBounds {n : ℕ} (hn : 13 ≤ n) :
    6 ≤ diff n 1 ∧ (n:ℤ)-3 ≤ diff n 2 ∧ (n:ℤ)+2 ≤ diff n 3 ∧
    diff n 4 = 2*(n:ℤ)-7 ∧
    (diff n 2 = (n:ℤ)-3 ↔ n%4 = 0 ∨ n%4 = 1) ∧
    (n%4 = 2 ∨ n%4 = 3 → diff n 2 = (n:ℤ)-2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases base : n < 17
    · interval_cases n <;> decide
    have prev := ih (n-4) (by omega) (by omega)
    have inc (i : ℕ) (hi : i ≤ 4) : diff n i = diff (n-4) i + 2*(i:ℤ) := by
      have e := diffStep (n := n-4) (i := i) (by omega)
      rwa [show n-4+4 = n by omega] at e
    rw [inc 1 (by decide),inc 2 (by decide),inc 3 (by decide),inc 4 (by decide)]
    omega

theorem mainBounds {n : ℕ} (hn : StepOrders n) :
    7 ≤ diff n 1 ∧ (n ≠ 15 → 8 ≤ diff n 1) ∧ (n:ℤ)-3 ≤ diff n 2 ∧
    (n:ℤ)+4 ≤ diff n 3 ∧ diff n 4 = 2*(n:ℤ)-7 := by
  unfold StepOrders at hn
  have small := smallBounds (n := n) (by omega)
  by_cases base : n < 17
  · have e : n = 15 := by omega
    subst n
    decide
  have prev := smallBounds (n := n-4) (by omega)
  have inc (i : ℕ) (hi : i ≤ 4) : diff n i = diff (n-4) i + 2*(i:ℤ) := by
    have e := diffStep (n := n-4) (i := i) (by omega)
    rwa [show n-4+4 = n by omega] at e
  have h1 := inc 1 (by decide)
  have h3 := inc 3 (by decide)
  omega

theorem hitBound (counts : ∀ t ≥ 5, fcFour t = formula t)
    {n : ℕ} {G : Families n} (win : extremal G)
    (A : Ground n) (ha : A.card+5 ≤ n) : diff n A.card ≤ (touches G A : ℤ) := by
  have h := restriction win.1 win.2.1 A
  rw [win.2.2, counts n (by omega), counts (n-A.card) (by omega)] at h
  unfold diff
  omega

/-- Tightness at n-3 for a pair forces the two exceptional residues,
    and the untouched members have exactly the extremal cardinality. -/
theorem pairTight (counts : ∀ t ≥ 5, fcFour t = formula t)
    {n : ℕ} (hn : 13 ≤ n) {G : Families n} (win : extremal G)
    (A : Ground n) (ha : A.card = 2) (cost : touches G A ≤ n-3) :
    (n%4 = 0 ∨ n%4 = 1) ∧ touches G A = n-3 ∧
    (G.filter fun g => Disjoint g A).card + 1 = fcFour (n-2) := by
  have d := smallBounds hn
  have h := hitBound counts win A (by omega)
  rw [ha] at h
  have eq : diff n 2 = (n:ℤ)-3 := by omega
  refine ⟨by omega,by omega,?_⟩
  have m := win.2.2
  have total : (G.filter fun g => Disjoint g A).card + touches G A = G.card :=
    G.card_filter_add_card_filter_not (fun g => Disjoint g A)
  unfold diff at eq
  rw [counts n (by omega)] at m
  rw [counts (n-2) (by omega)]
  omega

#print axioms rows
#print axioms diffStep
#print axioms smallBounds
#print axioms mainBounds
#print axioms hitBound
#print axioms pairTight

end Paper7Threshold.Ordered
