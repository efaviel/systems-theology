import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Tables
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Separation

/-! # Kernel verification of the sorted scores through seven interior vertices -/

namespace DeckFour

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Consecutive blocks share one endpoint, so the comparison across
the boundary is included. This bounds peak memory during reduction. -/
private theorem joinOrdered {n : ℕ} {l : List ℕ} (k : ℕ)
    (ha : ordered n (l.take (k+1)) = true) (hb : ordered n (l.drop k) = true) :
    ordered n l = true := by
  induction k generalizing l with
  | zero => simpa using hb
  | succ k ih =>
    match l with
    | [] => rfl
    | [_] => rfl
    | a :: b :: t =>
      simp only [List.take_succ_cons, ordered, orderedFrom, Bool.and_eq_true] at ha
      simp only [List.drop_succ_cons] at hb
      rw [ordered, orderedFrom, Bool.and_eq_true]
      exact ⟨ha.1, ih (l := b :: t) ha.2 hb⟩

theorem ordered0 : ordered 0 table0.flatten = true := by decide +kernel

theorem ordered1 : ordered 1 table1.flatten = true := by decide +kernel

theorem ordered2 : ordered 2 table2.flatten = true := by decide +kernel

theorem ordered3 : ordered 3 table3.flatten = true := by decide +kernel

theorem ordered4 : ordered 4 table4.flatten = true := by decide +kernel

theorem ordered5 : ordered 5 table5.flatten = true := by decide +kernel

theorem ordered6 : ordered 6 table6.flatten = true := by
  iterate 4
    apply joinOrdered 64
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem ordered7 : ordered 7 table7.flatten = true := by
  iterate 31
    apply joinOrdered 64
    · as_aux_lemma => decide +kernel
  decide +kernel

end DeckFour
