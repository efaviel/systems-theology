import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Blocks
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.PackedBound

/-!
# Geometry of the zero positions preceding a chosen deletion

A recorded zero at position z leaves r ones. Its prefix mass lies between
the mass for packed earlier ones and that mass plus the number of earlier
zeros times the number of earlier ones outside the initial run.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem mass_bounds (i : ℕ) (xs : List Bool) :
    let t : ℚ := xs.count true
    let L : ℚ := xs.length
    let m : ℚ := prefixSumFrom i xs
    t*i + t*(t-1)/2 ≤ m ∧ m ≤ t*i + t*(t-1)/2 + t*(L-t) := by
  induction xs generalizing i with
  | nil => simp [prefixSumFrom]
  | cons b xs ih =>
    obtain ⟨hlo,hhi⟩ := ih (i+1)
    have hct : (xs.count true : ℚ) ≤ xs.length := by exact_mod_cast List.count_le_length
    have hp : 0 ≤ (xs.count true : ℚ) := by positivity
    push_cast at hlo hhi
    cases b <;> simp [prefixSumFrom] <;> constructor <;> linarith

theorem trace_len (i r P : ℕ) (xs : List Bool) :
    (traceGaps i r P xs).length + xs.count true = xs.length := by
  induction xs generalizing i r P with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · simp [traceGaps, Nat.add_right_comm, ih]
    · simp [traceGaps, ← Nat.add_assoc, ih]

theorem trace_mass (i r P : ℕ) (xs : List Bool) :
    tri ((i : ℚ)+xs.length-1) - (P + (prefixSumFrom i xs : ℚ)) =
      tri ((i : ℚ)-1) - P + ((traceGaps i r P xs).map gapPos).sum := by
  induction xs generalizing i r P with
  | nil => simp [traceGaps, prefixSumFrom]
  | cons b xs ih =>
    cases b with
    | false =>
      have hi := ih (i+1) r P
      simp only [traceGaps, prefixSumFrom, Bool.false_eq_true, ↓reduceIte,
        zero_add, List.map_cons, List.sum_cons, List.length_cons, gapPos]
      unfold tri at hi ⊢
      push_cast at hi ⊢
      linear_combination hi
    | true =>
      have hi := ih (i+1) (r-1) (P+i)
      simp only [traceGaps, prefixSumFrom, ↓reduceIte, List.length_cons]
      unfold tri at hi ⊢
      push_cast at hi ⊢
      linear_combination hi

/-- The exact initial block that precedes the nth recorded zero. -/
theorem trace_split (i r P : ℕ) (xs : List Bool) (hr : xs.count true ≤ r)
    (n : ℕ) (g : Gap) (hg : (traceGaps i r P xs)[n]? = some g) :
    ∃ u v : List Bool, xs = u ++ false :: v ∧
      (traceGaps i r P xs).take n = traceGaps i r P u ∧
      n + u.count true = u.length ∧
      g.p = (P : ℚ) + prefixSumFrom i u ∧
      g.r + u.count true = r ∧ gapPos g = (i : ℚ) + u.length := by
  induction xs generalizing i r P n with
  | nil => simp [traceGaps] at hg
  | cons b xs ih =>
    cases b with
    | false =>
      simp at hr
      cases n with
      | zero =>
        simp only [traceGaps, List.getElem?_cons_zero, Option.some.injEq] at hg
        subst g
        exact ⟨[], xs, by simp [traceGaps, prefixSumFrom, gapPos]⟩
      | succ n =>
        rw [traceGaps, List.getElem?_cons_succ] at hg
        obtain ⟨u,v,hx,hg',hn,hp,hr',hz⟩ := ih (i+1) r P hr n hg
        refine ⟨false :: u,v,by simp [hx],?_,?_,?_,?_,?_⟩
        · simp [traceGaps, hg']
        · simp; omega
        · simpa [prefixSumFrom] using hp
        · simpa using hr'
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hz ⊢
          linarith
    | true =>
      simp at hr
      rw [traceGaps] at hg
      obtain ⟨u,v,hx,hg',hn,hp,hr',hz⟩ := ih (i+1) (r-1) (P+i) (by omega) n hg
      refine ⟨true :: u,v,by simp [hx],?_,?_,?_,?_,?_⟩
      · simpa only [traceGaps] using hg'
      · simp; omega
      · simp [prefixSumFrom]
        push_cast at hp
        linarith
      · rw [Nat.cast_sub (by omega : 1 ≤ r)] at hr'
        simp
        norm_num at hr'
        linarith
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hz ⊢
        linarith

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
