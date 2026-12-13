import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ascent

/-!
# Geometry at the first and second zero positions

The packed excess equals the sum of the remaining one counts at the
gaps. The second zero has exactly one preceding zero, so its prefix
mass is fixed by its own count.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

set_option maxHeartbeats 4000000

theorem actual_first (a t : ℕ) (xs : List Bool) :
    let q := xs.count true+t+1
    let R := a+q
    ∃ rest, before (a+1) (prefixSumFrom 1 (List.replicate a true)) t xs =
      medFirst R q :: rest := by
  dsimp only [before,traceGaps]
  refine ⟨_,congrArg (fun g => g :: _) ?_⟩
  unfold medFirst tri
  rw [prefix_replicate]
  push_cast
  congr 1 <;> ring

theorem actual_ranks (x q A : ℕ) (xs : List Bool) (n : ℕ) (g : Gap)
    (hg : (traceGaps x q A xs)[n]? = some g) : ∃ r : ℕ, g.r = (r : ℚ) := by
  induction xs generalizing x q A n with
  | nil => simp [traceGaps] at hg
  | cons b xs ih =>
    cases b with
    | true => exact ih _ _ _ _ hg
    | false =>
      cases n with
      | zero =>
        simp only [traceGaps,List.getElem?_cons_zero,Option.some.injEq] at hg
        subst g
        exact ⟨q,rfl⟩
      | succ n => exact ih _ _ _ _ hg

private theorem heights_sum (Q : ℚ) (gs : List Gap)
    (hg : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → g.h=Q+n) :
    tri (Q+gs.length-1) - (gs.map gapPos).sum - tri (Q-1) = (gs.map Gap.r).sum := by
  induction gs generalizing Q with
  | nil => simp
  | cons g gs ih =>
    have hz := hg 0 g (by simp)
    simp only [Nat.cast_zero,add_zero] at hz
    have ht := ih (Q+1) (by
      intro n a ha
      have hh := hg (n+1) a (by simpa using ha)
      rw [Nat.cast_add,Nat.cast_one] at hh
      linarith only [hh])
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      gapPos]
    rw [show Q+((gs.length : ℚ)+1) = Q+1+gs.length by ring, hz]
    unfold tri at ht ⊢
    linear_combination ht

theorem packed_ranks (R q K j P S : ℚ) (gs : List Gap) (hs : Admissible R q K j P S gs) :
    tri (j+K-1)-(gs.map gapPos).sum-tri R = (gs.map Gap.r).sum := by
  have ht := heights_sum (R+1) gs (fun n g hn => (hs.earlier n g hn).height)
  rwa [add_sub_cancel_right, ← hs.hj] at ht

private theorem ranks_min (K : ℚ) (gs : List Gap)
    (hg : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → K ≤ g.r) :
    K*gs.length ≤ (gs.map Gap.r).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hf := hg 0 g (by simp)
    have ht := ih (fun n z hz => hg (n+1) z (by simpa using hz))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linear_combination hf + ht

theorem second_metadata (R q K j P S : ℚ) (gs : List Gap) (hs : Admissible R q K j P S gs)
    (r : ℕ) (g : Gap) (rest : List Gap) (hg : gs = medFirst R q :: g :: rest)
    (hr : g.r = (r : ℚ)) :
    g = medNext R q r ∧ K ≤ (r : ℚ) ∧ (r : ℚ) ≤ q ∧
      q + (r : ℚ) + K*((gs.length : ℚ)-2) ≤ tri (j+K-1)-(gs.map gapPos).sum-tri R := by
  have hx := hs.earlier 1 g (by simp [hg])
  have hprev := hx.prev
  rw [hg] at hprev
  simp only [List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,missing,gapPos,medFirst] at hprev
  have ht := hx.height
  rw [Nat.cast_one] at ht
  have hp : g.p = tri (R-(r : ℚ))+q-r := by
    rw [ht,hr] at hprev
    unfold tri at hprev ⊢
    linear_combination -hprev
  refine ⟨?_,hr ▸ hx.low,hr ▸ hx.high,?_⟩
  · cases g
    simp_all only [medNext]
  · rw [packed_ranks _ _ _ _ _ _ _ hs]
    have hlim := ranks_min K rest (by
      intro n z hz
      apply (hs.earlier (n+2) z ?_).low
      simpa [hg] using hz)
    rw [hg]
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,medFirst]
    rw [hr]
    linarith only [hlim]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
