import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Shapes

/-!
# Realizing a fixed-rank comparison as an improving single-bit flip

The middle block may have arbitrarily many runs. Deleting the designated member
of the nonterminal ones to the right of the first gap and inserting at the
first gap are both legal. A positive paired test selects at least one.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- The geometric facts for a chosen later nonterminal one. -/
structure GeneralShape (R q K j P S : ℚ) (gs : List Gap) : Prop where
  hK : 2 ≤ K
  hq : K ≤ q
  hR : q+1 ≤ R
  hpos : 1 ≤ gs.length
  hj : j+K = R+1+gs.length
  hP : tri (R-K) ≤ P
  hpref : P = tri (j-1) - (gs.map gapPos).sum
  hvol : tri (j+K-1) - (gs.map gapPos).sum ≤ S
  earlier : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → Earlier R q K j gs n g
  packed_min : K*gs.length ≤ tri (j+K-1) - (gs.map gapPos).sum - tri R
  packed_max : tri (j+K-1) - (gs.map gapPos).sum - tri R ≤ q*gs.length

def UniversalRank (R q K S : ℚ) : Prop :=
  ∀ (j P : ℚ) (gs : List Gap), GeneralShape R q K j P S gs → 0 < pairTest R q K j P S gs

theorem trace_rank_shape (x q A : ℕ) (bs : List Bool) (R K j P S : ℚ)
    (hA : (A : ℚ) = tri ((x : ℚ)-1)) (hx : 2 ≤ (x : ℚ))
    (hR : R+1 = (x : ℚ)+q) (hk : K + bs.count true = (q : ℚ))
    (hj : j = (x : ℚ) + bs.length) (hp : P = (A : ℚ) + prefixSumFrom x bs)
    (hs : P + K*j + K*(K-1)/2 ≤ S) (hpos : 1 ≤ (traceGaps x q A bs).length)
    (hK : 2 ≤ K) (hq : K ≤ q) :
    GeneralShape R q K j P S (traceGaps x q A bs) := by
  have hlen : ((traceGaps x q A bs).length : ℚ) + bs.count true = bs.length := by
    exact_mod_cast trace_len x q A bs
  have hpre : P = tri (j-1) - ((traceGaps x q A bs).map gapPos).sum := by
    have hm := trace_mass x q A bs
    rw [← hj, ← hp, hA] at hm
    linarith
  let L : ℚ := (traceGaps x q A bs).length
  have hrel : j = R-K+1+L := by dsimp only [L]; linarith
  have hm : tri (R-K) ≤ P ∧ P ≤ tri (R-K)+((q : ℚ)-K)*L := by
    obtain ⟨hlo,hhi⟩ := mass_bounds x bs
    rw [show R-K = (x : ℚ)-1+bs.count true by linarith, hp, hA,
      show (q : ℚ)-K = bs.count true by linarith]
    dsimp only [L,tri]
    constructor
    · linear_combination hlo
    · linear_combination hhi - (bs.count true : ℚ)*hlen
  refine ⟨hK,hq,by linarith,hpos,by linarith,hm.1,hpre,?_,
    trace_earlier x q A bs hA R K j hR hk hj (by linarith),?_,?_⟩
  · rw [hpre] at hs
    unfold tri at hs ⊢
    linear_combination hs

  · have hh := hm.1
    rw [hpre, hrel] at hh
    rw [hrel]
    dsimp only [L,tri] at hh ⊢
    linear_combination hh
  · have hh := hm.2
    rw [hpre, hrel] at hh
    rw [hrel]
    dsimp only [L,tri] at hh ⊢
    linear_combination hh

theorem segment_rank_shape (a : ℕ) (xs ys : List Bool) (ha : 1 ≤ a) (hy : 1 ≤ ys.count true) :
    let x := a+1
    let j := x+1+xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x+1) xs
    let S : ℚ := (P : ℚ) + j + prefixSumFrom (j+1) ys
    let r := ys.count true
    let q := xs.count true+r+1
    GeneralShape ((a : ℚ)+q) q ((r : ℚ)+1) j P S (before x A r xs) := by
  dsimp only [before]
  apply trace_rank_shape _ _ _ (false :: xs)
  · rw [prefix_replicate, tri]
    push_cast
    ring
  · exact_mod_cast (show 2 ≤ a+1 by omega)
  · push_cast
    ring
  · simp
    ring
  · simp
    ring
  · simp [prefixSumFrom]
  · have hb := (mass_bounds (a+1+1+xs.length+1) ys).1
    push_cast at hb ⊢
    linear_combination hb
  · simp [traceGaps]
  · exact_mod_cast (show 2 ≤ ys.count true+1 by omega)
  · push_cast
    linarith [Nat.cast_nonneg (α := ℚ) (xs.count true)]

theorem split_ones (tail : List Bool) (m : ℕ) (hm : m < tail.count true) :
    ∃ xs ys : List Bool, tail = xs ++ true :: ys ∧ xs.count true = m := by
  induction tail generalizing m with
  | nil => simp at hm
  | cons b tail ih =>
    cases b with
    | false =>
      simp at hm
      obtain ⟨xs,ys,he,hc⟩ := ih m hm
      exact ⟨false::xs,ys,by simp [he,hc]⟩
    | true =>
      simp at hm
      cases m with
      | zero => exact ⟨[],tail,by simp⟩
      | succ m =>
        obtain ⟨xs,ys,he,hc⟩ := ih m (by omega)
        exact ⟨true::xs,ys,by simp [he,hc]⟩

theorem segment_sum (a : ℕ) (xs ys : List Bool) :
    let x := a+1
    let j := x+1+xs.length
    let A := prefixSumFrom 1 (List.replicate a true)
    let P := A + prefixSumFrom (x+1) xs
    ((onePositionsFrom 1 (code a (segment false true xs ys)).tail).sum : ℚ) =
      (P : ℚ) + j + prefixSumFrom (j+1) ys := by
  dsimp only [code, List.tail_cons]
  rw [prefix_eq_positions, prefix_append, List.length_replicate, Nat.add_comm 1 a,
    segment_volume]
  simp
  ring

theorem rank_ascent_ge_two (a : ℕ) (tail : List Bool) (h : ℕ)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : h+2 ≤ tail.count true)
    (hu : UniversalRank ((a : ℚ)+tail.count true) (tail.count true) ((tail.count true : ℚ)-h)
      (onePositionsFrom 1 (code a (false :: tail)).tail).sum) :
    let c := code a (false :: tail)
    ∃ i : ℕ, 2 ≤ i ∧ i+1 < c.length ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  obtain ⟨xs,ys,he,hm⟩ := split_ones tail h (by omega)
  subst tail
  have hcount : (xs ++ true :: ys).count true = xs.count true + ys.count true + 1 := by
    simp [add_assoc]
  rw [hcount] at hq
  have hy : 1 ≤ ys.count true := by omega
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hlast : ys.getLast? = some true := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hne] at hl
  have hshape := segment_rank_shape a xs ys ha hy
  change UniversalRank _ _ _ (onePositionsFrom 1 (code a (segment false true xs ys)).tail).sum at hu
  rw [hcount, segment_sum] at hu
  rw [show ((xs.count true+ys.count true+1 : ℕ) : ℚ)-h =
    (ys.count true : ℚ)+1 by rw [hm]; push_cast; ring] at hu
  have hpair := pair_ascent a xs ys hlast (hu _ _ _ hshape)
  dsimp only at hpair ⊢
  have hlen := List.length_pos_iff.mpr hne
  rcases hpair with h|h
  · refine ⟨a+1, by omega, ?_, h⟩
    simp only [code, List.length_cons, List.length_append, List.length_replicate]
    omega
  · refine ⟨a+1+1+xs.length, by omega, ?_, h⟩
    simp only [code, List.length_cons, List.length_append, List.length_replicate]
    omega

theorem rank_ascent (a : ℕ) (tail : List Bool) (h : ℕ)
    (ha : 1 ≤ a) (hl : tail.getLast? = some true) (hq : h+2 ≤ tail.count true)
    (hu : UniversalRank ((a : ℚ)+tail.count true) (tail.count true) ((tail.count true : ℚ)-h)
      (onePositionsFrom 1 (code a (false :: tail)).tail).sum) :
    let c := code a (false :: tail)
    ∃ i : ℕ, 1 ≤ i ∧ i+1 < c.length ∧
      graphK (thresholdGraph c) < graphK (thresholdGraph (flipBitAt c i)) := by
  obtain ⟨i,hi,hi',hg⟩ := rank_ascent_ge_two a tail h ha hl hq hu
  exact ⟨i,by omega,hi',hg⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
