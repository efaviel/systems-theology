import FCDesign.Six
import FCDesign.Composition
import FCAsym.Quadratic

/-!
# Small cuts with a shared budget of exceptional four-sets

At each step, allow a mixed non-FC family on at most six fresh points,
a previously constructed tail and arbitrary extra sets. No stability or
non-FC requirement is imposed on the assembled family. Exceptions may
be concentrated at any step. Every step of width other than four pays
for two of them, and the proof counts the total across all steps.

The exact threshold conclusion at the end has an explicit structural
hypothesis. The cut inequality and its obstruction are unconditional.
-/

namespace FCDesign.Cuts

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCStructure (Blocks relabel)
open Finset

/-- Four times the target number of blocks, plus three times the order. -/
def score (n : ℕ) : ℕ := n^2 + 4 + 2 * ((n%4+1)/2)

/-- A step can omit an arbitrary number of allowed products. The six-point
labels are padded for widths below six. Each permitted prefix block must lie
on the k active labels. -/
structure Prefix (k : ℕ) where
  active : Finset (Fin 6)
  width : active.card = k
  A : Blocks
  Q : Blocks
  triples : ∀ s ∈ A, s.card = 3
  quads : FourUniform Q
  support : ∀ s ∈ A ∪ Q, s ⊆ active
  separated : PoonenNonFC (A ∪ Q)

private theorem small_triples {k : ℕ} (P : Prefix k) (h : k < 6) : P.A.card ≤ 2 := by
  by_contra! bad
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (show 3 ≤ P.A.card by omega)
  have hs : HasStrictSeparator S := by
    obtain ⟨t,B,m,st,neg⟩ := (poonen_nonFC_iff_strict_separator _).mp P.separated
    exact ⟨t,B,m,fun i => ⟨(st i).1,fun u hu g hg =>
      (st i).2 _ hu _ (mem_union_left _ (sub hg))⟩,neg⟩
  obtain ⟨e,he⟩ := Six.triple_orbit (T := S) (fun s hs => P.triples s (sub hs)) card hs
  have full : ∀ i : Fin 6, ∃ s ∈ Six.base, i ∈ s := by decide +kernel
  have covered : (univ : Finset (Fin 6)) ⊆ P.active.map e.toEmbedding := by
    intro i _
    obtain ⟨s,hs',hi⟩ := full i
    rw [← he] at hs'
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hs'
    change i ∈ u.map e.toEmbedding at hi
    exact (Finset.map_subset_map.mpr (P.support _ (mem_union_left _ (sub hu)))) hi
  have b := Finset.card_le_card covered
  rw [card_map,P.width,card_univ,Fintype.card_fin] at b
  omega

private theorem crude {k : ℕ} (P : Prefix k) :
    P.A.card ≤ k.choose 3 ∧ P.Q.card ≤ k.choose 4 := by
  have ta : P.A ⊆ P.active.powersetCard 3 :=
    fun s h => mem_powersetCard.mpr ⟨P.support _ (mem_union_left _ h),P.triples _ h⟩
  have tq : P.Q ⊆ P.active.powersetCard 4 :=
    fun s h => mem_powersetCard.mpr ⟨P.support _ (mem_union_right _ h),P.quads _ h⟩
  have a := card_le_card ta
  have q := card_le_card tq
  rw [card_powersetCard,P.width] at a q
  exact ⟨a,q⟩

/-- Every width-four step preserves the target exactly at saturation.
All five other widths have room for at least two additional blocks. -/
theorem one_cut {n k : ℕ} (P : Prefix k) (hk : 0 < k) (hn : 13 ≤ n+k) :
    score n + 4 * (P.A.card * n + P.Q.card) + 3*k +
      8 * (if k = 4 then 0 else 1) ≤ score (n+k) := by
  have top : k ≤ 6 := by
    have c := card_le_univ P.active
    rw [P.width,Fintype.card_fin] at c
    exact c
  obtain ⟨ha,hq⟩ := crude P
  have hsmall := small_triples P
  have h6 : k = 6 → P.A.card * n + P.Q.card ≤ 3*n+2 := by
    intro he
    exact (Six.exact_six_profile n (by omega)).2
      ⟨P.A,P.Q,P.triples,P.quads,P.separated,rfl⟩
  unfold score
  rw [add_sq]
  interval_cases k
  · change P.A.card ≤ 0 at ha
    change P.Q.card ≤ 0 at hq
    rw [show P.A.card = 0 by omega]
    norm_num
    omega
  · change P.A.card ≤ 0 at ha
    change P.Q.card ≤ 0 at hq
    rw [show P.A.card = 0 by omega]
    norm_num
    omega
  · change P.A.card ≤ 1 at ha
    change P.Q.card ≤ 0 at hq
    have t := Nat.mul_le_mul_right n ha
    norm_num
    omega
  · have t := Nat.mul_le_mul_right n (hsmall (by decide))
    norm_num [Nat.choose] at hq ⊢
    omega
  · have t := Nat.mul_le_mul_right n (hsmall (by decide))
    norm_num [Nat.choose] at hq ⊢
    omega
  · have t := h6 rfl
    norm_num
    omega

/-- The last two indices count exceptions and cuts of width different
from four. Redundant exceptions are harmless. The terminal block count is
checked directly, without any unproved small-order threshold. -/
inductive Chain : (n : ℕ) → Family (Fin n) → ℕ → ℕ → Prop
  | terminal {n : ℕ} {G : Family (Fin n)}
      (lo : 7 ≤ n) (hi : n ≤ 12) (bound : 4*G.card + 3*n ≤ score n) :
      Chain n G 0 0
  | step {n k b d : ℕ} {T : Family (Fin n)} {G : Family (Fin (n+k))}
      (P : Prefix k) (width : 0 < k) (large : 13 ≤ n+k)
      (e : Fin (n+k) ↪ Fin 6 ⊕ Fin n)
      (E : Family (Fin 6 ⊕ Fin n))
      (cover : G.map (Finset.mapEmbedding e).toEmbedding ⊆ fourBlocks P.A P.Q T ∪ E)
      (tail : Chain n T b d) :
      Chain (n+k) G (b + E.card) (d + if k = 4 then 0 else 1)

/-- An unconditional inequality for a decomposition, with the cost of
all exceptional blocks and the savings of all non-four widths visible. -/
theorem budget {n b d : ℕ} {G : Family (Fin n)} (h : Chain n G b d) :
    4*G.card + 3*n + 8*d ≤ score n + 4*b := by
  induction h with
  | terminal _ _ ub => simpa using ub
  | @step n k b d T G P width large e E cover _ ih =>
    have cc := (card_le_card cover).trans (card_union_le _ _)
    rw [card_map,fourBlocks_card T P.triples P.quads,Fintype.card_fin] at cc
    have step := one_cut P width large
    omega

theorem excess_requires_exceptions {n b d : ℕ} {G : Family (Fin n)}
    (h : Chain n G b d) (heavy : score n < 4*G.card + 3*n) : 2*d < b := by
  have := budget h
  omega

/-- Only a single extremal witness at the given order needs to admit
such a decomposition. The conclusion gives an exact threshold at this order. -/
theorem exact_of_extremal_cut {n b d : ℕ} {G : Family (Fin n)} (hn : 12 ≤ n)
    (extremal : fcFour n ≤ G.card + 1) (h : Chain n G b d) (pool : b ≤ 2*d) :
    4 * fcFour n + 3*n = score n + 4 := by
  have le := budget h
  have ge := FCAsym.fcFour_residue_lower n hn
  unfold score at le ⊢
  omega

end FCDesign.Cuts
