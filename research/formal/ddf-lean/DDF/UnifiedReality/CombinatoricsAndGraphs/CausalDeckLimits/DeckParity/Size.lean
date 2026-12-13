import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Exact order of the signed-face construction

For t ≥ 2 the number of events, including both bounds, is
(t+2)·2^t + tL + t(t−1)/2 − 1. The labels run from zero through t−1.
Each arm i contributes exactly L+i events. An ordinary incidence is indexed
by its removed label and a signed face on the remaining t−1 labels.
-/

namespace DeckParity

open Finset

variable {t L : ℕ} {ε : Bit}

private def Restricted (s : Finset (Fin t)) (ε : Bit) :=
  {x : Face (Fin t) // x.1 ⊆ s ∧ x.1.Nonempty ∧ (x.1 = s → x.2 = ε)}

private theorem restricted_count (s : Finset (Fin t)) (hs : s.Nonempty) (ε : Bit) :
    Nat.card (Restricted s ε) + 3 = 2 ^ (s.card + 1) := by
  let pairs := s.powerset ×ˢ (univ : Finset Bit)
  let bad : Finset (Face (Fin t)) := {(∅, 0), (∅, 1), (s, ε + 1)}
  have hsub : bad ⊆ pairs := by
    intro x hx
    simp only [bad, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [pairs]
  have hbad : bad.card = 3 := by
    simp [bad, hs.ne_empty.symm]
  have hmem : ∀ x : Face (Fin t),
      (x.1 ⊆ s ∧ x.1.Nonempty ∧ (x.1 = s → x.2 = ε)) ↔ x ∈ pairs \ bad := by
    rintro ⟨u, b⟩
    have hbit : b = 0 ∨ b = 1 := (by decide : ∀ z : Bit, z = 0 ∨ z = 1) b
    have he : b ≠ ε + 1 ↔ b = ε :=
      (by decide : ∀ x y : Bit, x ≠ y + 1 ↔ x = y) b ε
    simp only [pairs, bad, mem_sdiff, mem_product, mem_univ, mem_powerset, and_true,
      mem_insert, mem_singleton, Prod.mk.injEq, nonempty_iff_ne_empty]
    grind
  have he : Nat.card (Restricted s ε) = (pairs \ bad).card := by
    let e : Restricted s ε ≃ ↥(pairs \ bad) := Equiv.subtypeEquivRight hmem
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [he, ← hbad, card_sdiff_add_card_eq_card hsub, pow_succ]
  simp only [pairs, card_product, card_powerset, card_univ, Bit, ZMod.card]

theorem vertex_count (ε : Bit) (ht : 0 < t) :
    Nat.card (Vertex (Fin t) ε) + 3 = 2 ^ (t + 1) := by
  have h : (univ : Finset (Fin t)).Nonempty := card_pos.mp (by simpa using ht)
  let e : Vertex (Fin t) ε ≃ Restricted univ ε :=
    Equiv.subtypeEquivRight (fun x => by simp only [Core, subset_univ, true_and])
  rw [Nat.card_congr e, restricted_count _ h, card_univ, Fintype.card_fin]

private abbrev Remainder (i : Fin t) (ε : Bit) := Restricted (univ.erase i) ε

private theorem removed_not_mem {i : Fin t} (x : Remainder i ε) : i ∉ x.val.1 :=
  fun h => notMem_erase i univ (x.property.1 h)

private def insertParent (i : Fin t) (x : Remainder i ε) : Vertex (Fin t) ε :=
  ⟨(insert i x.val.1, x.val.2), insert_nonempty _ _, by
    intro h
    apply x.property.2.2
    change insert i x.val.1 = univ at h
    exact (erase_insert (removed_not_mem x)).symm.trans (congrArg (fun u => u.erase i) h)⟩

private def insertEdge (p : Σ i : Fin t, Remainder i ε) : Incidence (Fin t) ε :=
  let i := p.1
  let x := p.2
  let z := insertParent i x
  let y : Vertex (Fin t) ε := ⟨eraseAt z.val i, by
    constructor
    · change ((insert i x.val.1).erase i).Nonempty
      rw [erase_insert (removed_not_mem x)]
      exact x.property.2.1
    · intro h
      have hi : i ∈ (eraseAt z.val i).1 := h.symm ▸ mem_univ i
      exact (notMem_erase i z.val.1 hi).elim⟩
  ⟨(z, y), i, mem_insert_self _ _, rfl⟩

private theorem insertEdge_injective :
    Function.Injective (insertEdge (t := t) (ε := ε)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hc : (insert i x.val.1).erase i = (insert j y.val.1).erase j :=
    congrArg (fun e => e.val.2.val.1) h
  rw [erase_insert (removed_not_mem x), erase_insert (removed_not_mem y)] at hc
  have hp : (insert i x.val.1, x.val.2) = (insert j y.val.1, y.val.2) :=
    congrArg (fun e => e.val.1.val) h
  have hij : i = j := by
    have hi : i ∈ insert j y.val.1 := (Prod.mk.inj hp).1 ▸ mem_insert_self _ _
    exact (mem_insert.mp hi).resolve_right (fun hiy => removed_not_mem x (hc.symm ▸ hiy))
  subst j
  have he : x = y := Subtype.ext (Prod.ext hc (Prod.mk.inj hp).2)
  rw [he]

private theorem insertEdge_surjective :
    Function.Surjective (insertEdge (t := t) (ε := ε)) := by
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨i, hi, he⟩ := h
  change i ∈ x.val.1 at hi
  change y.val = eraseAt x.val i at he
  let z : Remainder i ε := ⟨(x.val.1.erase i, x.val.2), by
    refine ⟨erase_subset_erase i (subset_univ _), ?_, ?_⟩
    · have hy := y.property.1
      rw [he] at hy
      exact hy
    · intro hU
      apply x.property.2
      change x.val.1.erase i = univ.erase i at hU
      exact (insert_erase hi).symm.trans
        ((congrArg (insert i) hU).trans (insert_erase (mem_univ _)))⟩
  refine ⟨⟨i, z⟩, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · exact Prod.ext (insert_erase hi) rfl
  · change eraseAt (insert i (x.val.1.erase i), x.val.2) i = y.val
    rw [insert_erase hi, he]

theorem incidence_count (ε : Bit) (ht : 2 ≤ t) :
    Nat.card (Incidence (Fin t) ε) + t * 3 = t * 2 ^ t := by
  let e : (Σ i : Fin t, Remainder i ε) ≃ Incidence (Fin t) ε :=
    Equiv.ofBijective insertEdge ⟨insertEdge_injective, insertEdge_surjective⟩
  let _ (i : Fin t) : Finite (Remainder i ε) := by unfold Remainder Restricted; infer_instance
  rw [← Nat.card_congr e, Nat.card_sigma]
  have hsum : (∑ i : Fin t, (Nat.card (Remainder i ε) + 3)) = ∑ _ : Fin t, 2 ^ t := by
    apply sum_congr rfl
    intro i _
    have hi : (univ.erase i).card + 1 = t := by
      rw [card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]
    have hn : (univ.erase i).Nonempty := card_pos.mp (by omega)
    exact (restricted_count _ hn ε).trans (congrArg (fun n => 2 ^ n) hi)
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using hsum

private def tailEquiv (t L : ℕ) : Tail t L ≃ (Σ i : Fin t, Fin (L + i.val)) where
  toFun p := ⟨p.val.2, p.val.1, p.property⟩
  invFun p := ⟨(p.2.val, p.1), p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem tail_count (t L : ℕ) :
    Nat.card (Tail t L) = t * L + t * (t - 1) / 2 := by
  rw [Nat.card_congr (tailEquiv t L), Nat.card_sigma]
  simp only [Nat.card_fin, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]

/-- Exact vertex count with the final subtraction cleared. -/
theorem carrier_count (ε : Bit) (L : ℕ) (ht : 2 ≤ t) :
    Nat.card (Carrier t L ε) + 1 = (t + 2) * 2 ^ t + t * L + t * (t - 1) / 2 := by
  classical
  let _ : Fintype (Tail t L) := Fintype.ofEquiv _ (tailEquiv t L).symm
  have hv := vertex_count ε (show 0 < t by omega)
  have he := incidence_count ε ht
  have hb : Nat.card Bool = 2 := by simp
  have hbit : Nat.card Bit = 2 := Nat.card_zmod _
  unfold Carrier Interior Center Left Right
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum,
    Nat.card_prod, Nat.card_fin, hb, hbit, tail_count]
  rw [pow_succ] at hv
  rw [add_mul, Nat.mul_comm 2]
  omega

end DeckParity
