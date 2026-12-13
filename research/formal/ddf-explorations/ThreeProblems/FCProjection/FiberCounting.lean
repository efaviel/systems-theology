import FCProjection.MixedArea
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Removing bounded occurrences across satellite fibers

A pattern uses a specified source triple as its representative. Delete
this one triple at every destination containing that pattern. Double
counting charges at most the per-pattern common-satellite bound.
-/

namespace FCProjection

open Finset
open FCDesign.SatelliteOrder

theorem clean_occurrences {ι κ τ : Type*} [DecidableEq κ] [DecidableEq τ]
    (Z : Finset ι) (P : Finset κ) (F : ι → Finset τ)
    (shape : κ → Finset τ) (root : κ → τ) (limit : κ → ℕ)
    (chosen : ∀ K ∈ P, root K ∈ shape K)
    (cap : ∀ K ∈ P, (Z.filter fun z => shape K ⊆ F z).card ≤ limit K) :
    ∃ C : ι → Finset τ,
      (∀ z ∈ Z, C z ⊆ F z) ∧
      (∀ z ∈ Z, ∀ K ∈ P, ¬shape K ⊆ C z) ∧
      (∑ z ∈ Z, (F z \ C z).card) ≤ ∑ K ∈ P, limit K := by
  let hits := fun z => P.filter fun K => shape K ⊆ F z
  let remove := fun z => (hits z).image root
  let C := fun z => F z \ remove z
  have sub (z) : C z ⊆ F z := sdiff_subset
  refine ⟨C, fun z _ => sub z, ?_, ?_⟩
  · intro z _ K hK hz
    have seen : K ∈ hits z := mem_filter.mpr ⟨hK, hz.trans (sub z)⟩
    have removed : root K ∈ remove z := mem_image_of_mem root seen
    exact (mem_sdiff.mp (hz (chosen K hK))).2 removed
  · have count (z) : (F z \ C z).card ≤ (hits z).card := by
      apply le_trans _ (card_image_le (f := root) (s := hits z))
      apply card_le_card
      intro t h
      obtain ⟨ht, hc⟩ := mem_sdiff.mp h
      by_contra hbad
      exact hc (mem_sdiff.mpr ⟨ht,hbad⟩)
    calc
      _ ≤ ∑ z ∈ Z, (hits z).card := sum_le_sum fun z _ => count z
      _ = ∑ K ∈ P, (Z.filter fun z => shape K ⊆ F z).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun z K => shape K ⊆ F z)
      _ ≤ _ := sum_le_sum cap

private theorem triangular (n : ℕ) : 2*(∑ j ∈ range n, j)+n = n^2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ]; nlinarith

/-- All retained triples lie in their earlier prefix. The clean-fiber
hypothesis can use its size p directly. The two exceptional budgets pay
for uncovered blocks and for common-pattern occurrences, respectively. -/
theorem quarter_of_clean_fibers {n : ℕ} {κ : Type*} [DecidableEq κ]
    (G E : Blocks n) (F : ℕ → Blocks n) (v : ℕ → Fin n)
    (P : Finset κ) (shape : κ → Blocks n) (root : κ → Finset (Fin n)) (limit : κ → ℕ)
    (chosen : ∀ K ∈ P, root K ∈ shape K)
    (cap : ∀ K ∈ P, ((range n).filter fun p => shape K ⊆ F p).card ≤ limit K)
    (half : ∀ p < n, ∀ A ⊆ F p, (∀ K ∈ P, ¬shape K ⊆ A) → 2*A.card ≤ p)
    (cover : G ⊆ E ∪ (range n).biUnion fun p => (F p).image (insert (v p))) :
    4*G.card+n ≤ n^2+4*E.card+4*(∑ K ∈ P, limit K) := by
  obtain ⟨C, sub, avoid, cost⟩ := clean_occurrences (range n) P F shape root limit chosen cap
  have h : 2*(∑ p ∈ range n, (C p).card) ≤ ∑ p ∈ range n, p := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => half p (mem_range.mp hp) (C p) (sub p hp) (avoid p hp)
  have eq : (∑ p ∈ range n, (F p \ C p).card)+(∑ p ∈ range n, (C p).card) =
      ∑ p ∈ range n, (F p).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p hp => card_sdiff_add_card_eq_card (sub p hp)
  have inc : ((range n).biUnion fun p => (F p).image (insert (v p))).card ≤
      ∑ p ∈ range n, (F p).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have b := (card_le_card cover).trans (card_union_le _ _)
  have tri := triangular n
  omega

#print axioms clean_occurrences
#print axioms quarter_of_clean_fibers

end FCProjection
