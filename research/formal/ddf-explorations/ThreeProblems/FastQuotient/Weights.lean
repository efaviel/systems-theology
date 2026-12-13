import FastQuotient.HeightTwo
import DeckLocal.EightAtSeventeenWeights

/-! The eleven weight partitions of a nine-class fifteen-point order have
distinct products. The product is measured by the transversal card count. -/

namespace FastQuotient
open Finset DeckLocal.RigidCore DeckLocal.EightAtSeventeen
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

set_option maxRecDepth 4096 in
theorem nine_partitions : (partitions 9 15 1).length = 11 ∧
    ∀ a ∈ partitions 9 15 1, ∀ b ∈ partitions 9 15 1, a.prod = b.prod → a = b := by decide

theorem product_identifies_nine {I : Type*} [Fintype I] (size : Fintype.card I = 9)
    (w v : I → ℕ) (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i)
    (ws : (∑ i, w i) = 15) (vs : (∑ i, v i) = 15) (prod : (∏ i, w i) = ∏ i, v i) :
    weightBag w = weightBag v := by
  classical
  let sorted := fun u : I → ℕ => (weightBag u).sort (· ≤ ·)
  have bag (u : I → ℕ) : (↑(sorted u) : Multiset ℕ) = weightBag u := Multiset.sort_eq ..
  have card (u : I → ℕ) : (sorted u).length = 9 := by simp [sorted,weightBag,size]
  have sum (u : I → ℕ) : (sorted u).sum = ∑ i, u i := by
    rw [← Multiset.sum_coe,bag]
    rfl
  have product (u : I → ℕ) : (sorted u).prod = ∏ i, u i := by
    rw [← Multiset.prod_coe,bag]
    rfl
  have member (u : I → ℕ) (positive : ∀ i, 0 < u i) (fifteen : (∑ i, u i) = 15) :
      sorted u ∈ partitions 9 15 1 := by
    rw [← card u,← fifteen,← sum u]
    apply in_partitions
    · intro z hz
      have hm : z ∈ weightBag u := (Multiset.mem_sort ..).mp hz
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
      exact positive i
    · exact Multiset.pairwise_sort ..
  exact (bag w).symm.trans ((congrArg ((↑) : List ℕ → Multiset ℕ)
    (nine_partitions.2 _ (member w wp ws) _ (member v vp vs)
      ((product w).trans (prod.trans (product v).symm)))).trans (bag v))

/-- The ordinary nine-deck determines the multiset of all nine ambient
class sizes when the two unweighted quotient types are identified. -/
theorem weightBag_nine {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) {I : Type*} [Fintype I] {H : I → I → Prop} (free : TwinFree H)
    (size : Fintype.card I = 9) (cr cs : Fin 15 → I) (onr : Function.Surjective cr) (ons : Function.Surjective cs)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) :
    weightBag (fiberSize cr) = weightBag (fiberSize cs) := by
  have positive (f : Fin 15 → I) (onto : Function.Surjective f) (i : I) : 0 < fiberSize f i := by
    obtain ⟨x,hx⟩ := onto i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have total (f : Fin 15 → I) : (∑ i, fiberSize f i) = 15 := by
    simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv f)
  exact product_identifies_nine size _ _ (positive _ onr) (positive _ ons) (total _) (total _)
    (base_product_eq deck (by decide) free cr cs pr ps size.le)

/-- At the fifteen-point interior order, both the unweighted height-two
quotient and its entire unordered multiplicity list are determined. -/
theorem nine_height_two_weights {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (size : Fintype.card (Classes r) = 9) (flat : HeightTwo r) (used : NoIsolate r) :
    ∃ e : quotientRel s ≃r quotientRel r,
      weightBag (fiberSize (classOf r)) = weightBag (fiberSize (e.toEquiv ∘ classOf s)) := by
  obtain ⟨_,⟨e⟩⟩ := odd_height_two_rank deck (by decide) (by decide) (by decide) size flat used
  refine ⟨e,weightBag_nine deck (quotient_twinFree r) size _ _
    (class_onto r) (e.surjective.comp (class_onto s)) (fun x y => (quotient_pull r x y).symm) ?_⟩
  exact fun x y => (quotient_pull s x y).symm.trans e.map_rel_iff.symm

#print axioms nine_height_two_weights

end FastQuotient

