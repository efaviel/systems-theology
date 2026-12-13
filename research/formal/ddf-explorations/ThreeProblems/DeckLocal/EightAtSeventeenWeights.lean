import DeckLocal.RigidCoreBalanced

/-! Eight positive class sizes with sum fifteen are determined as a multiset
by their product. The finite arithmetic certificate checks the fifteen
partitions of the excess seven. -/

namespace DeckLocal.EightAtSeventeen

open Finset
open DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, total, _ => if total = 0 then [[]] else []
  | slots+1, total, lower =>
    if total < (slots+1)*lower then [] else
      (List.range (total+1)).flatMap fun head =>
        if lower ≤ head then
          (partitions slots (total-head) head).map (head :: ·)
        else []

private theorem sum_floor (xs : List ℕ) (a : ℕ) (le : ∀ x ∈ xs, a ≤ x) : xs.length*a ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    have start := le h (by simp)
    have tail := ih (fun x hx => le x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons,Nat.succ_mul]
    omega

theorem in_partitions (xs : List ℕ) (lower : ℕ) (le : ∀ x ∈ xs, lower ≤ x)
    (ord : xs.Pairwise (· ≤ ·)) : xs ∈ partitions xs.length xs.sum lower := by
  induction xs generalizing lower with
  | nil => simp [partitions]
  | cons x xs ih =>
    have bound := sum_floor (x::xs) lower le
    simp only [List.length_cons,List.sum_cons] at bound ⊢
    rw [partitions,ite_eq_right (by omega)]
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left (le x (by simp)),Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨xs,ih x (List.pairwise_cons.mp ord).1 (List.pairwise_cons.mp ord).2,rfl⟩

set_option maxRecDepth 10000 in
private theorem product_check : (partitions 8 15 1).length = 15 ∧
    ∀ w ∈ partitions 8 15 1, ∀ v ∈ partitions 8 15 1, w.prod = v.prod → w = v := by decide

noncomputable def weightBag {I : Type*} [Fintype I] (w : I → ℕ) := univ.val.map w

theorem product_identifies_weights {I : Type*} [Fintype I] (eight : Fintype.card I = 8)
    (w v : I → ℕ) (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i)
    (ws : (∑ i, w i) = 15) (vs : (∑ i, v i) = 15) (prod : (∏ i, w i) = ∏ i, v i) :
    weightBag w = weightBag v := by
  classical
  let sorted := fun u : I → ℕ => (weightBag u).sort (· ≤ ·)
  have bag (u : I → ℕ) : (↑(sorted u) : Multiset ℕ) = weightBag u := Multiset.sort_eq ..
  have card (u : I → ℕ) : (sorted u).length = 8 := by simp [sorted,weightBag,eight]
  have sum (u : I → ℕ) : (sorted u).sum = ∑ i, u i := by
    rw [← Multiset.sum_coe,bag]
    rfl
  have product (u : I → ℕ) : (sorted u).prod = ∏ i, u i := by
    rw [← Multiset.prod_coe,bag]
    rfl
  have member (u : I → ℕ) (positive : ∀ i, 0 < u i) (fifteen : (∑ i, u i) = 15) :
      sorted u ∈ partitions 8 15 1 := by
    rw [← card u,← fifteen,← sum u]
    apply in_partitions
    · intro z hz
      have hm : z ∈ weightBag u := (Multiset.mem_sort ..).mp hz
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
      exact positive i
    · exact Multiset.pairwise_sort ..
  have eq := product_check.2 _ (member w wp ws) _ (member v vp vs) ((product w).trans (prod.trans (product v).symm))
  exact (bag w).symm.trans ((congrArg ((↑) : List ℕ → Multiset ℕ) eq).trans (bag v))

theorem weights_from_nine {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) {I : Type*} [Fintype I] {H : I → I → Prop} (free : TwinFree H)
    (eight : Fintype.card I = 8) (cr cs : Fin 15 → I) (onr : Function.Surjective cr) (ons : Function.Surjective cs)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) :
    weightBag (fiberSize cr) = weightBag (fiberSize cs) := by
  have positive (f : Fin 15 → I) (onto : Function.Surjective f) (i : I) : 0 < fiberSize f i := by
    obtain ⟨x,hx⟩ := onto i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have total (f : Fin 15 → I) : (∑ i, fiberSize f i) = 15 := by
    simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv f)
  exact product_identifies_weights eight _ _ (positive _ onr) (positive _ ons) (total _) (total _)
    (base_product_eq deck (by decide) free cr cs pr ps (by omega))

#print axioms product_identifies_weights
#print axioms weights_from_nine

end DeckLocal.EightAtSeventeen

