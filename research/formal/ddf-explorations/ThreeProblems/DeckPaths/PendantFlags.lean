import Mathlib

/-! Recovering exact arm lengths from the counts of their initial segments. -/

namespace DeckPaths.Pendant

open Finset

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]

private def Fits (x base : ι → ℕ) (equal longer : Finset ι) : Prop :=
  (∀ i, base i ≤ x i) ∧ (∀ i ∈ equal, x i = base i) ∧ (∀ i ∈ longer, base i < x i)

private noncomputable def cells (w : α → ι → ℕ) (base : ι → ℕ) (equal longer : Finset ι) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => Fits (w a) base equal longer)).card

private theorem split_cell (w : α → ι → ℕ) (base : ι → ℕ) (A B : Finset ι) (i : ι) :
    cells w base A B = cells w base (insert i A) B + cells w base A (insert i B) := by
  classical
  let e := Finset.univ.filter (fun a => Fits (w a) base (insert i A) B)
  let l := Finset.univ.filter (fun a => Fits (w a) base A (insert i B))
  have joint : Finset.univ.filter (fun a => Fits (w a) base A B) = e ∪ l := by
    apply Finset.ext
    intro a
    constructor
    · intro hit
      obtain ⟨h,ha,hb⟩ := (Finset.mem_filter.mp hit).2
      rcases (h i).eq_or_lt with hi | hi
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,?_,hb⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi.symm
        · exact ha j hj
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,ha,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hb j hj
    · intro hit
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp hit with h | h
      · obtain ⟨hx,ha,hb⟩ := (Finset.mem_filter.mp h).2
        exact ⟨hx,fun j hj => ha j (Finset.mem_insert_of_mem hj),hb⟩
      · obtain ⟨hx,ha,hb⟩ := (Finset.mem_filter.mp h).2
        exact ⟨hx,ha,fun j hj => hb j (Finset.mem_insert_of_mem hj)⟩
  have dis : Disjoint e l := by
    apply Finset.disjoint_left.mpr
    intro a he hl
    have t := (Finset.mem_filter.mp he).2.2.1 i (Finset.mem_insert_self _ _)
    have u := (Finset.mem_filter.mp hl).2.2.2 i (Finset.mem_insert_self _ _)
    omega
  exact (congrArg Finset.card joint).trans (Finset.card_union_of_disjoint dis)

private theorem pin (x : α → ι → ℕ) (y : β → ι → ℕ) (base : ι → ℕ) (A B : Finset ι)
    (h : ∀ J ⊆ A, cells x base ∅ (B ∪ J) = cells y base ∅ (B ∪ J)) :
    cells x base A B = cells y base A B := by
  induction A using Finset.induction_on generalizing B with
  | empty => simpa using h ∅ (Finset.Subset.refl _)
  | @insert i C hi ih =>
    have h₁ := ih B (fun J hJ => h J (hJ.trans (Finset.subset_insert _ _)))
    have h₂ := ih (insert i B) (fun J hJ => by
      simpa only [Finset.insert_union,Finset.union_insert] using h (insert i J) (Finset.insert_subset_insert _ hJ))
    have hx := split_cell x base C B i
    have hy := split_cell y base C B i
    omega

/-- Assignments count bijections of the arms together with an isomorphism of their cores. -/
noncomputable def initialSegments (w : α → ι → ℕ) (base : ι → ℕ) (extend : Finset ι) : ℕ :=
  cells w base ∅ extend

/-- If all but one arm are tested at their full lengths, the common total determines the
last. The two finite assignment types can independently encode every core automorphism. -/
theorem recover_one_omitted [Fintype ι] (x : α → ι → ℕ) (y : β → ι → ℕ) (lengths : ι → ℕ)
    (last : ι) (hlast : 0 < lengths last) (present : ∃ a, x a = lengths)
    (total : ∀ b, ∑ i, y b i = ∑ i, lengths i)
    (h : ∀ J ⊆ univ.erase last, initialSegments x (Function.update lengths last 1) J =
      initialSegments y (Function.update lengths last 1) J) : ∃ b, y b = lengths := by
  classical
  let base := Function.update lengths last 1
  let A := (univ : Finset ι).erase last
  have eq := pin x y base A ∅ (fun J hJ => by simpa [initialSegments,base,A] using h J hJ)
  obtain ⟨a,ha⟩ := present
  have hp : 0 < cells x base A ∅ := by
    apply Finset.card_pos.mpr
    refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [ha]
    refine ⟨?_,?_,by simp⟩
    · intro i
      by_cases e : i=last
      · simpa [base,e] using (show 1 ≤ lengths last by omega)
      · simp [base,e]
    · intro i hi
      have ne : i ≠ last := (Finset.mem_erase.mp hi).1
      simp [base,ne]
  rw [eq] at hp
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hp
  have hb' := (Finset.mem_filter.mp hb).2
  have he (i : ι) (hi : i ∈ A) : y b i = lengths i := by
    have ne : i ≠ last := (Finset.mem_erase.mp hi).1
    simpa [base,ne] using hb'.2.1 i hi
  have hsum : ∑ i ∈ A, y b i = ∑ i ∈ A, lengths i := Finset.sum_congr rfl he
  have hx := Finset.sum_erase_add (s := (univ : Finset ι)) (fun i => y b i) (Finset.mem_univ last)
  have hy := Finset.sum_erase_add (s := (univ : Finset ι)) lengths (Finset.mem_univ last)
  change (∑ i ∈ A, y b i) + y b last = ∑ i, y b i at hx
  change (∑ i ∈ A, lengths i) + lengths last = ∑ i, lengths i at hy
  refine ⟨b,funext fun i => ?_⟩
  by_cases hi : i=last
  · subst i
    have ht := total b
    omega
  · exact he i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)

#print axioms recover_one_omitted

end DeckPaths.Pendant
