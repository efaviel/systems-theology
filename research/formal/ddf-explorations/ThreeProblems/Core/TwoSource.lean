import Core.SparseColumns

/-! When at most two row labels are available, the global column sizes
and the row degrees already determine every exact column. -/

namespace ThreeProblems.Core.SparseColumns

open Finset
open scoped Classical BigOperators
noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] [DecidableEq I]

private theorem singleton_of_two (f : V → Finset I) (card : Fintype.card I=2) (i : I) :
    fiber f {i}=degree f i-bin f 2 := by
  simp only [fiber,degree,bin,count,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases eq : f x={i}
  · simp [eq]
  by_cases full : (f x).card=2
  · have one : f x=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [full,card])
    have yes : i∈f x := one.symm ▸ mem_univ _
    simp [eq,full,yes]
  · have small : (f x).card≤1 := by have := card_le_univ (f x); omega
    have no : i∉f x := by
      intro hi
      exact eq (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simpa using small)).symm
    simp [eq,full,no]

theorem two_or_fewer (f : V → Finset I) (g : W → Finset I) (p : Fintype.card I≤2)
    (bins : ∀ a, bin f a=bin g a) (degrees : ∀ i, degree f i=degree g i)
    (T : Finset I) : fiber f T=fiber g T := by
  classical
  by_cases empty : T=∅
  · simpa [fiber,bin,count,empty] using bins 0
  by_cases full : T=univ
  · have test (U : Finset I) : U=T ↔ U.card=Fintype.card I := by
      rw [full]
      exact ⟨fun h => by rw [h,card_univ],fun h =>
        eq_of_subset_of_card_le (subset_univ _) (by simp [h])⟩
    have val {X : Type} [Fintype X] (F : X → Finset I) : fiber F T=bin F (Fintype.card I) := by
      unfold fiber bin; congr 1; funext x; exact propext (test _)
    rw [val f,val g,bins]
  · have lt := card_lt_card (ssubset_of_subset_of_ne (subset_univ T) full)
    rw [card_univ] at lt
    have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have one : T.card=1 := by omega
    have two : Fintype.card I=2 := by omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp one
    rw [singleton_of_two f two,singleton_of_two g two,degrees,bins]

#print axioms two_or_fewer

end
end ThreeProblems.Core.SparseColumns
