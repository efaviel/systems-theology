import DeckLocal.SeventeenCoverageIsolates

/-! Counts of induced labelled patterns without isolated points determine all
induced labelled pattern counts on a given finite host size. -/

namespace DeckLocal.SeventeenCoverage.Isolates

open Finset DeckLocal.Overlaps
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

def missing (H : I → I → Bool) := univ.filter (fun i => ∀ j,H i j=false ∧ H j i=false)

private theorem strictly_fewer {i : I} {H M : I → I → Bool} (hi : i∈missing H)
    (ag : outside i H M) (diff : M≠H) : (missing M).card<(missing H).card := by
  classical
  have vanished := (mem_filter.mp hi).2
  have sub : missing M⊆missing H := by
    intro x hx
    obtain ⟨_,hx⟩ := mem_filter.mp hx
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro y
    by_cases xi : x=i
    · simpa only [xi] using vanished y
    by_cases yi : y=i
    · exact yi ▸ (vanished x).symm
    · rw [←ag x y xi yi,←ag y x yi xi]
      exact hx y
  have lost : i∉missing M := by
    intro member
    apply diff
    have null := (mem_filter.mp member).2
    funext x y
    by_cases xi : x=i
    · exact xi ▸ ((null y).1.trans (vanished y).1.symm)
    by_cases yi : y=i
    · exact yi ▸ ((null x).2.trans (vanished x).2.symm)
    · exact ag x y xi yi
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same => lost (same ▸ hi)⟩

/-- Equality on every smaller nonisolated pattern suffices. Loops and directed
edges are allowed in the abstract argument. -/
theorem complete {k : ℕ} {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (size : Fintype.card A=Fintype.card B)
    (known : ∀ (I : Type) [Fintype I] (H : I → I → Bool),Fintype.card I≤k → missing H=∅ →
      (copies H r).card=(copies H s).card)
    (I : Type) [Fintype I] (H : I → I → Bool) (budget : Fintype.card I≤k) :
    (copies H r).card=(copies H s).card := by
  classical
  have recur (n : ℕ) : ∀ (J : Type) [Fintype J] (G : J → J → Bool), Fintype.card J=n → n≤k →
      (copies G r).card=(copies G s).card := by
    induction n using Nat.strong_induction_on with
    | ind n outer =>
      intro J inst G hn small
      have byMissing (b : ℕ) : ∀ M : J → J → Bool,(missing M).card=b →
          (copies M r).card=(copies M s).card := by
        induction b using Nat.strong_induction_on with
        | ind b below =>
          intro H stars
          by_cases zero : missing H=∅
          · exact known J H (hn.trans_le small) zero
          obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr zero
          let K := {z : J // z≠i}
          have less : Fintype.card K < n := by
            have positive := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨i⟩)
            have cardK : Fintype.card K=Fintype.card J-1 := by simp [K]
            rw [cardK,hn]
            omega
          have shorter : (copies (restrictAt i H) r).card=(copies (restrictAt i H) s).card := outer _ less K (restrictAt i H) rfl (less.le.trans small)
          have sums := (outside_total i H r).trans
            (by rw [shorter,size,←outside_total i H s])
          let F : Finset (J → J → Bool) := univ.filter (outside i H)
          have member : H∈F := mem_filter.mpr ⟨mem_univ _,fun _ _ _ _ => rfl⟩
          have totals : (∑ M ∈ F,(copies M r).card)=∑ M ∈ F,(copies M s).card := by
            simpa only [F,sum_filter] using sums
          have other : (∑ M ∈ F.erase H,(copies M r).card)=∑ M ∈ F.erase H,(copies M s).card := by
            apply sum_congr rfl
            intro M hM
            obtain ⟨ne,occ⟩ := mem_erase.mp hM
            exact below _ ((strictly_fewer hi (mem_filter.mp occ).2 ne).trans_eq stars) M rfl
          have p := sum_erase_add F (fun M => (copies M r).card) member
          have q := sum_erase_add F (fun M => (copies M s).card) member
          omega
      exact byMissing _ G rfl
  exact recur _ I H rfl budget

#print axioms complete

end
end DeckLocal.SeventeenCoverage.Isolates

