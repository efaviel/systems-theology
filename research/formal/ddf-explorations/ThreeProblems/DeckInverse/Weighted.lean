import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! A product of linear factors isolates an atom in a finite set of
words. The product of the successive alphabet sizes bounds the size
of that set from below. -/
namespace DeckInverse

open Finset

variable {ι α : Type*} [DecidableEq α]

/-- Each forbidden coordinate-value pair gives one linear factor over
a numeric alphabet. The retained word is its unique common survivor. -/
theorem separating_factors (S : Finset (ι → α)) (nonempty : S.Nonempty)
    (D : ℕ) (cap : ∀ i, (S.image fun w => w i).card ≤ D) :
    ∃ x∈S, ∃ Q : Finset (ι × α), ∃ h : List ℕ,
      h.prod ≤ S.card ∧ (∀ n∈h, 2≤n ∧ n≤D) ∧
      Q.card ≤ (h.map fun n => n-1).sum ∧
      ∀ y∈S, (∀ p∈Q, y p.1 ≠ p.2) ↔ y=x := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih
  by_cases one : S.card ≤ 1
  · obtain ⟨x,hx⟩ := nonempty
    refine ⟨x,hx,∅,[],?_,by simp,by simp,?_⟩
    · simpa using card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    · intro y hy
      simp [card_le_one.mp one y hy x hx]
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (by omega : 1<S.card)
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ w i := by
    by_contra! eq
    exact ne (funext eq)
  let A := S.image fun u => u i
  have many : 1 < A.card := one_lt_card.mpr
    ⟨v i,mem_image_of_mem _ hv,w i,mem_image_of_mem _ hw,hi⟩
  let T (a : α) := S.filter fun y => y i=a
  obtain ⟨a,ha,small⟩ := exists_min_image A (fun a => (T a).card) (card_pos.mp (by omega))
  obtain ⟨y,hy,ya⟩ := mem_image.mp ha
  have nz : (T a).Nonempty := ⟨y,mem_filter.mpr ⟨hy,ya⟩⟩
  have joint : A.card*(T a).card ≤ S.card := by
    calc
      _ = ∑ _b ∈ A, (T a).card := by simp
      _ ≤ ∑ b ∈ A, (T b).card := sum_le_sum small
      _ = _ := (card_eq_sum_card_fiberwise (f:=fun u : ι → α => u i)
        (fun z hz => mem_image_of_mem _ hz)).symm
  have proper : T a ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro eq
    have en : (T a).card = S.card := congrArg card eq
    have pos := card_pos.mpr nz
    nlinarith
  have shrink (j : ι) : ((T a).image fun w => w j).card ≤ D :=
    (card_le_card (image_subset_image (filter_subset _ _))).trans (cap j)
  obtain ⟨x,hx,Q,h,prod,letters,count,test⟩ := ih (T a) proper nz shrink
  let bad := (A.erase a).image fun z => (i,z)
  have bc : bad.card ≤ A.card-1 := card_image_le.trans (by rw [card_erase_of_mem ha])
  refine ⟨x,(mem_filter.mp hx).1,bad∪Q,A.card::h,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left A.card prod).trans joint
  · intro n hn
    rcases List.mem_cons.mp hn with e | e
    · rw [e]
      exact ⟨by omega,cap i⟩
    · exact letters _ e
  · simpa using (card_union_le bad Q).trans (Nat.add_le_add bc count)
  · intro y hy
    constructor
    · intro pass
      have hit : y i=a := by
        by_contra neq
        exact (pass _ (mem_union_left _ (mem_image_of_mem (fun z => (i,z))
          (mem_erase.mpr ⟨neq,mem_image_of_mem _ hy⟩)))) rfl
      apply (test _ (mem_filter.mpr ⟨hy,hit⟩)).mp
      exact fun p hp => pass p (mem_union_right _ hp)
    · rintro rfl p hp
      rcases mem_union.mp hp with hb | hq
      · obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
        exact fun eq => (mem_erase.mp hz).1 (eq.symm.trans (mem_filter.mp hx).2)
      · exact (test _ hx).mpr rfl p hq

end DeckInverse

#print axioms DeckInverse.separating_factors

