import Mathlib

/-! A twin-free bipartite matrix always has distinguishable vertex deletions.
Critical columns that uniquely distinguish two rows have a lighter and a
heavier neighbor whenever every row is critical. -/

namespace FastQuotient
open Finset

variable {X Y : Type*}

def ColFree (b : X → Y → Bool) : Prop := Function.Injective (fun y x => b x y)
def RowGood (b : X → Y → Bool) (i : X) : Prop :=
  ∀ j l, (∀ x, x ≠ i → b x j = b x l) → j = l
def ColGood (b : X → Y → Bool) (j : Y) : Prop :=
  ∀ i h, (∀ y, y ≠ j → b i y = b h y) → i = h

def degree [Fintype X] (b : X → Y → Bool) (j : Y) := (univ.filter fun x => b x j).card

private theorem criticalRow (b : X → Y → Bool) (free : ColFree b) {i : X} (bad : ¬RowGood b i) :
    ∃ a c, b i a ≠ b i c ∧ ∀ x, x ≠ i → b x a = b x c := by
  classical
  unfold RowGood at bad
  push Not at bad
  obtain ⟨a,c,same,ne⟩ := bad
  refine ⟨a,c,?_,same⟩
  intro eq
  apply ne
  apply free
  funext x
  by_cases h : x = i
  · simpa [h] using eq
  · exact same x h

/-- Changing the i-coordinate must involve j when only j distinguishes i from h. -/
private theorem neighbor (b : X → Y → Bool) (free : ColFree b) {i h : X} {j : Y}
    (ne : i ≠ h) (unique : ∀ y, y ≠ j → b i y = b h y) (bad : ¬RowGood b i) :
    ∃ z, b i z ≠ b i j ∧ ∀ x, x ≠ i → b x z = b x j := by
  obtain ⟨a,c,diff,same⟩ := criticalRow b free bad
  by_cases e : a = j
  · subst a
    exact ⟨c,diff.symm,fun x hx => (same x hx).symm⟩
  · have eq : c = j := by
      by_contra eq
      exact diff ((unique a e).trans ((same h ne.symm).trans (unique c eq).symm))
    subst c
    exact ⟨a,diff,same⟩

private theorem lower [Fintype X] (b : X → Y → Bool) {j z : Y} {i : X}
    (zero : b i z = false) (one : b i j = true) (same : ∀ x, x ≠ i → b x z = b x j) :
    degree b z < degree b j := by
  classical
  have sub : (univ.filter fun x => b x z) ⊆ (univ.filter fun x => b x j) := by
    intro x hx
    obtain ⟨_,hx⟩ := mem_filter.mp hx
    by_cases e : x = i
    · subst x
      simp [zero] at hx
    · exact mem_filter.mpr ⟨mem_univ _,(same x e).symm.trans hx⟩
  apply card_lt_card ((ssubset_iff_of_subset sub).mpr ?_)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,one⟩,by simp [zero]⟩

/-- No lightest or heaviest column can be critical when every row is critical. -/
theorem critical_between [Fintype X] (b : X → Y → Bool) (rf : Function.Injective b)
    (cf : ColFree b) (all : ∀ i, ¬RowGood b i) {j : Y} (bad : ¬ColGood b j) :
    (∃ lo, degree b lo < degree b j) ∧ ∃ hi, degree b j < degree b hi := by
  classical
  unfold ColGood at bad
  push Not at bad
  obtain ⟨i,h,agree,ne⟩ := bad
  have atj : b i j ≠ b h j := by
    intro e
    apply ne
    apply rf
    funext c
    by_cases t : c = j
    · simpa [t] using e
    · exact agree c t
  obtain ⟨u,du,eu⟩ := neighbor b cf ne agree (all i)
  obtain ⟨v,dv,ev⟩ := neighbor b cf ne.symm (fun y hy => (agree y hy).symm) (all h)
  cases bi : b i j <;> cases bh : b h j
  · exact False.elim (atj (bi.trans bh.symm))
  · have hu : b i u = true := by cases e : b i u <;> simp_all
    have hv : b h v = false := by cases e : b h v <;> simp_all
    exact ⟨⟨v,lower b hv bh ev⟩,⟨u,lower b bi hu (fun x hx => (eu x hx).symm)⟩⟩
  · have hu : b i u = false := by cases e : b i u <;> simp_all
    have hv : b h v = true := by cases e : b h v <;> simp_all
    exact ⟨⟨u,lower b hu bi eu⟩,⟨v,lower b bh hv (fun x hx => (ev x hx).symm)⟩⟩
  · exact False.elim (atj (bi.trans bh.symm))

theorem two_degrees [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (b : X → Y → Bool)
    (rf : Function.Injective b) (cf : ColFree b) (all : ∀ i, ¬RowGood b i) :
    ∃ u v, ColGood b u ∧ ColGood b v ∧ degree b u < degree b v := by
  classical
  obtain ⟨lo,_,hlo⟩ := exists_min_image univ (degree b) univ_nonempty
  obtain ⟨hi,_,hhi⟩ := exists_max_image univ (degree b) univ_nonempty
  have lg : ColGood b lo := by
    by_contra bad
    obtain ⟨w,hw⟩ := (critical_between b rf cf all bad).1
    exact (not_lt_of_ge (hlo w (mem_univ _))) hw
  have hg : ColGood b hi := by
    by_contra bad
    obtain ⟨w,hw⟩ := (critical_between b rf cf all bad).2
    exact (not_lt_of_ge (hhi w (mem_univ _))) hw
  let i : X := Classical.choice inferInstance
  obtain ⟨a,c,ne,same⟩ := criticalRow b cf (all i)
  have unequal : degree b a ≠ degree b c := by
    cases da : b i a <;> cases dc : b i c
    · exact False.elim (ne (da.trans dc.symm))
    · exact (lower b da dc same).ne
    · exact (lower b dc da (fun x hx => (same x hx).symm)).ne'
    · exact False.elim (ne (da.trans dc.symm))
  have loA := hlo a (mem_univ _)
  have loC := hlo c (mem_univ _)
  have hiA := hhi a (mem_univ _)
  have hiC := hhi c (mem_univ _)
  exact ⟨lo,hi,lg,hg,by omega⟩

/-- Two coordinate deletions differ in side counts or in total number of incidences. -/
theorem deletion_alternatives [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (b : X → Y → Bool) (rf : Function.Injective b) (cf : ColFree b) :
    ((∃ i, RowGood b i) ∧ (∃ j, ColGood b j)) ∨
    (∃ i h, RowGood b i ∧ RowGood b h ∧ degree (Function.swap b) i < degree (Function.swap b) h) ∨
    (∃ j l, ColGood b j ∧ ColGood b l ∧ degree b j < degree b l) := by
  classical
  by_cases rg : ∃ i, RowGood b i
  · by_cases cg : ∃ j, ColGood b j
    · exact Or.inl ⟨rg,cg⟩
    · exact Or.inr (Or.inl (two_degrees (Function.swap b) cf rf (fun j hj => cg ⟨j,hj⟩)))
  · exact Or.inr (Or.inr (two_degrees b rf cf (fun i hi => rg ⟨i,hi⟩)))

#print axioms deletion_alternatives

end FastQuotient

