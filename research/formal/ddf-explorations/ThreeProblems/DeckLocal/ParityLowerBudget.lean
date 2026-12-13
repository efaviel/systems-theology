import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Lower bounds for switches supported outside one occupied row

The sign-changing port bijections can be any set of permutations. Each must
change some arm length, since a length-preserving core isomorphism extends
over all its arms. A rectangular cut inspects one of L common rows.
-/

namespace DeckLocal.ParityLower.Budget
open Finset

/-- Every selection of at most k real slots leaves one row supporting a sign change. -/
def Rectangular {t : ℕ} (L k : ℕ) (switch : Equiv.Perm (Fin t) → Prop) : Prop :=
  ∀ S : Finset (Fin L × Fin t), S.card ≤ k →
    ∃ g : Fin L, ∃ π : Equiv.Perm (Fin t), switch π ∧ ∀ i, (g,i) ∈ S → π i=i

/-- Length-preserving port bijections extend across all decorated paths. -/
def LengthChanges {t : ℕ} (extra : Fin t → ℕ) (switch : Equiv.Perm (Fin t) → Prop) : Prop :=
  ∀ π, switch π → ∃ i, extra (π i) ≠ extra i

/-- Any one color class gives an explicit set that blocks every allowable switch. -/
theorem color_blocker {t L k : ℕ} {extra : Fin t → ℕ} {switch : Equiv.Perm (Fin t) → Prop}
    (cert : Rectangular L k switch) (changes : LengthChanges extra switch) (c : ℕ) :
    k < L * (t - (univ.filter fun i => extra i=c).card) := by
  classical
  let X := univ.filter fun i => extra i ≠ c
  have count : X.card +(univ.filter fun i => extra i=c).card=t := by
    simpa [X, Nat.add_comm] using card_filter_add_card_filter_not
      (s := (univ : Finset (Fin t))) (fun i => extra i=c)
  let S := (univ : Finset (Fin L)).product X
  have sc : S.card = L * (t - (univ.filter fun i => extra i=c).card) := by
    calc
      S.card = (univ : Finset (Fin L)).card * X.card := Finset.card_product _ _
      _ = _ := by rw [card_univ,Fintype.card_fin,show X.card=t-#(univ.filter fun i => extra i=c) by omega]
  by_contra! tooSmall
  obtain ⟨g,π,hπ,fix⟩ := cert S (sc ▸ tooSmall)
  obtain ⟨i,change⟩ := changes π hπ
  have fixed (j : Fin t) (hj : extra j ≠ c) : π j=j :=
    fix j (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)
  by_cases h : extra i=c
  · have dst : extra (π i) ≠ c := by simpa [h] using change
    exact change (congrArg extra (π.injective (fixed _ dst)))
  · exact change (congrArg extra (fixed _ h))

private theorem distinct_cost (s : Finset ℕ) : s.card*(s.card-1) ≤ 2*∑ i ∈ s, i := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s small ih =>
    have out : a ∉ s := fun ha => (Nat.lt_irrefl a (small a ha))
    have cap : s.card ≤ a :=
      (card_le_card (t := range a) (fun i hi => mem_range.mpr (small i hi))).trans_eq (card_range a)
    rw [card_insert_of_notMem out, sum_insert out, Nat.add_sub_cancel]
    by_cases hz : s.card=0
    · simp [hz]
    have diff : s.card-1+1=s.card := by omega
    nlinarith [congrArg (fun n : ℕ => s.card*n) diff]

private theorem image_cost_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ∑ z ∈ s.image f,z ≤ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [image_insert,sum_insert ha]
    by_cases h : f a ∈ s.image f
    · simpa [insert_eq_of_mem h] using ih.trans (Nat.le_add_left _ _)
    · simpa [sum_insert h] using Nat.add_le_add_left ih (f a)

/-- With q different residual lengths, the missed slots contribute at least v, the multiplicities
give k+1 ≤ (q-1)v, and the distinct lengths contribute at least q(q-1)/2. -/
theorem budget_witness {t L k : ℕ} (ht : 0<t) (extra : Fin t → ℕ)
    {switch : Equiv.Perm (Fin t) → Prop} (cert : Rectangular L k switch)
    (changes : LengthChanges extra switch) :
    ∃ q v : ℕ, 1 ≤ q ∧ q ≤ t ∧ k+1 ≤ (q-1)*v ∧
      k+1+v ≤ t*L ∧ q*(q-1) ≤ 2*∑ i, extra i := by
  classical
  let V := univ.image extra
  let m := fun c => (univ.filter fun i => extra i=c).card
  have vn : V.Nonempty := ⟨extra ⟨0,ht⟩,mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨c,hc,maximal⟩ := V.exists_max_image m vn
  have all : t = ∑ u ∈ V,m u := by
    simpa [V,m] using card_eq_sum_card_image extra (univ : Finset (Fin t))
  have total : t ≤ V.card*m c := by
    calc
      t = _ := all
      _ ≤ ∑ _u ∈ V,m c := sum_le_sum maximal
      _ = _ := by simp
  have atMost : m c ≤ t := (card_filter_le _ _).trans_eq (by simp)
  have qpos : 1 ≤ V.card := card_pos.mpr vn
  have qpred : V.card-1+1=V.card := by omega
  have split : t-m c+m c=t := Nat.sub_add_cancel atMost
  have budget := color_blocker cert changes c
  change k<L*(t-m c) at budget
  have other : t-m c ≤ (V.card-1)*m c := by
    have he := congrArg (fun z : ℕ => z*(m c)) qpred
    nlinarith
  have mulSplit := congrArg (fun z : ℕ => L*z) split
  refine ⟨V.card,L*(m c),qpos,(card_image_le.trans_eq (by simp)),?_,?_,?_⟩
  · calc
      k+1 ≤ L*(t-m c) := budget
      _ ≤ L*((V.card-1)*m c) := Nat.mul_le_mul_left _ other
      _ = (V.card-1)*(L*m c) := by ring
  · nlinarith
  · exact (distinct_cost V).trans (Nat.mul_le_mul_left 2 (image_cost_le _ extra))

private theorem cubic_ineq (x v : ℕ) : 27*(x*v)^2 ≤ (2*v+x^2)^3 := by
  zify
  have eq : (2*(v:ℤ)+(x:ℤ)^2)^3 - 27*((x:ℤ)*v)^2 =
      ((x:ℤ)^2-v)^2*((x:ℤ)^2+8*v) := by ring
  have nn : 0 ≤ (x:ℤ)^2+8*v := by positivity
  nlinarith only [eq, mul_nonneg (sq_nonneg ((x:ℤ)^2-v)) nn]

/-- The excess over the rectangular deck window is at least (3/2)(k+1)^(2/3) plus one
and the core size. The integer formulation also applies at finite deck orders. -/
theorem cubic_lower {t L k n core : ℕ} (ht : 0<t) (extra : Fin t → ℕ)
    {switch : Equiv.Perm (Fin t) → Prop} (cert : Rectangular L k switch)
    (changes : LengthChanges extra switch) (size : core+t*L+(∑ i,extra i) ≤ n) :
    27*(k+1)^2 ≤ 8*(n-k-core-1)^3 := by
  obtain ⟨q,v,hq,_,hit,slots,cost⟩ := budget_witness ht extra cert changes
  have diff : q-1+1=q := by omega
  have square : (q-1)^2 ≤ q*(q-1) := by nlinarith [congrArg (fun z : ℕ => z*(q-1)) diff]
  have bound : 2*v+(q-1)^2 ≤ 2*(n-k-core-1) := by omega
  calc
    27*(k+1)^2 ≤ 27*((q-1)*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hit _)
    _ ≤ (2*v+(q-1)^2)^3 := cubic_ineq _ _
    _ ≤ (2*(n-k-core-1))^3 := Nat.pow_le_pow_left bound _
    _ = _ := by ring

/-- Including a port vertex for every arm and the two global bounds rules out orders below 23
for a uniform rectangular certificate through nine events. -/
theorem nine_requires_twenty_three {t L n : ℕ} (ht : 0<t) (extra : Fin t → ℕ)
    {switch : Equiv.Perm (Fin t) → Prop} (cert : Rectangular L 9 switch)
    (changes : LengthChanges extra switch) (size : 2+t+t*L+(∑ i,extra i) ≤ n) : 23 ≤ n := by
  obtain ⟨q,v,qpos,qt,hit,slots,cost⟩ := budget_witness ht extra cert changes
  have vpos : 0<v := by
    by_contra! h
    have zero : v=0 := by omega
    rw [zero,Nat.mul_zero] at hit
    omega
  have qtwo : 2 ≤ q := by
    by_contra! h
    have one : q=1 := by omega
    rw [one] at hit
    norm_num at hit
  by_cases h2 : q=2
  · subst q
    norm_num at cost hit
    omega
  by_cases h3 : q=3
  · subst q
    norm_num at cost hit
    omega
  by_cases h4 : q=4
  · subst q
    norm_num at cost hit
    omega
  have q5 : 5 ≤ q := by omega
  have qq : (5:ℕ)*4 ≤ q*(q-1) := Nat.mul_le_mul q5 (by omega)
  omega

#print axioms cubic_lower
#print axioms nine_requires_twenty_three

end DeckLocal.ParityLower.Budget
