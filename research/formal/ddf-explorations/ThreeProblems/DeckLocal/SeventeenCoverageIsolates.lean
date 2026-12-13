import DeckLocal.OverlapsMoments

/-! Counting all ways to fill one unobserved row and column of an induced labelled pattern. -/

namespace DeckLocal.SeventeenCoverage.Isolates

open DeckLocal.Overlaps Finset
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

def matrix (r : A → A → Prop) [DecidableRel r] (f : I → A) (x y : I) : Bool := decide (r (f x) (f y))

def outside (i : I) (H M : I → I → Bool) : Prop := ∀ a b,a≠i → b≠i → M a b=H a b

def restrictAt (i : I) (H : I → I → Bool) (x y : {z : I // z≠i}) := H x.val y.val

private theorem weighted (r : A → A → Prop) [DecidableRel r] (W : (I → I → Bool) → ℕ) :
    (∑ H,(copies H r).card * W H)=∑ f : I → A,if Function.Injective f then W (matrix r f) else 0 := by
  classical
  calc
    _ = ∑ H,∑ f : I → A,if IsCopy H r f then W H else 0 := by
      apply sum_congr rfl
      intro H _
      rw [← sum_filter]
      simp [copies]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      have see (H : I → I → Bool) : IsCopy H r f ↔ Function.Injective f ∧ H=matrix r f := by
        simp only [IsCopy,matrix,funext_iff,eq_comm]
      by_cases inj : Function.Injective f <;> simp [see,inj]

private def append (i : I) (f : {z : I // z≠i} → A) (x : A) (j : I) : A :=
  if h : j=i then x else f ⟨j,h⟩

private def splitAt (i : I) : (I → A) ≃ (({z : I // z≠i} → A) × A) where
  toFun f := (fun y => f y.val,f i)
  invFun z := append i z.1 z.2
  left_inv f := by funext j; by_cases h : j=i <;> simp [append,h]
  right_inv z := by
    obtain ⟨f,x⟩ := z
    apply Prod.ext
    · funext j
      simp [append,j.property]
    · simp [append]

omit [Fintype I] [Fintype A] in
private theorem injective_append (i : I) (f : {z : I // z≠i} → A) (x : A) :
    Function.Injective (append i f x) ↔ Function.Injective f ∧ x∉Set.range f := by
  classical
  constructor
  · intro h
    constructor
    · intro u v eq
      apply Subtype.ext
      apply h
      simpa only [append,dite_eq_right u.property,dite_eq_right v.property] using eq
    · rintro ⟨u,hu⟩
      apply u.property
      apply h
      simp [append,u.property,hu]
  · rintro ⟨inj,out⟩ a b eq
    by_cases ha : a=i <;> by_cases hb : b=i
    · exact ha.trans hb.symm
    · exact False.elim (out ⟨⟨b,hb⟩,by simpa [append,ha,hb] using eq.symm⟩)
    · exact False.elim (out ⟨⟨a,ha⟩,by simpa [append,ha,hb] using eq⟩)
    · exact congrArg Subtype.val (inj (show f ⟨a,ha⟩=f ⟨b,hb⟩ by simpa [append,ha,hb] using eq))

omit [Fintype I] [Fintype A] in
private theorem matrix_append (i : I) (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r]
    (f : {z : I // z≠i} → A) (x : A) :
    outside i H (matrix r (append i f x)) ↔
      ∀ a b,decide (r (f a) (f b))=restrictAt i H a b := by
  constructor
  · intro h a b
    simpa [matrix,append,a.property,b.property,restrictAt] using h a.val b.val a.property b.property
  · intro h a b ha hb
    simpa [matrix,append,ha,hb,restrictAt] using h ⟨a,ha⟩ ⟨b,hb⟩

/-- Every embedding of the smaller pattern has the same number of extensions
when the new row and column of comparison tests have not yet been specified. -/
theorem outside_total (i : I) (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] :
    (∑ M,if outside i H M then (copies M r).card else 0)=
      (copies (restrictAt i H) r).card * (Fintype.card A-Fintype.card {z : I // z≠i}) := by
  classical
  let J := {z : I // z≠i}
  let W (M : I → I → Bool) := if outside i H M then 1 else 0
  have total := weighted r W
  have lhs (M : I → I → Bool) :
      (copies M r).card*W M=(if outside i H M then (copies M r).card else 0) := by
    by_cases h : outside i H M <;> simp [W,h]
  simp only [lhs] at total
  rw [total]
  let V (f : I → A) := if Function.Injective f then W (matrix r f) else 0
  change (∑ f,V f)=_
  have splitSum : (∑ f,V f) = ∑ z : (J → A) × A,V ((splitAt i).symm z) :=
    Fintype.sum_equiv (splitAt i) _ _ (fun f => by simp)
  rw [splitSum,Fintype.sum_prod_type]
  let d := Fintype.card A-Fintype.card J
  have fibre (f : J → A) :
      (∑ x : A,V ((splitAt i).symm (f,x)))=if IsCopy (restrictAt i H) r f then d else 0 := by
    have one (x : A) : V ((splitAt i).symm (f,x))=
        if IsCopy (restrictAt i H) r f ∧ x∉Set.range f then 1 else 0 := by
      change (if Function.Injective (append i f x) then W (matrix r (append i f x)) else 0)=_
      simp only [injective_append,W,matrix_append,IsCopy]
      by_cases h : Function.Injective f <;> by_cases z : x∈Set.range f <;>
        by_cases b : ∀ a b,decide (r (f a) (f b))=restrictAt i H a b <;> simp [h,z,b]
    simp only [one]
    by_cases good : IsCopy (restrictAt i H) r f
    · rw [ite_eq_left good]
      simp only [good,true_and,sum_boole,Nat.cast_id]
      have complement : (univ.filter fun x : A => x∉Set.range f)=(univ.image f)ᶜ := by ext x; simp
      rw [complement,card_compl,card_image_of_injective _ good.1,card_univ]
    · simp [good]
  simp only [fibre]
  rw [← sum_filter]
  simp [copies,d,J]
  left
  apply congrArg Finset.card
  ext f
  simp

#print axioms outside_total

end
end DeckLocal.SeventeenCoverage.Isolates

