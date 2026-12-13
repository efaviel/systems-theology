import DeckLocal.SeventeenCoverageHalfProfile

/-! Two ranked middle points, each missing one vertex on each flank.
When both missing pairs are distinct, exchanging the middles fixes each of
the two optional edges and reverses the entire order. -/

namespace DeckLocal.SeventeenCoverage.Holes

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

abbrev V (A : Type) := A ⊕ (Bool ⊕ A)

abbrev low {A : Type} (x : A) : V A := Sum.inl x
abbrev mid {A : Type} (b : Bool) : V A := Sum.inr (Sum.inl b)
abbrev top {A : Type} (x : A) : V A := Sum.inr (Sum.inr x)

def shape {A : Type} (L R : Bool → A) (E : A → A → Prop) : V A → V A → Prop
  | .inl x,.inr (.inl b) => x≠L b
  | .inr (.inl b),.inr (.inr y) => y≠R b
  | .inl x,.inr (.inr y) => E x y
  | _,_ => False

def Forced {A : Type} (L R : Bool → A) (E : A → A → Prop) :=
  ∀ x y b,x≠L b → y≠R b → E x y

private def reflect {A : Type} (e : Equiv.Perm A) (w : Equiv.Perm Bool) : Equiv.Perm (V A) where
  toFun
    | .inl x => top (e x)
    | .inr (.inl b) => mid (w b)
    | .inr (.inr y) => low (e.symm y)
  invFun
    | .inl x => top (e x)
    | .inr (.inl b) => mid (w.symm b)
    | .inr (.inr y) => low (e.symm y)
  left_inv x := by rcases x with x|b|y <;> simp
  right_inv x := by rcases x with x|b|y <;> simp

theorem reverses {A : Type} {L R : Bool → A} {E : A → A → Prop} (e : Equiv.Perm A) (w : Equiv.Perm Bool)
    (invol : ∀ b,w (w b)=b) (align : ∀ b,e (L b)=R (w b))
    (reflE : ∀ x z,E x (e z) ↔ E z (e x)) :
    Nonempty (shape L R E ≃r flipRel (shape L R E)) := by
  refine ⟨⟨reflect e w,?_⟩⟩
  intro x y
  rcases x with x|b|x <;> rcases y with y|c|y <;> simp only [reflect,Equiv.coe_fn_mk,flipRel,shape]
  · rw [←align c]
    exact not_congr e.injective.eq_iff
  · simpa using reflE (e.symm y) x
  · have h : e (L (w b))=R b := (align (w b)).trans (congrArg R (invol b))
    rw [←h]
    exact not_congr e.symm_apply_eq

/-- Holds on flanks of arbitrary common size. The optional low/high
comparisons can be chosen independently. -/
theorem distinct {A : Type} [Fintype A] {L R : Bool → A} {E : A → A → Prop}
    (lo : Function.Injective L) (hi : Function.Injective R) (force : Forced L R E) :
    Nonempty (shape L R E ≃r flipRel (shape L R E)) := by
  let w : Equiv.Perm Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩
  obtain ⟨e,align⟩ := Equiv.Perm.exists_extending_pair L (fun b => R (w b)) lo (hi.comp w.injective)
  apply reverses e w (fun b => Bool.not_not b) align
  have diff : L false≠L true := fun h => Bool.false_ne_true (lo h)
  have full (x z : A) (xz : x≠z) : E x (e z) := by
    have opts : (x≠L false ∧ z≠L true) ∨ (x≠L true ∧ z≠L false) := by
      by_cases a : x=L false <;> by_cases b : z=L true <;> grind
    rcases opts with o|o
    · apply force _ _ false o.1
      change e z≠R (w true)
      rw [←align true]
      exact fun h => o.2 (e.injective h)
    · apply force _ _ true o.1
      change e z≠R (w false)
      rw [←align false]
      exact fun h => o.2 (e.injective h)
  intro x z
  by_cases eq : x=z
  · rw [eq]
  · exact iff_of_true (full _ _ eq) (full _ _ (Ne.symm eq))

#print axioms distinct
end
end DeckLocal.SeventeenCoverage.Holes

