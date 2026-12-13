import FastQuotient.Weights
import DeckLocal.HeightNine

/-! Weighted quotient formulas for marked edge moments. -/

namespace FastQuotient
open Finset DeckLocal.RigidCore
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {n k : ℕ}

def weightedOut (H : I → I → Prop) (w : I → ℕ) (u : I) : ℕ :=
  ∑ j, if H u j then w j else 0

def weightedIn (H : I → I → Prop) (w : I → ℕ) (v : I) : ℕ :=
  ∑ i, if H i v then w i else 0

def weightedMoment (H : I → I → Prop) (w : I → ℕ) (p q : ℕ) : ℕ :=
  ∑ i, ∑ j, if H i j then w i*w j*(weightedOut H w i)^p*(weightedIn H w j)^q else 0

def endpointMoment (r : Fin n → Fin n → Prop) [DecidableRel r] (p q : ℕ) : ℕ :=
  ∑ i, ∑ j, if r i j then (outDeg r i)^p * (inDeg r j)^q else 0

theorem fiber_sum (c : Fin n → I) (F : I → ℕ) :
    (∑ x, F (c x)) = ∑ i, fiberSize c i * F i := by
  rw [← (Equiv.sigmaFiberEquiv c).sum_comp (fun x => F (c x))]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  have inside (x : {x // c x = i}) : c x.val = i := x.property
  change (∑ x : {x // c x = i}, F (c x.val)) = _
  simp [inside,fiberSize,Nat.card_eq_fintype_card]

theorem model_degree {r : Fin n → Fin n → Prop} [DecidableRel r] {H : I → I → Prop}
    (c : Fin n → I) (pr : ∀ x y, r x y ↔ H (c x) (c y)) (x : Fin n) :
    outDeg r x = weightedOut H (fiberSize c) (c x) ∧ inDeg r x = weightedIn H (fiberSize c) (c x) := by
  have out := fiber_sum c (fun j => if H (c x) j then 1 else 0)
  have inc := fiber_sum c (fun i => if H i (c x) then 1 else 0)
  constructor
  · rw [outDeg,card_filter]
    simp only [pr] at *
    simpa [weightedOut,mul_ite] using out
  · rw [inDeg,card_filter]
    simp only [pr] at *
    simpa [weightedIn,mul_ite] using inc

theorem model_moment {r : Fin n → Fin n → Prop} [DecidableRel r] {H : I → I → Prop}
    (c : Fin n → I) (pr : ∀ x y, r x y ↔ H (c x) (c y)) (p q : ℕ) :
    endpointMoment r p q = weightedMoment H (fiberSize c) p q := by
  let F := fun i j => if H i j then
    (weightedOut H (fiberSize c) i)^p * (weightedIn H (fiberSize c) j)^q else 0
  have reduce : endpointMoment r p q = ∑ x, ∑ y, F (c x) (c y) := by
    unfold endpointMoment
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp only [F,pr,(model_degree c pr x).1,(model_degree c pr y).2]
  rw [reduce]
  simp only [fiber_sum c]
  rw [fiber_sum c (fun i => ∑ j, fiberSize c j * F i j)]
  unfold weightedMoment
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : H i j <;> simp [F,h]; ring

private def Lcut : DeckLocal.Height.Cut := ⟨0,1,0,0,0⟩
private def Rcut : DeckLocal.Height.Cut := ⟨0,0,0,0,1⟩

theorem endpointMoment_eq {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hn : k ≤ n) (p q : ℕ) (room : p+q+2 ≤ k) :
    endpointMoment r p q = endpointMoment s p q := by
  let F : Fin p ⊕ Fin q → DeckLocal.Height.Cut := Sum.elim (fun _ => Lcut) (fun _ => Rcut)
  let cuts := F ∘ finSumFinEquiv.symm
  have eval (u : Fin n → Fin n → Prop) [DecidableRel u] (x y : Fin n) :
      DeckLocal.Height.weight cuts (DeckLocal.Height.label u x) (DeckLocal.Height.label u y) =
      (outDeg u x : ℤ)^p * (inDeg u y : ℤ)^q := by
    unfold DeckLocal.Height.weight
    rw [← finSumFinEquiv.prod_comp (fun i => (cuts i).eval (DeckLocal.Height.label u x) (DeckLocal.Height.label u y))]
    simp [cuts,F,Fintype.prod_sum_type,Lcut,Rcut,DeckLocal.Height.Cut.eval,DeckLocal.Height.label]
  have he := DeckLocal.Height.momentData_of_sameDeck deck hn (by omega) (p+q) room cuts
  simp only [DeckLocal.Height.edgeMoment,eval] at he
  unfold endpointMoment
  exact_mod_cast he

theorem weightedMoment_eq {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hn : k ≤ n) {H : I → I → Prop} (cr cs : Fin n → I)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (p q : ℕ) (room : p+q+2 ≤ k) :
    weightedMoment H (fiberSize cr) p q = weightedMoment H (fiberSize cs) p q :=
  (model_moment cr pr p q).symm.trans ((endpointMoment_eq deck hn p q room).trans (model_moment cs ps p q))

end
end FastQuotient

