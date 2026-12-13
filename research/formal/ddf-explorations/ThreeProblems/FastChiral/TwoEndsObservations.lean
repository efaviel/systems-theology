import DeckLocal.CardCount
import Mathlib.Tactic

namespace FastChiral.TwoEnds

open Finset
open scoped Classical
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

noncomputable section

variable {V W : Type} [Fintype V] [Fintype W]

abbrev Weight (I : Type) := (I → I → Bool) → (I → I → Bool) → Nat

def total {I : Type} [Fintype I] (f : Weight I) (r : V → V → Prop) [DecidableRel r] : Nat :=
  ∑ z : I → V, f (fun i j => decide (z i=z j)) (fun i j => decide (r (z i) (z j)))

def Observes (k : Nat) (r : V → V → Prop) (s : W → W → Prop) [DecidableRel r] [DecidableRel s] : Prop :=
  ∀ {I : Type} [Fintype I], Fintype.card I≤k → ∀ f : Weight I,total f r=total f s

theorem totalIso {I : Type} [Fintype I] (f : Weight I) {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : total f r = total f s := by
  classical
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl I) e.toEquiv)
  intro t
  apply congrArg₂ f
  · funext i j
    exact decide_eq_decide.mpr e.injective.eq_iff.symm
  · funext i j
    exact decide_eq_decide.mpr e.map_rel_iff.symm

theorem observesPresented {n k : Nat} {r s : Fin n → Fin n → Prop} {u : V → V → Prop}
    {v : W → W → Prop} [DecidableRel r] [DecidableRel s] [DecidableRel u] [DecidableRel v]
    (h : SameDeck r s k) (kn : k≤n) (l : r ≃r u) (t : s ≃r v) : Observes k u v := by
  intro I _ size f
  have eq : total f r = total f s := by
    unfold total
    convert! DeckLocal.allMapWeight_eq h kn f size using 1 <;> congr!
  exact (totalIso f l).symm.trans (eq.trans (totalIso f t))

private theorem project {I Z : Type} [Fintype I] [Fintype Z] (f : Weight I)
    (r : V → V → Prop) [DecidableRel r] (e : (I → V) ≃ Z) (g : Z → Nat)
    (h : ∀ x,f (fun i j => decide (x i=x j)) (fun i j => decide (r (x i) (x j)))=g (e x)) :
    total f r=∑ z,g z := by
  unfold total
  exact Fintype.sum_equiv e _ _ h

def edge (r : V → V → Prop) [DecidableRel r] (a b : V) : Nat := if r a b then 1 else 0

def degree (r : V → V → Prop) [DecidableRel r] (a : V) : Nat := ∑ b,edge r a b

def paths (r : V → V → Prop) [DecidableRel r] (x y z : V) : Nat :=
  ∑ m,edge r x m * edge r m y * edge r m z

def joint (r : V → V → Prop) [DecidableRel r] [DecidableEq V] (a b : Nat) : Nat :=
  ∑ x, ∑ y, ∑ z,if y=z then 0 else (paths r x y z)^a * (degree r x)^b

private abbrev Idx (a b : Nat) := Fin 3 ⊕ (Fin a ⊕ Fin b)

private def bit (v : Bool) : Nat := if v then 1 else 0

private def test (a b : Nat) : Weight (Idx a b) := fun E A =>
  if E (.inl 1) (.inl 2) then 0 else
    (∏ i : Fin a,bit (A (.inl 0) (.inr (.inl i))) *
      bit (A (.inr (.inl i)) (.inl 1)) * bit (A (.inr (.inl i)) (.inl 2))) *
    (∏ i : Fin b,bit (A (.inl 0) (.inr (.inr i))))

private def parts (a b : Nat) : (Idx a b → V) ≃ V × V × V × (Fin a → V) × (Fin b → V) where
  toFun f := (f (.inl 0),f (.inl 1),f (.inl 2),f ∘ Sum.inr ∘ Sum.inl,f ∘ Sum.inr ∘ Sum.inr)
  invFun p := Sum.elim ![p.1,p.2.1,p.2.2.1] (Sum.elim p.2.2.2.1 p.2.2.2.2)
  left_inv f := by
    funext i
    rcases i with i|(i|i)
    · fin_cases i <;> rfl
    · rfl
    · rfl
  right_inv p := by rcases p with ⟨_,_,_,_,_⟩; rfl

private theorem joint_eq (r : V → V → Prop) [DecidableRel r] [DecidableEq V] (a b : Nat) :
    total (test a b) r = joint r a b := by
  let term := fun p : V × V × V × (Fin a → V) × (Fin b → V) =>
    if p.2.1=p.2.2.1 then 0 else
      (∏ i,edge r p.1 (p.2.2.2.1 i) * edge r (p.2.2.2.1 i) p.2.1 * edge r (p.2.2.2.1 i) p.2.2.1) *
      (∏ i,edge r p.1 (p.2.2.2.2 i))
  calc
    _ = ∑ p, term p := project _ _ (parts a b) _ (fun f => by
      simp [parts,term,test,bit,edge,Function.comp_def])
    _ = _ := by
      simp only [joint,Fintype.sum_prod_type,term]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      by_cases yz : y=z
      · simp [yz]
      · simp only [ite_eq_right yz,← mul_sum,← sum_mul]
        exact congrArg₂ (fun l h : Nat => l*h)
          (Fintype.sum_pow (fun m : V => edge r x m * edge r m y * edge r m z) a).symm
          (Fintype.sum_pow (edge r x) b).symm

theorem joint_agrees {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] [DecidableEq V] [DecidableEq W]
    {k a b : Nat} (h : Observes k r s) (fit : 3+a+b≤k) : joint r a b=joint s a b := by
  apply (joint_eq r a b).symm.trans
  apply Eq.trans _ (joint_eq s a b)
  apply h
  simpa [Idx,Nat.add_assoc] using fit

def stars (r : V → V → Prop) [DecidableRel r] (k : Nat) : Nat :=
  ∑ x,(degree r x)^k

private def starTest (k : Nat) : Weight (Unit ⊕ Fin k) := fun _ A =>
  ∏ i : Fin k, bit (A (.inl ()) (.inr i))

private def starParts (k : Nat) : (Unit ⊕ Fin k → V) ≃ V × (Fin k → V) where
  toFun f := (f (.inl ()),f ∘ Sum.inr)
  invFun p := Sum.elim (fun _ => p.1) p.2
  left_inv f := by funext i; rcases i with ⟨⟩|i <;> rfl
  right_inv p := by rcases p with ⟨_,_⟩; rfl

private theorem stars_eq (r : V → V → Prop) [DecidableRel r] (k : Nat) :
    total (starTest k) r=stars r k := by
  calc
    _ = ∑ p : V × (Fin k → V), ∏ i, edge r p.1 (p.2 i) :=
      project _ _ (starParts k) _ (fun f => by
        simp [starParts,starTest,bit,edge]
        congr!)
    _ = _ := by simp only [stars,Fintype.sum_prod_type,degree,Fintype.sum_pow]

theorem stars_agree {r : V → V → Prop} {s : W → W → Prop} [DecidableRel r] [DecidableRel s]
    {k d : Nat} (h : Observes k r s) (fit : 1+d≤k) : stars r d=stars s d := by
  apply (stars_eq r d).symm.trans
  apply Eq.trans _ (stars_eq s d)
  apply h
  simpa using fit

#print axioms joint_agrees
#print axioms stars_agree

end

end FastChiral.TwoEnds
