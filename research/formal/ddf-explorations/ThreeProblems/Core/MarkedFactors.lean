import DeckFork.Observations
import DeckLocal.SeparationMoments

/-! Shifted ambient degree factors may be attached to any marked tuple
test, including a non-induced star with freely chosen center. -/

namespace ThreeProblems.Core.MarkedFactors

open DeckFork Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {M J : Type} [Fintype M] [Fintype J]
private def term (n : ℕ) (cut : ℤ) (lo hi eq : Bool) : ℤ :=
  (if lo then 1 else 0)+(if hi then (n:ℤ)+1 else 0)-(if eq then cut else 0)

private theorem sum_term (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) (t : ℤ) :
    (∑ y, term n t (decide (r y x)) (decide (r x y)) (decide (x=y))) =
    DeckLocal.Separation.degreeCode r x-t := by
  classical
  simp only [term,decide_eq_true_eq,sum_sub_distrib,sum_add_distrib]
  have into : (∑ y, if r y x then (1:ℤ) else 0) = (inDeg r x : ℤ) := by simp [inDeg,sum_boole]
  have away : (∑ y, if r x y then (n+1:ℤ) else 0) = (outDeg r x:ℤ)*(n+1) := by
    rw [← sum_filter]
    simp [outDeg]
  rw [into,away]
  simp [DeckLocal.Separation.degreeCode]

private def decorate (G : Probe M) (pick : J → M) (cut : J → ℤ) (n : ℕ) : Probe (M⊕J) :=
  fun E A => (restrictProbe Sum.inl G E A) *
    ∏ j, term n (cut j) (A (.inr j) (.inl (pick j))) (A (.inl (pick j)) (.inr j))
      (E (.inl (pick j)) (.inr j))

omit [Fintype M] in
private theorem at_marks (r : Fin n → Fin n → Prop) [DecidableRel r]
    (G : Probe M) (pick : J → M) (cut : J → ℤ) (a : M → Fin n) :
    rooted r (decorate G pick cut n) a = evalProbe r G a *
      ∏ j, (DeckLocal.Separation.degreeCode r (a (pick j))-cut j) := by
  unfold rooted
  let f (j : J) (y : Fin n) :=
    term n (cut j) (decide (r y (a (pick j)))) (decide (r (a (pick j)) y)) (decide (a (pick j)=y))
  have ev (z : J → Fin n) : evalProbe r (decorate G pick cut n) (Sum.elim a z) =
      evalProbe r G a * ∏ j, f j (z j) := rfl
  simp only [ev,← Finset.mul_sum]
  rw [← Fintype.prod_sum]
  congr 1
  exact Finset.prod_congr rfl (fun j _ => sum_term r _ _)

theorem transfer {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k≤n) (G : Probe M) (pick : J → M) (cut : J → ℤ)
    (budget : Fintype.card M+Fintype.card J≤k) :
    (∑ a, evalProbe r G a * ∏ j, (DeckLocal.Separation.degreeCode r (a (pick j))-cut j)) =
      ∑ a, evalProbe s G a * ∏ j, (DeckLocal.Separation.degreeCode s (a (pick j))-cut j) := by
  have h := observes_of_sameDeck deck kn _ (decorate G pick cut n) (by simpa using budget)
  rw [total_rooted,total_rooted] at h
  simpa only [at_marks] using h

private def gate (I : Type) : Probe (Option I) :=
  fun E A => if (∀ i j : I,E (some i) (some j)=true ↔ i=j) ∧
      (∀ i : I,A (some i) none=true) then 1 else 0

private def coordinates {A B : Type} : (Option A → B) ≃ B × (A → B) where
  toFun f := (f none,fun a => f (some a))
  invFun z := fun x => x.elim z.1 z.2
  left_inv f := by funext x; cases x <;> rfl
  right_inv _ := rfl

@[simp] private theorem coord_none {A B : Type} (p : B × (A → B)) :
    coordinates.symm p none=p.1 := rfl
@[simp] private theorem coord_some {A B : Type} (p : B × (A → B)) (i : A) :
    coordinates.symm p (some i)=p.2 i := rfl

/-- Give each named source a common target. All other comparisons are free. -/
def stars (r : Fin n → Fin n → Prop) [DecidableRel r] (pick : J → M) (cut : J → ℤ) (y : Fin n) : ℤ :=
  ∑ a : M → Fin n, if Function.Injective a ∧ (∀ i, r (a i) y) then
    ∏ j, (DeckLocal.Separation.degreeCode r (a (pick j))-cut j) else 0

private theorem unpack (r : Fin n → Fin n → Prop) [DecidableRel r] (pick : J → M) (cut : J → ℤ) :
    (∑ a, evalProbe r (gate M) a * ∏ j,
        (DeckLocal.Separation.degreeCode r (a (some (pick j)))-cut j)) = ∑ y,stars r pick cut y := by
  classical
  let p (z : Fin n × (M → Fin n)) := evalProbe r (gate M) (coordinates.symm z) *
    ∏ j, (DeckLocal.Separation.degreeCode r (z.2 (pick j))-cut j)
  calc
    _ = ∑ z, p z := Fintype.sum_equiv coordinates _ p (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      simp only [p,gate,evalProbe,coord_some,coord_none]
      split
      · rename_i yes
        have ok : Function.Injective a ∧ ∀ i,r (a i) y := ⟨fun i j eq =>
          (yes.1 i j).mp (decide_eq_true eq),fun i => of_decide_eq_true (yes.2 i)⟩
        simp [ok]
      · rename_i no
        have ok : ¬(Function.Injective a ∧ ∀ i,r (a i) y) := by
          rintro ⟨inj,h⟩
          exact no ⟨fun i j => ⟨fun d => inj (of_decide_eq_true d),fun d =>
            decide_eq_true (congrArg a d)⟩, fun i => decide_eq_true (h i)⟩
        simp [ok]

theorem star_transfer {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k≤n) (pick : J → M) (cut : J → ℤ)
    (budget : 1+Fintype.card M+Fintype.card J ≤ k) :
    ∑ y, stars r pick cut y = ∑ y,stars s pick cut y := by
  rw [← unpack,← unpack]
  convert! transfer deck kn (gate M) (fun j => some (pick j)) cut
    (by simpa [add_comm] using budget) using 2 <;>
    exact congrArg (@Fintype.elems (Option M → Fin n)) (Subsingleton.elim _ _)

#print axioms transfer
#print axioms star_transfer

end
end ThreeProblems.Core.MarkedFactors
