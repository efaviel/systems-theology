import Core.DistinctReconstruct

/-! The exact worst subset cost in the distinct-row reconstruction
argument, including all orders and both parities. -/

namespace ThreeProblems.Core.DistinctRows

open SmallSource
open DeckLocal.Separation (degreeCode)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

def cardBudget (p : ℕ) := max (2*p+1) (1+(p+1)^2/4)

private theorem rectangle (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)-(b:ℤ))]

theorem subset_cost (p t : ℕ) (ht : t ≤ p) :
    1+t+t*(p-t) ≤ 1+(p+1)^2/4 := by
  let b := p+1-t
  have sum : t+b=p+1 := by dsimp [b]; omega
  have factor : b=p-t+1 := by dsimp [b]; omega
  have bound : t*b ≤ (p+1)^2/4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr
    have rect := rectangle t b
    rw [sum] at rect
    simpa only [mul_comm, mul_assoc, mul_left_comm] using rect
  rw [factor,Nat.mul_add,Nat.mul_one] at bound
  omega

/-- The bound on the unordered star tests is attained at a middle subset. -/
theorem exact_subset_cost (p : ℕ) :
    ∃ t ≤ p,1+t+t*(p-t)=1+(p+1)^2/4 := by
  let u := p/2
  have split : p=2*u ∨ p=2*u+1 := by dsimp [u]; omega
  rcases split with even|odd
  · refine ⟨u,by omega,?_⟩
    have v : p-u=u := by omega
    have sq : (p+1)^2=4*(u+u*u)+1 := by rw [even]; ring
    rw [v,sq]
    omega
  · refine ⟨u+1,by omega,?_⟩
    have v : p-(u+1)=u := by omega
    have sq : (p+1)^2=4*((u+1)+(u+1)*u) := by rw [odd]; ring
    rw [v,sq]
    omega

theorem reconstruct_at_budget {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (cap : k ≤ n) (degrees : degreeProfile r=degreeProfile s)
    (unique : Function.Injective (fun i : ↥(active r) => degreeCode r i.1))
    (budget : cardBudget (active r).card ≤ k) :
    ∃ g : Fin n ≃ Fin n,∀ x y,r x y ↔ s (g x) (g y) := by
  apply reconstruct deck cap degrees unique ((le_max_left _ _).trans budget)
  intro t ht
  exact (subset_cost _ _ ht).trans ((le_max_right _ _).trans budget)

#print axioms exact_subset_cost
#print axioms reconstruct_at_budget

end
end ThreeProblems.Core.DistinctRows
