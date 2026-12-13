import FCHeavyAudit.Saturation
import FCStructure.RobustPromotion

namespace FCHeavyAudit.Saturation
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCStructure.RobustLift Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- At four intersecting generators, the sharper saturation estimate depends
on the total point weight, independently of the ground size. -/
theorem promote_four_intersecting {A : Family ι} {w : ι → ℝ} {margin : ℝ}
    (nA : A.card=4) (hit : ∀ E ∈ A, ∀ g ∈ A, ¬Disjoint g E)
    (hw : ∀ x, 0≤w x) (hp : ∃ x, 0<w x) (hm : 0 ≤ margin)
    (rob : Robust A w margin) (triples : ∀ E ∈ A, E.card=3)
    (e : ι ↪ α) (G : Family α) (t : ℕ) (ht : 0<(t:ℝ))
    (budget : 735*(∑ i,w i) ≤ 4*(t:ℝ)*margin)
    (rich : ∀ E ∈ A, t≤(FCAsym.leafSet G (E.map e)).card) :
    ¬PoonenNonFC G := by
  refine promotes_with_penalty (margin:=margin) (k:=(15/4)*(∑ i,w i)) hw hp ?_ triples e G t ht ?_ rich ?_
  · exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => hw i)
  · nlinarith only [budget]
  · intro B stable
    exact ambient_with_penalty (intersecting_budget nA hit hw hm rob) e B stable.1

end FCHeavyAudit.Saturation

#print axioms FCHeavyAudit.Saturation.promote_four_intersecting
