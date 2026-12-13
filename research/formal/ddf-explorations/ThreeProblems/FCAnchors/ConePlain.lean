import FCAnchors.Cone

/-! A direct finite evaluator for homogeneous union certificates. -/

namespace ThreeProblems.FCAnchors.UnionCone.Plain

open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def check (n : Nat) (A w : List Nat) (ts : List Term) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    ts.all (legal n A) &&
    (List.range (2^n)).all (fun i => coefficient ts i == maskScore n w i)

theorem forces {n : Nat} {A w : List Nat} {ts : List Term}
    (ok : check n A w ts = true) : ¬HasDeficientExtension (maskFamily n A) := by
  obtain ⟨⟨hw,ht⟩,hc⟩ : ((∃ i < n, 0 < pointWeight w i) ∧
      (∀ t ∈ ts, legal n A t = true)) ∧ ∀ i < 2^n, coefficient ts i = maskScore n w i := by
    simpa [check,List.any_eq_true,List.all_eq_true] using ok
  exact positive hw ht hc

#print axioms forces

end ThreeProblems.FCAnchors.UnionCone.Plain

