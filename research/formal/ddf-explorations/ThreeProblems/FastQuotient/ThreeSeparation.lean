import FastQuotient.ThreeShape
import FastQuotient.ThreeCertificate

namespace FastQuotient.Three
open Finset

/-- Equality of the six explicit class measurements gives an actual
automorphism simultaneously aligning all nine vertex multiplicities. -/
theorem weights_align {m : ℕ} (hm : listed m) (wr ws : V → ℕ)
    (pr : ∀ i, 0 < wr i) (ps : ∀ i, 0 < ws i) (sr : (∑ i, wr i)=15) (ss : (∑ i, ws i)=15)
    (measure : data m (encode wr) = data m (encode ws)) :
    ∃ g : edge m ≃r edge m, ∀ i, wr i = ws (g i) := by
  obtain ⟨lr,ur⟩ := encode_valid wr pr sr
  obtain ⟨ls,us⟩ := encode_valid ws ps ss
  have code := three_certificates hm lr ls measure
  obtain ⟨a,ha⟩ := auto_to_canonical hm (encode wr)
  obtain ⟨b,hb⟩ := auto_to_canonical hm (encode ws)
  refine ⟨a.symm.trans b,?_⟩
  intro i
  have lhs := ha (a.symm i)
  have rhs := hb (a.symm i)
  rw [code,ur,a.apply_symm_apply] at lhs
  rw [us] at rhs
  exact lhs.symm.trans rhs

#print axioms weights_align

end FastQuotient.Three

