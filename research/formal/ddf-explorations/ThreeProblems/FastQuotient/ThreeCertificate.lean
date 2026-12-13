import FastQuotient.ThreeCasesOne
import FastQuotient.ThreeCasesThree
import FastQuotient.ThreeCasesSeven

namespace FastQuotient.Three

/-- All positive assignments of total fifteen on the three explicit incidence
matrices are separated by the six arithmetic measurements. -/
theorem three_certificates {m u v : ℕ} (hm : m=1 ∨ m=3 ∨ m=7)
    (hu : u ∈ codes 9 6) (hv : v ∈ codes 9 6) (same : data m u = data m v) :
    canonical m u = canonical m v := by
  rcases hm with rfl|rfl|rfl
  · exact checks_sound validOne hu hv same
  · exact checks_sound validThree hu hv same
  · exact checks_sound validSeven hu hv same

#print axioms three_certificates

end FastQuotient.Three

