import DeckLocal.ComponentsFifthNormal
import DeckLocal.ComponentsFifthTable

/-! Relate the native multiset of degrees of an explicit fifth-point
model to the numerical attachment table. -/

namespace ThreeProblems.Core.FifthDegreeBridge

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

def rel (i j : Fin 6) (x y : Fin 5) := fifthEdge i j x y=true
instance (i j : Fin 6) : DecidableRel (rel i j) := fun x y => inferInstanceAs (Decidable (fifthEdge i j x y=true))
def valid (i j : Fin 6) : Bool :=
  let x := chainPosition i
  let y := chainPosition j
  !((x.2.2.1 || x.2.2.2) && (y.1 || y.2.1))

def observed (i j : Fin 6) :=
  ((degreeProfile (rel i j)).map (fun d => (8:ℕ)^(5*d.1+d.2))).sum

/-- The native joint degree multiset on a model determines the directed
relation up to isomorphism among all admissible fifth-point models. -/
theorem modeled (i j u v : Fin 6) (ij : valid i j=true) (ji : valid j i=true)
    (uv : valid u v=true) (vu : valid v u=true)
    (same : degreeProfile (rel i j)=degreeProfile (rel u v)) :
    Nonempty (rel i j ≃r rel u v) := by
  apply same_fifth_normal_iso
  have known : observed i j=observed u v := by simp only [observed,same]
  have finite : ∀ i j u v : Fin 6, valid i j=true → valid j i=true → valid u v=true → valid v u=true →
      observed i j=observed u v → canonicalFifth i j=canonicalFifth u v := by decide +kernel
  exact finite i j u v ij ji uv vu known

#print axioms modeled

end ThreeProblems.Core.FifthDegreeBridge
