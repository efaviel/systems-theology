import DeckLocal.SeventeenDisconnectedRoot
import DeckLocal.SeventeenDisconnectedSwitch
import Mathlib.Algebra.Polynomial.Roots

/-! The full DDF antichain profile separates the two boundary attachments
over arbitrary nine-event cores. -/

namespace DeckLocal.Seventeen.Switch

open Finset Polynomial
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

theorem joined_polynomial {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop) [DecidableRel r] (sw : Bool) :
    antiPoly (joined r sw)=(1+3*X+X^2)^2+(antiPoly r-1)*(if sw then (1+2*X)^2 else 1+4*X+4*X^2+X^3) := by
  apply Polynomial.funext
  intro z
  rw [antiPoly_eval,joined_formula,(boundary_values sw z).1,(boundary_values sw z).2]
  cases sw <;> simp [antiPoly_eval]

theorem different_histograms (P Q : CausalSet (Fin 9)) [DecidableRel P.before] [DecidableRel Q.before] :
    ∃ j,antichainHistogram (joined P.before false) j≠antichainHistogram (joined Q.before true) j := by
  classical
  by_contra! all
  have same : antiPoly (joined P.before false)=antiPoly (joined Q.before true) := by simp [antiPoly,all]
  rw [joined_polynomial,joined_polynomial] at same
  exact no_switched_polynomial P (antiPoly Q.before) (add_left_cancel same)

#print axioms joined_polynomial
#print axioms different_histograms

end DeckLocal.Seventeen.Switch
