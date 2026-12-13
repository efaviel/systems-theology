import FCExact.EightHereditary

import FCExact.Consequences

import FCExact.WideFast

import FCExact.WeakBoundData

namespace ThreeProblems.FCExact.Weak.L14

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

def inv : Invariant 8 := quickSpectrum

def codes : Array Nat := #[21162218225664]

def target : Array (List Nat) := Weak.layer14

theorem facts : ∀ A ∈ Weak.layer13.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

end ThreeProblems.FCExact.Weak.L14
