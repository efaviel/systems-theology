import FCExact.EightHereditary

import FCExact.Consequences

import FCExact.WideFast

import FCExact.WeakBoundData

namespace ThreeProblems.FCExact.Weak.L13

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

def inv : Invariant 8 := quickSpectrum

def codes : Array Nat := #[16760523967500,18759121108992,18923925798912,19086715125760]

def target : Array (List Nat) := Weak.layer13

theorem facts : ∀ A ∈ Weak.layer12.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

end ThreeProblems.FCExact.Weak.L13
