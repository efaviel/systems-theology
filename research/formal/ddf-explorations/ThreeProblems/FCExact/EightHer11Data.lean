import FCExact.EightHereditary

import FCExact.Consequences

namespace ThreeProblems.FCExact.Hereditary.L11

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

def inv : Invariant 8 := intersections

def codes : Array Nat := #[13544889893186,14002890972036,14007391320900,14007517281092,14007720835586,14637951164930,14648577359872,14651446307138,14803045187584,14963559104512,15120042295296,15274510123008,15276525486080]

def target : Array (List Nat) := Eight.keep11

theorem facts : ∀ A ∈ Eight.keep10.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L11
