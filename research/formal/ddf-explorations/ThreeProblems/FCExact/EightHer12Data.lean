import FCExact.EightHereditary

import FCExact.Consequences

import FCBulk.EightLargest

namespace ThreeProblems.FCExact.Hereditary.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

def inv : Invariant 8 := degreeInvariant 8

def codes : Array Nat := #[70369854652416,72057594073677824,72057594106151936]

def target : Array (List Nat) := Eight.keep12 ++ #[_root_.FCBulk.Checked1283.generators]

theorem facts : ∀ A ∈ Eight.keep11.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

end ThreeProblems.FCExact.Hereditary.L12
