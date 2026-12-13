import FCExact.EightHereditary

import FCExact.Consequences

import FCExact.WideFast

import FCExact.WeakBoundData

import FCBulk.EightLargest

namespace ThreeProblems.FCExact.Weak.L12

open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue

set_option maxRecDepth 131072

set_option maxHeartbeats 0

def inv : Invariant 8 := quickSpectrum

def codes : Array Nat := #[15053156706570,15891937291204,16381786272258,16697866059776,16699881422848,16858510000128,16860525363200,17019153940480,17021169303552,17177782517760]

def target : Array (List Nat) := Weak.layer12 ++ #[_root_.FCBulk.Checked1283.generators]

theorem facts : ∀ A ∈ Weak.layer11.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=
  facts_of_check (by decide +kernel)

end ThreeProblems.FCExact.Weak.L12
