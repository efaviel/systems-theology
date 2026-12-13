import FCExact.EightHereditary
import FCExact.BulkProgram
import FCNineCover.LaneData

/-! The packed nine-point intersection sum also evaluates eight-point inputs. -/

namespace ThreeProblems.FCExact.Weak

open ThreeProblems.FCNineCover ThreeProblems.FCExact.Hereditary ThreeProblems.FCExact.BulkBits

def spectrum (A : List Nat) : Nat :=
  if A.length≤16 && A.all isFour then
    withNat (A.map column9).sum fun value => laneScore blockRank value A
  else intersectionCode nineWeight A

theorem spectrum_eq (A : List Nat) : spectrum A = intersections.value A := by
  change spectrum A = intersectionCode nineWeight A
  rw [←packed_correct]
  simp only [spectrum,packedIntersection,withNat_eq]

def quickSpectrum : Invariant 8 where
  value := spectrum
  agrees := by
    intro A B ha hb e
    rw [spectrum_eq,spectrum_eq,intersections.agrees ha hb e]

def quickRefine (deepKeys pairKeys : List Nat) : Invariant 8 where
  value A := withNat (spectrum A) fun k =>
    if pairKeys.contains k then (pairs 8).value A + 2^70 * deep.value A
    else if deepKeys.contains k then deep.value A else k
  agrees := by
    intro A B ha hb e
    simp only [withNat_eq,spectrum_eq,intersections.agrees ha hb e,deep.agrees ha hb e,(pairs 8).agrees ha hb e]

#print axioms quickRefine

end ThreeProblems.FCExact.Weak
