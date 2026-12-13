import FCCorePerm.Fields
import FCCorePerm.Search
import FCNineCover.DoubleData

/-! Completeness of the finite test for two seven-point cores and their table of moves. -/

namespace ThreeProblems.FCCorePerm

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCNineCover

def pairCheck (a b : List Nat) (same : Bool) (group : Array Nat) : Bool :=
  if a.length ≠ b.length ∨ degreeCode 7 a ≠ degreeCode 7 b then true else
    walk (rowDegree b) (colors a) (List.range 7) 0 fun ds rank =>
      let w := pack ds
      if blocksFit a b w then same && atRank group w rank else true

theorem pairCheck_sound {a b : List Nat} {same : Bool} {group : Array Nat}
    (ga : Good 7 a) (gb : Good 7 b) (p : Equiv.Perm (Fin 7))
    (iso : rename p (unpack 7 a) = unpack 7 b) (ok : pairCheck a b same group) :
    same = true ∧ ∃ w∈group, ∃ hv : valid 7 w, permutation hv = p := by
  have sizes : a.length=b.length := by
    rw [←good_card ga,←good_card gb,←iso]
    simp [rename]
  have degrees := (degreeInvariant 7).agrees ga gb ⟨p,iso⟩
  change degreeCode 7 a = degreeCode 7 b at degrees
  rw [pairCheck,ite_eq_right (by simp [sizes,degrees]),colors_of_iso ga gb p iso] at ok
  obtain ⟨rank,finish⟩ := walk_sound _ (digits p) _ _ _ (digits_perm p) ok
  have actual := blocksFit_of_iso ga p iso
  change (if blocksFit a b (pack (digits p)) then same && atRank group (pack (digits p)) rank
    else true) = true at finish
  rw [ite_eq_left actual] at finish
  obtain ⟨eqv,present⟩ := Bool.and_eq_true_iff.mp finish
  exact ⟨eqv,_,atRank_mem present,valid_digits p,permutation_digits p⟩

open ThreeProblems.FCNineCover.Double

def coreAt (i : Nat) : List Nat := cores[i]?.getD []

def rowOK (i : Nat) : Bool :=
  (List.range cores.size).all fun j =>
    pairCheck (coreAt i) (coreAt j) (i == j) (groups[i]?.getD #[])

def pageOK (lo count : Nat) : Bool := (List.range count).all fun j => rowOK (lo+j)

end ThreeProblems.FCCorePerm
