import FCExact.Lower
import FCExact.EightData

/-! Stable union-closed tests witnessing deficiency of every retained
eleven-block representative on eight points. -/

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def row0 : List Nat := [15,46,209,210,212,216,225,226,228,232,240]

private def centers0 : Array (List Nat) := #[
  [15,209,225], [15,46,210,226], [15,46,212,228], [15,46,216,232], [208], [46,224], [208,224], [208,224]]

private theorem bad0 : HasDeficientExtension (unpack 8 row0) := by
  apply deficient_of_basis _ (fun i : Fin 8 => unpack 8 ((centers0[i.val]?).getD []))
    (fun i => (([2656,10864,10864,10864,31689,38544,86933,86933] : List Nat)[i.val]?).getD 0)
  · decide +kernel
  · decide +kernel

private def row1 : List Nat := [201,202,204,209,210,212,225,226,228,232,240]

private def centers1 : Array (List Nat) := #[
  [201,209,225], [202,210,226], [204,212,228], [201,202,204,232], [209,210,212,240], [224], [200,208,224], [200,208,224]]

private theorem bad1 : HasDeficientExtension (unpack 8 row1) := by
  apply deficient_of_basis _ (fun i : Fin 8 => unpack 8 ((centers1[i.val]?).getD []))
    (fun i => (([24,24,24,592,592,629,3606,3606] : List Nat)[i.val]?).getD 0)
  · decide +kernel
  · decide +kernel

private def row2 : List Nat := [202,204,209,210,212,216,225,226,228,232,240]

private def centers2 : Array (List Nat) := #[
  [209,225], [202,210,226], [204,212,228], [202,204,216,232], [208], [224], [202,204,208,224], [202,204,208,224]]

private theorem bad2 : HasDeficientExtension (unpack 8 row2) := by
  apply deficient_of_basis _ (fun i : Fin 8 => unpack 8 ((centers2[i.val]?).getD []))
    (fun i => (([52,5980,5980,17606,29956,29956,139345,139345] : List Nat)[i.val]?).getD 0)
  · decide +kernel
  · decide +kernel

theorem all_eleven_deficient : ∀ r ∈ keep11.toList, HasDeficientExtension (unpack 8 r) := by
  have rows : keep11.toList = [row0,row1,row2] := by decide +kernel
  intro r hr
  have cases : r = row0 ∨ r = row1 ∨ r = row2 := by simpa [rows] using hr
  rcases cases with rfl | rfl | rfl
  · exact bad0
  · exact bad1
  · exact bad2

theorem eleven_iff (cover : Covers 8 11 keep11.toList) {H : Family (Fin 8)}
    (uniform : FourUniform H) (size : H.card = 11) :
    HasDeficientExtension H ↔ Covered H keep11.toList := by
  refine ⟨cover H uniform size, ?_⟩
  rintro ⟨r,hr,e,he⟩
  have bad : HasDeficientExtension (rename e H) := he.symm ▸ all_eleven_deficient r hr
  have b := deficient_rename e.symm bad
  simpa [rename_trans] using b

#print axioms all_eleven_deficient
#print axioms eleven_iff

end ThreeProblems.FCExact.Eight

