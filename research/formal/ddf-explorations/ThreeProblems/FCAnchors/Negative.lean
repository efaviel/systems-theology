import FCDual.SingleCoordinate
import FCDual.Masks

/-! Exact deficient witnesses for the four non-FC fourteen-block anchor families. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests (g : List ℕ) (extra : List (List ℕ)) (i : Fin 9) : Family (Fin 9) :=
  canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i

private theorem from_tests (g : List ℕ) (extra : List (List ℕ)) (m : List ℕ)
    (h : ∀ j : Fin 9, ∑ i : Fin 9, ((m[i.val]?.getD 0 : ℕ) : ℤ) * frequencyRow (tests g extra i) j < 0) :
    HasDeficientExtension (maskFamily 9 g) := by
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  apply strict_multiplier_excludes_poonen_weight _ _ _ _ h
  intro i
  have ht := stable_canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i
  exact ⟨ht.1, fun b hb a ha => ht.2 b hb a (Finset.mem_union_left _ ha)⟩

def anchor22 : List ℕ := [27, 29, 30, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480]
private def extra22 : List (List ℕ) := [[], [], [], [], [], [416], [448], [416], [416]]
private def multiplier22 : List ℕ := [2, 2, 2, 4, 4, 13, 12, 33, 33]

theorem deficient22 : HasDeficientExtension (maskFamily 9 anchor22) :=
  from_tests anchor22 extra22 multiplier22 (by decide +kernel)

def anchor56 : List ℕ := [30, 46, 54, 58, 389, 393, 401, 417, 449, 450, 452, 456, 464, 480]
private def extra56 : List (List ℕ) := [[385], [], [], [], [], [], [448], [385, 448], [385, 448]]
private def multiplier56 : List ℕ := [25, 9, 6, 6, 6, 6, 26, 69, 69]

theorem deficient56 : HasDeficientExtension (maskFamily 9 anchor56) :=
  from_tests anchor56 extra56 multiplier56 (by decide +kernel)

def anchor187 : List ℕ := [77, 85, 89, 92, 390, 394, 402, 417, 418, 420, 424, 432, 450, 480]
private def extra187 : List (List ℕ) := [[], [386], [], [], [], [416], [], [386, 416], [386, 416]]
private def multiplier187 : List ℕ := [6, 26, 6, 6, 6, 27, 9, 71, 71]

theorem deficient187 : HasDeficientExtension (maskFamily 9 anchor187) :=
  from_tests anchor187 extra187 multiplier187 (by decide +kernel)

def anchor215 : List ℕ := [92, 108, 116, 120, 389, 390, 393, 394, 401, 402, 417, 418, 449, 450]
private def extra215 : List (List ℕ) := [[385], [386], [], [], [], [], [], [385, 386], [385, 386]]
private def multiplier215 : List ℕ := [28, 28, 6, 6, 6, 6, 9, 75, 75]

theorem deficient215 : HasDeficientExtension (maskFamily 9 anchor215) :=
  from_tests anchor215 extra215 multiplier215 (by decide +kernel)

#print axioms deficient22
#print axioms deficient56
#print axioms deficient187
#print axioms deficient215

end ThreeProblems.FCAnchors
