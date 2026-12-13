import FCExact.Catalogue

/-! The nine-point part of the checked thirty-four-block obstruction. -/

namespace ThreeProblems.FCExact

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def oldNine : Family (Fin 9) :=
  maskFamily 9 [71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]

/-- The four new labels occupy the first four positions in the recurrence. -/
def oldNineLabels : Fin 9 ↪ Fin 13 where
  toFun i := ⟨4+i.val, by omega⟩
  inj' := by intro i j h; apply Fin.ext; have hj := congrArg Fin.val h; change 4+i.val=4+j.val at hj; omega

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem nine_deficient : HasDeficientExtension oldNine := by
  have large : HasDeficientExtension blocks13 := by
    rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
    exact frankl_n13_34blocks_nonFC_certified.2.2.2.2.2.2.2
  apply pullback_deficient oldNineLabels _ large
  decide +kernel

theorem nine_lower : 16 ≤ fcFour 9 := by
  have hsize : oldNine.card = 15 := by decide +kernel
  have hunif : FourUniform oldNine := by unfold FourUniform; decide +kernel
  by_contra h
  have le : fcFour 9 ≤ 15 := by omega
  exact (fc_four_forcing_threshold 9 15).mp le oldNine hunif hsize.ge nine_deficient

#print axioms nine_deficient
#print axioms nine_lower

end ThreeProblems.FCExact

