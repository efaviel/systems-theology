import FCRegular.ThreeCheck
import FCRegular.ThreeColors
import FCPositive.Claim00
import FCPositive.Claim01
import FCPositive.Subjects

/-!
# Exclusion of maximum codegree three

The remaining boundary is an independent nine-point coverage statement
for twelve-block rows, with degrees five through eight and codegree at
most three. The other two retained rows have explicit positive weights.
-/

namespace ThreeProblems.FCRegular.Three

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCRegular.Triangle

def boundaryRows := rows.map Row.blocks ++ [FCPositive.ninePatterns 0,FCPositive.ninePatterns 1]

def NineCovers : Prop := ∀ B : Blocks 9, FourUniform B → B.card = 12 → HasDeficientExtension B →
  (∀ z, 5 ≤ vertexDegree B z ∧ vertexDegree B z ≤ 8) → Capped 3 B → Covered B boundaryRows

theorem regular_three_excluded (cover : NineCovers) (H : Blocks 10)
    (hU : FourUniform H) (h20 : H.card = 20) (bad : HasDeficientExtension H)
    (reg : ∀ z, vertexDegree H z = 8) (cap : Capped 3 H) : False := by
  refine triangle_exclusion (colorsOf encode H) (colors_symm encode H) ?_
  intro x
  obtain ⟨hc,hu,hbad⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  rw [h20,reg] at hc
  have bd := (deficient_extension_iff_strict_separator _).mpr
    (hbad ((deficient_extension_iff_strict_separator H).mp bad))
  obtain ⟨s,hs,e,he⟩ := cover _ (hu hU) hc bd (by
    intro j
    have hd := degree_delete_add_codegree H x j
    rw [reg] at hd
    have hm := cap x (x.succAbove j) (Fin.succAbove_ne x j).symm
    omega) (capped_delete cap x)
  simp only [boundaryRows,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ⟨r,hr,rfl⟩ | rfl | rfl
  · have hh := rootCheck_spec (List.all_eq_true.mp roots r hr)
    refine ⟨r,hr,Nat.zero_le _,realizes_normalized encode x H r (liftLabels x e)
      (liftLabels_point x e) (trim_normalized x H e r.blocks hh.1 he) hh.2⟩
  · have h : HasDeficientExtension (unpack 9 (FCPositive.ninePatterns 0)) :=
      he ▸ deficient_rename e bd
    exact (FCPositive.Case00.positive h).elim
  · have h : HasDeficientExtension (unpack 9 (FCPositive.ninePatterns 1)) :=
      he ▸ deficient_rename e bd
    exact (FCPositive.Case01.positive h).elim

#print axioms regular_three_excluded

end ThreeProblems.FCRegular.Three
