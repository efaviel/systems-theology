import FCRegular.ThreeSeedReduction
import FCRegular.SeedThreeRoots
import FCPositive.Claim00
import FCPositive.Claim01

/-! Cap-three regular families reduced to the weak seven-block seed catalogue on eight points. -/

namespace ThreeProblems.FCRegular.SeedThree

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue ThreeProblems.FCRegular.Triangle
open ThreeProblems.FCRegular.Fingerprint ThreeProblems.FCRegular.SeedThreeReduction

def boundaryRows := rows.map Row.blocks ++ [FCPositive.ninePatterns 0,FCPositive.ninePatterns 1]

theorem regular_seed_three_excluded (bases : List (List ℕ)) (base : EightCoverage bases)
    (augment : Augmentations bases boundaryRows)
    (H : Blocks 10) (hU : FourUniform H) (h20 : H.card = 20) (bad : HasDeficientExtension H)
    (reg : ∀ z, vertexDegree H z = 8) (cap : Capped 3 H) : False := by
  apply excludes (cover base augment) (projected project graph) _ H hU h20 bad reg cap
  intro s hs
  simp only [boundaryRows,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with ⟨r,hr,rfl⟩ | rfl | rfl
  · exact Or.inr ⟨0,each_row_removed r hr⟩
  · exact Or.inl FCPositive.Case00.positive
  · exact Or.inl FCPositive.Case01.positive

#print axioms regular_seed_three_excluded

end ThreeProblems.FCRegular.SeedThree
