import FCExact.SmallCoverage
import FCExact.EightData8
import FCExact.EightData7

/-! Reduction for the seven- and eight-block small catalogues. -/

namespace ThreeProblems.FCExact.Eight

open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCExact.SmallCoverage
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

theorem reduce_small7
    (c4 : Covers 7 4 Seven.keep4.toList) (c5 : Covers 7 5 Seven.keep5.toList)
    (c6 : Covers 7 6 Seven.keep6.toList) (c7 : Covers 7 7 Seven.keep7.toList)
    (g4 : Good 7 4 codes7 Seven.keep4) (g5 : Good 7 5 codes7 Seven.keep5)
    (g6 : Good 7 6 codes7 Seven.keep6) (g7 : Good 7 7 codes7 Seven.keep7) :
    Covers 8 7 keep7.toList := by
  intro H hu hs bad
  obtain ⟨x,least,small⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [hs] at small
  rcases (show vertexDegree H x = 3 ∨ vertexDegree H x = 2 ∨
      vertexDegree H x = 1 ∨ vertexDegree H x = 0 by omega) with h | h | h | h
  · exact reduce_degree Seven.keep4 c4 g4 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep5 c5 g5 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep6 c6 g6 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep7 c7 g7 H hu hs bad x least (by omega)

theorem reduce_small8
    (c4 : Covers 7 4 Seven.keep4.toList) (c5 : Covers 7 5 Seven.keep5.toList)
    (c6 : Covers 7 6 Seven.keep6.toList) (c7 : Covers 7 7 Seven.keep7.toList)
    (c8 : Covers 7 8 Seven.keep8.toList)
    (g4 : Good 8 4 codes8 Seven.keep4) (g5 : Good 8 5 codes8 Seven.keep5)
    (g6 : Good 8 6 codes8 Seven.keep6) (g7 : Good 8 7 codes8 Seven.keep7)
    (g8 : Good 8 8 codes8 Seven.keep8) :
    Covers 8 8 keep8.toList := by
  intro H hu hs bad
  obtain ⟨x,least,small⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  rw [hs] at small
  rcases (show vertexDegree H x = 4 ∨ vertexDegree H x = 3 ∨ vertexDegree H x = 2 ∨
      vertexDegree H x = 1 ∨ vertexDegree H x = 0 by omega) with h | h | h | h | h
  · exact reduce_degree Seven.keep4 c4 g4 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep5 c5 g5 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep6 c6 g6 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep7 c7 g7 H hu hs bad x least (by omega)
  · exact reduce_degree Seven.keep8 c8 g8 H hu hs bad x least (by omega)

#print axioms reduce_small7
#print axioms reduce_small8

end ThreeProblems.FCExact.Eight
