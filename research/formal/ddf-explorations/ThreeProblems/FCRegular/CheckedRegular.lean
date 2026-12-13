import FCRegular.FromEight
import FCRegular.SeedHash
import FCBulk.RegularRows

/-! The eight-point-only entry point with both exceptional positive weights checked. -/

namespace ThreeProblems.FCRegular

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCSearch ThreeProblems.FCExact.Catalogue

def checked_chart_from_eight (rows : List (List ℕ)) : TriangleChart :=
  Sieve.chart baseChart ((rows.map (unpack 9)).toFinset)

theorem checked_boundary_from_eight
    (base7 base8 rows : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (augment : SeedHash.Augmentations base7 base8 (rows++positiveRows))
    (empty : Sieve.layer baseChart ((rows.map (unpack 9)).toFinset) 12 = ∅) :
    (checked_chart_from_eight rows).NineBoundary := by
  apply Fingerprint.boundary_of_rows _ (rows++positiveRows)
    (Seed.cover_from_augmentations _ _ _ seven eight (SeedHash.sound augment))
  intro r hr
  rcases List.mem_append.mp hr with hs|hs
  · right
    exact Sieve.certificate (B := unpack 9 r)
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := unpack 9) hs)) empty
  · left
    simp only [positiveRows,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · exact FCPositive.Case00.positive
    · exact FCPositive.Case01.positive
    · exact Extra.first_positive _root_.FCBulk.Checked1239.positive
    · exact Extra.second_positive _root_.FCBulk.Checked1165.positive

theorem checked_regular_from_eight (upper : fcFour 8 ≤ 12) (high : HighBoundary)
    (base7 base8 rows : List (List ℕ)) (seven : Covers 8 7 base7) (eight : Covers 8 8 base8)
    (augment : SeedHash.Augmentations base7 base8 (rows++positiveRows))
    (empty : Sieve.layer baseChart ((rows.map (unpack 9)).toFinset) 12 = ∅)
    (H : Blocks 10) (hu : FourUniform H) (h20 : H.card = 20)
    (bad : HasDeficientExtension H) (reg : ∀ z, vertexDegree H z = 8) :
    Covered H FCPositive.survivors :=
  regular_covered upper high (checked_chart_from_eight rows)
    (checked_boundary_from_eight base7 base8 rows seven eight augment empty) H hu h20 bad reg

#print axioms checked_boundary_from_eight
#print axioms checked_regular_from_eight

end ThreeProblems.FCRegular
