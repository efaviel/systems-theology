import FCSearch.BranchUpper
import FCSearch.Five
import FCSearch.AnchorLists
import FCSearch.Residual
import FCNineCover.Sixteen
import FCRegular.Regular

/-! Assembly of the classified nine-point roots and the regular triangle. -/

namespace ThreeProblems.FCSearch

open ThreeProblems.FCDual ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def ExcludesRoots (d : Nat) (rows : List (List Nat)) : Prop :=
  ∀ (H : Blocks 10) (x : Fin 10), FourUniform H → vertexDegree H x = d →
    Covered (deleteVertexFamily x H) rows → ¬HasDeficientExtension H

theorem fifteen_roots : Five.bases = FCNineCover.keep15.toList := by decide +kernel

theorem threshold_from_roots
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (comp13 : ∀ a ∈ FCNineCover.keep13, a ∉ Seven.bases → ¬HasDeficientExtension (maskFamily 9 a))
    (comp14 : ∀ a ∈ FCNineCover.keep14, a ∉ Six.bases → ¬HasDeficientExtension (maskFamily 9 a))
    (five : ExcludesRoots 5 Five.bases) (six : ExcludesRoots 6 Six.bases)
    (seven : ExcludesRoots 7 Seven.bases)
    (regular : ∀ H : Blocks 10, FourUniform H → H.card = 20 → HasDeficientExtension H →
      (∀ z, vertexDegree H z = 8) → False) : fcFour 10 = 20 := by
  apply threshold_from_degree_branches (empty_covers_upper (FCNineCover.covers16 c15)) _ _ _ regular
  · intro H x u _ degree U card D
    apply five H x u degree
    rw [fifteen_roots]
    exact c15 _ U card D
  · intro H x u _ degree U card D
    exact six H x u degree (Residual.covered_residual (c14 _ U card D) D
      (fun a ha => comp14 a (by simpa using ha)))
  · intro H x u _ degree U card D
    exact seven H x u degree (Residual.covered_residual (c13 _ U card D) D
      (fun a ha => comp13 a (by simpa using ha)))

theorem threshold_from_classified_roots
    (c13 : Covers 9 13 FCNineCover.keep13.toList)
    (c14 : Covers 9 14 FCNineCover.keep14.toList)
    (c15 : Covers 9 15 FCNineCover.keep15.toList)
    (red13 : ∀ a ∈ FCAnchors.positive13Rows, ¬HasDeficientExtension (maskFamily 9 a))
    (red14 : ∀ a ∈ FCAnchors.positive14Rows, ¬HasDeficientExtension (maskFamily 9 a))
    (five : ExcludesRoots 5 Five.bases) (six : ExcludesRoots 6 Six.bases)
    (seven : ExcludesRoots 7 Seven.bases)
    (upper : fcFour 8 ≤ 12) (high : FCRegular.HighBoundary)
    (ch : FCRegular.TriangleChart) (nine : ch.NineBoundary) : fcFour 10 = 20 := by
  apply threshold_from_roots c13 c14 c15 _ _ five six seven
    (FCRegular.regular_impossible upper high ch nine)
  · rw [seven_deletions]
    exact FCAnchors.thirteen_complement red13
  · rw [six_deletions]
    exact FCAnchors.fourteen_complement red14

#print axioms threshold_from_classified_roots
end ThreeProblems.FCSearch
