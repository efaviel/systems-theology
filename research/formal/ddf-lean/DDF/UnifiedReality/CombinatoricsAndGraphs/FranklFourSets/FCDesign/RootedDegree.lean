import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.RootedRealization
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score10
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score11
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.Score12Original

/-! Every rich triple system in a non-FC four-family has point degree at most
three. Richness here is a numerical lower bound on each individual leaf set. -/

namespace FCDesign.Rooted

set_option linter.unusedSimpArgs false

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual FCAsym Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [DecidableEq α] [Fintype α]

theorem three_absent {G H : Family α} (nf : PoonenNonFC G)
    (rich : ∀ T ∈ H, 235200 ≤ (leafSet G T).card) :
    NoMask H 4 [11,13,14] ∧ NoMask H 5 [19,25,22] ∧ NoMask H 6 [35,38,56] := by
  have p : NoMask H 5 Score11.generators :=
    noMask_of_score (w:=Score11.weights) (by decide) Score11.certified (by decide) (by decide) nf rich
  have eq : maskFamily 5 [19,25,22] = maskFamily 5 Score11.generators := by decide
  refine ⟨?_,(by simpa only [NoMask,eq] using p),?_⟩
  · exact noMask_of_score (w:=Score10.weights) (by decide) Score10.certified
      (by decide) (by decide) nf rich
  · exact noMask_of_score (w:=Score12Original.weights) (by decide) Score12Original.certified
      (by decide) (by decide) nf rich

theorem heavy_degree_three {G H : Family α} (nf : PoonenNonFC G)
    (tri : ∀ T ∈ H, T.card=3) (rich : ∀ T ∈ H, 235200 ≤ (leafSet G T).card) (x : α) :
    deg H x ≤ 3 := by
  obtain ⟨t,p,d⟩ := three_absent nf rich
  exact degree_of_shape tri (FCHeavyAudit.no_heavy_fans nf
    (fun T hT => (by decide : 1029 ≤ 235200).trans (rich T hT))) x (link_shape tri t p d x)

theorem heavy_card_le {G H : Family α} (nf : PoonenNonFC G)
    (tri : ∀ T ∈ H, T.card=3) (rich : ∀ T ∈ H, 235200 ≤ (leafSet G T).card) :
    H.card ≤ Fintype.card α := by
  have lim := sum_le_sum (s:=univ) (fun x _ => heavy_degree_three nf tri rich x)
  rw [degree_sum tri (fun T _ => subset_univ T)] at lim
  simp only [sum_const,smul_eq_mul,card_univ] at lim
  omega


end FCDesign.Rooted
