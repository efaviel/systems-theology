import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientScores
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.AmbientLeaves
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.ClawTight
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalModels

/-! Common leaves for the four exceptional source patterns in any ambient ground set. -/

namespace FCPositive.Ambient

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual FCProjection Finset

variable {α : Type} [Fintype α] [DecidableEq α] {G : Family α}

theorem pairStar_cap (nf : PoonenNonFC G) (e : Fin 5 ↪ α) :
    (common G (maskFamily 5 PairStar.generators) e).card < 768 :=
  common_lt nf e PairStar.nonempty PairStar.spans (by rw [PairStar.total]; decide)
    PairStar.rootPoint (by rw [PairStar.total]; decide)

theorem matchingStar_cap (nf : PoonenNonFC G) (e : Fin 7 ↪ α) :
    (common G (maskFamily 7 MatchingStar.generators) e).card < 2048 :=
  common_lt nf e MatchingStar.nonempty MatchingStar.spans (by rw [MatchingStar.total]; decide)
    MatchingStar.rootPoint (by rw [MatchingStar.total]; decide)

theorem adjacentDouble_cap (nf : PoonenNonFC G) (e : Fin 7 ↪ α) :
    (common G (maskFamily 7 AdjacentDouble.generators) e).card < 5120 :=
  common_lt nf e AdjacentDouble.nonempty AdjacentDouble.spans (by rw [AdjacentDouble.total]; decide)
    AdjacentDouble.rootPoint (by rw [AdjacentDouble.total]; decide)

theorem claw_cap (nf : PoonenNonFC G) (e : Fin 9 ↪ α) :
    (common G (maskFamily 9 Claw.generators) e).card < 12288 :=
  common_lt nf e Claw.generators_nonempty Claw.spans (by rw [Claw.weight_sum]; decide)
    Claw.rootPoint (by rw [Claw.weight_sum]; decide)

theorem caps (G : Family α) (nf : PoonenNonFC G) : ∀ M ∈ exceptionalModels,
    ∀ e : Fin M.width ↪ α, ((univ : Finset α).filter (fun x =>
      ∀ T ∈ M.family, x ∈ FCAsym.leafSet G (T.map e))).card ≤ 12288 := by
  intro M hm e
  change (common G M.family e).card ≤ 12288
  simp only [exceptionalModels,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (pairStar_cap nf e).le.trans (by decide)
  · exact (matchingStar_cap nf e).le.trans (by decide)
  · exact (claw_cap nf e).le
  · exact (adjacentDouble_cap nf e).le.trans (by decide)


end FCPositive.Ambient
