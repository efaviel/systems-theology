import Core.TwoByTwoChiral
import Core.QuotientReversal
import DeckLocal.EightAtFourteen
import DeckFork.SeventeenAnchorFiveAll

/-! Necessary conditions on a fourteen-point order that would give a
seventeen-event witness by reversal. -/

namespace ThreeProblems.Core.SeventeenFrontier

open DeckLocal DeckLocal.Components DeckLocal.RigidCore DeckFork.SeventeenAnchor
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem fourteen_restrictions (P : CausalSet (Fin 14)) [DecidableRel P.before]
    (deck : SameDeck P.before (flipRel P.before) 9) (apart : ¬Nonempty (P.before ≃r flipRel P.before))
    (ord : Connected (incomparable P.before)) (comp : Connected P.before) :
    9 ≤ Fintype.card (Classes P.before) ∧
    (FastQuotient.HeightTwo P.before → 10 ≤ Fintype.card (Classes P.before)) ∧
    (TwoByTwoAnchor.NoFour P.before → 3 ≤ (OrdinalBlocks.minima P.before).ncard ∧
      3 ≤ (OrdinalBlocks.maxima P.before).ncard ∧ (OrdinalBlocks.middlePoints P.before).ncard ≤ 8) ∧
    ¬∃ e : Equiv.Perm (Fin 14), ∀ x y,
      P.before (e (ModFive.rotate x)) (e (ModFive.rotate y)) ↔ P.before (e x) (e y) := by
  have low : 9 ≤ Fintype.card (Classes P.before) := by
    by_contra! few
    exact apart (EightAtFourteen.fourteen_at_most_eight deck P.irrefl (@fun _ _ _ => P.trans) (by omega))
  refine ⟨low,?_,?_,?_⟩
  · intro ht
    have live : FastQuotient.NoIsolate P.before := by
      intro x
      by_contra! no
      have both := Set.disjoint_left.mp (TwoByTwoAnchor.disjoint_ends comp)
      exact both (show x∈TwoByTwoAnchor.bottoms P.before from fun y => (no y).2)
        (show x∈TwoByTwoAnchor.tops P.before from fun y => (no y).1)
    have nine := QuotientReversal.no_nine deck (by decide) ht live
    omega
  · intro short
    obtain ⟨a,b,c⟩ := TwoByTwoAnchor.three_extrema P (by decide) (by decide) deck ord comp apart short
    exact ⟨a,b,by omega⟩
  · rintro ⟨e,sym⟩
    exact apart (FiveCycle.conjugate_reverses P.irrefl (@fun _ _ _ => P.trans) e sym deck)

#print axioms fourteen_restrictions

end ThreeProblems.Core.SeventeenFrontier
