import Core.TwoByTwoPresentation
import Core.SeventeenChiralLayers
import FastChiral.TwoEnds

/-! Five-card exclusion of reversal obstructions with two extrema
on either side in a height-three connected order. -/

namespace ThreeProblems.Core.TwoByTwoAnchor

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem selfdual_five {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (room : 5 ≤ n) (deck : SameDeck P.before (flipRel P.before) 5)
    (short : NoFour P.before) (lo : (bottoms P.before).ncard=2) (hi : (tops P.before).ncard=2)
    (conn : Connected P.before) : Nonempty (P.before ≃r flipRel P.before) := by
  classical
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨T,B,⟨e⟩⟩ := presentation P.before short lo hi (disjoint_ends conn)
  exact FastChiral.TwoEnds.selfDual T B e (fun a b => P.trans a b) deck room

private theorem lower_eq {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] :
    bottoms P.before=OrdinalBlocks.minima P.before := by
  ext x
  change (∀ y,¬P.before y x) ↔ (Finset.univ.filter (fun z => P.before z x)).card=0
  simp

private theorem upper_eq {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] :
    tops P.before=OrdinalBlocks.maxima P.before := by
  ext x
  change (∀ y,¬P.before x y) ↔ (Finset.univ.filter (fun z => P.before x z)).card=0
  simp

theorem three_extrema {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (lo : 9 ≤ m) (hi : m ≤ 15) (deck : SameDeck P.before (flipRel P.before) 9)
    (ord : Connected (incomparable P.before)) (conn : Connected P.before)
    (apart : ¬Nonempty (P.before ≃r flipRel P.before)) (short : NoFour P.before) :
    3 ≤ (OrdinalBlocks.minima P.before).ncard ∧ 3 ≤ (OrdinalBlocks.maxima P.before).ncard ∧
      (OrdinalBlocks.middlePoints P.before).ncard+6 ≤ m := by
  obtain ⟨least,equal,total⟩ := OrdinalBlocks.layer_counts P lo hi deck ord conn
  have ne : (OrdinalBlocks.minima P.before).ncard≠2 := by
    intro two
    apply apart
    exact selfdual_five P (by omega) (sameDeck_down deck lo (by decide)) short
      ((congrArg Set.ncard (lower_eq P)).trans two) ((congrArg Set.ncard (upper_eq P)).trans (equal.symm.trans two)) conn
  omega

#print axioms selfdual_five
#print axioms three_extrema
end ThreeProblems.Core.TwoByTwoAnchor
