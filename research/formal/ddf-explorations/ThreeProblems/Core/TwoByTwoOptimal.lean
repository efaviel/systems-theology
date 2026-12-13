import Core.TwoByTwoChiral
import FastChiral.SharpFourGeometry

/-! The exact card budget for identifying reversal in the class of
orders of height at most three with two distinct minima and two
distinct maxima in disjoint ranks. -/

namespace ThreeProblems.Core.TwoByTwoAnchor

open DeckLocal
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

def TwoEnds {α : Type} (r : α → α → Prop) : Prop :=
  NoFour r ∧ (bottoms r).ncard=2 ∧ (tops r).ncard=2 ∧ Disjoint (bottoms r) (tops r)

def DetectsReversal (k : ℕ) : Prop :=
  ∀ (n : ℕ) (P : CausalSet (Fin n)) [DecidableRel P.before], k≤n → TwoEnds P.before →
    SameDeck P.before (flipRel P.before) k → Nonempty (P.before ≃r flipRel P.before)

/-- Five and every larger budget suffice. Every smaller budget fails
on the same explicit fourteen-point strict order. -/
theorem exact_budget (k : ℕ) : DetectsReversal k ↔ 5 ≤ k := by
  constructor
  · intro claim
    by_contra! small
    have fit : k ≤ 14 := by omega
    have budget : k ≤ 4 := by omega
    have partialDeck := sameDeck_down FastChiral.SharpFour.sameFour (by decide) budget
    exact FastChiral.SharpFour.chiral (@claim 14 FastChiral.SharpFour.order
      (inferInstanceAs (DecidableRel FastChiral.SharpFour.r)) fit FastChiral.SharpFour.shape partialDeck)
  · intro ge n P _ room shape deck
    obtain ⟨short,lo,hi,sep⟩ := shape
    obtain ⟨T,B,⟨e⟩⟩ := presentation P.before short lo hi sep
    exact FastChiral.TwoEnds.selfDual T B e (fun u v => P.trans u v) (sameDeck_down deck room ge) (by omega)

#print axioms exact_budget

end ThreeProblems.Core.TwoByTwoAnchor
