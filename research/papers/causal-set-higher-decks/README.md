# Five-card reconstruction and time reversal in finite orders

**When do all the five-point views identify the whole order?**

Use [the census script](five_deck.py) to reconstruct directed orders from their small suborders. Run `python -B five_deck.py --small` for a quick test, then `python -B five_deck.py` for the five-card census. At nine points there are 183,231 directed types and as many distinct five-decks.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

The directed five-deck of a finite order records the isomorphism type of each induced five-point suborder with its multiplicity. We show that these data determine every order on five through nine points. For orders with a least and a greatest point the range extends through eleven. At every larger size there are examples that remain distinct even up to reversal. A census gives 183,231 different five-decks on nine points. At ten points we construct two orders that agree on all 252 five-point cards and separate them by counting comparisons on six-point cards. We also determine the reconstruction ranges for smaller cards, where allowing reversal can change the answer. For bounded orders we require in addition equal chain counts, antichain counts, interval abundances, joint degrees and three-point counts. The least size of an inequivalent pair with these data and equal directed decks, divided by the card size, tends to one, even with connected interiors. At every sufficiently large size we give height-four examples whose indistinguishable cards contain a fraction of the points tending to one. Finally, among orders of height at most three with two minimal and two maximal points in disjoint sets, five-point cards always detect failure of self-duality. A fourteen-point example shows that four can fail.

## Results

* For directed cards of sizes 1 through 5, the last universally reconstructible order sizes are 1, 2, 4, 6 and 9 up to isomorphism, or 1, 3, 5, 7 and 9 up to duality. Requiring a least and a greatest point adds two to every cutoff.
* At ten points every five-card multiplicity can agree while the counts of six-point cards with an even number of comparisons differ by sixteen. For bounded orders with all five global invariants and cards through k, the unrestricted and connected collision minima are 8 for k through 3, then 10 and 12 for k equal to 4 and 5.
* Both minima divided by k tend to one. A written refinement gives bounded height-four examples with connected interiors for every sufficiently large n, even when the cards omit only (1+o(1)) n/log₂ n points.
* For height at most three with two minimal and two maximal points in disjoint sets, three integers from a directed five-deck decide self-duality. A fourteen-point example shows that four-point cards can fail.

## Formal statements

* [DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants](../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.FiveCardReversal](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CombinatorialGovernanceAndEpistemicLimits](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CombinatorialGovernanceAndEpistemicLimits.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckFour.Exact](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckGraphs.Collisions](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldAsymptotic](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean)
* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealRigidity](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckLocal/IdealRigidity.lean)
