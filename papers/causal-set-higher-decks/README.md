# Five-card reconstruction and time reversal in finite orders

Elijah Faviel · Systems Theology Research Division · Working paper 2, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib)

The directed five-deck of a finite order records the isomorphism type of each induced five-point suborder with its multiplicity. We show that these data determine every order on five through nine points. For orders with a least and a greatest point the range extends through eleven. At every larger size there are examples that remain distinct even up to reversal. A census gives 183,231 different five-decks on nine points. At ten points we construct two orders that agree on all 252 five-point cards and separate them by counting comparisons on six-point cards. We also determine the reconstruction ranges for smaller cards, where allowing reversal can change the answer. For bounded orders we require in addition equal chain counts, antichain counts, interval abundances, joint degrees and three-point counts. The least size of an inequivalent pair with these data and equal directed decks, divided by the card size, tends to one, even with connected interiors. At every sufficiently large size we give height-four examples whose indistinguishable cards contain a fraction of the points tending to one. Finally, among orders of height at most three with two minimal and two maximal points in disjoint sets, five-point cards always detect failure of self-duality. A fourteen-point example shows that four can fail.

## Check the result

Run `python -B five_deck.py --small` to check the smaller decks. Run `python -B five_deck.py` for the five-card census. It should find 183,231 directed orders of size nine with distinct five-decks.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/causal-set-higher-decks) · [Licenses](../../LICENSE.md)
