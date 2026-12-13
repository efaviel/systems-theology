# The Frankl-complete threshold for four-sets

Elijah Faviel · Systems Theology Research Division · Working paper 7, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib)

How many distinct four-sets on n points guarantee that in every finite union-closed extension some point of the original family occurs in at least half the members? We prove that the threshold is n²/4 + O(n), answering the four-set case of a limit question of Liu. The factor 1/4 comes from a packing. We order the points of a non-forcing family and discard O(n) sets. Each remaining set receives two pairs of its own points, both ending at its last point, with no pair used twice. A family within O(n) of the threshold therefore uses all but O(n) pairs. The same order controls every induced prefix and bounds the point degrees from both sides with linear total error. We give finite certificates and a formalization of the counting argument in Lean 4.

## Check the result

[Build the independent four-set proof](FourSetProof/README.md) and inspect [the recorded statements](Proof-dependencies.txt). The threshold concerns four-sets. Check the written deductions about the packing and degrees alongside the formal statements.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/frankl-four-set-threshold) · [Licenses](../../LICENSE.md)
