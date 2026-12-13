# How many reports preserve a repeated binary decision?

Elijah Faviel · Systems Theology Research Division · Working paper 8, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib)

A sensor applies the same deterministic quantizer to each of several independent draws from one of two finite probability laws. We determine the smallest message alphabet that preserves the Bayes error of the full sample at equal priors. An interval partition of the ordered likelihood ratios suffices. Independent randomization on each draw cannot reduce the minimum. Strict crossings of the decision threshold force individual cuts, and ties impose a vertex cover problem on the remaining boundaries. For two draws the graph is a subgraph of a ladder, which yields a polynomial-time algorithm for rational laws. For every fixed sample size of at least three, every finite simple graph can occur. Deciding whether a given alphabet size suffices is complete for nondeterministic polynomial time even for positive integer counts encoded in unary and likelihood ratios arbitrarily close to one. For a fixed experiment the minimum eventually stabilizes, but it can decrease arbitrarily many times before then, even on three symbols.

## Check the result

[Build the independent Lean supplement](RepeatedReportProof/README.md). Run `python -B sensor.py` for the illustrative sensor, `python -B complexity.py` for the graph experiments and `python -B examples.py --cards` for the reporting examples. The general complexity reduction and one-bit criterion are written proofs.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/lossless-repeated-reports) · [Licenses](../../LICENSE.md)
