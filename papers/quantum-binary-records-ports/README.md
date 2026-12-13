# Paired binary quantum records

Elijah Faviel · Systems Theology Research Division · Working paper 3, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib)

We determine the minimum number of nonzero scalar Kraus rows needed to reproduce two binary records on a fixed plus qubit with a computational reference and deterministic readout. Two inequalities characterize the feasible calibration errors a,b and disagreement rates d,r before and after a relative sign change, even in arbitrary finite dimension. Four complex rows are necessary exactly when (d+r)/2 lies strictly between 1/2 and a+b-2ab. The real minimum is four when both inequalities are strict and equals the complex minimum otherwise. If a classical random choice of measurement is free, three real rows per choice always suffice. We give an exact test for when mixtures of projective qubit measurements reproduce all four rates.

## Check the result

Run `python -B check_rows.py` for a numerical check of the allocation formulas. The enumeration is a consistency test of the implementation model.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/quantum-binary-records-ports) · [Licenses](../../LICENSE.md)
