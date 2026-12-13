# When proxy optimization reverses a gain

Elijah Faviel · Systems Theology Research Division · Working paper 5, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib) · [Focused article](article.pdf) · [Article source](article.tex)

When can an initial gain from optimizing a proxy be followed by a fall below baseline? On a finite table, some full-support exponential tilt exhibits this reversal exactly when three policies in strictly increasing proxy order have a middle value greater than both outer values. We show that three policies also attain the largest positive intermediate gain consistent with a given baseline and minimum final loss. The maximum number of changes of direction depends on the longest alternating sequence of values across proxy levels. Four policies already permit two changes despite strict likelihood-ratio ordering and an increasing log score. We then examine separate decisions about which inputs to audit and how to assign distinct resources under incomplete information. An audit pass rate can improve while deployment error stays constant. A common assignment requires intersecting eligibility sets for each recipient before applying Hall's inequalities. We compute the number of universal spares needed and the exact minimax costs of one noisy question under three rules for sharing randomness.

## Check the result

[Check the four-policy example in Lean](TurnsProof/README.md). The general bounds and the continuous example have written proofs. Inspect the precise assumptions in the cited paper before drawing conclusions about the scope of the example.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/goodhart-comonotonicity-minimax-hall) · [Licenses](../../LICENSE.md)
