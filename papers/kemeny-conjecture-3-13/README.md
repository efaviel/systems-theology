# Local ascent for Kemeny’s constant on threshold graphs

Elijah Faviel · Systems Theology Research Division · Working paper 1, revision 2 · 13 December 2026

[Read the paper](paper.pdf) · [TeX](main.tex) · [Lean statement index](declarations.txt) · [Cite](../../CITATIONS.bib)

For the simple random walk on the threshold graph with creation code 00101, flipping any single interior bit decreases Kemeny's constant. Swapping the first one with the preceding zero increases the constant by 1/8. We prove that adjoining this one candidate to the single-bit moves suffices to maximize Kemeny's constant over connected threshold graphs of every order n ≥ 4. The swap is available whenever it preserves the boundary bits. Every maximal sequence of strictly improving moves ends at a global maximizer, regardless of the choices along the way. Prefix and suffix sums evaluate all candidate gains in O(n) rational operations per step. The proof pairs two possible moves so that their dependence on the remaining suffix cancels. We give a Lean verification of the ascent theorem and a creation-code proof of the known pineapple classification. We also determine how rounding the optimal clique size affects the maximum. The scaled residual has limiting law U(1−U) for U uniform on [0,1]. Through order N, the uniform distance between the empirical and limiting distribution functions is cN^(−1/4)+O(N^(−1/2)), where we determine c exactly and obtain c ≈ 3.18321.

## Check the result

[KemenyEquality.lean](KemenyEquality.lean) indexes results in the main DDF library. The asymptotic estimates include written arguments.

Compile TeX with XeLaTeX and GNU FreeSerif until references settle. The statement index lists the formal results associated with the full study. Its length does not measure formal coverage of the prose.

This is an AI-assisted working paper. See the manuscript for the division between formal statements, written arguments and computational evidence. [First version](https://github.com/efaviel/systems-theology-research/tree/papers-v1/papers/kemeny-conjecture-3-13) · [Licenses](../../LICENSE.md)
