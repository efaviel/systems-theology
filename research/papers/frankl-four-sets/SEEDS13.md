# The five inputs to `seeds13`

[The Lean theorem](lean/CriticalThreshold.lean#L198-L200) proves the exact four-set threshold for every **n ≥ 5** from five hypotheses. The [paper](https://hexagonmath.org/2701.00259) and its finite checks establish these inputs outside Lean. A block is one of the prescribed four-sets.

| Lean hypothesis | Paper proof | What to check |
| :-- | :-- | :-- |
| `fc : UniformFC13` | [Theorem T.1, pp. 71–79](https://hexagonmath.org/pdf/2701.00259v1#page=71) | [Equation (24)](checks/density/start.tex#L7-L14) gives the four incidence bounds. [Local checks](#local-checks) support the [simultaneous choice of weights](checks/density/main/main.tex#L1-L251). |
| `a : fcFour 9 ≤ 16` | [Lemma M.3, p. 49](https://hexagonmath.org/pdf/2701.00259v1#page=49) | [Deleting a minimum-degree label](main-small.tex#L31-L38) leaves at least nine blocks on eight labels. The [search](checks/bases/bases.cpp#L747-L753) finds [zero candidates with 16 blocks](checks/bases/verification.log#L24). |
| `b : fcFour 10 ≤ 20` | [Theorem N.1, pp. 50–51](https://hexagonmath.org/pdf/2701.00259v1#page=50) | [Four candidates with 19 blocks](checks/bases/verification.log#L58-L59) each have two labels of degree 13. For 20 blocks the [deletion count](ten.tex#L3-L12) would force 7 to divide 40. |
| `c : fcFour 11 ≤ 25` | [Theorem O.1, pp. 52–56](https://hexagonmath.org/pdf/2701.00259v1#page=52) | The [11-label replay](#eleven-labels) leaves a single non-FC family of 24 blocks up to relabeling. Its two labels of degree eight give a [contradiction modulo nine](unique.tex#L401-L410) at 25 blocks. |
| `d : fcFour 12 ≤ 29` | [Lemmas P.1–P.2, pp. 56–59](https://hexagonmath.org/pdf/2701.00259v1#page=56) and [Theorem Q.1, pp. 59–64](https://hexagonmath.org/pdf/2701.00259v1#page=59) | The [pair, two-star and local checks](#twelve-labels) support the [weight argument](checks/twelve/local/twelve.tex#L471-L511) ruling out a non-FC family of 29 blocks. |

## How the inputs enter Lean

For `fc`, take any family of distinct four-sets on n ≥ 13 labels. Suppose [each choice](lean/UniversalThreshold.lean#L16-L17) of one, two, three or four labels meets at least **7, n − 2, n + 3, 2n − 6** blocks, respectively. [Each block counts once](lean/Paper7Deletion.lean#L351-L353), even if it meets several chosen labels. [`UniformFC13`](lean/CriticalThreshold.lean#L177-L180) says these conditions rule out a [deficient extension](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean#L851-L855).

For `a` through `d`, [the forcing equivalence](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean#L1031-L1032) says `fcFour n ≤ m` holds exactly when no family of **at least** m blocks on n labels has a deficient extension. It suffices to rule one out for **exactly** m blocks. A deficient extension of a larger family would also be a deficient extension of any m of its blocks.

[Lean combines the four bounds](lean/CriticalThreshold.lean#L191-L200) using 16 + 20 + 25 + 29 = 90. In the induction, [`profileDense`](lean/CriticalThreshold.lean#L158-L169) supplies the four incidence bounds needed to apply `fc`. [The conclusion](lean/UniversalThreshold.lean#L91-L103) includes the formula, the first equality in each residue class and the least permanent start of the recurrence. The classification of extremal families is a separate argument.

## Replaying the checks

From the [paper directory](README.md#computational-evidence-and-dependencies), run `pwsh -NoProfile -File checks/run.ps1`. The outputs below are selected lines from that replay. [Build the Lean modules separately](README.md#lean-coverage).

### Local checks

T.1 reuses the [allocation method of Appendix Q](checks/twelve/local/twelve.tex#L42-L87) and [its local tests](checks/twelve/local/verify12.py). The first five scripts in the [density loop](checks/run.ps1#L60-L62) check the cases below. The sixth checks sharpness in Corollary T.7.

- [T.3](checks/density/zero/check.py) · `PASS six local allocations, admissible subsets 164`
- [T.4](checks/density/one/check.py) · `total 107 4359`
- [T.5](checks/density/HubCases.py) · `total centers and inequalities 139 2474`
- [T.6](checks/density/MonotoneStars.py) · `Total 31 centers, 475 inequalities`
- [Conclusion of T.1](checks/density/main/check.py) · `TOTAL 195 5174` (195 assignments, 5,174 admissible subsets)

### Nine and ten labels

[The covering-list verifier](checks/bases/check.py#L144-L180) uses [Liu’s starting catalogues](README.md#computational-evidence-and-dependencies). The [separate comparison](checks/compare_liu.py) checks the transcription of all 377 input rows. The proof relies on Liu for completeness. The nine-label case uses the eight-label catalogue from nine blocks onward.

For both 10 and 11 labels, let aⱼ count labels of degree j in the hypothetical larger family. The representatives are stored as bit masks for [10 labels](checks/replay/data/c19.rem) and [11 labels](checks/replay/data/lift11.txt). [Lemma L.1](counts.tex#L5-L14) counts the effects of deleting each block. At 10 labels it gives 40 = 7a₁₃ + 14a₁₄, which is impossible.

### Eleven labels

[The verifier](checks/replay/verify.cpp#L910-L922) checks the search for the unique 24-block family. At 25 blocks Lemma L.1 gives 50 = 17a₈ + 9a₉, so a₈ ≡ 4 (mod 9) but a₈ ≤ 2. The [extension check](checks/replay/verify.cpp#L887-L907) also tests all possible additions to the surviving family by comparing degree multisets after deletion.

```text
PASS incompatible one-edge extensions 306
PASS unique 24-edge non-FC orbit on 11 labels, F(11) = 25
```

### Twelve labels

- **P.1** · [Pair deletion](checks/twelve/pair/verify.cpp) gives [at least 12 blocks meeting each pair](checks/twelve/pair/verification.log#L77-L82) in any hypothetical 29-block counterexample.
- **P.2** · [Two stars with shared anchors](checks/twelve/stars/check.py) · `PASS  21232 positive records, 298104041 integer tests`
- **Q.1** · [Local allocations](checks/twelve/local/verify12.py) · [268 local certificates and 24,017 integer inequalities](checks/twelve/local/replay12.log#L8-L10). The [last step on p. 64](https://hexagonmath.org/pdf/2701.00259v1#page=64) combines the allocations.

The [28-block pair search](checks/twelve/pair/eq28.tex) belongs to the separate [classification on twelve labels](checks/structure/short12.tex#L284-L289). Only the exclusion at 29 is needed for `d`.
