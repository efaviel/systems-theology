# Reconstructing a quantum measurement from binary marginals

Elijah Faviel · Systems Theology Research Division · Working paper · December 14, 2026

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Prior work](prior-work.md) · [Exact examples](check_threshold.py) · [IBM experiment](ibm-experiment.md) · [Historical data replay](hardware.md) · [Related experiments](../../docs/research/physics/panel-reconstruction.md)

A detector sends out a string of bits. Suppose a calibration file contains the complete histogram for each pair of bits on a spanning set of known input states. Can two detectors fit the file exactly and disagree about the complete output?

For a qubit, suppose one candidate is informationally complete. Its full output probabilities distinguish all input states. Count one row for each rank-one component needed to implement its effects. The competitor can have any number of rows.

| Rows | What pair calibration can tell us |
| :-- | :-- |
| 4 | There is just one answer, with a uniform error bound at fixed reader count. |
| 5 or 6 | The answer is still unique for exact data. Two such detectors can be arbitrarily close on every pair and give disjoint complete outputs on the same state. |
| 7 | Ambiguity first becomes possible. All compatible measurements then form one line segment. A suitable three-bit frequency on the maximally mixed state identifies a point on it. |
| 8 | The differences can now have rank two. Even the whole output law on the maximally mixed state can miss them. |

In the seven-row example, both devices agree on every pair for every input. On the first basis state one assigns probability 1/16 to 000 and the other assigns zero. One device uses seven nonzero words. The other uses only four.

The [paired-records paper](../quantum-binary-records-ports/README.md) studies the cost of implementing specified rates under several protocols. Here a whole family of joint bit distributions is known on calibrated inputs. The unknown is which detector produced them.

## The choice of pairs can decide the outcome

[Theorem 17](paper.pdf#page=19) tests a four-level measurement specified by [Yan and colleagues](https://arxiv.org/pdf/2603.20085#page=18). It has sixteen outcomes. Subtract one from the outcome number, write it in four bits and number the bits from the right starting at zero. Each pair in the table means all four of its cell probabilities on a spanning set of known inputs.

| Retain these pairs | What can be inferred about the ideal detector? |
| :-- | :-- |
| 01, 12, **13**, 23 | These determine all sixteen effects, even among competitors of unrestricted rank. |
| 01, 12, **03**, 23 | Another informationally complete detector fits every retained pair. Its full distribution differs by more than 0.02 in total variation on the second basis input and by more than 0.074 on one coherent input. |

**Which input reveals the difference?** On each of the four computational basis inputs, the two detectors agree on every cell of pair 13. Prepare $(1,i,1,-i)^T/2$ instead. The probability of bits 1 and 3 agreeing is below 42.7% for the target and above 46.9% for the alternative. With ideal preparations, [a test using 3,500 independent shots](paper.pdf#page=21) and a 44.8% cutoff bounds each error below 5% for this specific comparison.

This is a calculation on the ideal vectors in the paper. The [certificate](check_photonic.py) checks both choices with integer arithmetic and outward bounds on the input vectors. It takes a few seconds and needs no quantum computer. The labeling is part of the result. Testing how much of this distinction survives on the chip requires suitable experimental counts.

[Theorem 16](paper.pdf#page=18) explains why the input dimension matters. With sixteen nonzero rank-one effects, no qubit design admits a linear recovery bound from all pairs. A three-level design does. This statement concerns stability. It does not classify every detector in dimension three.

## How many pairs should we keep?

**Four is the minimum for this ordering.** [Theorem 18](paper.pdf#page=21) rules out all twenty choices of three pairs. Four omit a bit, thirteen admit strictly positive alternatives and three have exact alternatives on the boundary of the positive cone. A competing detector can still be informationally complete. The data here consist of the chosen pair histograms on spanning inputs.

**A fifth pair buys accuracy.** Suppose a calibration bounds the change in every retained pair cell on every input by 0.01 percentage point. How far could the probability of a single complete word move? The [bounds and chart in Theorem 20](paper.pdf#page=24) use the same tolerance for every design.

| Record kept | Worst-case change in one word on one input |
| :-- | :-- |
| Any four pairs | More than 0.58 percentage point is possible for every choice |
| Five pairs, omitting 23 | Less than 0.47 percentage point is guaranteed |
| All six pairs | Less than 0.34 percentage point is guaranteed |

These are one-sided bounds on worst cases. For the best possible linear error multiplier, omitting pair 12 is uniquely worst among the six five-pair choices. The other five choices each beat every four-pair choice. Any optimal four-pair selection must include both 12 and 13. The exact ranking of the three remaining candidates is open. One shot with a full label can feed all six histograms, so counting stored pairs alone says little about shot cost.

**What would I save?** From the same shots, store four singleton counts and one joint `11` count per retained pair, plus the total. The other three cells follow by subtraction. Five pairs therefore take nine counts per input beyond the total, compared with eight for four pairs, ten for six and fifteen for the full histogram. If all sixteen word counts are already available, save them for independent checks. The comparison matters when those counts would otherwise be discarded.

[Theorem 19](paper.pdf#page=23) gives the general criterion. A single feasible change invisible to the calibration breaks exact recovery. Even when every such change is visible, a sequence of changes can become invisible after normalizing their size. This second test decides whether a linear bound exists.

## Can the full device distinguish all states?

A qubit measurement is informationally complete (IC) when no two different input states have the same distribution of recorded words. How well the detector separates nearby inputs is a different question from how well its calibration identifies the detector.

* [Theorem 14](paper.pdf#page=16) recovers every trace and every Hilbert–Schmidt overlap if all effects have rank at most one and the measurement data lose just one fully supported linear combination. Above dimension two it recovers the effects themselves.
* [Theorem 15](paper.pdf#page=17) gives the first pairs of three-bit detectors that disagree on IC. They need eight rows per detector as a common upper budget. Requiring all words to be active raises the threshold to nine, even if the full distribution on the maximally mixed state is available.
* [Theorem 21](paper.pdf#page=27) bounds the smallest singular value using only pair cells. The sharp scalar constants for supports of three through seven words are 3, 7, 13, 21 and 31. With three bits and six active words the projected estimate lies between half the true value and the true value. It is exact for the symmetric five-row example in the absence of sampling error.
* [Theorem 22](paper.pdf#page=29) gives the shot cost for distinguishing a zero minimum from a promised positive floor $τ$ with at most seven active words. At fixed confidence the cost is of order $τ^{-2}$, even if full-output competitors keep quantum memory. For the two specified simple hypotheses the minimum miss probability at zero false alarms is $(1-4τ^2)^N$. A fixed input and two pair counts attain it. At $τ=0.1$ this takes 74 calls for a miss probability under 5%. That number applies only to this two-detector comparison.

In 1,000 simulated devices with random complex amplitudes, pairs often certified IC while full records were more accurate for estimating the numerical floor. The historical IBM and Rigetti replay tests classical compression. Our separate [experiment on two IBM processors](ibm-experiment.md) uses coherent qubit inputs. The [comparison with prior work](prior-work.md) specifies which conclusions depend on the support, rank and measurement access assumptions.

## What can an experimenter check?

For a three-bit qubit detector, suppose the design rules out the word `111`. Count that word before the data are reduced to pairs. On the uniformly mixed input let its actual rate be $p$. Let $δ$ bound the error in any pair answer on any input. The full measurement distance, including when a reference system is kept, is bounded by

$$D \le 8p + 6δ.$$

Both coefficients are sharp together. For every $0<8p+6δ<1$ there are two informationally complete detectors attaining equality, each using at most seven rows. See [Theorem 10](paper.pdf#page=10). The formula bounds ordinary output differences even when the competitor can have unlimited rows.

In the exact example the pair errors vanish. The alternative detector produces `111` once in 32 trials on average. With 95 independent shots the chance of seeing it at least once exceeds 95%. This calculation applies to that specific alternative. It makes no guarantee that 95 shots are enough for an arbitrarily small change.

For a longer record, the same strategy works with an aggregate counter for **anything outside the allowed list**. With pair data the list can contain up to seven words. The count here is of distinct allowed words. The rank threshold uses scalar rows, which can repeat a word.

When there is no such counter, the [conditioning theorem](paper.pdf#page=12) gives a second route. For a qubit with at most six rows, let $τ$ be a known positive lower bound on the smallest singular value of the reference measurement on Hermitian matrices. In the stated parameter range, the worst full error is of order $\min(1,(n+τ^{-2})δ)$ on $n$ bits. The result permits an arbitrary competing detector. Both terms are necessary. The constants are conservative. [Section 16](paper.pdf#page=26) shows how to estimate a lower bound on $τ$ from noisy pairs. [Section 17](paper.pdf#page=28) gives a sharper upper bound on the symmetric family and a six-row lower example with triple the leading small-error coefficient.

The new five-row example has smallest singular value **exactly** $τ$ for $0<τ≤1/4$. Its parity gap can reach $\min(1-4τ^2,δ/(δ+3τ^2))$. At $τ=0.1$ and $δ=0.03$, all pair answers change by at most three percentage points on every state, yet one input changes its probability of odd parity from zero to one half. See [the construction](paper.pdf#page=14).

### What the measurements show

[On IBM Fez](paper.pdf#page=32), we ran the two measurements on six input states at three settings. At the smallest setting the largest observed change on any event using a single pair was **1.66 percentage points** across all six inputs. On the first input alone, the chance of an odd number of ones went from **4.84% to 48.25%**. A second processor, IBM Marrakesh, showed a 41.36-point parity gap at the middle setting. [Check the arithmetic, download the counts or reproduce the analysis offline](ibm-experiment.md).

![The largest changes on three pairs were 0.57, 1.66 and 0.67 percentage points on the first input. The odd rate changed by 43.40 points.](ibm-fez.png)

[Theorem 23](paper.pdf#page=30) makes the recording assumptions explicit. If the pairs count the same shots, exact covariances across repeated files reveal higher-order probabilities. With pair probabilities known on spanning probes, the first ambiguous IC reference costs seven rows. Including those covariances on one full-rank probe raises the threshold to eight, and on spanning probes to nineteen. These thresholds permit sufficiently many output bits. On just three bits, spanning covariance data already recover the whole measurement.

[Proposition 24](paper.pdf#page=31) estimates parity for any fixed record from matched groups of pair counts. Groups of 16 shots gave a 1.21-point root-mean-square error on the 108 main records. [Proposition 25](paper.pdf#page=33) bounds detector conditioning even with unknown qubit preparations. All six Fez configurations have positive lower bounds under the model. The proof requires a stable detector and commands that reach the detector only through a qubit.

### A different question about historical data

The [hardware replay](hardware.md) uses 6,639,808 shots from IBM Melbourne and Rigetti Aspen-8. Three pairs plus the count of 111 recovered every one of the 7,148 three-bit histograms. The pair counts alone admitted more than one histogram in 6,811 cases. Predicting additional shots gave a different result. A pair-only maximum-entropy estimate beat the raw reconstruction in mean held-out total variation on both devices. The preparations are computational-basis strings. They cannot determine the coherent frame strength needed to measure the inverse-square effect.

### What an independent replication should measure

A qubit here is the input. The three bits are the detector's output. The theorem assumes a trusted reference measurement with an exactly missing word and a stable device. A word absent from a finite sample does not by itself establish this design property.

1. Specify the reference effects and the missing word in advance. Prepare a second detector with a known change. Keep its full description hidden from the calibration team. Include both a control and a change that leaves every pair unchanged.
2. Prepare the six Pauli eigenstates. Keep pair histograms for each input. On a separate uniformly mixed input keep only the missing-word count. Equal randomization between two orthogonal basis states implements the required mixture.
3. Report an upper confidence bound on the full error before opening the held-out data. [Page 11](paper.pdf#page=11) splits the confidence budget between the two kinds of data. Its numerical example uses 600,000 pair-calibration shots and 10,000 separate counter shots. The 95-shot detection example answers a different question.
4. On fresh runs, retain the complete words. Compare the parity gap on the first basis state with the predicted bound, including uncertainty on the observed gap. Also compare with full detector tomography at the same shot budget. Report state-preparation errors, drift, storage and sample costs.

An observed gap above the joint limit would call for checking the assumptions, proof and implementation. A successful trial tests the calibration protocol. It cannot establish the universal theorem. A full three-bit histogram contains only one additional independent probability per probe beyond all the pairs. Whether this counter saves resources depends on the readout pipeline.

The companion [exact arithmetic check](check_threshold.py) uses 20 joint noise and counter budgets with three probe spectra each. It tests the explicit equality family without sampling. The [general optimal probe argument](paper.pdf#page=10) shows why the least eigenvalue matters when a single fixed input is used to count one missing word.

## What the proof establishes

For calibration through order $k$, let $L=2^k$. If one detector has $R<2L$ rows, all its word differences from any one competitor lie along one rank-one direction. A different completion forces $R\ge L+m-1$, where $m$ is the real dimension of the effect span. For $k\ge 2$ and $2\le d$ with $d^2\le L$, the first exact ambiguity for informationally complete detectors in dimension $d$ costs $L+d^2-1$. Uniform stability already fails at $L+d-1$.

| Result | Evidence |
| :-- | :-- |
| Alternating signs on the smallest conflicting panel | [PanelRows.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRows.lean), `core` |
| Common direction for each pair, one full-rank probe, row bound, positive support at equality | [PanelRowBound.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRowBound.lean), `common_ray`, `one_probe`, `row_bound`, `equality_support` |
| Unrestricted six-row lower bound and two normalized informationally complete seven-row tables with all panel and separation claims | [SevenRows.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SevenRows.lean), `seven_row_threshold` |
| Full interval, one-sided extremal trade and calibration error with exact panels | [PanelTrade.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelTrade.lean), [PanelInterval.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInterval.lean) |
| Uniform upper bounds, including a linear estimate when an answer is missing | [PanelStability.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelStability.lean) |
| Failure at the exact instability budget in every stated dimension | [PanelFrame.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelFrame.lean), [PanelInstability.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInstability.lean) |
| Known support, a single counter and arbitrary additional outcomes | [PanelCertificate.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCertificate.lean) |
| Sharp qubit test with a known missing word | [PanelCertificate.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCertificate.lean), `missing_word`, and [PanelCounter.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCounter.lean), `sharp` |
| Single optimal probe in spectral coordinates, singular probes and exact worst loss | [PanelProbe.lean](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelProbe.lean), `minimax` |
| Conditioning of triples from a lower bound on full-word probabilities | [PanelCells](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCells.lean), [PanelSeparation](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelSeparation.lean), [PanelOrdinary](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelOrdinary.lean), [PanelTriple](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelTriple.lean) |
| Additive upper rate from the restricted frame inequality and the number of readers | [PanelRestore](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRestore.lean), [PanelRate](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRate.lean), `general_rate` |
| Symmetric example, exact singular value, every pair cell and lower rate with factor $1/7$ | [PanelBalanced](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelBalanced.lean), `exact_floor`, `all_pairs` and `lower_rate` |
| Observable lower frame bound from pair margins and a sharp sparse scalar estimate | [PanelSparse](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelSparse.lean), [PanelProjection](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelProjection.lean), [PanelObservable](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelObservable.lean), `six`, `exact_recovery`, `from_pairs` |
| Hidden flag, adaptive overlap inequality and exact zero-false-alarm test | [PanelMemory](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelMemory.lean), `overlap_step`, `optimal`, `example_cutoff` |
| One lost direction, all overlaps, explicit inverse and signed bias | [PanelReflection](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelReflection.lean), [PanelInversion](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInversion.lean), `reconstruct`, `inversion`, `bias` |
| Eight- and nine-row witnesses | [PanelBoundary](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelBoundary.lean), `eight_boundary`, `nine_boundary` |
| Three-level interpolation, weights and entry bounds | [PanelFourBit](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelFourBit.lean), `cancellation`, `interpolation`, `entries` |
| General compression bound and constants for four and six pairs | [PanelDual](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelDual.lean), `inverse_energy`, `bound`, `four_pairs`, `six_pairs` |
| Certificates specific to the photonic SIC and a different IC detector giving identical data | [Integer checks](check_photonic.py) and [matrix and error arguments](paper.pdf#page=19) |
| Cases, algebraic signs and sums for the three-pair minimum | [PanelThreeCover](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelThreeCover.lean), [PanelThreeExact](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelThreeExact.lean) and [direct cell sums](check_minimum.py) |
| Normalized directions, compactness, inward step, signed coordinate bound and all twenty cases | [PanelCriterion](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCriterion.lean), `best`, `stable_iff`, `inward`, `combine`, `all_triples` |
| Fixed-SIC lower, upper and finite error certificates | [Integer verifier](check_sensitivity.py) and [certificate data](sensitivity.json.gz), with the operator argument on [pages 23 through 26](paper.pdf#page=23) |
| Physical reference systems as vector ensembles, sharper upper constants, general IC refinement and conversion from matrices to minimal rows | [Manuscript arguments](paper.pdf#page=35) |

The matched-count thresholds, random grouping variance, and unknown-preparation bound are proved in the manuscript. The hardware results are empirical. The Lean proofs cover the six- and seven-word upper bounds of 21 and 31. The sharp examples are checked by [the offline replay](ibm_groups.py).

Most Lean statements use scalar complex amplitudes and allow repeated labels. The symmetric example uses the four real coordinates of a Hermitian matrix. The upper proof only needs a three-dimensional restriction of the usual frame inequality. The paper explains the change of coordinates and how retained reference systems fit the formal test class. A word effect is tested by its quadratic form. The manuscript gives the translation to positive matrices and density-operator tomography. At the boundary a single chosen triple suffices under the IC promise. The formal result `one_probe` is different. It uses one all-yes frequency **on every** next-order panel and works without assuming the detector is informationally complete.

## Reproduce the results

From this directory, run the exact Python checks with Python 3.10 or newer. They require only the standard library. The script checks the qubit examples, the counter and shot counts, 24 rational cases of the original lower construction, 48 cases of the symmetric family, spanning constructions in dimensions 2 through 5 and all 37,850 candidate four-point supports on three through five bits.

```powershell
python -B check_threshold.py
python -B check_inversion.py
python -B check_photonic.py
python -B check_minimum.py
python -B check_sensitivity.py
```

The [inversion checks](check_inversion.py) cover 30 rank-one examples with two different kernel shapes, three qutrit frames, the four-bit weights and 15 six-row examples. The [photonic check](check_photonic.py) generates candidate witnesses numerically. Acceptance uses integer inequalities and outward bounds for the exact input data. Its printed masks are sums of bit weights, so pair 13 is mask 10 and pair 03 is mask 9.

[The minimum check](check_minimum.py) reads the ten integer candidates in the Lean source and constructs the remaining analytic alternatives. Run it from the repository checkout. [The sensitivity verifier](check_sensitivity.py) reads [sensitivity.json.gz](sensitivity.json.gz) next to the script. No optimizer is needed. Keep assertions enabled.

The gzip file contains JSON keyed by increasing decimal pair masks joined with underscores. Each list starts with a lower-bound direction. Four-pair lists then include the finite-error directions at denominators 1,000 and 10,000. These store fifteen blocks and recover the last by zero total. When an upper bound is supplied the next four entries correspond to labels 0, 1, 4, 5. Each has 32 tables in Hermitian coordinate order, positive sign first for each coordinate. Each table holds sixteen blocks. Blocks store the upper triangle by row, one integer for a diagonal entry and two for the real and imaginary parts above it. The common denominator is ten billion. All inequalities are verified from the candidates and the enclosed target vectors.

For the simulated shot counts use Python 3.12 or later with its standard library binomial sampler. The script uses a fixed seed and compares both estimators on the same trials.

```powershell
python -B check_conditioning.py
```

Follow the [main Lean setup](../../formal/ddf-lean/README.md) for the pinned toolchain and dependencies. From this directory run

```powershell
Push-Location ../../formal/ddf-lean
lake build DDF.UnifiedReality.QuantumAndRelativity.PanelCriterion DDF.UnifiedReality.QuantumAndRelativity.PanelInstability
Pop-Location
```

This builds all 30 modules in the paper, including their supporting lemmas. For the complete formal library, run `lake build DDF` in the Lean project. To typeset the manuscript, run `xelatex -jobname=paper main.tex` twice in this directory. The font falls back to Latin Modern Roman if FreeSerif is unavailable.

This AI-assisted working paper has not undergone peer review. The date refers to the manuscript. [License terms](../../../LICENSE.md) cover attribution, reuse of the paper and reuse of the proof code.
