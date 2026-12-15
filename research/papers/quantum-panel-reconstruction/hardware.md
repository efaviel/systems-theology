# How much do the pair histograms leave out?

The two devices together recorded 6,639,808 shots. On the triples tested here, a single extra count always recovered the original three-bit histogram. For prediction, retaining that count without statistical adjustment gave a slightly higher mean error than estimating the triple by maximum entropy from its three pairs.

[Paper, section 9](paper.pdf#page=15) · [Replay code](hardware.py) · [Experiment by Maciejewski et al.](https://arxiv.org/abs/2101.02331) · [Authors' data](https://github.com/fbm2718/QREM/tree/407a66797360ccbbad61ec817224dab87312645b/QREM/saved_data/mitigation_on_marginals) · [Original preprocessing](https://github.com/fbm2718/QREM/blob/407a66797360ccbbad61ec817224dab87312645b/QREM/examples/DDOT_analysis_and_noise_mitigation/01_DDOT_results_pre_processing.py)

## Reproduce the comparison

From this directory run the following with standard Python 3.10 or later. The recorded numbers use Python 3.12.10.

```powershell
python -B hardware.py --download
```

The first run fetches only the two pinned DDOT count files. They stay in the local research build directory. Subsequent runs work offline. The script checks the file digests and reads literal count entries without unpickling Python objects. It checks preparation and shot totals. Use `--splits 1` for the first split only. The default is 20.

| Readout | Inputs | Shots | Triples per input | Tables with multiple feasible histograms |
| :-- | --: | --: | --: | --: |
| IBM Melbourne, 15 bits | 724 | 6,135,808 | 5 | 3,346 of 3,620 |
| Rigetti Aspen-8, 23 bits | 504 | 504,000 | 7 | 3,465 of 3,528 |

The IBM output strings are reversed to agree with the input coordinate order. An error bit equals the measured bit XOR the prepared bit. Take successive disjoint groups of three, starting at position zero. Aspen-8's two leftover bits are ignored. The same shot contributes to multiple tables. The tables are equally weighted, irrespective of shots.

## An example that can be checked by hand

On Aspen-8 for input `01010011011110011101110`, positions 12, 13 and 14 in zero-based order gave the widest interval. These are counts in 1,000 shots. The endpoint rows are constructed alternatives. [Figure 2](paper.pdf#page=15) plots both against the observation.

| Count of 111 | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| Minimum | 153 | 95 | 0 | 109 | 140 | 334 | 109 | 60 |
| Recorded | 103 | 145 | 50 | 59 | 190 | 284 | 59 | 110 |
| Maximum | 44 | 204 | 109 | 0 | 249 | 225 | 0 | 169 |

For any pair of positions, sum over the omitted position. The resulting four counts agree in all three rows. Moving the 111 count up by one adds one to every odd word and subtracts one from every even word. The first cell to hit zero stops the motion. Odd parity has probability 29.5% at the first endpoint, 49.5% in the actual data and 73.1% at the second endpoint. The endpoint laws differ in total variation by $4(169-60)/1000=0.436$. The largest IBM diameter is $0.15625$. The median diameters are much smaller at $0.007324$ on IBM and $0.032$ on Rigetti.

## Held-out prediction

Each bin is split with independent fair coin draws on its observed count. Seeds run from 20261214 through 20261233. The three training pairs determine a segment. The midpoint bisects that segment. At the entropy maximum, the product of the four odd counts equals the product of the four even counts, so one-dimensional bisection suffices. For a collapsed segment all estimates agree. The extra count recovers the entire training histogram. The blend averages it with the entropy estimate.

| Mean held-out total variation | Pair midpoint | Pair maximum entropy | Pairs plus raw 111 | Half blend |
| :-- | --: | --: | --: | --: |
| IBM | 0.013372 | 0.011530 | 0.011563 | 0.011517 |
| Rigetti | 0.045259 | 0.043786 | 0.044284 | 0.043921 |

In each of the 20 splits, for each device, the mean error using the raw count was below the midpoint error and above the entropy error. The ranking can reverse on individual tables. On the first IBM split the raw count beat the entropy estimate 1,231 times, tied 996 and lost 1,393. On Rigetti it won 1,207, tied 871 and lost 1,450. The split comparison is exploratory. It reuses the same shots, ignores drift and does not compare independent calibration runs.

## Single-probe calculation

For 89 IBM pairs of prepared strings differing at one bit, hold every other input fixed and retain that bit and its next two cyclic neighbors. Relabel both readouts using the same zero-input string. The ideal outputs are 000 and 100. No matching preparations were available on Aspen-8.

Interpret the two observed distributions as the two diagonal entries of a qubit measurement. For each pair let $p_t$ be the 111 rate with weight $t$ on the first input, and let $δ$ be the largest empirical pair-answer error against the ideal readout over both inputs. The probe formula gives $\min(1,4p_t/\min(t,1-t)+6δ)$. This reweights two empirical distributions. It does not create an extra measurement.

| First input weight | Cases with bound below one | Mean capped bound |
| --: | --: | --: |
| 0.10 | 18 | 0.961241 |
| 0.25 | 24 | 0.956624 |
| 0.50 | 25 | 0.954227 |
| 0.75 | 25 | 0.954273 |
| 0.90 | 25 | 0.954414 |

The median observed full error was 0.223022 and the median bound was one. The ordering of these bounds follows algebraically from nonnegative rates. A stronger special-purpose bound is available here because each ideal answer is deterministic. Every erroneous triple spoils at least two pairs. Summing the three probabilities of pair failure and dividing by two gives an upper bound of $3δ/2$ on the full error. The code checks both inequalities.

## From the historical data to a controlled experiment

Computational-basis inputs alone leave the off-diagonal effects undetermined. The diagonal channels constructed here cannot distinguish all qubit states. We tested the [symmetric five-row reference](paper.pdf#page=14) separately with six Pauli preparations on IBM Fez. IBM Marrakesh supplied a check at the middle setting. See the [direct experiment, counts and confidence analysis](ibm-experiment.md).

The exponent remains a theoretical result. A precision test should estimate the reference measurement independently, vary the setting over a wider range, quantify drift and separate preparation error from detector error. The missing-word protocol is another experiment. It requires a verified missing reference word and a hidden direction rotated relative to a fixed probe.
