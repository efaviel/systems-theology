# What changes when you read all three bits?

We ran two three-bit measurements on IBM Quantum processors. At the smallest setting on Fez, the largest observed change in the probability of **any event on any pair of bits** was 1.66 percentage points across six inputs. On one of those inputs, the probability of an odd number of ones changed by **43.40 points**. Both comparisons use the same trials.

[Paper, sections 18 and 19](paper.pdf#page=30) · [Counts](ibm-counts.csv) · [Main shots](ibm-words.txt.gz) · [Offline analysis](ibm_analysis.py) · [Grouping experiment](ibm_groups.py) · [Circuit](ibm_circuits.py)

![On the first input at tau 0.05, the maximal changes for the three pairs were 0.57, 1.66 and 0.67 points. Odd parity changed by 43.40 points.](ibm-fez.png)

## Check the headline by hand

Take the $Z+$ input, also called $|0⟩$, at $τ=0.05$. Sum the three Fez main jobs for each measurement. The output words are in the displayed order.

| Measurement | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 | Total |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: | --: |
| M | 6,026 | 274 | 255 | 5,793 | 423 | 6,074 | 5,493 | 238 | 24,576 |
| N | 3,245 | 3,073 | 2,737 | 3,269 | 3,122 | 3,277 | 2,928 | 2,925 | 24,576 |

The odd words are 001, 010, 100 and 111. Adding gives 1,190 versus 11,857. Divide the difference by 24,576. The odd rates were 4.84% and 48.25%, rounded separately.

To compare bits 1 and 3, sum over the middle bit. The four cells for M are 6,281, 6,067, 5,916 and 6,312. For N they are 5,982, 6,342, 6,050 and 6,202. The two cells that increase gain 409 counts together. This gives a total variation of $409/24576$, or 1.66 percentage points. Total variation measures the largest difference on any subset of the four answers. Repeat for the other pairs and all six probes. No larger pair change occurs at this setting.

## The comparison across settings

The reference is the five-row family in [section 8](paper.pdf#page=14). Its ideal smallest singular value is $τ$. With $r=2$, theory predicts an odd-rate increase of 50 points on $Z+$ and a decrease of $3τ^2$ in each pair's 11 rate on $Z-$. The latter input is $|1⟩$. The mean drop uses the fraction of a shot's three pairs equal to 11 as a single score. All entries other than $τ$ are percentage points.

| $τ$ | Ideal 11 drop | Observed mean drop | Max single pair cell, six inputs | Max pair TV, six inputs | Odd gap on $Z+$ | Range over three jobs |
| --: | --: | --: | --: | --: | --: | --: |
| 0.20 | 12.00 | 10.55 | 10.84 | 10.84 | 43.45 | 43.04 to 44.17 |
| 0.10 | 3.00 | 2.60 | 2.73 | 2.73 | 42.98 | 42.69 to 43.15 |
| 0.05 | 0.75 | 0.79 | 1.61 | 1.66 | 43.40 | 42.88 to 43.90 |

The largest empirical discrepancy is sensitive to noise. The signed average on $Z-$ tracks the design more closely. The gap falls short of the ideal 50 points. The data show a large contrast at finite settings. They cannot establish a limiting exponent, prove exact equality, or validate the separate photonic experiment in section 12.

### How much can be inferred?

The confidence calculation assumes independent shots. Half the 5% error budget covers 384 differences simultaneously. For each of 3 settings, 6 probes and 3 pairs there are 7 nontrivial events up to complements. Add 3 parity differences and 3 mean drops. With 24,576 trials per side, the Hoeffding radius is 2.051 points rounded up. At the smallest setting this gives a lower bound of 41.35 points on the parity difference and an upper bound of 3.72 points on all tested pair differences. No independence among pairs on a shot is required.

The remaining 2.5% covers six smallest singular values. The [analysis](ibm_analysis.py) computes seven orthonormal Walsh coordinates from pairs and uses exact rational elimination on the four-column Gram matrix. It brackets each empirical singular value to $10^{-7}$. The statistical radius is much larger at 0.03736 rounded up. Under the model of [Proposition 25](paper.pdf#page=33), all six lower bounds on the detector's smallest singular value are positive, including 0.0063 for M at the smallest setting. Only the qubit dimension and a fixed measurement per configuration are assumed about the devices. The preparation command must reach the measurement only via that qubit. Leakage, correlated errors or changes of the measurement can invalidate the inference. Extending the pair comparisons to every qubit state additionally assumes accurate Pauli preparations.

## What to keep when readers are separate

A single full-word counter is enough for the missing frequency if the raw output is accessible. A different option is available when the readers can agree on shot groups. On each circuit we shuffled the 8,192 recorded shots once and formed equal groups. Within a group, a reader needs only sums of signs from singleton and pair tables. Products of matching group sums contain a contribution from the same shot, plus cross terms whose expected contribution is known.

[Proposition 24](paper.pdf#page=31) gives an unbiased estimate over random assignments for **any fixed record**, even one that drifted. We applied it to each of the three complementary pair and singleton choices and averaged the estimates. With groups of 16, the root-mean-square difference from the complete recorded odd rates was 1.21 points across 108 circuits. With groups of 256 it rose to 4.76 points. This exploratory replay uses the measured records as the target. It evaluates compression error on those trials. It requires extra storage and matched group labels. A lab that saved only one pooled histogram per pair cannot recreate the groups afterward.

## Reproduce the results offline

Use Python 3.12 with the standard library. These commands need no IBM account or network access.

```powershell
python -B ibm_analysis.py
python -B ibm_groups.py
```

The CSV has 132 rows. The first two sets of 12 are the Fez pilot and Marrakesh comparison. Only the 108 rows marked main0 through main2 enter the main estimates. The order column starts at zero within each job. The measurement column $r$ is 1 for M and 2 for N. The gzip file contains one line per main circuit in CSV order, one digit from 0 to 7 per shot in the order returned by the sampler. Each digit represents the corresponding three-bit word. The replay checks every histogram before grouping. The presentation order of circuits does not imply individual execution timestamps.

## Hardware and implementation

The five completed jobs ran December 14, 2026 Pacific time (December 15 UTC). We used the [IBM Quantum Platform](https://quantum.cloud.ibm.com/), Qiskit 2.6.3 and Qiskit IBM Runtime 0.52.1. Fez was the first available pilot to finish and was used for every main job. A separate Marrakesh run checked the middle setting. We selected layouts from reported gate and readout errors before examining counts. The two devices were analyzed separately.

| Processor | Physical qubits in circuit order | Setting | Circuits | Shots per circuit | Total |
| :-- | :-- | :-- | --: | --: | --: |
| ibm_fez | 22, 23, 16, 24 | 0.10 pilot | 12 | 4,096 | 49,152 |
| ibm_fez | 22, 23, 16, 24 | All three, 3 jobs | 108 | 8,192 | 884,736 |
| ibm_marrakesh | 54, 53, 39, 52 | 0.10 check | 12 | 4,096 | 49,152 |

On $Z+$ at $τ=0.10$ the Fez pilot had a 42.90-point odd gap and 1.68-point maximum pair TV. Marrakesh had a 41.36-point gap and 3.91-point maximum pair TV. There was one comparison on the second processor. This is insufficient for estimating a distribution of device variation.

The [circuit](ibm_circuits.py) starts with an input qubit $d$ and three zero ancillas $f,a,g$. A controlled rotation accepts basis amplitudes with factors $1/√r$ and $2τ√r$. A flag distinguishes a rejected second basis amplitude so it cannot interfere with the other branches. The remaining gates mix phases and encode parity. Measured bits in displayed order are $(a,d,f)$. We sum out $g$ by leaving it unmeasured. No result is discarded. Each [compiled template](ibm_layout.py) uses 16 controlled-Z gates on a star, with seed 9 and optimization level 3. The same template is bound to both measurements after compilation. The state preparation precedes a barrier. We used classified sampler output, initialized each shot and disabled gate twirling, measurement twirling and dynamical decoupling.

### Optional circuit checks

In an environment with Qiskit 2.6.3 and NumPy, run the following offline. The figure script also needs Matplotlib.

```powershell
python -B ibm_circuits.py
python -B ibm_layout.py
python -B ibm_figure.py
```

The first script checks 38 input states at six settings against the analytic effects. The second checks the native template for all six probes at each setting, including the assignment of measured wires. [The execution module](ibm_run.py) documents the SamplerV2 options and accepts an explicitly supplied service and instance. No script submits a cloud job when run from the command line. A researcher repeating the physical experiment should check current device connectivity and [their own plan](https://quantum.cloud.ibm.com/docs/en/ibm-quantum-platform/plans-overview) first. The original counts and all offline calculations remain usable if the devices change.
