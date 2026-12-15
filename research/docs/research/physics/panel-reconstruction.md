# What disappears when we keep only pairs?

A qubit detector reports three bits. There are two states that give exactly the same probability for **every possible answer on every pair of bits**. The full detector can distinguish every qubit state. To see the missing difference, count how often the number of yes answers is even.

| Observation | State $+Y$ | State $-Y$ |
| :-- | --: | --: |
| Each individual bit is yes | 1/2 | 1/2 |
| Each particular pair of answers, on any two bits | 1/4 | 1/4 |
| Each particular word with even parity | 1/6 | 1/12 |
| Each particular word with odd parity | 1/12 | 1/6 |
| Total probability of even parity | **2/3** | **1/3** |

This is also the [star and triangle example](../review/grounding-incidence.md). Number the events 1, 2 and 3. A cause gets a 1 for every event it supports. The four causes of the star have words 100, 010, 001 and 111. Those of the triangle have words 000, 110, 101 and 011. Pick a model and then a cause uniformly within it. The two columns above result from reversing the probabilities of picking the two models.

The equality concerns the **entire distribution**, with an explicit quantum realization below. It gives no evidence that physical measurements select metaphysical causes. The shared mathematical object is a probability law on named binary records.

[Formal reconstruction](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelReconstruction.lean) · [Sharp examples](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelSharpness.lean) · [Qubit calculation](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/HiddenDirection.lean) · [Exact matrix checks](check_panel_reconstruction.py)

## Three different questions

A reader is a binary function of a single joint measurement outcome. A panel of size $k$ keeps the joint distribution of a chosen group of $k$ readers. We know which reader is which throughout. These claims concern exact probabilities.

| What is unknown? | What pairs determine for a qubit | First possible failure |
| :-- | :-- | :-- |
| The measuring device | Its complete table of effects if one candidate costs at most 4 scalar rows | 5 rows |
| The measuring device, with one candidate informationally complete | Its complete table if that candidate costs at most 6 scalar rows | 7 rows |
| The input state of a known detector | Everything the full readout distinguishes if at most 7 output words are possible | 8 words |

The first two rows require equality of the panel probabilities for all inputs, equivalently equality of the corresponding measurement effects. A spanning set of known input states suffices. The last row compares distributions from two states on **one** fixed detector. It recovers the state itself only when the full detector is informationally complete, meaning it distinguishes every pair of states.

These are worst-case thresholds. Knowing that a detector has a certain size does not tell us that it fails. The distinction between rows and words matters. Two rows can carry the same word. All three thresholds have Lean proofs. The [working paper](../../../papers/quantum-panel-reconstruction/paper.pdf) also explains which differences can survive and how to measure them.

## A detector that hides exactly one direction

Use $m\ge2$ bits and write $U$ for the set of yes answers. Write $s_i(U)=-1$ for yes and $+1$ for no. Set $\chi(U)=(-1)^{|U|}$. Choose distinct readers $i,j$. With the usual Pauli matrices, assign the effect

$$
M_U=2^{-m}\big(I+\alpha s_i(U)X+\gamma\chi(U)Y+\beta s_j(U)Z\big).
$$

Assume $\alpha^2+\beta^2+\gamma^2\le1$. The eigenvalues are $2^{-m}(1\pm\sqrt{\alpha^2+\beta^2+\gamma^2})$. All effects are positive and their sum is $I$ because the three signs each sum to zero. For a state with Bloch coordinates $(x,y,z)$ the probability is

$$
p(U)=2^{-m}\big(1+\alpha s_i(U)x+\gamma\chi(U)y+\beta s_j(U)z\big).
$$

Take $\alpha=\beta=2/3$ and $\gamma=1/3$. Each effect has rank one. The three sign functions are orthogonal under the uniform distribution on words. Hence their observed means satisfy

$$
\mathbb E[s_i]=2x/3,\qquad \mathbb E[s_j]=2z/3,\qquad \mathbb E[\chi]=y/3.
$$

Every omitted bit pairs words of opposite parity. The $y$ term cancels on every proper panel. On the $Y$ axis the formula agrees literally with `GroundingObservations.parity` at parameter $c=\gamma y$. The Lean theorem `same_law` proves the identity. The earlier [grounding lemma](../../../formal/ddf-lean/DDF/Reality/GroundingObservations.lean) also proves a converse. Any scalar difference invisible upon deleting each single bit must be a constant times $\chi$. See `HiddenDirection.kernel`.

This gives an experimental instruction for a calibrated detector of this family. Store the parity bit per trial in addition to the two single-reader averages. One need not store the full histogram to estimate the state. For $n$ independent trials the estimator $3\overline{\chi}$ for $y$ has variance $(9-y^2)/n$. For these two known poles with equal prior probabilities, one trial and the parity rule already succeed with probability $2/3$. Any single fixed proper panel succeeds at best half the time. Pooling separate trials taken on different proper panels still has zero distinguishing power.

For 23 independent, identically prepared copies of one unknown pole, vote according to whether a majority of trials have even parity. Under the stated ideal detector model the success probability is **95.195%**. The exact error is $3^{-23}\sum_{j=0}^{11}\binom{23}{j}2^j$. It remains 50% if each trial retains just one pair chosen before seeing its output. Retaining several overlapping pairs from the **same** trial can reconstruct the full word and is a different experiment.

The same formula gives a calibration warning. A second detector with $\gamma=0$ agrees on **all proper panels for all inputs** and can never recover $y$. The number of labels alone cannot certify informational completeness. The omitted direction here concerns correlations among the output bits. The [four-outcome study](calibrated-parity.md) instead restricts the *input* preparations. Keeping these two restrictions separate prevents a false inference from either experiment.

## How much room can an undetected difference occupy?

For a finite measurement on a $d$-dimensional input, aggregate all contributions with the same word into one positive semidefinite effect $M_w$. The effects sum to $I$. The size convention of the [paired records paper](../../../papers/quantum-binary-records-ports/README.md) gives

$$
R(M)=\sum_w \operatorname{rank} M_w.
$$

This is the least number of nonzero complex scalar rows with deterministic labels. Each row supplies a rank-one positive effect, and a spectral decomposition attains each required rank. It is also the dimension of the direct-sum dilation using the ranges of the effects. It need not be the number of physical components in a laboratory. Coarse graining cannot increase it.

**Rank bound.** Suppose two measurements differ. Choose a smallest set of readers on which the joint tables differ. Write its size as $m\ge1$ and $L=2^{m-1}$. For this set the difference on each word is $+H$ or $-H$ according to parity, for one nonzero Hermitian matrix $H$. Write $r=\operatorname{rank} H$. Then

$$
\boxed{\min\{R(M),R(N)\}\ \ge\ d+(L-1)r.}
$$

In particular if all panels through $k$ agree, a size **strictly below** $d+2^k-1$ on either side forces the complete word effects to agree, whatever the other candidate's size. This identifies every observable word effect. It leaves freedom in the Kraus representation, hidden labels and post-measurement states.

**Proof.** Deleting any one of the $m$ readers adds two adjacent entries of the binary cube. Their differences must cancel. Toggling one bit therefore reverses the difference. Every vertex is reachable by toggles, which proves the parity statement. For general finite labels, probabilities of all-positive events already suffice by inclusion-exclusion.

Group the $2^m$ words into $L$ pairs by omitting the last bit. For $m\ge2$ each pair has a common total effect $S_z=M_{z0}+M_{z1}=N_{z0}+N_{z1}$. For $m=1$ use the common total $I$. If $v$ is in the kernel of $S_z$, positivity forces all four component effects to kill $v$. Therefore the range of $H$ is contained in the range of every $S_z$. Together those ranges span dimension $d$ since the effects sum to $I$. Counting their shared $r$ dimensions $L$ times costs at least $d+(L-1)r$ in total. The rank of each pair sum is at most the sum of the two ranks. This proves the claim on both sides.

The [Lean proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelReconstruction.lean) uses the same dimension argument recursively at each split. It also works inside a branch whose total effect is not the identity. In that case the rank of the branch total replaces $d$. Theorems `first_difference`, `povm_unique` and `device_unique` give the rank statement and its consequences for the existing DDF types.

**Equality for every hidden rank.** Choose a rank-$r$ orthogonal projection $P$. Give each even word effect $P/L$ in one model and each odd word effect $P/L$ in the other. Put $I-P$ on the same fixed word in both. This does not affect the differences. The extra effect is orthogonal to $P$, so both costs are exactly $Lr+d-r$. The [sharpness module](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelSharpness.lean) verifies the matching panels, difference rank and cost for every finite number of readers and coordinate subspace.

## Recovering a state with a known detector

Here the set of possible words is fixed in advance. If two distributions differ for the first time on an $m$-reader panel, their difference on it is a **nonzero scalar** times parity. Every one of the $2^m$ patterns must therefore have at least one possible full word above it. Fewer than $2^{k+1}$ possible words suffice for panels through size $k$ to preserve all the detector's state discrimination. The example with nonzero $\alpha,\beta,\gamma$ attains this threshold at $m=k+1$ for every $k\ge1$.

Theorems `first_on_fixed_table`, `fixed_table_unique` and `state_readout` prove this implication. The first two also apply to arbitrary matrix tables on the same known set. Neither positivity nor an assumed sparse *second* description is needed for the fixed-table argument.

## The sharper cutoff for informationally complete qubit detectors

**Six rows give uniqueness. Seven rows can hide a difference.** In the [Lean example](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SevenRows.lean), two normalized detectors identify every qubit state from their full outputs. They agree on every pair for every input. Yet for the first basis state the probability of 000 is $1/16$ on one detector and zero on the other.

The proof allows extra readers, repeated labels and an arbitrarily large competitor. Let $L=2^k$ for calibration on all panels of at most $k$ readers. Write $R$ for the first detector's total rank and $m$ for the real dimension of the span of its word effects.

1. **Find a direction.** Take a smallest panel on which the two devices disagree. The differences alternate in sign. If $R<2L$, one cell must be empty on the first side, fixing the sign of the positive matrix difference. At least $L$ cells on the first side dominate it. One such cell has only one row, so the difference lies along a single rank-one projection $P$.
2. **Keep adding readers.** Suppose the differences still lie along $P$. Every cell with positive difference costs one row. Every cell that responds to some input orthogonal to $P$ costs another, even if it was already counted. There are fewer than $L$ cells of the second kind. On adding a reader only their children could reveal a new direction. A scalar test that vanishes on $P$ would then have a nonzero difference on fewer than $2L$ cells, contradicting the classical signed support bound.
3. **Count independent effects.** All words outside those exceptional cells lie along $P$. Hence $m\le 1+R-L$. Informational completeness on a qubit means $m=4$. Ambiguity requires at least $L+3$ rows for $k\ge2$.

To attain $L+3$ for $k\ge2$, divide one effect of a four-effect rank-one IC qubit detector among the $L$ even words in one table and among the $L$ odd words in the other. Put the three remaining effects on the same three distinct odd words in both. The remaining odd word carrying only the divided effect makes it possible to recover the original span. At $k=1$ the smallest IC table already costs four. The two-reader detector above attains that cost with matching singleton effects by taking opposite nonzero signs of $\gamma$.

The distinction between words and rows has a consequence for pairs. Seven rows can hide which detector was used. Seven possible words cannot hide a state difference from every pair on a fixed detector.

The [general bound](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRowBound.lean) also proves a calibration rule. If $R<2L$, the original data plus the all-yes frequency of **each** panel of $k+1$ readers on the same full-rank probe determine the measurement.

At the first ambiguous IC budget there is a stronger conclusion. All possible completions form one line segment. For seven rows the experimenter can select **one** triple on which the all-yes probability varies and calibrate that frequency on the maximally mixed state. [Section 4 of the paper](../../../papers/quantum-panel-reconstruction/paper.pdf) gives the proof, a test from a known detector and a procedure using only pair data. At eight rows even the full output distribution on the maximally mixed state can miss a rank-two difference.

## What if calibration is inexact?

The [stability theorem](../../../papers/quantum-panel-reconstruction/paper.pdf) puts a second boundary at five rows for informationally complete qubit detectors calibrated through pairs. At most four rows give a uniform error bound for a fixed number of readers. At five or six rows two detectors can agree arbitrarily closely on every pair and still give disjoint complete output laws on the same input. This leaves the exact six-row uniqueness result intact.

**A direct calibration check.** If a three-bit qubit detector should never return `111`, count that word on the maximally mixed input. For population rate $p$ and pair-answer effect errors bounded by $δ$, the full measurement distance is at most $8p+6δ$. The [qubit construction](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCounter.lean) attains both coefficients together whenever $0<8p+6δ<1$. Finite data need upper confidence bounds for these inputs. With any known set of at most seven allowed words, the [general counter proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCertificate.lean) uses the aggregate rate outside the set.

The [interval classification](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInterval.lean) includes every compatible table, including the endpoints. The [upper estimates](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelStability.lean) and the [sharp obstruction](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelInstability.lean) also hold in higher dimensions under the stated hypotheses. For qubit references with up to six rows, [Section 8](../../../papers/quantum-panel-reconstruction/paper.pdf#page=12) gives a quantitative bound in terms of the smallest singular value of the full reference measurement. It also gives a family forcing the inverse square dependence.

**One further reader.** Consider $m=k+1$ binary readers, $k\ge1$, and let $L=2^k$. Suppose every exact pattern in every $k$-reader marginal has effect error at most $\varepsilon$ in operator norm. Equivalently, this is a uniform error over input states for each such pattern. A bound on a few raw frequencies does not automatically imply it.

Let $D_w=M_w-N_w$ and $s=d+L-1-R(M)>0$. Then

$$
\|D_w\|_{\rm op}\le
\min\left\{1,\sqrt{L/s}\,(\sqrt{\varepsilon}+k\varepsilon)\right\}.
$$

To see this, pair outcomes along the last bit. Let $P_z$ project onto the range of the pair sum $S_z$ for $M$. Put $Q_z=I-P_z$. Since $0\preceq S_z\preceq P_z$ and $\sum_z S_z=I$, the matrix $G=\sum_z P_z-I$ is positive with trace at most $R(M)-d$. Thus $\sum_z Q_z=(L-1)I-G\succeq sI$.

For any word $u$ in pair $z$, $Q_zM_u=0$ and $Q_z N_u Q_z\preceq\varepsilon Q_z$. Since $0\preceq N_u^2\preceq N_u$, this gives $\|Q_zD_u\|_{\rm op}\le\sqrt{\varepsilon}$. From $w$ one can reach a word in pair $z$ by changing at most $k$ bits. Each step reverses the sign of the difference up to error $\varepsilon$. Hence $\|Q_zD_w\|_{\rm op}\le\sqrt{\varepsilon}+k\varepsilon$ for every $z$. Apply the lower bound on $\sum_z Q_z$ to $D_w v$ for a unit vector $v$ and sum the squared inequalities. The bound by one holds for any difference of effects.

If $R(M)<2L$ there is a missing word. Applying the same kernel estimate to that positive competing effect gives the stronger linear bound $\min(1,(k+1)(1+L/s)\varepsilon)$, proved in `linear_stability`. For four qubit rows this is $15\varepsilon$ for any triple from pairs.

The same proof controls hidden directions separately. For the $r$th largest singular value of $D_w$, replace the factor $L/s$ under the square root by $rL/[r(L-1)-(R(M)-d)]$ when the denominator is positive. Sum the previous inequalities over the first $r$ right singular vectors and use the trace bound on $G$ on their left singular space. No claim of optimal noise dependence is made.

### Which input should drive the counter?

For one missing word on $k+1$ bits, a full-rank input with smallest eigenvalue $λ$ gives worst-case loss $\min(1,2^k p/λ+2^{k-1}(k+1)δ)$. The [single-probe proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelProbe.lean) checks that uniform mixing is minimax. If $p>0$ and the optimal bound is below one, every nonuniform spectrum performs strictly worse in the worst case. A probe missing a direction can miss a change of size one.

### When there is no counter

A qubit reference with at most six rows and smallest frame singular value at least $τ$ gives worst-case error of order $\min(1,(n+τ^{-2})δ)$ for $0<τ≤1/4$. The [upper rate](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelRate.lean) uses the full detector, even when individual triples lose informational completeness. The [matching example](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelBalanced.lean) uses four symmetric phases and one residual effect. At $τ=0.1$, pair effects can agree within 0.03 while the probability of odd parity changes by 0.5.

The [hardware replay](../../../papers/quantum-panel-reconstruction/hardware.md) tests the classical compression step and compares four estimators. A direct measurement of the conditioning exponent would require coherent input data.

## Which pairs should a calibration retain?

The [four-bit comparison](../../../papers/quantum-panel-reconstruction/paper.pdf#page=19) uses the ideal four-level measurement in [Yan et al., Supplement S6](https://arxiv.org/pdf/2603.20085#page=18). Subtract one from the printed outcome index. Number bits from zero at the right. Read each pair on a spanning set of known inputs.

* Keeping 01, 12, 13 and 23 determines all sixteen effects under exact calibration.
* Keeping 01, 12, 03 and 23 allows a different informationally complete detector. The full distributions differ by more than 0.074 in total variation on the coherent input $(1,i,1,-i)^T/2$. A test on the added pair 13 misses the change on every computational basis input.

The [integer certificate](../../../papers/quantum-panel-reconstruction/check_photonic.py) checks the ideal design using the [general recovery criterion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelDual.lean). Testing whether measured devices come close enough for useful bounds needs coherent calibration data.

The [three-pair obstruction](../../../papers/quantum-panel-reconstruction/paper.pdf#page=21) rules out every smaller selection. [Theorem 19](../../../papers/quantum-panel-reconstruction/paper.pdf#page=23) characterizes linear recovery using all limiting directions of physically possible changes. [Theorem 20](../../../papers/quantum-panel-reconstruction/paper.pdf#page=24) compares all fifteen four-pair choices and all six five-pair choices at fixed labeling. Keeping five pairs and omitting 23 beats every four-pair choice in worst-case sensitivity. Dropping 12 is uniquely worst among five-pair options.

Run [the exact cell check](../../../papers/quantum-panel-reconstruction/check_minimum.py) and [the sensitivity check](../../../papers/quantum-panel-reconstruction/check_sensitivity.py) from the paper checkout. [PanelCriterion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelCriterion.lean) links the three-pair certificates and proves the abstract margin test and the coordinate estimate. The paper supplies the matrix arguments and the translation from the certificates to probability errors.

## Can pairs tell us if the full detector is informative?

[Theorems 14 and 15](../../../papers/quantum-panel-reconstruction/paper.pdf#page=16) separate recovery of the measurement from recovery of the information it carries. Losing one fully supported combination can preserve all overlaps even when the actual effects are ambiguous. With rank-two effects allowed, two three-bit qubit detectors can agree on every pair and on the full output for the maximally mixed input, yet differ on state identification.

[Theorems 21 and 22](../../../papers/quantum-panel-reconstruction/paper.pdf#page=27) give a measured lower bound on conditioning and the shot cost of detecting a gap. The deterministic inequalities and overlap argument are in [PanelObservable](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelObservable.lean) and [PanelMemory](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelMemory.lean). The concentration proof and physical interpretation of the purified controls are in the manuscript.

## What we measured on IBM hardware

The [Fez and Marrakesh experiment](../../../papers/quantum-panel-reconstruction/ibm-experiment.md) implements the symmetric comparison directly. Across six probes at the smallest Fez setting, the largest empirical total variation of a pair was 1.66 percentage points. On the first probe the odd rate changed by 43.40 points. A separate middle-setting check on Marrakesh found a 41.36-point parity change.

When pair counts use the same shots, grouping matters. [Theorem 23](../../../papers/quantum-panel-reconstruction/paper.pdf#page=30) shows how higher moments of matched counts change the reconstruction threshold. [The replay](../../../papers/quantum-panel-reconstruction/ibm_groups.py) estimates the odd rate of fixed records from pair summaries alone when the groups are shared. The [conditioning calculation](../../../papers/quantum-panel-reconstruction/paper.pdf#page=33) allows unknown preparations on a qubit with a fixed detector.

## What carries back to the grounding problem

The [original grounding study](../review/grounding-incidence.md) counted intermediate causes. Give each cause a positive probability instead. The probability of supporting every event in a group is a one-dimensional measurement effect. Its only possible nonzero rank is one. The quantum bound now says that fewer than $2^k$ causes suffice for observations through size $k$ to recover every profile's total weight. Only one candidate needs the size bound. The competing weights can be different.

If each cause has a distinct profile in each model, the nonzero words give an actual matching of causes and hence an isomorphism of grounding orders. See `asMeasurement`, `recover_order` and `weighted_order`. With duplicates, splitting a cause of mass $p$ into two identical causes of mass $p/2$ preserves the entire experiment. Probability alone cannot count those copies. This is also why measurement effects do not fix a unique microscopic implementation.

For infinitely many intermediates, [summable weights](../review/grounding-incidence.md#what-changes-if-we-measure-probability) recover the aggregate mass of each full profile from all finite panels, even in cases where every compatible finite observation has infinitely many witnesses. The assumptions are stronger than knowing the unweighted counts.

## Verification and prior work

Run the following from `research/formal/ddf-lean`.

```powershell
lake build DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction DDF.UnifiedReality.QuantumAndRelativity.PanelSharpness DDF.UnifiedReality.QuantumAndRelativity.HiddenDirection DDF.Reality.GroundingWeights DDF.UnifiedReality.QuantumAndRelativity.SevenRows DDF.UnifiedReality.QuantumAndRelativity.PanelCounter DDF.UnifiedReality.QuantumAndRelativity.PanelInstability
python -B ../../docs/research/physics/check_panel_reconstruction.py
python -B ../../papers/quantum-panel-reconstruction/check_threshold.py
```

The Lean proofs cover the rank bound for positive matrices, its sharp family, recovery on a fixed table, the state discrimination implication, the Bloch probability calculation, the identical grounding law and the weighted reconstruction results. The Bloch file uses the real unit ball. The Pauli eigenvalue calculation translating it to complex matrices is given above. The [Lean overview](../../../papers/quantum-panel-reconstruction/README.md) lists the verified thresholds, classification, optimal probe and matching conditioning rates. The paper explains the matrix interpretation, reference-system reduction and tighter upper constants.

The [independent arithmetic checks](check_panel_reconstruction.py) use rational Pauli coefficients. They verify positivity, normalization, the rank sum, the effect span and every one-bit deletion for examples with two through eight readers. They also check the two three-bit mixtures and the finite allocation step of the informational completeness argument. The tests do not establish the general bounds.

The scalar support bound predates this work. See [Deza, Frankl and Singhi](https://link.springer.com/article/10.1007/BF02579189), [Kahle, Lemma 9](https://arxiv.org/pdf/0809.0786) and the theory of [combinatorial trades](https://arxiv.org/abs/1810.02296). [Guerini and Terra Cunha](https://arxiv.org/abs/1711.04804) study uniqueness of joint measurements through perturbations. [Skrzypczyk and colleagues](https://arxiv.org/abs/1908.10085) study parent measurement size for compatible measurements. [Haapasalo and Pellonpää](https://arxiv.org/abs/1809.09935) study rank combinations for extreme measurements. [Carmeli, Heinosaari and Toigo](https://arxiv.org/abs/1111.3509) analyze informational completeness of joint measurements. The specific questions here concern the rank cost of the first invisible correlation and the number of readers needed for reconstruction. See the [prior work comparison](../../../papers/quantum-panel-reconstruction/prior-work.md).
