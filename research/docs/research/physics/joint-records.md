# When three feasible pairs cannot share a quantum instrument

[Experiment and controls](records-and-history.md) · [Lean proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/JointRecordCuts.lean) · [Exact calculator](../../../tools/research/records.py)

Two readers pass a calibration test. Add a third reader. Even if each of the three pairs can be realized by a qubit and each trial arm separately admits a joint classical distribution, one preparation and one downstream instrument may still be impossible.

## What is measured

For each fresh trial keep the state, sharp binary observable and downstream device fixed. Every reader reports a bit from the same fine outcome. Ordinary trials give pair disagreement probabilities $d_{ij}$. In separate calibration trials, measure the reference first and compare each reader with that saved bit, obtaining errors $a_i$. In phase trials, apply the coherent difference of the reference projections with no reference readout. Record the pair disagreements $r_{ij}$. The phase operation and the calibration measurement are different physical interventions.

The [paired experiment](../../../papers/quantum-binary-records-ports/main.tex) and [four-rate region](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordRegion.lean) give the exact test for two readers with errors $a,b$. For $d,r$ in the unit interval,

$$
(1-a-b)^2 \le (1-d)(1-r), \qquad (b-a)^2 \le dr.
$$

## A sharp phase response at fixed calibration

The [contrast theorem](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PhaseContrast.lean) projects the region onto one signed observable $z=d-r$. For $a,b$ in the unit interval the full answer is

$$z^2 \le 16a(1-a)b(1-b).$$

Here is a way to see **where** the maximum occurs. Write $m=a+b-2ab$, the disagreement probability of independent errors with these marginals. Independence is unnecessary. Write $U=(1-d)(1-r)-(1-a-b)^2$ and $V=dr-(b-a)^2$. The exact identity is

$$16a(1-a)b(1-b)-z^2=(d+r-2m)^2+2(d+r)U+2(2-d-r)V.$$

Every summand on the right is nonnegative. A deficit of at most $\eta$ in squared contrast therefore pins the observed midpoint within $\sqrt{\eta}/2$ of $m$. Conversely, $d=m+z/2$ and $r=m-z/2$ realize every permitted value through the qubit construction. Pooling the calibration errors loses information. The pooled squared ceiling $[(a+b)(2-a-b)]^2$ agrees with the exact ceiling only when $a=b$.

If a joint device exists, [how much of it can smaller groups identify?](panel-reconstruction.md) The answer depends on the total rank of the effects and on whether the device or the input state is unknown.

## The whole panel when ordinary readings agree

Assume $d_{ij}=0$ for every pair. The four-rate inequalities force all $a_i$ to equal one value $a$. Put $v=4a(1-a)$. For each binary coloring $C$ of the readers, let $\delta_C(i,j)$ be one if their colors differ and zero otherwise.

**Joint criterion.** One finite instrument exists exactly when the matrix $r$ is a nonnegative mixture of the cut matrices with total weight at most $v$. A constant coloring absorbs unused weight. This includes $v=0$, when all phase disagreements vanish.

1. **Necessity.** Choose one reader. Make a second bit by flipping its report exactly when the panel splits. This is a function of an already recorded outcome. Ordinary disagreement with the new bit is zero. The two-reader bound therefore limits the probability of any split in the phase arm to $v$. Each split contributes exactly its own cut to the matrix.
2. **Sufficiency.** Take a pair with zero ordinary disagreement, common calibration error $a$ and phase disagreement equal to the total nonconstant weight. Normalize the positive weights and split each Kraus row into labeled copies scaled by their square roots. In each copy route readers to the left or right pointer by their colors. The resulting instrument is complete, preserves each error rate and realizes every entry simultaneously. For zero weight use the constant cut.

Lean checks `joint_necessary` for arbitrary finite dimensions. The converse `joint_sufficient` constructs a fixed pure qubit with extra outcome labels. `panel_iff` combines the two directions for a nonempty panel. No self-testing statement about the original device follows.

## Three readers, including an interior counterexample

A three-reader cut separates at most two pairs. Thus $r_{12}+r_{23}+r_{31}\le2v$ at ordinary unanimity. Take $a=1/8$, hence $v=7/16$, and set all three phase disagreements to $7/16$. Each pair attains its bound. The perimeter exceeds $2v$. A classical phase distribution nevertheless exists. Use probability $7/32$ on each singleton cut, leaving $11/32$ on unanimity. The obstruction concerns the common device across arms. Two readers cannot exhibit this particular failure, because the pair criterion is sufficient.

A stronger test tolerates **nonzero ordinary disagreement**. Let $p$ and $q$ be the ordinary and phase perimeters divided by two. For binary records these are exactly the split probabilities. The same synthetic reader implies that some error $b$ satisfies the four-rate region at $(a,b,p,q)$. Eliminating $b$ from its two intervals gives the necessary test

$$ |1-2a| \le \sqrt{pq}+\sqrt{(1-p)(1-q)}.$$

Set every ordinary pair to $1/100$ and every phase pair to $2/5$, again at $a=1/8$. Both pair inequalities have strict slack. Yet $p=3/200$ and $q=3/5$ force incompatible intervals. Lean proves the contradiction directly in `interior_obstruction`. Each arm alone is feasible. In the calibration arm assign mass $41/400$ to each single error, $9/400$ to all three errors and the balance to no errors. This even matches the required calibration disagreement $(d+r)/2$. The perimeter test is only necessary outside ordinary unanimity.

## A hierarchy invisible to every smaller panel

This is a mathematical corollary of the checked representation. The counting argument below has an independent rational replay. It has no separate Lean declaration.

For $n$ readers with a constant off-diagonal rate, no cut separates more than $\lfloor n^2/4\rfloor$ pairs. Uniformly mixing balanced cuts attains the bound at every pair by symmetry. Thus the largest rate is $v\lfloor n^2/4\rfloor/\binom n2$.

For $n=2k+1$ and $0<v\le 1/2$, set every rate to $vk/(2k-1)$. Every proper subpanel is feasible by restricting a balanced mixture on $2k$ readers. The whole panel would require a rate at most $v(k+1)/(2k+1)$. The excess is $v/((2k-1)(2k+1))$. A classical distribution for the phase arm alone still exists, since its unscaled ceiling exceeds one half. Hence there is no fixed panel size at which local testing settles the general question.

At $a=1/8$, try four readers and then five. From the research directory run

```powershell
python -B tools/research/records.py 4 1/8 7/24
python -B tools/research/records.py 5 1/8 7/24
python -B -m unittest tools.research.test_records -v
```

The four-reader mixture assigns $7/48$ to each of three balanced cuts. The five-reader separator is ten ones followed by $-6$. In other words, the sum of the ten requested pair rates exceeds six times the budget. To supply unequal rates, enter one rational number per pair in lexicographic order, starting with readers 0 and 1. A mask bit selects one side of a cut, with the final reader fixed at zero. Mask zero stores unused budget. The independent verifier checks either the mixture against every pair or the inequality against every cut. Enumeration grows exponentially and the tool limits panels to ten readers.

## An exact test with nonzero ordinary disagreement

The [signed cell proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SignedRecordCells.lean) extends the representation to binary panels with only the stated rates prescribed. Lean checks extraction from any finite device in `extract_cells` and a qubit realization in `signed_iff`, allowing repeated colorings. [ThreeReaderCriterion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ThreeReaderCriterion.lean) proves the aggregation rule `compress` and the exact four-interval criterion `three_iff`. The independent calculator can generate a Lean proof of either answer.

Choose one coloring for each complementary pair of colorings, including the constant pair. Write $s_{Ci}=+1$ for a zero bit and $-1$ for a one bit, and $t_i=1-2a_i$. **One common device exists if and only if** there are two probability vectors $p,q$ on these cells and signed real numbers $u_C$ with

$$
d_{ij}=\sum_C p_C\delta_C(i,j),\qquad
r_{ij}=\sum_C q_C\delta_C(i,j),\qquad
t_i=\sum_C s_{Ci}u_C,\qquad
u_C^2\le p_Cq_C.
$$

This is a finite second-order cone feasibility problem. Each cell contributes one positive semidefinite two-by-two real matrix with diagonal $p_C,q_C$ and off-diagonal $u_C$. Fixing the last reader to zero takes $2^{n-1}$ cells. The test allows the realizing state and apparatus to vary. Fixing a particular instrument or extra marginals can only add constraints.

**Necessity.** Refine the outcomes to Kraus rows indexed by $w$. Let $X=K_wP_0\sqrt\rho$, $Y=K_wP_1\sqrt\rho$. Use the Hilbert-Schmidt norm. The arm weights are $p_w=\|X+Y\|^2$ and $q_w=\|X-Y\|^2$. The difference in the two calibration weights is

$$u_w=\|X\|^2-\|Y\|^2=\operatorname{Re}\langle X+Y,X-Y\rangle.$$

Cauchy-Schwarz bounds its magnitude by $\sqrt{p_w q_w}$. Put both colorings into one cell, negating $u_w$ for a complemented coloring so that the contributions to each $t_i$ agree with the chosen signs. Summing gives the three linear equations. Another Cauchy-Schwarz bound on the sum of square roots gives the cell inequality.

**Construction.** Use the state $|+\rangle$, the computational basis reference and the sign gate $Z$. For each cell take real numbers $x,y,z$ with $x^2=p_C$, $y^2+z^2=q_C$, $xy=u_C$. For $p_C>0$ use $x=\sqrt{p_C}$ and $y=u_C/x$. Otherwise take $x=y=0$. The inequality makes $z=\sqrt{q_C-y^2}$ real in both cases.

For each of $(l,m)=(x,y),(0,z)$ take two real Kraus rows

$$
((l+m)/2,(l-m)/2),\qquad ((l-m)/2,(l+m)/2).
$$

Report the chosen coloring on the first and its complement on the second. In the plus and minus basis the sum of their effects is diagonal with entries $l^2,m^2$. Thus all rows sum in effect to the identity and the ordinary and phase probabilities in the cell are $p_C,q_C$. The two signed calibration differences before orientation are $lm/2$ and $-lm/2$. Reversing the second coloring adds them with the same sign, yielding $xy=u_C$. This realizes the prescribed data on a single qubit. The code function `verify_cells` checks the four conditions on supplied rational witnesses without building amplitudes.

### Four intervals settle three readers

Choose the constant zero coloring and the three singleton-one colorings. Each arm uniquely fixes its cell probabilities. For $D=(d_{12}+d_{13}+d_{23})/2$ they are $p_0=1-D$ and $p_i=D-d_{jk}$ where $j,k$ are the two other readers. Obtain $q$ from $r$ the same way. Reject any negative mass.

Let $c=u_0+u_1+u_2+u_3$. Then $u_i=(c-t_i)/2$ for singletons and $u_0=(\sum_i t_i-c)/2$. One device exists exactly when four closed intervals, centered respectively at $\sum_i t_i,t_1,t_2,t_3$ with radii $2\sqrt{p_jq_j}$, share a point. For intervals, pairwise intersection is sufficient. After centering, this uses the same one-dimensional feasibility principle as the [unknown baseline experiment](../methods/contrasts.md).

With equal calibration error $a$ and constant pair rates $d,r\le2/3$, the test reduces to

$$|1-2a|\le\sqrt{(1-3d/2)(1-3r/2)}+\sqrt{dr}/2.$$

The perimeter test substitutes $3\sqrt{dr}/2$ for the last term. Here that difference is decisive. Set $a=1/8,d=1/10,r=7/20$. Every pair passes both inequalities strictly. Both arms have positive cell weights. Each singleton contributes $1/20$ ordinary mass and $7/40$ phase mass. The perimeter test passes, yet the two distinct interval centers are $3/2$ apart and the radii sum to less than $3/2$. Even the calibration error distribution alone can give these marginals and the implied disagreement $(d+r)/2$. Give each single error mass $9/80$, all three errors $1/80$ and no errors the balance.

```powershell
python -B tools/research/records.py --triple 1/8 1/8 1/8 1/10 1/10 1/10 7/20 7/20 7/20
```

The exact comparison uses squared radii $x,y$ and squared center distance $h$. The intervals are disjoint if $g=h-x-y>0$ and $g^2-4xy>0$. The command returns $g=3/5$ and $g^2-4xy=1339/10000$. A zero margin would permit contact. [Regression tests](../../../tools/research/test_records.py) compare the three-reader test with the independent cut simplex on 500 unanimity instances, including endpoint and unequal rates.

Append `--lean` to print a Lean proof for the nine numbers you supplied. To check it immediately after building the proof project, run either example below. The first proves impossibility. The second proves existence for unequal rates. The generated proof reduces the device statement to polynomial inequalities and checks them in Lean.

```powershell
python -B tools/research/records.py --lean-check --triple 1/8 1/8 1/8 1/10 1/10 1/10 7/20 7/20 7/20
python -B tools/research/records.py --lean-check --triple 7/16 5/16 5/16 1/2 1/4 1/4 1/4 3/4 1/2
```

## Prior work and next tests

The classical relation between binary disagreement and cut polytopes is established mathematics. See [Huber and Marić, Bernoulli Correlations and Cut Polytopes](https://arxiv.org/abs/1706.06182). For the role of reproducibility in agreement see [Ozawa, Intersubjectivity and value reproducibility](https://arxiv.org/abs/1911.10893). The contribution here is the calibration-dependent scale, its common-instrument converse and the joint counterexamples in the DDF three-protocol model. Publication priority remains open.

The [symmetric panel study](symmetric-panels.md) gives a dual certificate with five readers, an exact size threshold and an interval test. The [four-reader study](four-readers.md) handles unequal rates with independently verifiable certificates. It can leave a boundary case undecided. The [repeated-probe experiment](record-dynamics.md) tests histories of the same device. Experimental application would require sampling intervals and explicit preparation and gate error models.
