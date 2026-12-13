# What survives when a quantum system leaves records?

Suppose a passing system marks a row of fresh binary probes before it reaches a detector. Each probe stores a noisy trace of the same observable. Can later readers tell how many such records the system could have left?

For the interaction below, each reader's calibration error stays fixed. The sum of ordinary and phase disagreements also stays fixed. Their **difference** contracts by a measured factor at each encounter. This gives a test of an entire proposed history from a single panel of rates. On the [four-reader example](../../../tools/research/FourReaderParity.lean), the least adjustment needed for a shared device is below 0.583 percentage points. Requiring even one of the specified 90% accurate probes raises a certified lower bound to **2.179 percentage points**.

[Standalone Lean proof](../../../tools/research/RecordPersistence.lean) · [Joint experiment](joint-records.md) · [Open dynamics questions](records-and-history.md#6-research-program)

## A probe that acquires a record

Fix a finite system, a density matrix, two complementary reference projections $P_0,P_1$ and one downstream instrument $M$ with an arbitrary number of binary readers. The coupling fixes the reference basis. Each encounter supplies a fresh register with two Kraus operators

$$
A_0=uP_0+vP_1,\qquad A_1=vP_0+uP_1,\qquad u^2+v^2=1.
$$

The amplitudes are real. In the numerical example both are positive. For a reference eigenstate with bit zero, the probe amplitudes are $(u,v)$. For bit one they are $(v,u)$. The system remains in its original eigenspace. The overlap of these two probe states is $s=2uv$. Their error in the displayed readout basis is $e=v^2$, so $s^2=4e(1-e)$.

`Probe.meter` proves completeness. Stacking the two operators gives an isometry by [`Device.isometry`](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordAgreement.lean). The proof attaches the detector by multiplying its Kraus rows by the actual operators $A_b$. The new output contains the probe result as well as the later detector outcome.

- `calibrated_mass` factors the probability of each branch, including the later outcome, after a sharp reference measurement. Repetition gives independent probe errors **conditional on the saved reference bit** in this calibration protocol.
- `probe_error` gives error $e$ for the new register. `same_error` says the earlier interaction leaves each later reader's calibration intact. It applies recursively to stored probes too.
- Two fresh probes disagree with probability $2e(1-e)$, even before conditioning on a reference measurement. The two opposite ordered outcomes each have amplitude operator $uv\,1$, independent of the input. `register_split` sums over the downstream detector. At $e=0.1$ the registers agree on 82% of trials. Each remains 90% accurate against the reference.

These are distinct notions of reliability. At $e=0$ the probes make perfect records of this observable. At $u=v$ their register statistics carry no information about it. The latter case leaves the downstream phase response unchanged.

## The whole panel after repeated encounters

Let $a_i$ be the error against the saved reference, $d_{ij}$ the ordinary disagreement and $r_{ij}$ the disagreement after the coherent sign gate $P_0-P_1$. The downstream readers ignore the extra registers. For any fixed pair, write $d,r$ for its rates without probes. After $n$ encounters, put $t=s^n$. Then

$$
a_{i,n}=a_i,\qquad
d_n=\frac{d+r+t(d-r)}2,\qquad
r_n=\frac{d+r-t(d-r)}2.
$$

One way to see the mechanism is to split a detector row into $X=K_wP_0$ and $Y=K_wP_1$. The ordinary and phase amplitudes are $X+Y$ and $X-Y$. Summing over the new probe gives the two squared amplitudes of $uX+vY$ and $vX+uY$. The diagonal terms survive unchanged and the interference term gains the factor $2uv$. This works for every row and therefore for every pair simultaneously. `Panel.rates` derives the powers by iterating the composed instrument.

The [phase contrast bound](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PhaseContrast.lean) now gives the survival test in `Panel.survival_bound`.

$$
(d_n-r_n)^2 \le [4e(1-e)]^n 16a_i(1-a_i)a_j(1-a_j).
$$

This bound is sharp for an isolated pair. Choose the attaining detector from `PhaseContrast.contrast_iff` before the encounters, then apply the rate identity. If only the calibration error is known, the sign of $uv$ remains open. The squared bound covers either sign. More generally $e$ alone cannot identify the microscopic coupling.

### Test all readers with the same prehistory

For $t\ne0$, keep the observed calibration rates and recover the proposed earlier disagreements by replacing $t$ by $1/t$ in the displayed mixing rule applied to the observed pair. Test **all** recovered rates together with the [signed cells criterion](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SignedRecordCells.lean). Each coloring has ordinary and phase masses $p,q$ and a signed calibration contribution $c$ with $c^2\le pq$. Both mass lists sum to one.

`inverse_iff` makes this necessary and sufficient. The necessity proof allows arbitrary finite input and residual dimensions. The converse constructs a qubit detector from the cells and then physically prepends the probes. For $t=0$, use `history_iff` to retain the two unknown earlier tables. Only their common observed midpoint survives. No division by zero or extrapolation of the missing contrast is needed.

## A four-reader exclusion with a numerical margin

Use the synthetic data below, dividing each entry by 32. Pair order is 01, 02, 03, 12, 13, 23. The numbers are a test of the model, independent of any laboratory claim.

| Arm | Numerators |
| :-- | :-- |
| Calibration | 8, 12, 13, 6 |
| Ordinary | 14, 22, 15, 18, 21, 11 |
| Phase | 15, 17, 11, 22, 10, 20 |

**A small Lean certificate.** The theorem `two_probes_excluded` uses just three numbers. If each can move by at most $1/64$, the contrast for pair 13 remains at least $5/16$ and reader 3 has $a_3(1-a_3)\le1/6$. Reader 1 always has $a_1(1-a_1)\le1/4$. Two or more probes with $e=1/10$ force squared contrast at most $(9/25)^2(2/3)$, strictly below $(5/16)^2$. This rules out the whole panel without needing to know the other thirteen rates.

**A stronger calculation using all sixteen rates.** Let $T_t$ act on the rate vector by fixing calibration and blending the two disagreement tables as above. The matrix is symmetric and $T_t T_b=T_{tb}$. Write $y$ for the data and let $w\cdot x\le C$ be the inequality certified on all jointly feasible earlier tables by [the exact radius checker](../../../tools/research/record_radius.py). For $t\ne0$, put $w'=T_{1/t}w$. Then $w'\cdot T_t x=w\cdot x$. Consequently every admissible history has maximum absolute rate error at least

$$
\frac{w'\cdot y-C}{\sum_j |w'_j|}.
$$

The checker verifies the original coefficients on all eight complementary color classes and checks a feasible table $x_0$. Sending $x_0$ through the probes gives the upper bound $\lVert T_t x_0-y\rVert_\infty$. The table rounds the resulting rational bounds outward.

| Probes with $e=1/10$ | $\lvert t\rvert$ | Lower bound | Upper bound |
| :-- | --: | --: | --: |
| 0 | 1 | 0.00582705105 | 0.00582705110 |
| 1 | 0.6 | 0.02179681292 | 0.07457705107 |
| 2 | 0.36 | 0.03846393001 | 0.11582705107 |

The positive-overlap calculation covers both signs. Negating $t$ swaps the two earlier disagreement arms, and the signed cells allow this swap by exchanging $p,q$ while keeping $c$ fixed in each cell.

This also bounds stronger interactions. Whenever $|b|\le1$, the map $T_b$ can be absorbed into the earlier instrument. In each cell it replaces the masses by $p',q'$ with

$$
p'q'=pq+(1-b^2)(p-q)^2/4\ge pq.
$$

Both transformed masses stay nonnegative and normalized, so every signed constraint still holds. For $|t|\le0.6$ factor $T_t=T_{0.6}T_{t/0.6}$. Thus the one-probe lower bound applies to every such history, even at complete loss of contrast. The upper bounds in the table concern exactly the indicated overlap. The new intervals leave room to optimize both certificates.

### Reproduction

From `formal/ddf-lean` run

```powershell
lake --no-cache env lean -DwarningAsError=true ../../tools/research/RecordPersistence.lean
```

The following independent calculation uses only Python's standard library and the local checker. Run it from the research directory. The exact bounds depend on the supplied rational certificates. The decimal columns are for display.

```python
from tools.research.record_radius import F, RATES, NORMAL, CAPS, dot, bound, nearby

_, _, candidate = bound(4, RATES, NORMAL, CAPS, nearby())

def transform(v, t):
    a, d, r = v[:4], v[4:10], v[10:]
    def mix(x, y):
        return tuple((u+w+t*(u-w))/2 for u,w in zip(x,y))
    return a + mix(d,r) + mix(r,d)

for n in (0,1,2):
    t = F(3,5)**n
    w = transform(NORMAL, 1/t)
    lo = (dot(w,RATES) - F(sum(w[:4]),2) - sum(CAPS))/sum(map(abs,w))
    hi = max(abs(x-y) for x,y in zip(transform(candidate,t),RATES))
    assert 0 < lo <= hi
    print(n,lo,hi,float(lo),float(hi))
```

## What the model leaves open

The contraction and the storage law have antecedents. [Englert's visibility inequality](https://doi.org/10.1103/PhysRevLett.77.2154) relates interference visibility and distinguishability of two paths. Here $s^2+(1-2e)^2=1$ follows by direct calculation for the two specified pure probe states. [Campbell and colleagues, equation (4)](https://arxiv.org/pdf/1901.03335#page=3), exhibit conditional product states in a collision model. [Zwolak, Riedel and Zurek, equations (10) to (12)](https://arxiv.org/pdf/1603.01916#page=3), analyze how distinguishability accumulates across environment fragments. The result here joins a specified interaction to the simultaneous ordinary, phase and calibration criteria for an entire reader panel.

The model assumes a binary reference, fresh registers, one coupling, a retained register alphabet and a final detector without feedback from those registers. If a later interaction coherently undoes a copy before any register is retained, the [reversible copy example](../../../formal/ddf-lean/DDF/Physics/QuantumDecoherenceAndMeasurement.lean) shows how the lost coherence can return. The power law requires the stated causal arrangement.

There is a second ambiguity even within that arrangement. A history with probes can always be described by treating the whole chain as one new detector. Recovering a specific number of probes therefore requires an independent calibration of the downstream response or access to some registers. A direct experiment would vary the number of encounters, check the probe error and split rate, and then test whether every pair keeps its midpoint and shares the same contraction. Deviations can expose memory in the probes, feedback or a changing detector.

The [history reconstruction theorem](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHistoryDynamics.lean) requires accurate readouts and coverage of the events. Here the register is imperfect, and all the interactions are already ordered. Inferring an unknown causal order or selecting a unique realized outcome would require additional evidence. The remaining physical question is which interactions stabilize a readable observable and preserve its records when the environment itself evolves.
