# Four imperfect observers and one shared instrument

[Three protocols](joint-records.md) · [Lean proof](../../../tools/research/FourReaderParity.lean) · [Search and verify](../../../tools/research/four_readers.py) · [Error bounds](../../../tools/research/record_radius.py) · [Repeated probes](record-dynamics.md)

An observer can be a physical register, such as a detector that reports a click or no click. [NIST describes examples of single-photon detectors](https://www.nist.gov/pml/productsservices/quantum-networks-nist/technologies-quantum-networks/single-photon-detectors). A register can be fallible, correlated with another register, or sensitive to the measurement procedure. The model asks whether **one** state and one reading device could account for all the rates. Consciousness plays no part in this test. For background on reproducibility see [Ozawa](https://www.nature.com/articles/s41598-024-65927-z).

Write $a_i$ for disagreement with the reference when the reference is read first. Write $d_{ij}$ and $r_{ij}$ for disagreements in the ordinary and phase protocols. Order the six pairs as 01, 02, 03, 12, 13, 23.

## Every three readers work together. The four do not.

Divide every entry of this table by 32.

| Rates | Entries |
| :-- | :-- |
| Calibration | 8, 12, 13, 6 |
| Ordinary | 14, 22, 15, 18, 21, 11 |
| Phase | 15, 17, 11, 22, 10, 20 |

Each arm separately has a positive classical realization. Every three-reader restriction admits a joint device. Yet the following [necessary inequality](../../../tools/research/FourReaderParity.lean#L192) fails by $1/4$.

$$
4d_{02}-2d_{12}+6d_{13}-2d_{23}+3r_{01}+r_{02}+r_{12}+4r_{23}
\le 8\sum_i a_i.
$$

It follows from a weighted bound on the sum of calibration biases. In cell order 0 through 7 use weights $(4,2,2,0,2,0,0,2)$ and bound each $\sqrt{p_m q_m}$ by $(\lambda_m p_m+q_m/\lambda_m)/2$, with $\lambda_4=2$ and all others one. Slack terms in $p_5$ and $q_3$ remove the two remaining free parameters. The sum of absolute coefficients is 55. Thus moving every observed rate by less than $1/220$ cannot rescue the device.

## The sharp numerical question

How far is that table from the nearest realizable one in maximum absolute error? [Independent rational verification](../../../tools/research/record_radius.py) gives

$$
0.00582705105 < \mathrm{distance} < 0.00582705110 .
$$

About **0.583 percentage points** of common tolerance suffice. These are bounds on the optimal common tolerance, with no statistical coverage claim. A candidate search used Clarabel. The check uses only integer and rational arithmetic.

For the upper bound, verify eight nearby signed cells and recompute the rates. For the lower bound let $w$ be a linear functional on the rates. In cell $m$ let $s$ be its signs and $c$ its cut indicators. Set $L=\beta-w_d\cdot c$, $R=\gamma-w_r\cdot c$. The checker establishes $L,R\ge0$ and $(w_a\cdot s/2)^2\le 4LR$ in every cell. This bounds the signed cross term by $Lp+Rq$ since $u^2\le pq$. Sum, using normalization of both arms, to bound the score by $\sum w_a/2+\beta+\gamma$. Divide the observed excess by $\|w\|_1$. [Tests](../../../tools/research/test_record_radius.py) perturb both certificates.

## Why two additional numbers matter

For each mask $m$ let $s_i=1-2m_i$, fixing reader 3 at sign $+1$. Global reversal preserves every pair disagreement. On complementary pairs of colorings, each arm's six pair rates leave one parameter. [Lean gives the inversion](../../../tools/research/FourReaderParity.lean#L106),

$$
8p_m=1+\sum_{i<j}s_i s_j (1-2d_{ij})+\theta s_0s_1s_2.
$$

Use $r$ and $\phi$ for $q$. Nonnegativity gives an interval for each parameter. The [joint condition](../../../tools/research/FourReaderParity.lean#L380) requires one common pair of parameters and, for all directions $w$,

$$
|w\cdot (1-2a)|\le \sum_m \sqrt{p_m q_m}\,|w\cdot s_m|.
$$

The search uses the equivalent unanimous cell masses $p_0,q_0$. The 20 tested directions up to sign consist of twelve $e_i\pm e_j$ and eight sign vectors. They arise from the normals to independent triples of the eight sign columns, as in the [zonotope half-space construction](https://archivedsite.air.cs.tum.edu/Main/Publications/Althoff2010a.pdf#page=33). Each parity class of columns is an orthogonal basis. A triple from one class leaves its fourth column as normal. With two from one class and one from the other, the normal is proportional to a sum or difference of the two remaining columns of the majority class. [The tests enumerate them](../../../tools/research/test_four_readers.py). A positive certificate supplies actual cells. A negative one checks exclusions on a covering of the whole parameter rectangle. Thus trusting a returned decision does not require trusting a claim of search completeness.

The second example, `--conflict`, is stricter. Every direction separately can pass. At $(p_0,q_0)=(25,9)/128$ only $(0,1,1,0)$ fails. At $(27,12)/128$ only $(1,1,1,1)$ fails. No one choice satisfies both. This is the same logical issue as asking whether [several readings](../text-to-logic/COMPILATION.md) can be adopted together.

~~~powershell
python -B tools/research/four_readers.py --example | python -B tools/research/four_readers.py --example --verify -
python -B tools/research/four_readers.py --conflict | python -B tools/research/four_readers.py --conflict --verify -
python -B tools/research/record_radius.py
python -B -m unittest tools.research.test_four_readers tools.research.test_record_radius
~~~

The solver can return `UNKNOWN` at a precision or work limit. For a history with additional weak probes, [account for lost phase contrast](record-dynamics.md) before interpreting a shared device.
