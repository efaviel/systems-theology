# What changes when you keep the second bit?

A device reports two bits. The original experiment records two calibration errors and two disagreement rates. If the raw trials are available, keep one more number. How often does the second bit read positive on the plus arm, compared with the minus arm?

This extra number can double the minimum number of complex scalar rows needed to reproduce the observations. A stronger test also separates three rows from four in cases the first test misses.

[Original paper](../../../papers/quantum-binary-records-ports/README.md) · [Lean proof](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PairedRecordResponse.lean) · [Exact checks](check_fifth_statistic.py)

## A pair of devices

Keep the paper's fixed plus qubit, computational reference and sign flip. Let $a,b$ be the two reference error probabilities. Let $d,r$ be the probabilities of disagreement on $+X,-X$. The fifth number is

$$t=\Pr(B=+\mid +X)-\Pr(B=+\mid -X).$$

Count nonzero complex scalar Kraus rows of one fixed device with deterministic labels. Each row contributes a positive rank-one effect. The cost of an effect is its rank, including zero for an unused label. The measurement may vary subject to the observed numbers. A free random choice of the device would change this cost model.

| Device | $a$ | $b$ | $d$ | $r$ | $t$ | Minimum with all five |
| :-- | --: | --: | --: | --: | --: | --: |
| Projective, second bit constant | 1/5 | 1/2 | 1/2 | 1/2 | 0 | 2 |
| Four equally weighted labels | 1/5 | 1/2 | 1/2 | 1/2 | 4/5 | 4 |

The first device measures $(3Z+4Y)/5$ and always reports $B=+$. The second uses
$G_{ij}=(I+3iZ/5+4jX/5)/4$ with real signs $i,j\in\{-1,1\}$. These four positive rank-one effects sum to the identity. The second bit is positive on 90% of plus trials and 10% of minus trials. The first device gives 100% on both. Discarding $t$ makes the measurements interchangeable for the original task.

The second measurement itself admits a random choice between two projective settings. Nothing here certifies four irreducible outcomes under free classical mixing.

## A test using just three observed numbers

With at most three rows and $0<d<1$ one must have

$$t^2\le |d-r|\,|t|+|1-d-r|.$$

Both agreement and disagreement occur. One group consists of a single row. In the X basis write a row as $(u,v)$ with $p=|u|^2$, $q=|v|^2$ and $x+iy=\overline u v$. Let $\delta_i=p_i-q_i$ and give the single row index 0. Pad the other group with zeros if necessary. Normalization gives $\sum\delta_i=0$. Expanding the remaining two rows' determinant gives

$$1-p_0-q_0+\delta_1\delta_2
=p_1p_2+q_1q_2-2(x_1x_2+y_1y_2)\ge0.$$

Any binary readout has $t=0$ or $t=\pm\delta_i$. For $i=1$ substitute $\delta_2=-\delta_0-\delta_1$. The other cases follow by symmetry or directly. The singleton probabilities are $(d,r)$ or $(1-d,1-r)$, giving the bound.

If both disagreement rates are within $\varepsilon<1/2$ of one half, then $t^2\le 2\varepsilon$. This uses $|t|\le1$ and $|d-r|+|1-d-r|=2\max(|d-1/2|,|r-1/2|)$. For finite samples, apply the test to simultaneous probability bounds, allowing uncertainty in $t$ as well.

**Lean status.** The local module proves the inequality, tolerance rule, concrete Gram examples and their separation. The theorem `observable_stats` now derives all five statistics from the existing DDF measurement on arbitrary finite outcomes. `four_live_rows` counts only nonzero Kraus matrices. The calibration convention maps the positive outcome to Lean's false bit. The exact tests below are mathematical derivations with independent arithmetic checks. They have not yet been formalized in full.

## Exact tests for two, three and four complex rows

Group the labels by parity. Put $k_j$ equal to the signed calibration contribution of the **second** bit. The disagreement group therefore uses $a-b$.

| Group $j$ | $P_j$ | $Q_j$ | $k_j$ | $z_j=(P_j-Q_j)/2$ |
| :-- | --: | --: | --: | --: |
| 0, agreement | $1-d$ | $1-r$ | $1-a-b$ | $(r-d)/2$ |
| 1, disagreement | $d$ | $r$ | $a-b$ | $(d-r)/2$ |

All four rates must be in $[0,1]$, and $k_j^2\le P_jQ_j$ in each group. These are exactly the original feasibility constraints. Write $v v^\top$ for the outer product of a real column vector. Test whether a symmetric two-by-two matrix is positive semidefinite by checking both diagonal entries and its determinant.

### At most four

There must exist two real numbers $s,u$. Set $s_0=s$, $s_1=-s$, $u_0=u$ and $u_1=t-u$. For each group put

$$D_j=P_jQ_j-s^2,\quad v_j=(s_j,z_j)^\top,\quad w_j=(k_j,u_j)^\top.$$

The necessary and sufficient conditions are

$$D_j\ge0,\qquad D_j I+v_jv_j^\top-w_jw_j^\top\succeq0\qquad(j=0,1).$$

If no such choice exists, no number of scalar rows can reproduce the five statistics. Every feasible choice needs at most four. The proof below also gives a construction.

### The full feasible interval for the fifth rate

The two-variable test can be reduced to maximizing a **concave function of one real variable**. Put $h_j=P_jQ_j$, $H_j=(P_j+Q_j)/2$. Restrict $|s|\le\sqrt{\min(h_0,h_1)}$. Keep $s_0=s$ and $s_1=-s$.

For $h_j>0$ set

$$c_j(s)=\frac{k_j s_j z_j}{h_j},\qquad R_j(s)=H_j\sqrt{1-k_j^2/h_j}\sqrt{1-s^2/h_j}.$$

For $h_j=0$, necessarily $s=k_j=0$. Use $c_j=0$ and $R_j=H_j$. Then all feasible responses form the interval $[-T,T]$ where

$$T=\max_s\sum_{j=0}^1(c_j(s)+R_j(s)).$$

To verify the reduction, the matrix before subtracting $w_jw_j^\top$ has first diagonal entry $h_j$, off-diagonal entry $s_jz_j$ and determinant $H_j^2(h_j-s^2)$. Completing the square gives $|u_j-c_j(s)|\le R_j(s)$. If $k_j^2=h_j>0$, the first diagonal entry after subtraction vanishes and the off-diagonal must vanish too, forcing the same center with zero radius. If $h_j=0$, only the second coordinate can vary. Adding the sector intervals gives every response at fixed $s$. As $s$ varies the centers and radii are continuous, so their union is connected. Changing the sign of $s$ reverses the centers and preserves the radii. This proves the interval claim. Each term in the maximum is affine plus a nonnegative multiple of an upper semicircle.

In particular, if $d=r$, both centers vanish and $s=0$ is optimal. The exact endpoint is

$$T=\sqrt{(1-d)^2-(1-a-b)^2}+\sqrt{d^2-(a-b)^2}.$$

For the pair of devices above, $T=4/5$. The second device attains the largest possible response at those four rates. The [additional calibration study](calibrated-parity.md) fixes more observations and tests a new input direction. Its six-row examples retain more data than these five numbers.

### At most three

Try each singleton group $j$ with $P_j+Q_j\le1$ and each sign $\sigma=\pm1$ of its second bit. Write $\ell=1-j$, and set

$$D=1-P_j-Q_j,\quad v=(\sigma k_j,z_j)^\top,\quad w=(k_\ell,t-\sigma z_j)^\top.$$

Three rows suffice exactly when at least one of these four tests succeeds.

$$D I + vv^\top-ww^\top\succeq0.$$

This rule has no continuous search. A zero singleton is allowed. It handles the case where one parity is absent.

### Exactly two

If $d=r=0$ or $d=r=1$, two rows suffice precisely when $k_0^2+k_1^2+t^2\le1$. Otherwise require $d+r=1$ and signs $\sigma_0,\sigma_1$ with

$$k_1=-\sigma_0\sigma_1 k_0,\qquad t=(\sigma_0-\sigma_1)z_0.$$

One row cannot sum to the identity on a qubit. Thus the first successful test in increasing cost gives the minimum.

## Why the tests are exact

Work in the X basis. Write $X',Z'$ for the off-diagonal real and diagonal Pauli matrices in that basis. For each parity $j$, write $S_j$ for the sum of its effects and $H_j$ for the positive second-bit effect minus the negative one. Thus $S_0+S_1=I$ and $-S_j\preceq H_j\preceq S_j$. The diagonal entries of $S_j$ are $P_j,Q_j$.

The two visible coordinates of a Hermitian matrix $H$ are

$$L(H)=\big(\operatorname{tr}(HX')/2,\operatorname{tr}(HZ')/2\big)^\top.$$

In the two sectors $L(H_j)=(k_j,u_j)^\top$. Indeed, the first bit has signed observable $H_0-H_1$ and the second has $H_0+H_1$. Their calibration biases are $1-2a$ and $1-2b$. The second coordinate of $L(H_0+H_1)$ is $t$.

### The two-coordinate lemma

Let $S$ be any positive two-by-two matrix, $D=\det S$ and $v=L(S)$. The possible $w=L(H)$ for $-S\preceq H\preceq S$ are precisely

$$ww^\top\preceq DI+vv^\top.$$

Every such pair is attained with both $(S+H)/2$ and $(S-H)/2$ of rank at most one.

To see this, write $H=\sqrt S\,U\sqrt S$ for a Hermitian contraction $U$. On the support of $S$ this follows by conjugating the inequalities by the inverse square root. Positivity forces $H$ to vanish on the kernel of $S$, so extend $U$ there by zero.

For a real vector $h$ set $A=\sqrt S(h_1X'+h_2Z')\sqrt S$. Its determinant is $-D\|h\|^2$ and its trace is $2h^\top v$. The maximum of $\operatorname{tr}(AU)/2$ is half the sum of the absolute eigenvalues of $A$. The eigenvalues have opposite weak signs, so the maximum equals

$$\sqrt{D\|h\|^2+(h^\top v)^2}.$$

The maximizing contraction can always be chosen traceless, assigning opposite signs to the two eigenvectors even when one eigenvalue vanishes. Thus the visible image of the traceless Hermitian unit ball has the same support function as the full image. Both images are compact and convex, so they agree. Testing all directions $h$ gives the matrix inequality above.

Finally the space of traceless Hermitian matrices has real dimension three. Its unit ball in operator norm is a Euclidean ball in Pauli coordinates. The linear map $U\mapsto L(\sqrt S U\sqrt S)$ has a nonzero kernel on this space because its range has dimension at most two. Move along a kernel direction until the sphere is reached. At that point $U$ has eigenvalues $+1,-1$, so $(I\pm U)/2$ are rank-one projections. Conjugation by $\sqrt S$ gives the promised effects. This step uses complex amplitudes.

### Applying the lemma

**Four rows.** The off-diagonal entries of $S_0,S_1$ are opposites. Dropping both imaginary parts preserves the visible coordinates and increases both determinants by the same nonnegative quantity. The inequalities still hold. The lemma now constructs at most two rows per sector. Conversely any realization gives these inequalities after dropping the imaginary parts.

**Three rows.** One sector must have at most one row. Its effect has rank at most one and its trace cannot exceed one. If its label has sign $\sigma$, then $H_j=\sigma S_j$. This fixes $\operatorname{Re}(S_j)_{12}=\sigma k_j$ and $u_j=\sigma z_j$. The missing imaginary part can be chosen with square $P_jQ_j-k_j^2$. The complement $I-S_j$ has determinant $1-P_j-Q_j$ and visible vector $-v$. Apply the lemma to that complement. This time keeping the imaginary part matters because the singleton must retain rank at most one.

**Two rows.** Two rank-one effects summing to the identity are complementary projections. If both sectors occur, their traces are one and $H_j=\sigma_j S_j$. The equations follow by adding their visible vectors with those signs. Conversely choose the first projector with diagonal $(1-d,1-r)$ and real off-diagonal component $\sigma_0 k_0$. Complete it using its imaginary component. If a sector is absent the lemma applies to $S=I$ for the other sector.

## A separation the short test misses

Take $a=b=1/4$ and $d=r=3/8$. The short test allows $|t|\le1/2$. Only the disagreement group can be a singleton, and it has $k_1=z_1=0$. The full three-row test reduces to

$$\frac14 I-\begin{pmatrix}1/2\\t\end{pmatrix}\begin{pmatrix}1/2&t\end{pmatrix}\succeq0.$$

Its determinant is $-t^2/4$. Thus three rows work exactly at $t=0$. At $t=1/4$ four suffice by taking $s=u=0$ in the four-row test. Two are excluded since $d+r=3/4$. The endpoint formula gives $T=3/4$. So every nonzero response through $3/4$ in absolute value costs exactly four rows. The short test misses the entire range $0<|t|\le1/2$.

## Reproduction and related work

Run `python -B check_fifth_statistic.py` in this directory. Projecting the new tests onto the original four rates recovers the paper's complex row count on all 20,489 feasible grid points with denominator 16. Another 12,537 cases test symmetry in $t$, inclusion of the two-row cases and agreement with the Lean lower bound. A separate check starts with two orthonormal columns of a Householder reflection, varies their relative phase and tries all deterministic label assignments. All 1,008 resulting device cases pass the applicable row tests. These finite checks do not replace the proof.

[Skrzypczyk, Hoban, Sainz and Linden](https://arxiv.org/abs/1908.10085) study the size of parent measurements for specified compatible measurements. [Steinberg, Nguyen and Kleinmann](https://arxiv.org/abs/2105.09925) study certification of three outcomes under a different resource convention. [Cai and Yu](https://arxiv.org/abs/2612.17628) optimize errors of joint approximations, including worst errors on a common state. Here only five numbers are fixed. Their work motivates asking what survives when a joint measurement is summarized.

The new [finite Kraus-family module in TauCeti](https://github.com/TauCetiProject/TauCeti/blob/36fd72e0129c1a9ead2fb1e4776c0d09e9d170cf/TauCeti/Analysis/CStarAlgebra/Kraus.lean) proves invariance of a channel under isometric changes of its Kraus family. Mixing rows across labels can change the recorded statistics. This explains why the operational definition of a record matters even when the total channel is unchanged. For a scalar-output trace-preserving channel the unlabeled output contains only the trace. Its Choi rank alone cannot give the labeled cost.

This is a research note. Priority for the five-statistic classification remains open. The next proof obligation is the two-coordinate lemma in Lean, including the singular case.
