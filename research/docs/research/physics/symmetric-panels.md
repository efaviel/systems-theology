# How many readers can share one device?

[Open the interactive calculator](../../../explorer/panels.html) · [Three protocols](joint-records.md#what-is-measured) · [Lean certificates](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PanelEnvelope.lean) · [Exact calculator](../../../tools/research/panels.py) · [Independent checks](../../../tools/research/test_panels.py)

Four readers can each have calibration error $2/25$, ordinary pair disagreement $2/17$ and phase pair disagreement $25/136$. **A fifth reader with the same rates is impossible.** Every four-reader subset works. Each arm on its own passes the natural test using the mean squared report. Combining the arms sharpens the ceiling just enough to expose the failure.

This study asks for a common device when all readers have error $a$ and all distinct pairs have ordinary and phase rates $d,r$. The device itself need not be symmetric. The [signed-cell theorem](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/SignedRecordCells.lean) lets us convert the problem to exact arithmetic. The optimal construction uses at most **three minority sizes**, however many readers there are. One minority size may stand for many individual outcomes.

## Try it

Run these commands from the research directory. The last command asks for all sizes at once.

```powershell
python -B -m tools.research.panels horizon 2/25 2/17 25/136
python -B -m tools.research.panels 4 1/8 7/24 1/12
python -B -m tools.research.panels horizon 1/8 1/8 7/32
```

Read `feasible` for the decision. The two fractions under `squaredTerms` are the squares of two terms whose square roots **add** to the largest possible absolute calibration bias. The target is $T=|1-2a|$. The returned `support` maximizes attainable bias at those pair rates, even when the target exceeds it. If one arm already violates its classical bound, the calculator gives the offending arm and its maximum rate instead.

In the first experiment the five-reader terms are $441/1156$ and $225/4624$. Their square roots sum to $57/68$. The requested $21/25$ exceeds this by $3/1700$. Four readers permit $(\sqrt{559}+5)/34$, which is larger than $21/25$. The last command returns `allFiniteSizes` true. Increasing $7/32$ by only $10^{-12}$ makes the first impossible size **218,750,000,002**. This illustrates the resolution of the arithmetic. It would take a separate measurement model to attach such precision to experimental data.

## What the Lean proof checks

For any real weights $w_i$, let $z$ be the weighted sum of the signs of the reported bits, using $+1$ for zero. Its second moment in the ordinary arm is

$$
X_w=\sum_{i,j} w_i w_j(1-2d_{ij}).
$$

Use $Y_w$ for the same sum with $r_{ij}$ and $t_w=\sum_i w_i(1-2a_i)$. The diagonals are zero disagreement. In each signed cell, the arm masses $p,q$ and signed mass $u$ satisfy $u^2\le pq$. Thus $t_w=\sum zu$ and $X_w=\sum z^2p$. The theorem `weighted_law` proves $t_w^2\le X_w,Y_w$ for arbitrary, even unequal, reader rates.

**Two-arm certificate.** Find affine functions $\lambda,\mu$ nonnegative at every possible $s=z^2$, with $\lambda(s)\mu(s)\ge s$. The inequality $2zu\le\lambda(s)p+\mu(s)q$ holds cell by cell. Summing and using affinity gives the Lean result `dual_bound`,

$$
2t_w\le\lambda(X_w)+\mu(Y_w).
$$

For five equal weights $1/5$, only $1,9/25,1/25$ occur. Take $\lambda(s)=(25s+87)/128$ and $\mu(s)=(29s+3)/28$. Their product equals $s$ at the first two values and exceeds it at the third. Here $X_w=69/85$ and $Y_w=12/17$. Both exceed $(21/25)^2$. Yet the two-arm certificate gives $t_w\le57/68$. The dual also applies to unequal data whenever these weighted averages are known.

`four_but_not_five` proves the obstruction and constructs a four-reader device using five cells. The constant cell has $(p,q,u)=(13/17,43/68,589/850)$. Each singleton has $(1/17,25/272,5/68)$. Relabeling gives a witness on any four-reader subset. The remaining general optimization and extension arguments below are written proofs with executable arithmetic checks.

## The exact finite rule

Fix $n\ge2$. For $k=0,\ldots,\lfloor n/2\rfloor$, put $z_k=1-2k/n$ and $s_k=z_k^2$. Call these possible squares the knots. Their smallest value $\ell$ is zero for even $n$ and $1/n^2$ for odd $n$. With equal weights, the two observed moments are

$$
1-\frac{2(n-1)}n d,\qquad 1-\frac{2(n-1)}n r.
$$

Call the smaller one $X$ and the larger $Y$. Name the corresponding arm distributions $P,Q$ in that order. Reject if either moment lies outside $[\ell,1]$. Otherwise one device exists exactly when $T\le M$ for the following $M$.

Choose consecutive knots $c\le X\le b$ with $c<b$. Either adjacent interval works at an interior knot. Put $L=(b+c)X-bc$ and $H=(1+\ell)X-\ell$. Define

$$
F(c,b)=\frac{\sqrt{c(b-X)(b-Y)}+\sqrt{b(X-c)(Y-c)}}{b-c}.
$$

| Condition | Exact $M$ | Sizes needed |
| :-- | :-- | :-- |
| $XY<L$ | $F(c,b)$ | Two consecutive sizes |
| $L\le XY\le H$ | $\sqrt X$ | At most two consecutive sizes and unanimity |
| $XY>H$ | $F(\ell,1)$ | Unanimity and the most even split |

The last case can occur only for odd $n$. The middle regime includes $X=0$ and all equality boundaries. Each comparison can be made exactly on rational inputs. For $T\le\sqrt R+\sqrt S$, put $g=T^2-R-S$. Accept when $g\le0$ or $g^2\le4RS$. Squaring without checking the sign can reject feasible cases.

## Why the rule is exact

**Reduce to the minority count.** Orient each coloring so at most half the readers report one, reversing its signed mass if needed. Group cells by this count $k$. Cauchy-Schwarz gives $|U_k|\le\sqrt{P_kQ_k}$ for the grouped signed masses. Averaging over readers gives $1-2a=\sum_k z_k U_k$. Both distributions have total one and respective means $X,Y$ for $s$. Conversely, distribute each group's three masses uniformly over all colorings of that size. Every reader gets average sign $z_k$ and every pair splits in fraction $2k(n-k)/(n(n-1))$ of them. Therefore the optimum is

$$
M=\max_{P,Q}\sum_k\sqrt{s_kP_kQ_k}.
$$

For a feasible target and $M>0$, set $U_k=(1-2a)\sqrt{P_kQ_k}/M$. For $M=0$ take every $U_k=0$. Uniform splitting preserves the cell inequalities. Swap the two arm columns back if necessary and apply `signed_iff`. This step constructs a common instrument without assuming that the observed device was permutation invariant.

**When the single-arm bound is sharp.** Cauchy-Schwarz gives $M\le\sqrt X$. For $X>0$, equality requires and suffices that $XQ_k=s_kP_k$. Hence $\mathbb E_P s^2=XY$. For every knot $s$, the products $(s-c)(s-b)$ and $(s-\ell)(s-1)$ are respectively nonnegative and nonpositive. Their expectations give the bounds $L,H$. The two extreme values come from the two distributions of mean $X$ supported on the adjacent knots and the endpoints. Their mixtures fill the entire interval.

**Why three sizes suffice.** For $0<X<1$ in the middle regime, tilt $P$ by $(1-s)/(1-X)$. This removes unanimity. The resulting probability distribution has mean $Z=X(1-Y)/(1-X)$. Use just the two consecutive nonconstant knots bracketing $Z$, or the single knot $Z$ if available. For their masses $R_s$ set $P_s=(1-X)R_s/(1-s)$ and put the leftover at $1$. This leftover is nonnegative. Indeed the first construction above guarantees a distribution with that tilted mean. Among distributions of this mean on the nonconstant knots, adjacent interpolation minimizes the expectation of the convex function $1/(1-s)$. The secant through consecutive knots lies below the function at every other knot. Undoing the tilt therefore uses at most the available mass. Set $Q_s=sP_s/X$. If $X=1$, both arms are unanimous. If $X=0$, $P$ is entirely balanced and $Q$ can mix the endpoints.

Three is sometimes necessary. At $n=4$, $a=1/8,d=7/24,r=1/12$, one has $T^2=X=9/16$ and $Y=7/8$. The moments force equality. On knots $1,1/4,0$ the equations for total mass and the first two moments determine $P=(15/32,3/8,5/32)$ uniquely. All three entries are positive. Then $Q=(5/6,1/6,0)$. The regression test expands this example into individual signed cells.

**Outside the middle regime.** Use the indicated two knots, again called $c,b$. In the adjacent case $Y\le b$ follows from $XY<L\le bX$. The endpoint case contains both means automatically. The distributions with these means give $F(c,b)$ directly. To prove optimality for $0<c<X\le Y<b$, prescribe values at $i=c,b$ and extend affinely,

$$
\lambda(i)=\sqrt{i Q_i/P_i},\qquad
\mu(i)=\sqrt{i P_i/Q_i}.
$$

The slope of $\lambda$ is positive since $Y\ge X$. Squaring the endpoint values shows that the slope of $\mu$ has the sign of $X(b+c-Y)-bc$. In the adjacent case both slopes are positive. Their intercepts are nonnegative because $\lambda(i)\mu(i)=i$ and both functions increase between $c,b$. For instance $\mu(b)\ge\mu(c)$ gives $b\lambda(c)\ge c\lambda(b)$. In the endpoint case both functions are positive between the endpoints. If the slopes are $A,D$, the polynomial identity

$$
\lambda(s)\mu(s)-s=AD(s-c)(s-b)
$$

is nonnegative on every knot in both cases. The dual certificate applies. It attains equality on the chosen masses, proving optimality.

When $c=0$ in the adjacent case, every knot satisfies $\sqrt{s}\le s/\sqrt b$. Cauchy-Schwarz then gives $M\le\sqrt{XY/b}$, exactly the displayed two-point formula. In the endpoint case with $X=\ell$ or $Y=1$, one arm is concentrated at an endpoint. The other arm's mass at that endpoint is maximized by mixing the two endpoints, giving the same formula.

## When can readers be added indefinitely?

The rates work for **every finite size** precisely when

$$
(1-2a)^2\le1-2\max(d,r).
$$

Necessity follows by taking the limit in the single-arm bound. For sufficiency put $x=1-2\max(d,r)$ and $y=1-2\min(d,r)$. Both are nonnegative. Construct a common list of cells indexed by a latent class and all labeled colorings. In each class choose independent reader signs with mean $z$, using the same conditional law for both arms. A pair then disagrees with probability $(1-z^2)/2$.

For $y>0$ use a class of mean $\sqrt y$ with masses $x/y$ and $1$ in the two arms. Put the remaining first-arm mass in a class of mean zero. This gives the required disagreements. In the first class use signed mass $(1-2a)/\sqrt y$ times its conditional law and zero elsewhere. The cell bound follows from $(1-2a)^2\le x$. For $y=0$ use fair signs throughout with zero signed mass. This construction gives a finite device for each requested size.

If the criterion fails, write $h=2\max(d,r)$ and $\delta=T^2-(1-h)>0$. Any $n>h/\delta$ violates the single-arm bound. Restriction to fewer readers preserves feasibility, so binary search locates the first failure. Each size query uses integer square root to locate the adjacent knots and a bounded number of rational operations. Arithmetic cost depends on input bit length.

## Allowing uncertainty in the rates

A five-reader example shows why a range of measurements deserves its own calculation. Set $a=7/50$ and $r=3/10$. Let ordinary disagreement $d$ vary between zero and $3/10$.

| Ordinary rate | Squared bias ceiling | Decision at $T=18/25$ |
| :-- | :-- | :-- |
| $0$ | $1/2$ | Impossible |
| $1/40$ | $13/25$ | Feasible |
| $27/130$ | $13/25$ | Feasible |
| $3/10$ | $49/100$ | Impossible |

Both endpoints fail, yet the data allow a common device. At $27/130$ just two sizes suffice. The ordinary distribution puts $25/52$ on unanimity and $27/52$ on a singleton. The phase distribution puts $1/4$ and $3/4$ on the same two sizes. At zero ordinary disagreement, all ordinary mass is on unanimity, wasting the calibration contribution available from the singleton.

```powershell
python -B -m tools.research.panels 5 7/50 0 3/10 --upper 7/50 3/10 3/10
```

Enter the lower endpoints in order $a,d,r$, then the three upper endpoints. The answer `some` asks whether at least one compatible triple exists. The answer `allSymmetric` asks whether every constant-rate triple in the box works. They can differ. Each witness is an exact fraction.

**Proof for all.** The feasible triples form a convex set. Combine signed cells on a disjoint union, scaling all three masses in each table by its mixture weight. This preserves their inequalities and averages the rates. It follows that checking every corner settles the universal question.

**Proof for some.** Choose the error closest to $1/2$. In each arm transform the disagreement interval into a moment interval and intersect with $[\ell,1]$. An empty intersection rules out the box. Let $U$ be the smaller upper endpoint. One optimum sets that arm at $X=U$.

To see this, increasing the smaller moment toward the larger never reduces $M$. On a two-knot branch, differentiating $F$ in $X$ reduces this assertion to $b(Y-c)(b-X)\ge c(b-Y)(X-c)$, true for $c\le X\le Y\le b$. The middle branch increases too. The expressions agree at the joins. On the diagonal $M$ is increasing because it interpolates $\sqrt s$ between adjacent knots. If both moments lie below $U$, raise the smaller to the larger and continue up the diagonal to $U$. If the other arm already exceeds $U$, raise only the first.

With $X=U>0$, the ceiling increases in $Y$ up to $L/X$, stays flat through $H/X$ and then decreases. On either two-knot branch the derivative in $Y$ has the sign of $X(b+c-Y)-bc$, with the knots for that branch. Take the point of the other interval nearest $L/X$. For $U=0$ the ceiling is zero. This gives the command's `bestRates`.

The existential test even allows different rates for each reader and pair when they share the same respective bounds. Given a feasible heterogeneous table, mix all reader permutations uniformly. The averaged rates stay in the intervals and are symmetric. The reverse uses any symmetric witness directly. The universal test concerns symmetric triples only.

**A margin for the five-reader obstruction.** Give each individual measured error and pair disagreement a common absolute tolerance $\epsilon$ around the first example. The two positive slopes in `five_scores` imply that the right side of the dual bound can rise by at most $(8/5)(25/128+29/28)\epsilon$, and its left side can fall by at most $4\epsilon$. The initial gap is $3/850$. Hence every table remains impossible when $\epsilon<168/284155$. The exact interval test tightens the comparison. At $1/1692$ the answer is still no, while $1/1691$ admits a device. These are deterministic tolerances on rates. Statistical confidence requires a justified joint uncertainty region for the experiment.

## Scope and comparisons

The [finite exchangeable Bernoulli analysis of Fontana and Semeraro](https://arxiv.org/abs/2101.07693) supplies a comparison for count-based extremal distributions. [Nishiyama's Hellinger bound](https://arxiv.org/abs/2010.13548) concerns a related optimization with prescribed means and variances. Here the affinity has a multiplier $\sqrt s$, the allowed support depends on panel size, and the two arm distributions have separately prescribed first moments. [Ozawa's measurement agreement theorem](https://www.nature.com/articles/s41598-024-65927-z) addresses reproducibility of the same observable. The present question prescribes three experimental protocols and finite errors. These comparisons leave publication priority open.

To test the calculation, run `python -B -m unittest tools.research.test_panels -v`. The tests compare 2,197 rational triples per small panel size with the independent two-reader and three-reader rules, check the unanimity face against a cut simplex and enumerate pairs of mass distributions on a quarter grid through nine readers. The latter numerical comparisons are regression checks. The decision procedure itself uses rational arithmetic.

For a next experiment with unequal rates, choose an observable weighted sum before seeing the data, apply `dual_bound`, and compare the rejection with the full signed-cell feasibility problem. A bound with a strict positive margin can be checked against intervals on the measured rates.
