# Which modal questions have to travel together?

[Joint evidence](joint-evidence.md) · [Classifier](../../../formal/ddf-lean/DDF/FrontierDiscovery/QuantifiedModalOntologyAndHigherOrderCollapse.lean#L586) · [Observation proofs](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean)

Imagine two researchers comparing a collection of proposals about creation. Each can see every three-way table of the four modal switches. They agree on the fraction of all proposals that permit contingent creation. **Among proposals that pass the consistency test, their answers can differ by as much as $3-2\sqrt{2}$, about 17.16 percentage points.** Both researchers can be using the same definition of consistency.

## Three questions about one collection

Write $R$ for rigidity of positivity, $E$ for domain expansion, $S$ for domain shrinkage and $D$ for the presence of a distinct accessible pair. A cell lists the switches set to true. The five consistent cells are

$$
D,\quad SD,\quad ED,\quad ESD,\quad RES.
$$

Only $D$ and $SD$ allow a Godlike being with contingent creation. In the underlying model, contingency requires an actual individual that could be absent. The experiment puts arbitrary nonnegative weights summing to one on all sixteen proposals. These weights describe a collection under review. They supply no prior probability for the existence of God.

Let $V$ be the weight of the five consistent cells and $C$ the weight of the two that allow contingent creation. Each recorded marginal retains the full joint distribution of the switches it covers.

| Quantity | Exactly which collections of marginals suffice for all weights? | Largest gap when all triples agree |
| :-- | :-- | :-- |
| $V$ | Must include the four-way table | $1/8$ |
| $C$ | Some table must contain $R,E,D$ together | $0$ |
| $C/V$ for $V>0$ | Must include the four-way table | $3-2\sqrt2$ |

The [panel theorems](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean#L312) permit arbitrary computations on the retained tables. A new statistic computed before discarding the complete records can change these answers.

## Why the conditional gap is sharp

Let the smaller accepted weight be $a$ and the larger $a+d$. Both have the same contingent weight $x$. With all triples fixed, differences in cell weights alternate in sign, including a difference of $d$ at $ED$. Expansion is on in that cell, so it contributes to $V$ and lies outside $C$. The table with smaller accepted weight has at least $d$ there, so $a\ge x+d$. For $d>0$ the gap satisfies

$$
\frac{xd}{a(a+d)}
\le \frac{xd}{(x+d)(x+2d)}
\le \frac{1}{3+2\sqrt2}.
$$

The last inequality reduces to $(x-\sqrt2\,d)^2\ge0$. When $d=0$ the two shares agree.

To attain equality, start one table with a unit in each of the eight even cells and the other with a unit in each odd cell. Add $\sqrt2-1$ to cell $D$ in **both** and divide every entry by $7+\sqrt2$. All triples still match. The two conditional shares become $\sqrt2/(1+\sqrt2)$ and $\sqrt2/(2+\sqrt2)$. The [Lean construction](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean#L187) checks normalization, positive acceptance, agreement and equality in the bound.

## Two ways to improve the record

**With pairs alone, estimate $C$.** For each of $RE$, $RD$ and $ED$, compare the two answers with the target $R=0,E=0,D=1$. Score two agreements as $2$, one as $-1$ and none as $0$. Add the three mean scores, add one, then divide by eight. The result can be slightly negative. Its absolute error is at most $1/8$.

This is the smallest possible worst-case error for these three pairs. On the face $S=0$, distribute equal weight among the four even cells in one table and the four odd cells in another. Every marginal missing at least one of $R,E,D$ agrees, yet $C$ differs by $1/4$. Any estimate common to both misses at least one by $1/8$. See [the estimator and lower bound](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean#L389).

**With triples, keep one additional count.** Record how often an even number of switches were on. Given all triples, that one rate determines the whole table. More generally, a scalar mean of a score $f$ repairs the missing information exactly when its alternating sum $A(f)=\sum_u(-1)^{|u|}f(u)$ is nonzero. Its change between matching tables has magnitude $|A(f)|\,|\Delta V|$.

For scores in $[0,1]$, the [largest possible multiplier](../../../formal/ddf-lean/DDF/Reality/SwitchSeparation.lean#L450) is eight. The even-count question attains it. Thus if two proposals for the table both fit the same reported even rate within $\varepsilon$, their consistency masses differ by at most $\varepsilon/4$ so long as the triple tables are exact.

## Replay

From the research directory with the imported modules built, run

~~~powershell
Set-Location -LiteralPath .\formal\ddf-lean
lake --no-cache env lean -DwarningAsError=true DDF/Reality/SwitchSeparation.lean
~~~
