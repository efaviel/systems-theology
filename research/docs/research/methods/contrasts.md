# What can a panel distinguish when its zero point is unknown?

A panel reports three readings. One explanation predicts $(0,1,0)$ and another predicts $(2,3,2)$. An unknown shared offset makes them indistinguishable, even with perfect instruments. A different explanation predicting $(0,1,1)$ changes the last contrast. Whether the panel can resolve that change depends on error bounds and on which readings can fail together.

The [Python implementation](../../../tools/research/contrasts.py) computes the minimum number of origins that would have to fail across the two accounts. When the budget allows it, the program constructs a record that fits both. It also shows which distinctions in an ordered score remain observable. The [tests](../../../tools/research/test_contrasts.py) compare the algorithms with direct enumeration.

Run from `research` in PowerShell with the Python standard library.

```powershell
python -B -m tools.research.contrasts
python -B -m unittest tools.research.test_contrasts -v
```

## Assumptions to settle before counting evidence

1. **A common record.** Every candidate predicts one real signal per row. The observer can inspect all the rows together. Each candidate may posit its own unknown additive offset, fixed across the entire panel. A drifting baseline, an unknown gain or a separate offset for each origin needs another model.
2. **Closed error bounds.** Each reliable observation lies within its candidate's stated tolerance, including the endpoints. Tolerances may vary by row and candidate. They are deterministic bounds. No distribution, independence or confidence level is assumed. The Python version works with finite panels and rational inputs. Pass integers, fractions or strings such as `"0.25"` and `"1/4"`. Floats are rejected.
3. **Shared origins.** A failed origin can emit arbitrary values for all its rows. Give copies from one failure source the same identifier. Each account may discard at most $f$ distinct origins without telling the observer which ones. Two rival accounts can discard different sets. These sets can cover up to $2f$ origins together.
4. **A specific answer.** Exact recovery of a label requires separation of every pair needing different labels. Two candidates with the same answer may share a record. A worst-case guarantee is conditional on the candidate set, tolerances and failure model.

## From one row to a whole panel

The model and overlap criterion are [RelativeEvidence.lean](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/RelativeEvidence.lean), especially `common_iff`, `overlap_iff_cover` and `recovery_iff`. The interval sweep below is a finite implementation derived from that criterion.

Let $d=b_y-b_x$ be the difference between the two possible offsets. Row $i$ can satisfy both accounts if their intervals of possible readings intersect. With predicted signals $x_i,y_i$ and tolerances $e_i^x,e_i^y$, this requires

$$
d\in I_i=[x_i-y_i-(e_i^x+e_i^y),\ x_i-y_i+(e_i^x+e_i^y)].
$$

Intersect all the intervals from each origin. An empty intersection forces that origin into at least one fault set. Keep it in the origin count $n$ even though it contributes no endpoints. For the remaining intersections, sweep the endpoints in order, counting starts before ends at the same coordinate. Touching intervals share a possible offset.

Let $h$ be the maximum number of origin intervals covering a single offset. **The minimum size of the union of fault sets is $n-h$.** At any offset at most $h$ origins can be reliable for both accounts. Conversely, at an offset of maximum depth, excluding the other $n-h$ origins is sufficient. The sweep takes $O(m+n\log n)$ arithmetic and comparison operations for $m$ rows and $n$ origins, assuming constant-time identifier lookup.

If $n-h>2f$, the two candidates are distinguishable. Otherwise split the excluded origins between two sets of size at most $f$. Set $b_x=0$ and $b_y=d$. Where both accounts trust a reading, take the larger lower endpoint of the two reading intervals. Where only one trusts it, use that account's shifted prediction. This constructs the ambiguous record. With no jointly reliable origin, zero is a valid offset choice.

## Why five trials sometimes become nine

The [three-mechanism model](../../../formal/ddf-lean/DDF/FrontierDiscovery/AgencyAuthorshipHardeningAndGrace.lean) defines a menu with three bits. The internal mechanism follows the reason bit, the clamp follows the external bit, and the proxy follows the proxy bit. The model allows all eight menus. A singleton menu turns on exactly one bit. The following examples assign **one distinct origin per trial** and allow $f=1$.

| Counts of menus 100, 010, 001 | Per-reading tolerance | Minimum fault unions for internal/clamp, internal/proxy, clamp/proxy | All recoverable? |
| :-- | :-- | :-- | :-- |
| 2, 2, 1 | 1/5 | 3, 3, 3 | Yes |
| 2, 2, 1 | 1/4 | 2, 1, 1 | No |
| 3, 3, 3 | 1/4 | 3, 3, 3 | Yes |
| 3, 3, 3 | 49/100 | 3, 3, 3 | Yes |
| 3, 3, 3 | 1/2 | 0, 0, 0 | No |

Each difference between binary predictions is $-1$, $0$ or $1$. With common tolerance $\varepsilon$, two rows give incompatible offset intervals only when their differences are more than $4\varepsilon$ apart.

- **Below 1/4**, a nonzero difference and zero can conflict. Each pair of mechanisms must disagree on at least $2f+1$ rows, since otherwise those rows can all be discarded. A binary menu contributes at most two of the three possible pair disagreements. Hence $2m\ge 3(2f+1)$, requiring at least five rows for $f=1$.
- **From 1/4 up to but excluding 1/2**, zero touches or overlaps both signs. Each pair needs at least $2f+1$ rows of each sign. The same counting argument gives $2m\ge 3(4f+2)$, requiring at least nine rows for $f=1$.
- **At or above 1/2**, even opposite signs overlap. No number of these binary menus suffices.

[InterventionCodes.lean](../../../formal/ddf-lean/DDF/UnifiedReality/MindBioAndFormation/InterventionCodes.lean) proves the sharp minima $3f+2$ and $6f+3$ and the impossibility result in `low_iff`, `middle_iff` and `impossible`. The executable examples exhibit the two attainable designs. The tests check the necessary counts on every multiset of four and eight menus. These are mathematical mechanism models. They do not establish psychological classifications.

### Counterexample with shared failures

Use the five-trial design but let identical menus share a failure source. Run this example from the same PowerShell directory.

```powershell
@'
from tools.research.contrasts import contrast, singleton_panel
x, y, _ = singleton_panel((2, 2, 1), "1/5")
for origins in [range(5), "AABBC"]:
    result = contrast(x, y, origins, f=1)
    print(result.intervals, result.minimum_failures, result.witness)
'@ | python -B -
```

Separate trials require three failures across the two accounts. Grouping leaves just three origins, with disjoint offset intervals. One can be kept, so two failures suffice. The implementation returns $d=-7/5$, with A failed under the internal account and C failed under the clamp account. Both fit

$$(-7/5,-7/5,-1/5,-1/5,0).$$

For example, both accounts trust the B rows. The internal prediction there is zero and the shifted clamp prediction is $1-7/5=-2/5$. The record is exactly $1/5$ from each. The observer has no way to decide which set of failures occurred.

## Which score distinctions survive?

Suppose the proposed score $P$ orders a finite set of choices. For each distinct level $t$ below its maximum, consider the split between $P\le t$ and $P>t$. Keep the split only if **every** pair crossing it has disjoint possible records and every candidate value function gives the higher side at least as much value as the lower. Count the retained levels strictly below each choice to obtain its new rank. Tied scores stay tied. The maximum level is omitted because it never contributes to a rank.

[ObservableProxy.lean](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/ObservableProxy.lean) proves that this rank preserves every strict distinction available to an admissible score. Admissibility requires preserving the original weak order, decoding from records and nondecreasing expected value under Gibbs reweighting for every strictly positive prior and every supplied value function. The [Goodhart monotonicity theorem](../../../formal/ddf-lean/DDF/FrontierDiscovery/GeneralGoodhartMonotonicityAndLumpableEmergence.lean) connects that last requirement to pairwise value order. The Python function `observable_proxy(scores, values, overlap)` accepts a symmetric overlap test on choice indices and a finite list of value vectors. Its guarantees extend only to those scenarios.

The demo uses exact two-row readings with zero tolerance and no faults.

| Choice | Proposed score | Signal | Value 1 | Value 2 | Rank |
| :-- | --: | :-- | --: | --: | --: |
| A | 0 | (0, 0) | 0 | 0 | 0 |
| B | 1 | (0, 1) | 1 | 1 | 0 |
| C | 2 | (2, 2) | 2 | 2 | 0 |
| D | 3 | (0, 2) | 3 | 4 | 1 |
| E | 4 | (0, 3) | 4 | 3 | 1 |

Every adjacent pair is observationally distinct. Yet A and C can produce the same record after translation. Separating B from either would break the proposed order or assign different ranks to that same record. This blocks the cuts at 0 and 1. Value 2 independently blocks the cut at 3, even with perfectly distinguishable D and E. Only the cut at 2 survives.

In an [applied comparison](../applied/transfer.md), first ask which measurements are genuinely separate, what shifts they share and which values would veto a proposed ranking. The panel model does not turn empirical variation into a bounded error guarantee. A proposed bound or grouping needs its own evidence.
