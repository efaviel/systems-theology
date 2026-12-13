# When a rule travels

[Applied research](README.md) · [Run the analysis](README.md#reproduce-the-checks) · [Proposed CRM study](crm-empirical-pilot-protocol.md)

A decision rule can ignore a relevant change, respond to an irrelevant one, or perform well only in the mix of cases where it was selected. Three existing studies let us distinguish these failures. Two use artificial inputs. The third replays rules against archived observations. **The new comparisons below are exploratory.** They do not change the original study predictions.

## Two kinds of change

In [case M05](../../../studies/crm-pilot/matched-challenges.json), a certification record assigns a learner's result to someone else. The tutor either can edit it or must involve the registry manager. Moving the access policy from the beginning to the end of the page should leave that judgment unchanged. Changing who has permission should change it.

The [simulation](../../../tools/crm_validation/crm_models.py) encodes five families, two states and two orders as ten pairs of opposed labels. Its `causal_validity` function counts pairs where **both states** are classified correctly at the same order. The additional check holds family and state fixed and counts changes under the two orders. The script verifies the grid against the development packet. It never infers a correct decision from the narrative.

| Programmed response | Correct items out of 20 | Both states correct out of 10 | Responses changed by order out of 10 |
| :-- | --: | --: | --: |
| Read the supplied label | 20 | 10 | 0 |
| Read the simulated affect cue | 10 | 0 | 10 |
| Always answer false | 10 | 0 | 0 |

The last two rules tie on item and state-pair accuracy. Only one is insensitive to presentation. In this simulation the affect bit alternates with order by construction. This detects the programmed shortcut. Whether reordering real sentences changes a reader's judgment remains an empirical question. The [Lean construction](../../../formal/ddf-lean/DDF/FrontierDiscovery/AntiCircularConstructValidationAndMatchedChallengeCRM.lean) specifies which shortcut classes the controls address.

## Synthetic repair

Here the correct answer **stays fixed**. The [generator](../../../studies/model-repair/run_experiment.py) renders a circle or triangle against two backgrounds. The [manifest](../../../studies/model-repair/data_manifest.json) records 1,000 foregrounds and 2,000 matched images. Three initializations reuse the same final set. They measure variation across fits.

The [results file](../../../studies/model-repair/results.csv) gives item accuracy $a$, the fraction $b$ with both answers correct, and the fraction $c$ with equal correctness on both backgrounds. Among $N$ pairs there are $Nb$ with both correct, $N(1-c)$ with exactly one correct and $N(c-b)$ with both wrong. Check that $2a=2b+1-c$. A stable prediction can be wrong twice.

| Method | Exactly one correct, seed 20261010 | 20261011 | 20261012 | Both wrong at each seed |
| :-- | --: | --: | --: | --: |
| Ordinary empirical risk minimization | 11 | 8 | 14 | 0 |
| Balanced resampling | 0 | 0 | 0 | 0 |
| Group DRO | 0 | 0 | 0 | 0 |
| Balanced replacement head | 12 | 10 | 11 | 0 |
| Shape isolation | 0 | 0 | 0 | 0 |

For example, the first ordinary fit gets 1,989 images right. Its 11 errors each fall on a different foreground. Only 989 pairs have both answers right. The balanced replacement head gains three fully correct pairs over ordinary training at the last seed and loses one and two at the first two seeds. Aggregate counts cannot tell us **which** foregrounds changed between methods. A future run should retain prediction pairs by foreground and method to distinguish repaired errors from new ones.

The generator holds geometry and nominal brightness fixed. It also draws fresh pixel noise inside the shape when it changes the background. To isolate stripe orientation, repeat the comparison with identical foreground pixels and a common noise field across the pair. A result that disappears under that control would weaken the stripe explanation.

The [experiment design](../../../studies/model-repair/README.md) explains the generator-specific intensity cue used for shape isolation. Performance near the ceiling leaves little room to distinguish remedies. The table concerns only the matched condition. See the [other four conditions](../../../studies/model-repair/summary.csv) before drawing a conclusion about a training method.

## Site rotation

The [archived specification](../../../tools/empirical_benchmarks/prereg_k_per_041_uci_heart.json) defines a symptom flag $S$, a second flag $B$ based on exercise-related fields, and a cost of one per positive decision plus ten per missed positive label. The [original runner](../../../tools/empirical_benchmarks/run_k_per_041_benchmark.py) uses Cleveland for fitting the logistic comparator. Its three external sites have 617 scored records. These are retrospective labels and assigned losses. No treatment effects or observed costs are available.

**Original comparison.** The [stored results](../../../tools/empirical_benchmarks/results_k_per_041_uci_heart.json) give total loss 3,567 for $S$, 1,488 for $B$, 1,473 for $S$ or $B$, and 717 for the Cleveland logistic comparator. The original directional prediction compares the combined rule against $S$. Chapter 27 also considers a broader rule set, including the uncapped constant-positive rule at 617. The [formal bridge](../../../formal/ddf-lean/DDF/Reality/TypedBridgeConstitution.lean) concerns a compressed outcome. Its zero abstraction error for the combined rule follows from using that rule's own no-miss frequency as the higher-level reference. Its 105 missed positives remain in the loss.

**New question.** If we select between $B$ and the combined rule using the smaller total loss on two sites, does the choice survive on the remaining site? This comparison isolates the incremental effect of adding $S$. The rules differ only on $S$ true and $B$ false. If that cell contains $n$ records with $y$ positive labels, adding $S$ costs $n$ and avoids $y$ misses. For miss penalty $k$ the change in total loss is

$$D(k)=L(S\lor B)-L(B)=n-ky.$$

Negative values favor adding $S$. At $k=10$ the pooled difference is $115-10(13)=-15$. The [site counts and separate site comparisons](../../../formal/ddf-lean/DDF/UnifiedReality/CrossLayerSpine/CrossLayerConstraintDiscovery.lean) supply an independent arithmetic check against the raw-row replay.

| Site set aside | Its extra decisions $n$ | Its positive labels $y$ in that cell | $D(10)$ on other two | Rule chosen on other two | $D(10)$ here |
| :-- | --: | --: | --: | :-- | --: |
| Hungary | 94 | 4 | −69 | Combined | +54 |
| Switzerland | 7 | 5 | +28 | B | −43 |
| VA Long Beach | 14 | 4 | +11 | B | −26 |

**All three choices reverse.** The selected rules cost $411+514+617=1542$. Choosing the better of these same two rules with each site's labels already known would cost $357+471+591=1419$. The gap of 123 measures the cost of these reversals against a hindsight comparator. A single pooled rule costs 1,473 for the combined rule and 1,488 for $B$. Neither hindsight selection nor the choice between these two rules establishes an optimal policy.

The result persists beyond a single cost choice. A strict reversal occurs when $k$ lies strictly between the two break-even ratios $n/y$ for the omitted and retained records. For Hungary that interval is $(21/9,94/4)$, for Switzerland $(7/5,108/8)$ and for VA Long Beach $(14/4,101/9)$. Their intersection is **$7/2 < k < 101/9$**. A boundary tie ends the three-way reversal. This is an exact sensitivity calculation on these records. The rotations share data and cannot estimate a population probability of reversal.

## Prospective test

**Proposed transfer.** Bring the distinction between relevant facts, presentation and setting into [CRM Study 2](crm-empirical-pilot-protocol.md#72-study-2-compare-equally-supported-formulations). Leave the hospital flags, costs and model accuracies behind. The inference about human decisions remains open.

1. **Freeze the comparisons.** Before outcomes, specify new families from distinct settings, including already adequate cases. For each, name the action that should change, what must stay fixed and acceptable alternatives. Independent reviewers can reject a contrast whose two states warrant the same action. Balance the difficulty of local and multi-step tasks.
2. **Distinguish state from order.** Randomize teams to L or O. Within each arm allocate one variant per family per reader across both states and orders. Estimate the state contrast in the specified action separately within each order. Test order equivalence within each state. Stable inaction and attention to formatting now fail different tests.
3. **Challenge transfer without changing the primary outcome.** Keep the case-level probability of any wrong-target intervention. For each setting estimate the assigned L minus O difference there and on the remaining settings, using frozen family and state weights normalized within each subset. Report sign reversals, denominators and simultaneous uncertainty intervals respecting team assignment and shared families. A tie or imprecise estimate leaves the direction unresolved. Never transfer the hospital cost ratio into a CRM endpoint.
4. **State what would change the recommendation.** For a superiority claim across every named setting, specify a worthwhile reduction in advance. A simultaneous interval wholly on the adverse side of zero in one setting contradicts uniform benefit even if the pooled estimate favors L. An interval spanning the required reduction leaves that claim open. Preserve the six protections, error budget and separate efficiency route. Better scenario responses still leave actual delivery to Study 3.

The strongest simple rival is that recording dependencies changes how much teams write while leaving their actions unchanged. Keep planning sheets hidden from outcome raters, give both arms the same space and time, and score decisions against facts. A longer explanation alone earns no credit.
