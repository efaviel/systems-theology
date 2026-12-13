# Which readings can an interview recover after a wrong answer?

An editor checking the [Chapter 4 catalog](../text-to-logic/overlays/chapter4_eden_to_emmaus.json) asks whether a bracketed continuation of a fragment was admitted. A transcription slip can be caught by checking the answer again. If both copies came from a mistaken entry for the same editorial decision, asking again may add no evidence. The two assumptions lead to different answers even with exactly the same profiles.

The [original interviews](../text-to-logic/REUSE.md#how-many-questions-recover-a-reading) assume reliable replies. This analysis uses the same registered profiles and full classifications, with one possible error. Each question asks whether the profile selected **one named tag**. The target is the vector of verdicts on every claim in the catalog. Those vectors distinguish all nine Chapter 4 profiles and all eighteen [Chapter 5 profiles](../text-to-logic/overlays/chapter5_agency_hardening_and_grace.json). This coincidence lets an adaptive leaf name a profile. A new catalog needs that check again.

| Registered study | Claims | Reliable replies, fixed / adaptive | One bad reply, fixed / adaptive | One persistently faulty tag, recoverable profile groups |
| :-- | --: | --: | --: | --: |
| Chapter 4 | 34 | 5 / 4 | **14 / 7** | 8 of 9 |
| Chapter 5 | 37 | 12 / 7 | **33 / 15** | 5 of 18 |

Fixed and adaptive costs are sharp worst-case numbers of questions. The last column counts groups distinguishable under a different failure model. Each study has at least one indistinguishable pair under that model, so **no number of repeats through those same channels recovers the full verdict vector**.

## Run an interview

From the research directory in PowerShell, run the [analysis](../../../tools/research/robust_interviews.py) and [independent checks](../../../tools/research/test_robust_interviews.py) with standard-library Python.

```powershell
python -B -m tools.research.robust_interviews
python -B -m unittest tools.research.test_robust_interviews -v
$r = python -B -m tools.research.robust_interviews --study ch5 --tree --claim intentional_echo | ConvertFrom-Json
$r.ch5.fixed
$r.ch5.adaptive.tree.ask
$r.ch5.adaptive.tree.yes | ConvertTo-Json -Depth 20
$r.ch5.claim.ambiguity
$r.ch5.tag.recoverable
```

Start at `adaptive.tree`. Ask about `ask` and follow `yes` or `no` until a `profile` appears. A repeated tag needs a fresh check. For example, the Chapter 5 tree starts with `Synergy`. To recover the classification attached to a leaf, run the [TextLogic replay](../text-to-logic/tools/trace.py).

```powershell
python -B docs/research/text-to-logic/tools/trace.py trace ch5 intentional_echo --profile HistoricalCritical
python -B -m tools.research.robust_interviews --study ch4 --claim fragment_supply
```

The program reads both portable studies and replays their results against [the kernel export](../../../kernel/conclusions.json). The examples assume a recorded profile, equal question costs and a stable underlying selection. No frequencies of human mistakes or evidence of a historical person's actual commitments enter the calculation.

## Why an adaptive interview needs a final question in reserve

With one bad reply allowed **per interview**, a question can be repeated and at most one occurrence anywhere can return the wrong bit. This is a worst-case allowance with no probability model. Consider one truthful path through a proposed tree and a rival profile requiring a different verdict.

Suppose the rival disagrees with at most one answer **before the last question**. Give the rival's true answer to the final question. The entire transcript now fits the rival with at most one earlier error. It also fits the original profile with at most one final error. Since the earlier answers agree in the two accounts of that transcript, the strategy asks the same final question. It cannot return the right label in both accounts.

Consequently, each rival needs at least two disagreements **in the prefix**. If $k$ rivals differ from the anchor on pairwise disjoint sets of tags, no question can count toward two of those rivals. A successful interview needs at least $2k+1$ questions along that path. A shorter tree could be padded to its declared worst-case depth without changing its answer.

| Truthful anchor | Rivals with disjoint differences from the anchor | Lower bound |
| :-- | :-- | --: |
| Chapter 4, `QumranConservative` | `Raw`, `QumranReconstructed`, `DDFCurated` | 7 |
| Chapter 5, `Raw` | `OrigenWaxClay`, `ChrysostomPatience`, `AugustineJudicial`, `HistoricalCritical`, `EarlyAugustineUnderLaw`, `MatureAugustineChristianStruggle`, `ProsopopoeiaRhetorical` | 15 |

In the second row the seven disjoint differences are Wax, Patience/Synergy, Judgment/Initiation/Fixed, Layers/Distinct/Polysemy/Lexical, Law, Struggle and Voice. Keeping only the number of possible profiles would lose this constraint on which questions can actually be asked.

**How the upper bound is checked.** The search tracks two sets of profiles, those consistent so far and those requiring one earlier flip. On hearing a reply, move every newly contradicted clean profile to the second set. Drop profiles contradicted twice. Try both branches of every candidate split, allowing repeated tags. The same disjoint-rival bound prunes branches using each profile's remaining budget. A separate replay follows every profile truthfully and with a flip at every possible position. The resulting trees attain the two lower bounds.

## Why a fixed questionnaire needs 14 or 33 replies

For a fixed plan, list each tag once for each fresh check. The two true reply strings for any differently labelled pair must differ in **at least three positions**. Otherwise a mixed reply can be within one error of both. Three positions suffice to separate their one-error neighborhoods. The program reduces the tag differences to inclusion-minimal sets, then recursively spends one question on a still-deficient set and updates every set it helps. The shortest completed list supplies the upper bound.

Two compact lower certificates can be checked independently of the search.

- **Chapter 4.** Count the differences of `QumranConservative` against `QumranReconstructed` and `Raw` twice each. Add `Raw` against `MTContextual`, `Intertextual` against `HistoricalCritical`, `Intertextual` against `TheophilusIrenaeus`, `Raw` against `HistoricalCritical`, and `MTContextual` against `TheophilusIrenaeus`. These nine differences require 27 hits. Counting multiplicities, each tag hits at most two. Thirteen questions cannot supply 27 hits.
- **Chapter 5.** Six singleton differences force three checks apiece for Law, Struggle, Voice, Short, Long and Wax. A disjoint difference consisting of Distinct, Layers, Lexical and Polysemy needs three more. Two disjoint blocks remain. In the first, count checks in three buckets, Arc, Judgment and Fixed/Initiation. In the second use Mode, Patience, Synergy and Permission/Vessel. Every pair of buckets within a block occurs as a profile difference. Thus every pair of counts must sum to at least three. With three buckets the minimum is $1+2+2=5$. With four it is $1+2+2+2=7$. A zero would force all other counts to at least three. The total is $18+3+5+7=33$.

## When the same error can recur

Now suppose one **origin** can produce arbitrary answers every time it is consulted. A profile pair can share a transcript exactly when all its differing questions come from at most two origins. One account can assign the first source to its fault set, the other the second. The transcript follows the opposite profile on a failed source and the common answer elsewhere. Conversely, every disagreement must be covered by the union of the two fault sets. The general threshold is $2f$ for $f$ faults per account.

Join profiles admitting a common transcript. A decoder must give both endpoints the same answer. This equality propagates along paths, even if their endpoints cannot share a single transcript. Conversely a decoder can identify the connected component of any consistent transcript because all compatible profiles lie in the same component. Asking every tag once suffices for that task. Repeating questions adaptively cannot separate an overlapping pair because an adversary can keep supplying the same shared transcript.

| Study and assumed origin | Ambiguous profile pairs | Component sizes | Variable claim classifications recoverable |
| :-- | --: | :-- | --: |
| Chapter 4, tag ID | 1 | 2 and seven singletons | 20 of 21 |
| Chapter 4, `interventionKind` | 6 | 6 and three singletons | 4 of 21 |
| Chapter 5, tag ID | 35 | 13, 2 and three singletons | 1 of 18 |
| Chapter 5, `interventionKind` | 153 | 18 | 0 of 18 |

The second grouping is a sensitivity test. It assumes a common failure for all questions of the same catalogued kind. The metadata alone does not establish shared provenance. Chapter 5 has only two kinds, so this stress test permits every pair to overlap. The 13 Chapter 4 and 19 Chapter 5 classifications constant on these rows require no questions. These counts use equality of recorded classifications, a different criterion from the catalog's `profileInvariant` field.

**The local evidence is weaker than the full interview suggests.** Restrict each variable claim to the questions in its own `tagOrder`. Under one persistently faulty tag, **none of the 39 variable classifications** can be recovered in every case. The 21 recoverable from whole-catalog questions depend on correlations with other decisions in the registered profiles.

- For Chapter 4 `fragment_supply`, the conservative and reconstructed profiles agree on W1, W2 and S1. Only the reconstructed profile adds W3, the bracketed supply. A yes to W3 can be a fault under the first profile or a correct report under the second. Their classifications differ between `underdetermined` and `minimalSupport`. The interview leaves the historical status of the supplied text open.
- For Chapter 5 `intentional_echo`, the claim concerns an intended movement from weight to glory. Raw selects neither Echo nor Polysemy. HistoricalCritical selects Polysemy, yielding `refuted` instead of `underdetermined`. A faulty Polysemy answer can make the two local reports identical. Across the full catalog, HistoricalCritical also selects Layers, Distinct and Lexical. That extra separation is enough here. Those associated choices cannot establish the literary intention independently.

For a named claim, `claim.ambiguity` uses only its projected tags. The `tag.ambiguity` and `interventionKind.ambiguity` fields use the full catalog under their respective origin maps. A certificate lists the two profiles, two classifications, common yes set and each account's failed origins. Treat every other in-scope question as no. A null certificate means no conflicting pair under those assumptions. Adding unregistered legal selections can change these results.

## What was proved and what was computed

[RobustInterviews.lean](../../../formal/ddf-lean/DDF/UnifiedReality/HingesAndCalibration/RobustInterviews.lean) proves the grouped overlap threshold, its equivalent label recovery and connected-component criteria, and the adaptive final-question and disjoint-rival bounds. It shares the [unknown-offset panel's](contrasts.md) account of origins and failures. Here the answers come from an arbitrary alphabet with a known meaning. No numerical offset is fitted. The Python replay supplies the finite instances, cost certificates and decision trees. It does not certify the textual premises or the completeness of the historical profile lists.

## Does reliability survive new profiles?

In the recorded Chapter 5 interview, `intentional_echo` survives a faulty tag. The [minimum supplement for full classifications](../text-to-logic/COMPLETION.md) supplies a counterexample. The recorded `EarlyAugustineUnderLawLong` selects Law and Long. Additional selection 8 (zero-based) adds Echo and Judgment. The first gives `underdetermined`, the second `minimalSupport`. A report selecting **Echo, Law and Long** fits either profile. Echo could be a false yes in the first. Judgment could be a false no in the second.

The table counts **protected claims / varying claims** when a single tag can stay wrong throughout the interview. A claim varies if its output changes somewhere in the named population. Full classifications retain distinctions such as refutation versus underdetermination. Binary answers record only whether the claim follows. Both rows per chapter use the same full-classification supplement, adding 12 profiles in Chapter 4 and 17 in Chapter 5.

| Target | Recorded | With full supplement | All legal selections |
| :-- | --: | --: | --: |
| Chapter 4, full | 20 / 21 | 21 / 22 | 0 / 22 |
| Chapter 4, binary | 19 / 20 | 21 / 22 | 0 / 22 |
| Chapter 5, full | 1 / 18 | 0 / 18 | 0 / 18 |
| Chapter 5, binary | 4 / 18 | 3 / 18 | 0 / 18 |

Chapter 4 gains a varying claim about the cancelled noun (`first_hand`) in both modes. The relative reading (`eph_relative`) also begins to vary in binary mode. No previously ambiguous pair disappears. The separate Chapter 5 **binary** supplement also has 17 rows, yet all four original binary survivors remain recoverable there. These are properties of the particular checked supplements. The minimum coverage size alone says nothing about their resilience.

### Exactly which questions matter?

Call a tag essential to an output when two legal selections differ **only** on that tag and give different outputs. Both endpoints include all prerequisites. To connect any two legal selections, remove tags down to their intersection, always removing a tag that no retained tag requires. The prerequisites are acyclic, the intersection retains its prerequisites, and removing tags cannot introduce a forbidden pair. Reverse the corresponding deletion path from the other endpoint. This path touches only tags on which the endpoints differ.

Two consequences follow.

1. If the output varies, some step changes it. A persistent fault on that one tag hides the change. Conversely, agreement on all essential tags forces equal outputs because the connecting path avoids those tags.
2. For a **fixed** questionnaire with up to $f$ wrong replies anywhere and a fresh channel per occurrence, each essential tag needs at least $2f+1$ copies. Otherwise the two profiles witnessing that tag admit a common transcript by splitting the differing positions across the two fault budgets. Majority on each essential tag attains the bound. For several claims together, take the union of their essential tags.

For `intentional_echo`, the nearest examples are Raw versus Echo alone and Raw versus Polysemy alone. The former changes whether the claim follows. The latter changes underdetermination to refutation. Thus one wrong reply requires six fixed questions for its full classification and three for the binary outcome. In Chapter 4, adding W1 to S2 changes `serpent_question` from minimal to conditional support while preserving entailment.

| Target | Essential tags jointly | Fixed questions jointly, $f=1$ | If paid separately per claim | Minimum connected audit including Raw |
| :-- | --: | --: | --: | --: |
| Chapter 4, full | 26 | 78 | 108 | 29 |
| Chapter 4, binary | 24 | 72 | 72 | 27 |
| Chapter 5, full | 20 | 60 | 183 | 24 |
| Chapter 5, binary | 17 | 51 | 84 | 21 |

Full classification uses every catalog tag. The binary design omits S0 and W1 in Chapter 4, and Distinct, Lexical and Polysemy in Chapter 5. An omitted tag can still be a prerequisite for a legal selection. These counts concern the questions needed to recover the target.

### A minimum connected audit

The last column counts profiles in a separate test suite. Start at Raw. Every subsequent profile must differ from some earlier profile by one tag. For every essential **claim and tag** pair, the suite must display at least one such edge that changes that claim. This makes each dependence inspectable even when many changes can occur together in a coverage supplement.

The [completion factors](../text-to-logic/tools/completion.py) keep every constraint and every claim's switches inside one group. Their local graphs have just 47 edges in Chapter 4 and 60 in Chapter 5. Every global one-tag change projects to one of these edges. Conversely, setting all other factors to Raw realizes any local edge. This avoids listing 2,359,296 and 17,496 global selections.

Within each factor, search for the smallest connected suite containing Raw and witnessing all its dependencies. Let its size be $m_i$. **The global minimum is $1+\sum_i(m_i-1)$.** A spanning tree of any global suite projects to a connected graph in every factor. Its projection must still contain every required witness pair, even when the tree itself omits their edge. Each factor therefore needs at least $m_i-1$ tree edges, and each tree edge changes just one factor. Combining the local solutions at their common Raw profile attains the sum.

The [analysis](../../../tools/research/interview_transfer.py) checks the supplements and returns one-tag counterexamples. The [tests](../../../tools/research/test_interview_transfer.py) independently check sufficiency and rule out smaller connected audits. The path and spanning-tree arguments above are mathematical deductions with finite Python checks. They are separate from the Lean theorems in the preceding section.

```powershell
python -B -m unittest tools.research.test_interview_transfer -v
$r = python -B -m tools.research.interview_transfer --study ch5 --claim intentional_echo | ConvertFrom-Json
$r.ch5.classification.fullSupplement.ambiguity
$r.ch5.classification.allLegal.claims.intentional_echo.witnesses
$r.ch5.entailment.binarySupplement.protected
$d = python -B -m tools.research.interview_transfer --study ch4 --details --faults 2 | ConvertFrom-Json
$d.ch4.classification.allLegal.audit | ConvertTo-Json -Depth 5
```

`--faults` changes only the fresh-reply cost calculation. The persistent comparison always allows one faulty tag. All added selections are proposed model comparisons.
