# Reuse a TextLogic result

Start with a claim you might want to cite. What words does the catalog
record? Which decisions make the claim follow? Does the linked theorem
cite any of the same sources as its dossier?

Run these commands from the research directory in PowerShell with Python 3.10
or newer. They use the standard library and read the files in place.
No generated `out/` directory, treebank checkout, solver or Lean build is
needed.

```powershell
$tool = 'docs/research/text-to-logic/tools/trace.py'
python -B $tool audit
python -B docs/research/text-to-logic/tools/test_replay.py -v

$q = python -B $tool trace ch4 serpent_question --profile DDFCurated | ConvertFrom-Json
$q.witnesses | Select-Object id, status, text, editionRef
$q.tags | Select-Object id, requires, justification
$q.projection
$q.profiles
$q.links | Select-Object dossier, conclusion, interpretation, original, boundary
```

The commands in [trace.py](tools/trace.py) print JSON. A failed check or
unknown ID exits nonzero. Omit `--profile` to compare every profile in one
study. Use `ch4`, `ch5` or the exact stem of a [dossier file](overlays/dossiers/).
Claim IDs and tag names are local to their catalog.

## Which comparisons does the register miss?

The [profile completion study](COMPLETION.md) tests what survives beyond
the named profiles. Across Chapter 5, seven of 26 apparent implications
between variable claims hold for every legal selection. Seventeen
additional comparisons cover all reachable pairs of full verdicts and
every local claim setting. The tool supplies the rows and a proof that
no smaller supplement works.

```powershell
$study = python -B $tool completion ch5 --entailment --details | ConvertFrom-Json
$study.stats
$study.survivingImplications
python -B -m unittest discover -s docs/research/text-to-logic/tools -p 'test_*.py' -v
```

## How many questions recover a reading?

Suppose a colleague used one of the 18 registered Chapter 5 profiles.
You can ask whether they selected a given switch. To recover the verdict
on **all 37 claims**, a checklist fixed in advance needs **12 questions**.
If each answer can change the next question, **seven suffice in the
worst case**. Six cannot work, even though six unrestricted yes-or-no
questions would have more than enough answer patterns for 18 rows.
Each permitted question tests just one switch.

```powershell
$plan = python -B $tool interview ch5 | ConvertFrom-Json
$plan | Select-Object profileCount, vectorCount, fixedSize, worstCaseDepth
$plan.fixedSets[0]
$plan.tree | ConvertTo-Json -Depth 12
$plan.questionGuide.($plan.tree.ask)
```

Read `ask` as “Did the profile select this tag?” Follow `yes` or `no`
until reaching an `outcome`. Use that zero-based index in `outcomeVectors`.
Its entries follow the order of `claims`. For example, the first split
above asks about `Distinct`. A yes identifies the historical-critical
scenario within this register. Its verdicts are in
`$plan.outcomeVectors[$plan.tree.yes.outcome]`. The interview stops once
the remaining profiles give identical answers on the targets. Finding
the exact profile name can be unnecessary or impossible.

| Targets | Distinct answers | Minimum fixed | Optimal checklists | Adaptive worst case |
| :-- | --: | --: | --: | --: |
| Chapter 4, all 34 claims | 9 | 5 | 15 | 4 |
| Chapter 4, 8 linked claims | 6 | 4 | 12 | 3 |
| Chapter 5, all 37 claims | 18 | 12 | 140 | 7 |
| Chapter 5, 7 linked claims | 9 | 7 | 40 | 4 |
| Chapter 5, 7 linked claims, entailment only | 7 | 5 | 5 | 3 |

The default target is the full classification of each claim. Use
`--entailment` to ask only whether it follows. This groups refuted and
underdetermined answers together. `--linked` selects distinct claims from
the interpretation links. The interview predicts the **textual overlay
verdicts**, leaving the mathematical conclusions themselves fixed.

```powershell
python -B $tool interview ch4 --linked
python -B $tool interview ch5 --linked --entailment
python -B $tool interview PHIL.CG.001
```

The dossier studies have a different structure. All 178 have identical
fixed and adaptive costs, totaling 752 questions across separate studies.
In each dossier, every `ReviewN` differs in outcome from `Raw`. The
reviews use disjoint tag sets. Along the all-off path, a tree must ask
at least one question from each set to rule out every review. The
computed checklists attain that bound. See `audit` under `interviews`.

### Discover a missing comparison

```powershell
$pair = python -B $tool interview ch5 opening_arc assisted_attention | ConvertFrom-Json
$pair.separatingSelections
$pair.cuts
python -B $tool interview ch5 opening_arc assisted_attention --allow Arc
```

The 18 profiles agree, row by row, on whether Luke and Acts form an
opening narrative (`opening_arc`) and whether attention is enabled personal
activity (`assisted_attention`). Both receive the same classification in
every row. Asking about `Arc` and `Lexical` suffices to recover both verdicts.
With only `Arc`, `Raw` and `HistoricalCritical` look identical but disagree.
The tool returns those two rows under `indistinguishableProfiles`.

Try the new selection **`{Arc}` alone**. It satisfies the registered tag
prerequisites and exclusions. The first claim now has minimal support.
The second stays open because neither `Synergy` nor `Initiation` is
selected. This is a model prediction for an unregistered comparison.
It exposes an assumption that the recorded interview could miss.
`separatingSelections` searches pairs with matching answer columns and
returns a smallest legal separator when one exists. It enumerates both
claims' projected tags together and retains their prerequisites.

By default, questions come from the target claims' combined projections,
including switches that block a route. `--catalog` permits correlated
questions from anywhere in the same study. For example,
`interview ch5 prior_response` needs five questions even with branching.
Adding `--catalog` brings the adaptive depth to four by using correlations
with other choices. Those associations may vanish in a new profile.

### How optimality is checked

For each pair of profiles giving different target answers,
[interview.py](tools/interview.py) lists the permitted switches on which
they differ. A fixed checklist works exactly when it intersects every
such difference. The output `cuts` retains inclusion-minimal differences
and a witness pair for each. These separate profiles. The cuts in
`trace` instead break the supports of one claim.

The fixed search branches on a shortest remaining difference. Independent
enumeration checks all checklists at the reported minimum and one size
below, using mandatory singleton differences to reduce the search.
For adaptive depth the program caches each remaining set of profiles,
tries every informative split and minimizes one plus the larger child
depth. A second search rules out a tree one level shallower. Every row
then has to reach its predicted leaf. Each question has unit cost. The
objective is worst-case depth, with no probabilities assigned to readers.

## Which assumptions have to survive a summary?

In the [Genesis study](overlays/chapter4_eden_to_emmaus.json), the reply
can motivate reading the opening speech as a question (`S2`). A different
argument starts with the visible he in 4Q10 (`W1`), accepts the uncertain
pe (`W2`) and applies that reading to the MT choice (`S1`). Neither route
uses the proposed continuation `W3`.

The two minimal supports are `{S2}` and `{W1,W2,S1}`. Their intersection is
empty. A summary that retained only the common assumptions would make the
dialogue reading indistinguishable from `Raw`. The four tags in the union
let a reader recover whether either route succeeds. They need not all be
selected. Removing `S2` alone from the curated profile still leaves the
fragment route. Removing `W2` from that route as well destroys both
supports. The remaining bits are a test setting in the model. A new catalog
profile must also remove any dependent choice whose prerequisites are gone.

The [finite replay](tools/overlay_replay.py) tries every subset of visible
tags for each claim. For a set of visible tags **M**, it asks whether every
admissible local selection **S** has the same entailment result as **S ∩ M**.
Across 1,753 claims, 3,281 visibility masks and 2,992 admissible selections
(counts summed by claim), the answer is yes exactly when **M** contains
the union of the minimal supports.

The reason is short. Every positive selection in this finite model
contains a minimal support. Keeping the union retains at least one such
support whenever the claim follows. Forgetting a tag in the union breaks
a minimal support containing that tag. Use that support itself as the test
selection. This argument concerns entailment. A tag outside the union can
still distinguish **refuted** from **underdetermined** by blocking a route.

Seven claims lose entailed selections if the summary keeps only the
intersection. All 178 dossier catalogs have zero such losses.

| Study | Claim | Union | Intersection | Lost selections |
| :-- | :-- | :-- | :-- | --: |
| 4 | `serpent_question` | W1, W2, S1, S2 | empty | 9 |
| 5 | `prior_response` | Judgment, Patience, Wax | empty | 3 |
| 5 | `vessel_revision` | Patience, Permission, Vessel | Vessel | 2 |
| 5 | `explicit_testimony` | Law, Long, Struggle | Long | 2 |
| 5 | `coagency` | Initiation, Synergy | empty | 2 |
| 5 | `assisted_attention` | Arc, Initiation, Synergy | Arc | 2 |
| 5 | `perfected` | Fixed, Mode | empty | 2 |

The 22 losses count local selections, including settings that could not
be submitted as full profiles. Routes expand prerequisites transitively.
Registered profiles must list prerequisites. Local worlds need only avoid
excluded pairs. In JSON, `[]` is a world with every switch off and `null`
means no such world exists.

## Follow a reading to a formal result

```powershell
$a = python -B $tool trace ch5 assisted_attention | ConvertFrom-Json
$a.profiles | Where-Object profile -In Raw, HistoricalCritical, DDFCurated |
    Select-Object profile, classification, confirmingWorld, counterexample
$a.links | Select-Object conclusion, sharedDirectSources, interpretation, boundary
$a.scriptureRecords | Select-Object id, passage, blocks, gaps
$a.blocks | Select-Object id, ranges, modelTheorem, skipped
```

The [agency catalog](overlays/chapter5_agency_hardening_and_grace.json)
names Luke 24:45, Acts 16:14 and Philippians 2:13 as observations.
Both supports require the narrative connection `Arc`. They differ over
`Synergy` and `Initiation`. The two choices conflict. The curated profile
selects `Arc` and `Synergy`. The historical-critical scenario selects
`Lexical`, excluding `Arc`, so it refutes this particular reading in the
model. `Raw` leaves it open.

The recorded interpretation connects the reading to `K.PER.053` via
`PHIL.SC.039`. The result concerns whether a probability deadline can
certify voluntary assent. The conclusion and dossier share three direct
source IDs, covering Acts 16 and Ezekiel 18 and 36. Only Acts appears in
the claim's three observations. Keep the observation list, the dossier
inventory and the formal result's bindings distinct when citing this
case. The `original` field names the theorem and `joint` names the bridge.

Across the [kernel export](../../../kernel/conclusions.json), 11 of the
24 explicit interpretation links involve a profile-invariant claim.
Another count also gives 11 when asking which dossiers share a source ID
with a conclusion binding marked `isDirectEvidence`. Only four links meet
both tests.

| Linked claim | Shared direct source ID | No shared direct source ID |
| :-- | --: | --: |
| Profile-invariant | 4 | 7 |
| Varies by profile | 7 | 6 |

The unit here is a link. A claim can recur with several conclusions.
The audit lists the conclusion IDs in each cell under `linksByEvidence`.
An ID match alone says nothing about which premise a proof uses. For a
documentary experiment, try the following.

```powershell
python -B $tool trace PHIL.CG.001 apply3 --profile Review3
```

This tests applying a constrained reading of Genesis 1. Both the reading
`R3` and its qualification `Q3` are needed. The invariant documentary claim
`record` describes the review. Its presence cannot settle the question of
prior matter.

## Compare the words with the modeled passage

From the [library](../../../tools/research/README.md) try the following in PowerShell.

```powershell
$lib = 'tools/research/library.py'
python -B $lib path tl:ch5:assisted_attention block:0253-1 --via requires_span,same_verse_label
python -B $lib show block:0253-1
python -B $lib show finding:B0028_1.forced_1_meaning
```

The first path goes through `span:ch5:heart`, the MACULA-Greek witness for Acts 16:14. The modeled block includes Acts 16:14-15. Inspect the sentence text and the theorem `has_model`. It proves that a valuation satisfies the grounded forms. The other two observations in this claim lead to blocks `0856-1` and `0812-2`, in Luke and Philippians. The claims about enabled attention still use the explicit interpretive choices described above.

The `same_verse_label` relation compares the literal reference in the witness anchor with the sentence references of the modeled blocks. It finds 134 links among 115 of the 126 chapter witnesses. Multiple links can reflect overlapping windows. Verify numbering, edition, token range and wording before using any of them as the same text. Eleven witnesses have no identical label in those blocks. They cover Deuteronomy 6 and 8, Psalm 91, Exodus 13 and 14 in two traditions, and two patristic passages. See `unmatched_reference` on the [reuse record](http://localhost:8765/explorer/library.html#guide:text-to-logic/REUSE) for the complete list. A missing match is a coverage question.

The `Finding` records distinguish the 50 forced results under the default passage reader from the separate chapter and dossier overlays. Choose `sensitive_finding` on the reuse record for the 30 that lose a result on at least one recorded alternative. Follow `formal_witness` to inspect the theorem over the selected support. A case with no recorded alternatives gives no evidence of robustness.

## Scope and replication

The audit compares 180 portable inputs to the embedded inputs, hashes
the eight grammar modules and the [source registry](pipeline/all_ddf_scripture_sources.tsv),
checks dossier bindings, and reconstructs the projected problems from
catalog actions and observations. It checks 22,820 profile verdicts,
961 invariants and 984 deletion witnesses. The replay targets the
published schema 1 studies with consistent profiles and at most seven
local switches. It rejects unsupported cases. The tests pin snapshot
totals so a changed corpus prompts review.

The registry covers 861 Scripture records and 910 modeled blocks. Its
seven records with MorphGNT omissions list 19 omitted verse occurrences.
For example, John 7:53 through 8:11 contributes twelve while retaining a
MACULA block. The 7,570 sentence occurrences include overlapping windows.
Of 50 forced findings, 30 fail at least one tested alternative. These
counts concern the default passage reader, separate from the overlays.

`trace` checks the requested experiment and shows its registered links.
Run `audit` for the full registry and all experiments. The replay checks
internal agreement and recorded solver outcomes. Authenticating editions,
rebuilding linguistic analyses and checking Lean proofs require separate
work. See the [overlay semantics](spec/OVERLAY.md), [corpus review](spec/CORPUS-REVIEW.md),
[replication commands](README.md#full-source-and-dossier-replication)
and [DDF consumer checks](../../../formal/ddf-lean/TEXTLOGIC.md).
