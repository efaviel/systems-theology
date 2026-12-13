# Which apparent implications survive new readings?

In the [Chapter 5 study](overlays/chapter5_agency_hardening_and_grace.json),
reading the repeated opening language across Luke and Acts as a narrative
sequence always goes together with reading attention as enabled personal
activity. The 18 recorded profiles give these two claims identical verdicts.

**Only one direction survives all 17,496 legal selections.** The attention
reading requires the narrative connection plus either `Synergy` or
`Initiation`. Select `Arc` alone. The narrative connection now has
minimal support, while the stronger reading is underdetermined. A
comparison restricted to the original profiles cannot reveal that
asymmetry.

## Reproduce the finding

Run from the research directory in PowerShell with Python 3.10 or newer.
The commands read the [export](../../../kernel/conclusions.json) and
portable catalogs. They leave all inputs unchanged.

```powershell
$tool = 'docs/research/text-to-logic/tools/trace.py'
$binary = python -B $tool completion ch5 --entailment --details | ConvertFrom-Json
$binary.stats
$binary.survivingImplications
$gap = $binary.gaps | Where-Object {
    $_.pair.opening_arc -eq $true -and $_.pair.assisted_attention -eq $false
}
$binary.additionalSelections[$gap.witnessIndex]

$full = python -B $tool completion ch5 --details | ConvertFrom-Json
$full.lowerBound | ConvertTo-Json -Depth 5
python -B $tool completion ch4
python -B $tool completion PHIL.CG.001
python -B $tool completion dossiers
python -B docs/research/text-to-logic/tools/test_completion.py -v
```

`additionalSelections` gives the proposed switch lists. Each list stands
on its own, with every omitted switch off. `--details` adds each missing
cell and the zero-based index of a new row covering it. A row can test
several gaps, so the witness for a pair can include other tags. For a
smallest separator of two claims with identical recorded verdicts, run
`interview ch5 opening_arc assisted_attention` as described in
[the reuse guide](REUSE.md#discover-a-missing-comparison).

## Measure what the profiles hide

Call a claim **variable** if it has switches in its local problem.
The two chapter studies have 22 and 18 such claims. Fixed observations
are excluded from the following pair counts. They have the same answer
everywhere. Each implication below uses two different claims and asks
whether the first follows only in selections where the second follows.
It concerns the catalog's interpretation rules.

| Measure | [Chapter 4](overlays/chapter4_eden_to_emmaus.json) | [Chapter 5](overlays/chapter5_agency_hardening_and_grace.json) |
| --- | ---: | ---: |
| Registered profiles | 9 | 18 |
| Legal switch selections | 2,359,296 | 17,496 |
| Distinct full verdict vectors across legal selections | 884,736 | 7,128 |
| Distinct entailment vectors across legal selections | 442,368 | 2,016 |
| Apparent directed implications in the register | 138 | 26 |
| Implications valid across all legal selections | 4 | 7 |
| Apparent implications broken by an additional reading | 134 | 19 |
| Of those, implications with an antecedent never observed to follow | 42 | 0 |
| Pairs never seen to follow together that actually can | 83 | 84 |

The vacuous cases matter. In Chapter 4 the register never activates
`first_hand` or `eph_relative`. Each therefore appears to imply every
other variable claim. Even setting those 42 cases aside, 92 of the
remaining 96 apparent implications fail. The surviving four are
`fragment_supply` implying `fragment_pe`, `emmaus_echo` implying
`lexical_link`, and `restoration` implying both `emmaus_echo` and
`lexical_link`.

In Chapter 5 the original register already exhibits **every individual
verdict** the model permits for each claim. It still misses 374 reachable
pairs of full verdicts. For example, `judicial` and `material_response`
each imply `prior_response` under every legal selection. The apparent
implication from `judicial` to `coagency` disappears when the judicial
reading is tested separately from an account of cooperation.

## The smallest supplement

Two requirements define the experiment. First, exercise every reachable
setting of every claim's own switches, including rivals that can block
a route. Second, see every pair of reachable answers for each pair of
variable claims. The default distinguishes minimal support, conditional
entailment, refutation and underdetermination. `--entailment` records only
whether a claim follows. It retains the same local switch requirement.

| Study | Target | Missing local settings | Missing pair cells | Minimum extra profiles |
| --- | --- | ---: | ---: | ---: |
| Chapter 4 | Entailment | 15 | 217 | 7 |
| Chapter 4 | Full verdict | 15 | 429 | 12 |
| Chapter 5 | Entailment | 15 | 103 | 17 |
| Chapter 5 | Full verdict | 15 | 374 | 17 |

These minima hold with the existing register kept fixed. They count
fresh comparisons, irrespective of how many tags each selects. A suite
covering all pairs can still miss a distinctive combination of three or
more claims. The added settings test the catalog. They carry no claim
that any historical interpreter held that combination of views.

### Why Chapter 4 needs twelve

The serpent question can be underdetermined, refuted, minimally supported
or conditionally entailed. Independently, the Romans phrase can receive
one of the three registered senses (`RC`, `RK`, `RR`) or remain open.
The four by four grid has 16 cells. Only four occur in the register.
The output's 12 mutually exclusive obligations each designate one
missing cell. A single new profile can realize only one. The computed
12 rows also cover all other missing cells in the chapter.

For binary entailment, the seven missing local settings of the serpent
question alone force seven rows. The binary supplement attains that
bound. The difference shows the cost of keeping a blocked reading
distinct from an open one.

### Why Chapter 5 needs seventeen

Take one of `material_response`, `judicial`, `literary_layers` and
`vessel_revision`. Their supports require mutually exclusive readings
of the hardening material. Pair it with one of the rival speaker
assignments `under_law`, `present_struggle` and `represented_voice`.
None of the twelve combinations was recorded to follow together. All
twelve are possible and mutually exclusive.

The `vessel_revision` problem also lacks five local settings that support
none of those four hardening readings. In that projection they are
`{Distinct}`, `{Permission}`, `{Vessel}`, `{Distinct,Patience}` and
`{Distinct,Permission}`. These require five more rows. The resulting
lower bound of 17 is attained even when full verdicts are required.

## Dossiers

The 178 [documentary studies](overlays/dossiers/) contain 2,176 profile
entries and 990 distinct verdict vectors, counted separately within each
catalog. Their legal selection counts sum to 25,400 and their possible
vector counts to 10,774. They miss 169 local settings and 1,458 pair
cells. Each missing pair concerns two decisions that can apply together.
No apparent directed entailment implication fails. Testing each decision
in its own review already supplies the needed one-way counterexamples.

Three dossiers need no supplement, 58 need one row and 117 need two.
The total is 292 additional comparisons, summed across separate catalogs.
A switch applying a recorded exclusion tests the objection to a reading.
Selecting it alongside another decision does not affirm the excluded
reading. These are documentary experiments as defined in the
[overlay guide](spec/OVERLAY.md#reproduce-an-individual-dossier).

For a joint review across the 178 dossiers, [align the repeated reading IDs](ALIGNMENT.md). Thirteen complete rounds suffice to exercise every pair across all dossiers. The rounds start from a fresh design.

## How to verify the certificate

The [completion tool](tools/completion.py) connects tags that share a
prerequisite, an exclusion or a claim projection. Every constraint and
every output belongs to one connected group. Legal selections retain all
prerequisites and avoid excluded pairs. Independent groups can be freely
combined. Multiplying the numbers of local settings gives the global count.
Multiplying their numbers of distinct local verdict vectors gives the
corresponding number of distinct global answers.

Within each group the tool compares the numeric world problem with a
second prediction from minimal supports. Profile prerequisites and
world admissibility are separate. For example, the full profile must
select every prerequisite, while a local counterexample may keep a
dependent bit on after a prerequisite is deleted.

The search packs mutually incompatible missing observations to obtain a
lower bound. It then varies one group of switches in one proposed row at a
time to find a matching suite. This search is heuristic. A reported optimum
requires a verified suite meeting the bound. If the search fails to find
one, the command exits with an unresolved result. `lowerBound` and
`additionalSelections` expose both sides of the certificate.

The [independent tests](tools/test_completion.py) enumerate every pair's
visible settings and close prerequisites directly, without the group
decomposition. They check every gap witness and the incompatibility of
every pair of lower-bound obligations. They also enumerate the entire
Chapter 5 profile space directly and reject deliberately damaged
certificates. No Lean or Z3 job is performed by these commands.
