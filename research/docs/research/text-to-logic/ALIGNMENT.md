# Thirteen coordinated tests for 178 language dossiers

[Completion study](COMPLETION.md) · [Generate the plan](tools/alignment.py) · [Lean size bounds](../../../tools/research/CoveringProfiles.lean) · [Independent checks](tools/test_alignment.py)

Two dossiers consider the same reading of Romans 5:18. In [PHIL.FS.005](overlays/dossiers/PHIL.FS.005.json) the first application turns it on with `R1`. In [PHIL.SC.006](overlays/dossiers/PHIL.SC.006.json) the eighth application uses `R8`. Their common identifier is `R.ER.ROM5.UNIVERSAL_SYMMETRY`. That ID occurs in the source bindings of `K.FIN.011`, `K.FIN.012` and `K.HNG.049`. A researcher can now test the same decision in both places in the same round.

For each round the tool supplies one legal switch list **per dossier**. Thirteen rounds exercise all four on/off combinations of **every pair of distinct decisions**, including pairs in different dossiers. They also exercise every individual switch setting, including a qualifier by itself. Thirteen is the least possible number. When only pairs within the same dossier matter, the minimum is seven.

## What is being switched?

Each `apply` output asks whether to use a recorded decision in this model. Applying a recorded exclusion tests that exclusion. Two rival analyses can both be examined in one round. That observation gives no license to combine the two as historical facts. Likewise a shared reading ID is a proposed unit of review. The same words can still play different roles in each argument.

Among 752 application outputs, 665 have an explicit reading ID. These refer to 656 distinct IDs, nine appearing twice. The remaining 87 lack an ID and keep their dossier and application number as a local key. Aligning each repeated ID gives 743 decisions. The nine repeated pairs agree in recorded status and number of legal local settings. The tool verifies this before joining them. Running `--separate` treats all 752 applications separately. This control still requires exactly 13 rounds.

**The central modeling limitation.** In each of the 178 dossier catalogs the constraints factor into disjoint groups, one per application. Each group admits both binary outcomes. Consequently every subset of applications can be switched on. This is stronger than observing all four states of every pair. The [direct enumeration](tools/test_alignment.py) visits 25,400 legal selections and obtains 10,774 distinct binary vectors, summed across dossiers. The register contains 990 such vectors. All 1,534 within-dossier pairs already show both directions of separation and the all-off case. Only 76 show both applications on. The other 1,458 also permit it.

This structure explains why no nontrivial binary implication between different applications in the same dossier survives every legal selection. A study intended to establish a philological dependence needs an independently justified common premise, exclusion or other constraint. The two [chapter experiments](COMPLETION.md) already have interacting switches and give a different result.

The [joint adoption study](COMPILATION.md) takes the next step. It runs the actual profile compiler on all 3,355 nonempty within-dossier selections of eligible readings. An application can have company at the level of documentary tests and conflict with that same reading at the level of profile adoption.

## Generate, inspect and repeat

```powershell
$tool = 'docs/research/text-to-logic/tools/trace.py'
python -B $tool align
python -B $tool align --within
python -B $tool align --separate
$plan = python -B $tool align --details | ConvertFrom-Json -AsHashtable
$key = 'R.ER.ROM5.UNIVERSAL_SYMMETRY'
$plan.occurrences[$key]
$plan.readingUsers[$key]
$plan.columns[$key]
$round = $plan.columns[$key][0]
$plan.rounds[$round]['PHIL.FS.005']
$plan.rounds[$round]['PHIL.SC.006']
python -B $tool align --row 1
python -B docs/research/text-to-logic/tools/test_alignment.py -v
```

Round zero is Raw. Positive columns list the other rounds in which each application follows. In the global design, the twelve active rounds switch on 433 or 434 distinct decisions apiece. Each contains many local comparisons. For review by subject, `readingUsers` lists the registered conclusions with the corresponding reading IDs in their source bindings. The current join reaches **187 conclusions in all 12 areas** through 277 IDs. Check the binding role in the kernel before interpreting a connection. The list says where to investigate a change. Proving that a theorem depends on it takes a separate argument.

The [292 additional comparisons](COMPLETION.md#dossiers) answer a different question. They augment each dossier's existing profiles separately. The synchronized designs start afresh and count entire rounds over all dossiers. One round yields 178 local lists. No generated selection is silently added to the source register.

### Which links cross disciplines?

The [twelve area guides](../library/README.md) list 460 reading and conclusion bindings, including 298 textual witnesses, 84 thematic parallels, 66 formal premises and 12 empirical calibrations. Across all roles 47 reading IDs have users in multiple subjects. Requiring the same role throughout gives 20 cross-subject textual witnesses, six thematic parallels, four formal premises and two empirical calibrations. A single ID can serve several roles.

For example, the John 1 and Colossians 1 Creator readings each appear as textual witnesses in Christology, Hinge questions and Mathematics. Three conclusions cite both. [K.HNG.031](../../../formal/ddf-lean/DDF/Kernel/HingeClosureFoundations.lean) addresses quantifier scope, [K.CHR.013](../../../formal/ddf-lean/DDF/FrontierDiscovery/CovenantalRivalAndArchiveSelectionBounds.lean) compares forecasts and [K.MAT.072](../../../formal/ddf-lean/DDF/Kernel/LogicEngine.lean) applies a weighting rule. A premise that settles the first question does not supply the likelihoods for the other two.

## Why fewer rounds cannot work

Think of one binary column per decision. First allow arbitrary rows. Complementing individual columns preserves the requirement that each pair shows 00, 01, 10 and 11. Do this when necessary to make the first row all zero, then discard it for the lower bound.

Record each column by the subset of remaining rows where it is one. Two columns must have both a 10 and a 01, so neither subset contains the other. By [Sperner's theorem](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec_full.pdf#page=13), at most $\binom{m}{\lfloor m/2\rfloor}$ such sets exist on $m$ rows. One proof counts maximal chains through these sets. A set of size $j$ occurs in fraction $1/\binom mj$ of the chains, and each chain contains at most one chosen set.

- Twelve total rounds leave eleven rows. At most $\binom{11}{5}=462$ columns fit. The global design requires 743.
- Six total rounds leave five rows. At most $\binom 52=10$ columns fit. PHIL.FS.005 alone needs eleven.

This uses a classical strength-two covering array argument. See [Maltais on binary covering arrays and their history](https://site.uottawa.ca/~lucia/grads/elizabeth/ElizabethMaltais-M.Sc.Thesis.pdf#page=17). The research result here is the reduction from the portable catalogs to this problem, the ID alignment experiment and the checked local assignments.

## Why the designs attain the bounds

For thirteen rounds use Raw and twelve other rows. Assign distinct seven-element subsets of these twelve rows to the columns. There are $\binom{12}7=792$. Two must intersect, each has an element outside the other and Raw supplies 00. For seven rounds use four-element subsets of six rows, giving fifteen choices. Assign the nine shared IDs first and reuse unoccupied columns independently within each dossier.

One setting remains to check. A constrained application can be off with no switches or with just its qualifier. Use the first non-Raw off round for the qualifier alone and leave the other off rounds empty for that group. Every positive round selects the entire local support. The factors are disjoint, so these treatments coexist in the same legal list. The verifier reconstructs the outcomes from the lists and checks every pair.

[CoveringProfiles](../../../tools/research/CoveringProfiles.lean) proves `minimum_743` and `minimum_11` in Lean for abstract binary suites, both unrestricted and with a Raw row. The application counts, cross-dossier assignments, legal projections and data joins are Python checks. The Lean file is a standalone consumer of Mathlib. From `formal/ddf-lean` run

```powershell
lake --no-cache env lean -DwarningAsError=true ../../tools/research/CoveringProfiles.lean
```
