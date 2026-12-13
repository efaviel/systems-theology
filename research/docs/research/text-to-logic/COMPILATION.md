# Which readings can a single profile adopt?

The [history replay](../history/speakers.md) tests the upstream word and speaker assignments. It distinguishes new diagnostic readings from the registered alternatives used here.

[Documentary tests](ALIGNMENT.md) · [Run the Lean compiler](../../../tools/research/ReadingTransfer.lean) · [Three Lean proofs](../../../tools/research/ReadingCompletion.lean) · [Query the results](../../../tools/research/compilation.py)

In [Colossians 1:15–20](overlays/dossiers/PHIL.CG.009.json), a reviewer can test both the reading that the royal firstborn stands over creation and the rival that the first created being mediates the creation of the rest. The local switches `R1` and `Q2, R2` can be selected in the same documentary exercise. Yet a profile adopting both reading IDs fails the [interpretation compiler](../../../formal/ddf-lean/DDF/Kernel/LogicEngine.lean). Its isolated diagnostic identifies conflicting readings of the same passage.

[Compare the two applications](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.CG.009:apply1&to=tl:PHIL.CG.009:apply2&via=compilation). The **joint adoption** view shows the compiler result. The **does A imply B** view shows whether examining one decision entails examining the other. Switch the direction to see the converse.

## What the whole register shows

From 752 dossier applications, retain those with a registered ID and an admissible or constrained linguistic status. This gives 533 occurrences after setting aside 87 decisions without an ID and 132 recorded exclusions. Each occurrence keeps its dossier. Repeated IDs in different dossiers can therefore appear in more than one test. Applying an exclusion in a documentary study is different from activating the excluded reading.

Within each of the 178 dossiers, consider every nonempty subset of retained reading IDs. There are 3,355 tests including 757 pairs. The compiler uses its full Stage 1 list, neutral base and standard calibration. It receives only the selected IDs, in dossier order. The study tries two existing ways of charging for auxiliary interpretive clauses. The default global rule checks a clause across the relevant side of the comparison. The passage-specific rule narrows that check for clauses that actually have a local scope.

| Measured result | Global rule | Passage-specific rule |
| :-- | --: | --: |
| Subsets accepted directly by the certified compiler | 2,421 | 2,421 |
| Additional subsets accepted with at least one tested completion | 262 | 336 |
| Subsets still rejected | 672 | 598 |
| Minimal failed pairs after allowing completion | 77 | 69 |
| Dossiers containing those failed pairs | 44 | 44 |
| Restored inputs with both Creator-favored and commissioned-agent-favored completions | 89 | 125 |
| Restored inputs also permitting a tie alongside both verdicts | 0 | 18 |

**An exact compression of the tested table.** Every failure after allowing completion contains one of the failed pairs. Every superset of such a pair within its dossier fails. The raw certified table, before completion, is likewise determined by 73 incomplete singletons and 31 additional failed pairs. Neither conclusion presupposes monotonicity. The [checker](../../../tools/research/compilation.py) compares these descriptions in both directions with all 3,355 rows for each rule. It also compares the isolated diagnostic with completion feasibility and checks reversed input order for each pair. All 757 reversals reproduce the same first error or the same Hinge 3 status and odds in both direct and isolated tests.

The two rules differ on just **eight** minimal failed pairs. Those eight changes restore **74** entire selections. Two are in [PHIL.CG.011](overlays/dossiers/PHIL.CG.011.json) and 72 are in [PHIL.CG.017](overlays/dossiers/PHIL.CG.017.json). Every background accepted under the global rule in this completion experiment retains its status under the passage-specific rule. The new options nevertheless alter which conclusions remain invariant. The extra 36 cases with opposite verdicts all come from inputs previously admitting no completion.

## What counts as a completion?

When direct certification fails, the study tries all eight choices of one reading per passage in the compiler's `contestedHinge3Passages` list. These concern Mark 13:32, Matthew 24:36 and John 14:28. Keep the original IDs, append the three choices and remove duplicate IDs. Conflicting alternatives stay visible to the compiler. This gives 7,472 additional compiler calls per rule. The first diagnostic can concern a missing declaration even if the completed profile will still fail.

For comparison, the isolated probe calls `compileProfileFromReadings` with the required-declaration flag off, retaining the Stage 1 checks. Every isolated success in this census either compiles immediately or has a successful completion. This is a computed property of these inputs. The study does not search for other repairs, cross-dossier sets, alternative priors or arbitrary readings outside the register.

The [portable map](../library/reading-transfer.json) records each restored subset with eight letters in the order of the `backgrounds` array. C favors the Creator reading, A favors the commissioned-agent reading, T is a tie and a hyphen means rejection. Exact odds and error strings are in `build/research/reading-transfer.jsonl` after replay.

## A fixed text can leave the verdict open

Three registered questions about the Christological readings are easy to conflate.

- [K.HNG.031](../../../formal/ddf-lean/DDF/Kernel/HingeClosureFoundations.lean) asks whether the quantifier over created beings includes the mediator, assuming the mediator does not mediate its own origin.
- [K.CHR.013](../../../formal/ddf-lean/DDF/FrontierDiscovery/CovenantalRivalAndArchiveSelectionBounds.lean) asks which forecast remains discriminating after a common background cancels. Its cancellation requires matching positive forecasts under the two rivals.
- [K.MAT.048 and K.MAT.072](../../../formal/ddf-lean/DDF/Kernel/LogicEngine.lean) evaluate particular reading choices, likelihood factors and overlap rules. An isolated reading probe and a completed profile can answer different questions.

[ReadingCompletion.john and ReadingCompletion.colossians](../../../tools/research/ReadingCompletion.lean) keep the respective Creator identification reading fixed. Each reading alone lacks required declarations. Complete the other three passages with the two kenosis readings and economic subordination. The compiler favors the Creator reading. Use the two agent readings and ontological subordination instead. The compiler favors the commissioned-agent reading. Lean checks these outcomes against the actual certified compiler. The two completions change several assumptions together. They do not isolate one saying as the cause.

There is a sharper case where one change suffices. In PHIL.CG.017 hold fixed the Alexamenos agent-cultic-exception reading and the Kefar Othnay dedicatory-divine-address reading. No tested global completion works. Under passage-specific accounting the string is `CT----AA`. With the first two sayings held at kenosis, changing just the John 14 declaration moves the result from Creator-favored to tied. Both agent choices for the first two sayings lead to a commissioned-agent verdict under either John 14 choice. The theorem `ReadingCompletion.one_declaration` checks the first two outcomes, the all-agent endpoint and rejection of the first background under the global rule. These are model consequences conditional on the registered choices and weights.

## Reproduce the results

From the research directory run the following without a Lean rebuild to inspect the checked-in map.

```powershell
$tool = 'tools/research/compilation.py'
python -B $tool --case PHIL.CG.009 R.ER.COL1.CREATOR_SUPREMACY
python -B $tool --case PHIL.CG.009 R.ER.COL1.CREATOR_SUPREMACY R.ER.COL1.WISDOM_FIRST_AGENT
python -B $tool --mode specific --case PHIL.CG.017 R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS
python -B -m unittest tools.research.test_compilation -v
```

For a fresh calculation, run `python -B tools/research/compilation.py --replay` after building DDF. It executes [ReadingTransfer](../../../tools/research/ReadingTransfer.lean) and compares the full calculation's summary with the portable map. After reviewing changes, `--index` regenerates the map. Run `python -B tools/research/library.py index` afterward. The full [verification command](../../../tools/research/README.md#run-the-checks) also checks the separate proofs for John, Colossians and the change to one background declaration.

The census is a finite execution of Lean definitions with Python cross-checks. The two example theorems are kernel-checked separately. These experiments do not alter the authoritative readings or certify a historical interpretation.
