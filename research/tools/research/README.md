# Research tools

[Library](../../docs/research/README.md) · [Findings](../../docs/research/findings.md) · [Lean verification](../../formal/ddf-lean/README.md)

Use PowerShell from the research directory and Python 3.10 or newer. The graph, calculators and finite replays use only the standard library. The declaration index additionally needs the pinned Lean project. Generated data live in `build/research`.

## Run the checks

From the research directory run `./tools/research/verify.ps1` in PowerShell. It checks the Lean source inventory, runs the sensor, graph and Jeremiah examples, validates the public graph, runs Python tests, checks the TextLogic inputs and historical catalog, checks the explorer scripts with Node. If a declaration database is present, it also checks source ranges and shared proofs. Use `./tools/research/verify.ps1 -Full` to build the Lean targets, replay the production gates and extract a fresh declaration database, check the standalone covering and reading theorems, replay the full reading compiler experiment and verify exported three-reader proofs for both answers. The full check also compiles the three supporting modules and [their combined proof of the criterion for knowledge of free acts](../../docs/research/theology/divine-knowledge.md#checking-the-proofs). Neither mode rewrites the registered kernel outputs or tracked indexes.

For browser tests, run `npm ci` in the research directory. Leave the research server running in a separate PowerShell window. Use `node explorer/test-library.mjs` and `node explorer/test-panels.mjs` with the local installation of Playwright Core and Chrome. Both accept a port argument. These tests cover mobile widths, keyboard navigation, data downloads and the connections to the Python calculators. The [five-card exploration](../../formal/ddf-explorations/ThreeProblems/README.md#reproduce-the-five-card-result) has its own source replay and census.

## Find a result or a new question

```powershell
$lib = 'tools/research/library.py'
python -B $lib check
python -B $lib search --area MND --kind Conclusion proxy
python -B $lib show study:scope
python -B $lib path K.MND.051 K.MAT.005 --via proof
python -B $lib path tl:ch5:assisted_attention K.PER.053 --via interpretation
python -B $lib path tl:ch5:opening_arc tl:ch5:assisted_attention --via profile_counterexample
python -B $lib path tl:PHIL.FS.005:apply1 K.FIN.011 --via tests_reading,uses_reading --both
python -B $lib leads --area HIS --limit 8
python -B $lib serve
```

Open [the library](http://localhost:8765/explorer/library.html) or [the kernel](http://localhost:8765/explorer/index.html). Press `/` to search in the library. Select a result to see outgoing prerequisites and incoming uses. The link beside the title opens a source. Lean links highlight the declaration line. Use **Raw Lean** for the original text. **Export links** saves the displayed record with every direct neighbor and the incident edges. You can open the [HTML](../../explorer/library.html) offline and load a saved JSON graph if automatic loading is unavailable. A source link still needs the corresponding file.

Use **Compare** to pin one record and search for a second. A [proof comparison](http://localhost:8765/explorer/library.html#compare?from=K.MND.007&to=K.MAT.031&via=proof) follows the dependency direction. A [reading comparison](http://localhost:8765/explorer/library.html#compare?from=tl:ch5:opening_arc&to=tl:ch5:assisted_attention&via=readings) asks whether one entailment implies another. Select **Swap** to try its converse. An [ID comparison](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.FS.005:apply1&to=K.FIN.011&via=bindings) traces a documentary decision to a registered user. Export the result to retain the route, shared records and source graph size.

The server binds to the local machine and serves the graph, browser assets and indexed sources. Stop it with Ctrl+C in its PowerShell session. Choose another port with `serve --port 8800`. Rerun after editing sources. `build` refreshes only local exports. `index` also regenerates the [twelve subject pages](../../docs/research/library/README.md) from [collection.json](../../docs/research/collection.json). `check` validates sources, links, registered totals, the DDF import closure and generated subject pages.

**How leads work.** For every source marked direct evidence, enumerate pairs of conclusions from different primary areas. Exclude pairs with a direct proof, structural or conceptual edge in either direction. A source bound directly to $n$ conclusions contributes $1/n$ to each remaining pair. Sum exactly and sort by decreasing score, then ID. A rare shared source can be useful even with a small score. A common origin, an indirect proof or an editorial convention can explain a match. Test a proposed connection under joint perturbations, as in [the scope experiment](../../docs/research/findings.md#when-a-passage-is-missing-and-a-reading-narrows).

## Use the data independently

[Library builder](library.py) produces three equivalent views of the links.

| File | Schema and use |
| :-- | :-- |
| `library.json` | `nodes` have id, kind, title, detail, path and areas. Each edge is [source, relation, target, detail]. The top-level areas dictionary expands short codes. |
| `library.sqlite` | Tables `node(id,kind,title,detail,path)`, `edge(src,relation,dst,detail)`, `area(id,code)`. Both directions are indexed. |
| `edges.csv` | UTF-8 edge table with headers, for spreadsheets or network tools. Import IDs as text. |

```sql
SELECT a.id, a.title, b.id, b.title
FROM edge e JOIN node a ON a.id=e.src JOIN node b ON b.id=e.dst
JOIN area x ON x.id=a.id JOIN area y ON y.id=b.id
WHERE e.relation='proof' AND x.code<>y.code
ORDER BY a.id,b.id;
```

- `proof`, `structural` and `conceptual` come from the kernel's separate conclusion lists. `imports` is a file dependency. `declared_in` is a source location. For a proof-only route always pass `--via proof`. With `--both` the arrow shows the original direction of each edge.
- `formal_premise`, `empirical_calibration`, `textual_witness` and `thematic_parallel` preserve binding roles. `uses_reading`, `assesses`, `closed_flip` and `live_flip` distinguish a reading, its review and its availability for perturbation. A cataloged archive item has no automatic evidential status.
- `requires_span` attaches a registered observation. `includes_span` inventories witnesses even when unused. `interpretation` points from an overlay claim to its formal application. `research_connection` and `related_paper` are editorial. `shared_evidence_candidate` is an undirected suggestion stored once in ID order.
- `modeled_in` links a Scripture window to its grounded blocks. `same_verse_label` is a reference-string match with a witness. `grounded_in` locates a default-reader finding and `sensitive_finding` identifies losses under a tested alternative. See the [verse comparison](../../docs/research/text-to-logic/REUSE.md#compare-the-words-with-the-modeled-passage).
- `tests_reading` joins a dossier application to its explicit reading ID. Applications inherit subjects from the registered users of that ID. The 87 local decisions without an ID remain separate. The [joint switch plan](../../docs/research/text-to-logic/ALIGNMENT.md) shows the impact of synchronizing repeated IDs.
- `catalog_implication` holds for all legal selections in the same catalog. `profile_counterexample` gives a smallest legal failure where the register had none. `recorded_counterexample` also names an observed failure. The 3,836 ordered tests use binary entailment. Each comparison is direct. A sequence of counterexamples does not establish an inference.
- [Joint adoption](../../docs/research/text-to-logic/COMPILATION.md) compares two eligible reading IDs in the same dossier. `joint_profile` means direct certification, `needs_background` means that both modes admit completions, `scope_sensitive_pair` means that only passage-specific accounting admits a completion and `incompatible_pair` means that neither does. Each pair is stored once. Use `--both` when following it. The portable map is [reading-transfer.json](../../docs/research/library/reading-transfer.json). Run `python -B tools/research/compilation.py --replay` against a built Lean project to compare the current run. Use `--index` to refresh it after reviewing new results.
- Only registered conclusions have exactly one primary area. A study can span several. Some archive and infrastructure records have no assigned area. Search them with the area filter clear.

## Search the complete compiled declaration graph

```powershell
$proof = 'tools/research/proofs.py'
python -B $proof build
python -B $proof check
python -B $proof search recovery_iff --kind theorem
python -B $proof show K.HIS.033
python -B $proof depends signed_iff
python -B $proof uses QuantumRecordRegion.Realization.factor
python -B $proof path signed_iff QuantumRecordRegion.Realization.factor
python -B $proof path K.MND.051 K.MAT.005
```

[The extractor](decls.lean) loads the compiled DDF environment, including the audit. [The indexer](proofs.py) accepts a registered ID, a full Lean name or an unambiguous suffix. It refuses stale source fingerprints. `check` compares public theorem links with Lean's module and line information. The last command exposes an intermediate lemma, `FourToTwoNoisyLumpable.microKernel_EI_pos`, between two registered results.

In `proofs.sqlite`, `decl` contains one row per distinct name, file module and first and last line numbers. Zero denotes a missing range, common for compiler-generated terms. `registered` maps codes to declaration IDs. `occurrence` retains every module inventory entry. A generated equation can occur in several modules. When identical entries repeat, the final entry supplies the representative module. The current inventory has 132,770 entries and 132,705 distinct names. The corresponding theorem counts are 64,713 entries and 64,648 distinct names. Use `python -B tools/research/proofs.py check` to read these totals from a new build.

The `reference` table records direct references inside the owned DDF environment. `type` marks a constant appearing in the signature, even if it occurs elsewhere as well. `term` marks a remaining reference from the proof, definition or declaration structure. External library internals are excluded. These unpruned expression links answer a different question from the registered kernel's pruned proof dependencies. A reference alone cannot show that a premise is indispensable.

## Find reusable internal results

[The shared theorem study](../../docs/research/methods/shared-proofs.md) selects nonregistered lemmas used within one or two term references of registered results in several areas. In the library use `shared_theorem` to find one path per user. `reuse.csv` names its intermediate theorem, if any. `reuse.json` in the build directory contains the minimum cover counts. The [portable list](../../docs/research/library/reuse.json) holds one row per lemma with its name, module, line and a mapping from each user ID to an intermediate name or the empty string for a direct reference.

After changing Lean, refresh the proof database first, then the portable list and subject guides. To verify an existing portable list without updating it, run `python -B tools/research/reuse.py --check`.

```powershell
python -B tools/research/proofs.py build
python -B tools/research/reuse.py --index
python -B tools/research/library.py index
python -B tools/research/proofs.py check
python -B tools/research/library.py check
```

## Replay the investigations

| Question | Command or guide |
| :-- | :-- |
| Can four or five quantum readers agree in the ordinary arm? | `python -B tools/research/records.py 5 1/8 7/24` and [certificates](../../docs/research/physics/joint-records.md) |
| Can three noisy readers share a device? | `python -B tools/research/records.py --triple 1/8 1/8 1/8 1/10 1/10 1/10 7/20 7/20 7/20 --lean-check` |
| What is the first impossible panel size? | [Interactive calculator](http://localhost:8765/explorer/panels.html) or `python -B -m tools.research.panels horizon 2/25 2/17 25/136` |
| Can a range work when both endpoints fail? | `python -B -m tools.research.panels 5 7/50 0 3/10 --upper 7/50 3/10 3/10` and [the interval proof](../../docs/research/physics/symmetric-panels.md#allowing-uncertainty-in-the-rates) |
| Which pairs does the profile register miss? | `python -B docs/research/text-to-logic/tools/trace.py completion ch5 --details` |
| How can I exercise the dossiers together? | `python -B docs/research/text-to-logic/tools/trace.py align --details` |
| Can two readings be active together? | [Colossians example](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.CG.009:apply1&to=tl:PHIL.CG.009:apply2&via=compilation) or `python -B tools/research/compilation.py --case PHIL.CG.009 R.ER.COL1.CREATOR_SUPREMACY R.ER.COL1.WISDOM_FIRST_AGENT` |
| What if a wrong answer persists? | `python -B -m tools.research.interview_transfer --study ch5 --claim intentional_echo` and [the study](../../docs/research/methods/robust-interviews.md) |
| What if the baseline is unknown? | `python -B -m tools.research.contrasts` and [witnesses](../../docs/research/methods/contrasts.md) |
| Can we recover the verdicts with fewer questions? | [TextLogic replay and interview](../../docs/research/text-to-logic/REUSE.md) |
| Which setting changes the preferred rule? | [Held-out site replay](../../docs/research/applied/README.md#reproduce-the-checks) |
| Can single flips get stuck? | [Kemeny calculator and inventory](../../formal/ddf-explorations/ThreeProblems/README.md) |

```powershell
python -B -m unittest discover -s tools/research -p 'test_*.py'
python -B -m unittest tools.research_applied.test_transfer
python -B -m unittest discover -s docs/research/text-to-logic/tools -p 'test_*.py'
python -B docs/research/text-to-logic/tools/trace.py audit
python -B formal/ddf-explorations/ThreeProblems/catalog.py --check
```

Carry the assumptions, exact inputs and reproduction command with any result you reuse. Review the edition and applicable source permissions before redistributing text or data.
