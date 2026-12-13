# DDF Formal Kernel Explorer

For both explorers, run `python -B tools/research/library.py serve` from the research directory. Open the [research library](http://localhost:8765/explorer/library.html) for studies, source trails, typed links and downloads, or the [kernel explorer](http://localhost:8765/explorer/index.html) for the registered conclusions. The [library guide](../tools/research/README.md) covers offline data and rebuilding the index.

In the library, **Compare** shows the original direction of each link and exports a reusable route. Try the [Luke and Acts implication](http://localhost:8765/explorer/library.html#compare?from=tl:ch5:opening_arc&to=tl:ch5:assisted_attention&via=readings), [Romans 5 source binding](http://localhost:8765/explorer/library.html#compare?from=tl:PHIL.FS.005:apply1&to=K.FIN.011&via=bindings) and [symmetric panel calculator](http://localhost:8765/explorer/panels.html). The calculator uses the exact Python solver served by `tools/research/library.py`. For each example it provides a restorable URL and a JSON download. The static server below serves the original kernel explorer only.

Discipline: Systems Theology | Elijah Faviel

A standalone, zero-dependency static Web Explorer powered directly by [`../kernel/conclusions.json`](../kernel/conclusions.json) for the *Divine Design Framework* (DDF) **systems theology** Lean 4 formal kernel. For the underlying Lean 4 architecture, 4-layer tower, and 15 load-bearing spine modules, see [`../formal/ddf-lean/ARCHITECTURE.md`](../formal/ddf-lean/ARCHITECTURE.md) and [`../formal/ddf-lean/README.md`](../formal/ddf-lean/README.md).

## Quick Start

### Option 1: Serve locally from the research directory (recommended)

```bash
python -m http.server 8000
```

Then open [http://localhost:8000/explorer/](http://localhost:8000/explorer/) in your browser. The explorer automatically loads `../kernel/conclusions.json`.

To point at an alternate compiled JSON file, pass the `?data=` query parameter:

```text
http://localhost:8000/explorer/?data=/path/to/conclusions.json
```

### Option 2: Open directly offline over `file://`

Open [`index.html`](index.html) in a browser that permits loading local JavaScript modules. If the browser blocks the JSON request, use the file picker or drop `kernel/conclusions.json` onto the banner. If it also blocks the module itself, use the localhost command above. Both routes work offline with the files on disk.

## Seven Interactive Observatory Views

Navigate using the top tab bar or URL hashes (`#engines`, `#simulator`, `#conclusions`, `#observatory`, `#sources`, `#traditions`, `#bridge`). Press `/` outside a text field or selector to focus search.

1. **6 Irreducible Super-Engines (`#engines`)**: Interactive cards, a joint satisfaction and six-way operational independence banner (`K.SUF.018`, `K.ONT.038`, `K.ONT.041`, `K.ONT.033`), and a 6-node interlock graph for the six irreducible Lean 4 Super-Engines (`SE1..SE6`, documented in the [Six Super-Engines Atlas](../docs/research/methods/six-super-engines-and-compression-atlas.md)), with live conclusion counts matched dynamically against `conclusions.json`, irreducible-primitive notes, full domain-to-module breakdowns, and one-click filtering into the Proof-DAG Explorer and Scripture <-> Reality Bridges.
2. **Live 5-Hinge & Reading Simulator (`#simulator`)**:
   - Exact arbitrary-precision `BigInt` rational arithmetic (`Rat`) matching `DDF.Kernel.LogicEngine` across all five Hinges and all eight expanded axes (`13` non-competitive evaluated axes total).
   - One-click loaders for all `7` admissible, consistent reading-compiled profiles (each directly numerically attested inside `evaluateProfile`) in `conclusions.json`, plus the zero-smuggling `neutralCalibrationBase` skeleton.
   - Live diff badges comparing every axis status and numeric readout against `baselineRestorativeDDF`, alongside the `11`-cell symmetric Hinge 3 Four-Saying Table (plus `4` `+ Matt 28:18` sensitivity cells, pericope-aware `.passageSpecific` clause matching, and the certified `[13/8, 371293/8]` / `1.63` to `46,411.63 : 1` full-range dependence bracket across all `c in [0, 1]`, pairing the conservative generative shared-voice probability model at `173.23 : 1` with the direct monotone copy-star upper curve at `45,229.49 : 1` at the `0.7%` verbatim floor) and the `22`-row single-parameter sensitivity matrix with one-click perturbation replay.
3. **Conclusions & Proof-DAG Explorer (`#conclusions`)**: Search `561` conclusions across `12` reality domains (`510` substantive results, `40` record/table checks, `11` kernel meta results; `561` distinct `thmInfo` theorems; `21` pure, `20` `propext`/`Quot.sound`, `520` `Classical`) and filter by domain, epistemic role (`substantive_result`, `record_check`, `kernel_meta`), epistemic provenance track, axiom profile (`pure`, `propext/Quot`, `Classical`), mathematical engine, live reading flips, and DAG connectivity. Selecting any conclusion shows its copyable Lean 4 type signature, repository and GitHub module links, boundary notes, resolved primary sources, live vs. philologically closed flips, and an interactive clickable SVG local proof-dependency graph drawn from the `613` pruned kernel-extracted proof edges (`27` structural edges) and `803` declared conceptual edges (DAG acyclicity proved at max rank `32`).
4. **One-Reality Observatory (`#observatory`)**: Replaces competitive worldview scoreboards with a unified cross-layer discovery workbench powered directly by `oneRealityArchitecture`:
   - **Intersection Frontier Capstone Summary:** Displays the `12`-stratum spine (`OneRealityIntersection.lean`), `12` cross-scale operators (each proved across `>= 3` strata), `67`-cell directed `12x12` matrix, `10` universal rival-invariant laws, `21 / 21` rivals covered in `UnifiedReality`, `6` surviving open residual coordinates, and `0` stranded frontier islands remaining (`62` bridged).
   - **`531` Verified Transfer Atlas Entries:** Verified under the pruned `.thmInfo`-only central gate and filterable live by `Forbids` (`160`), `Prices` (`138`), `Shapes` (`133`), and `Leaves Open` (`100`), linking every Lean source law directly to its target consequence theorem, eliminated alternatives, open alternatives, and validity regime (`530` cross-node transfers across `11` canonical transfer nodes plus `1` intra-node law transfer at `L0_GROUND`).
   - **UCI Heart Capacity-Constrained Discovery & Certified Bridge Census:** Displays the held-out `n = 617` cohort policy frontier (`617` all-refer, `632` capacity-capped `502..616` vs. `717` logistic baseline and `>= 1,488` biomarker-only, `0.09958 bits` certified symptom info, and site-stratified `563` dominance) alongside the `6`-row `TypedBridgeConstitution` census (`BRG.EMP.01` certified `L1 = 224/617`).
   - **Proof-Carrying Inverse Order Solver (`E`, `S`, `N`, `R`):** Toggle empirical, secondary-causation, non-fungible standing, and common-root constraints live across all `8` source models and `5` compatibility equivalence classes without competitive duel scoring.
   - **Silhouette Identifiability, `4` Computed Hard-Text Tensions, and `17` Reality-to-Text Bridges:** Inspect the three mandatory identifiability fixtures, all `4` live `.inTension` records preserving symmetric revision paths, the honest prospective ledger (`0` frozen supernatural sign forecasts), and the `17`-entry `oneRealityBridgeCatalog`.
5. **Sources, `154` Philology Dossiers & Meaning Extraction (`#sources`)**:
   - **Deep Tier-1 primary sources:** Search `1,165` records by kind (`812` Scripture passages across all `66` canonical books, `166` empirical studies with `163` carrying verified quantitative bounds including the 48-study multi-study replication pool, `93` historical witnesses, and `94` formal premises; `659` distinct bound sources: `317` empirical/textual conclusion, `93` thematic-only, `319` philology-dossier, with `651` empirical/textual, `526` formal premise, and `178` thematic parallel binding edges), alongside `2,453` separate archive records (`1,011` Scripture references, `1,442` literature references; `3,618` total records) and `2,016` interpretive readings (`1,520` contested, `665` bound/flipped, `403` bridged to executable premises).
   - **Original-language philology dossiers:** Browse `154` Stage 1 dossiers across `10` kernel-isolated Stage 1 philology and morphology modules classifying `651` candidate readings by language or verdict (`111` ruled out, all `111` registered with `0` unlinked; `150` constrained; `390` admissible; `42` closed flips and `0` unreviewed flips; including `6` Aramaic dossiers and `3` reviewed readings on Titus 2:13 with NA28 manuscript groupings).
   - **Meaning extraction and LXX/Qumran audit:** Reports `812/812` Scripture sources verified in original script, `6,381` live glosses, `2,350` polysemous lemmas, `141` variant-flagged passages, zero commentary leaks, and the `12` verified LXX/Qumran divergences across `39` protocanonical OT books and `18` Greek lemmas.
6. **Christian Traditions Historical Matrix (`#traditions`)**: Chronological `5`-era timeline covering `12` intra-Christian movements with era/verdict filters (`3` proved core, `4` mixed with formal obstruction, `3` honest open hinge, `2` formally refuted), expandable Lean proofs/refutations, `46` audited witness cards, clickable primary source drawers, and links to related mathematical engines.
7. **Scripture <-> Reality Bridges (`#bridge`)**: Bidirectional workbench across ten concrete domain bridges (`E1..E10`, `52` audited theorem witnesses), each linked directly to its foundational Super-Engine (`SE1..SE6`) with a one-click jump back to Tab I, switching cleanly between **Scripture -> Law**, **Law -> Scripture**, and **Cross-Stack Convergence**.

## Files

- [`index.html`](index.html): Semantic HTML5 shell, ARIA tab structure, offline file drop zone, inline gzipped `offlineModule`, and narrow-viewport detail modal.
- [`styles.css`](styles.css): Self-contained responsive CSS with Obsidian Slate / Antique Gold dark mode (default) and Warm Parchment light mode.
- [`app.js`](app.js): Vanilla ES module implementing exact `Rat` arithmetic, all `13` `LogicEngine` evaluators, SVG graph generators, One-Reality Observatory cross-layer transfer filters, and all seven interactive tabs.
- [`README.md`](README.md): Usage and architecture guide.
