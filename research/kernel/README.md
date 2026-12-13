# DDF formal results

The [Lean project](../formal/ddf-lean/) generates these files. Use the Markdown files to read the statements and the JSON file to query them.

## Generated Artifacts

1. `conclusions.md`: Full catalog of **594** kernel-verified conclusions (543 substantive results, 40 record/table checks, and 11 kernel meta/infrastructure proofs; 594 distinct primary Lean theorems, each printed with its live Lean kernel type signature and kernel-extracted proof dependencies) across all 12 reality domains, live multi-profile evaluations (7 reading-compiled profiles across 13 non-competitive axes), bidirectional one-reality bridge diagnostics, and the 22-row single-parameter sensitivity matrix.
2. `sources.md`: Full atlas of **1279** Deep Tier-1 primary source anchors (861 original-language Hebrew/Aramaic/Greek Scripture anchors with full text, 189 empirical studies of which 174 carry kernel-checked rational intervals, 135 historical/patristic witnesses, and 94 explicit modeling premises; **792** distinct sources bound across the kernel: **371** direct-evidence conclusion sources, **117** thematic-parallel-only conclusion sources, and **427** philology-dossier sources), plus **2117** interpretive readings (1555 contested, 687 bound/flipped, **402** bridged directly to executable premises) and a clearly separated **2453**-entry Repository Reference Archive (1011 normalized Scripture references and 1442 bibliographic literature citations).
3. `philology.md`: Deep original-language Hebrew, Aramaic, and Koine Greek philological tightening atlas (**178** dossiers auditing **752** candidate readings: **132** linguistically ruled out [132 registered readings, 0 unlinked claims], **169** linguistically constrained, **451** linguistically admissible; **42** conclusion reading flips actively closed by the philology gate), each printed with its witness theorem's live Lean type signature.
4. `meaning-extraction.md`: Live corpus-wide original-language Meaning Extraction Engine audit across all Deep Tier-1 sources, readings, and philology dossiers, enforcing 5-layer grammar/context separation, strict commentator-prestige invariance (Layer X quarantine), zero-silent-leap bridge conservation, automated commentary-smuggling detection, and the 32-passage cross-corpus hard-text extraction benchmark.
5. `conclusions.json`: Machine-readable graph of all Deep Tier-1 sources, separate archive references, readings, primary-to-premise reading projections, cross-layer constraint transfers (`constraintTransfers`), bidirectional one-reality bridge catalog (`oneRealityBridgeCatalog`), philology dossiers, corpus-wide meaning extraction summary, audited conclusions (with typed binding kinds, 3-way conclusion roles, live Lean type signatures, proof dependencies, and philologically partitioned flips), axiom profiles, profile evaluations, and sensitivity perturbations.

## How Inputs Become Outputs (Plain-English Pipeline)

1. **Primary Inputs (`formal/ddf-lean/DDF/Sources/`):** Raw Hebrew, Aramaic, Greek, Latin, Arabic, historical, and empirical records plus explicit modeling premises and multi-sided `R.*` interpretive reading options.
2. **Stage 1 Language Filter (`DDF/Kernel/Philology*`):** 178 original-language philology dossiers classify candidate readings as *Linguistically Ruled Out*, *Linguistically Constrained*, or *Linguistically Admissible* BEFORE any Hinge or profile runs. Unreviewed textual readings are rejected.
3. **Formal Mathematics & Hinges (`DDF/Foundations/`, `DDF/Reality/`, `DDF/Hinges/`):** Machine-checked theorems separate what pure math proves, what requires normative/metaphysical postulates (`N`, `R`, `C`), and what remains formally open (`ForecastMissing` or `SymbolicReserveInterval`).
4. **Executable Compiler (`DDF/Kernel/LogicEngine.lean` + `Compiler.lean`):** Compiles reading lists into 13-axis profile verdicts, audits all theorems against Lean's live kernel (`0 sorry`, `0 custom axioms`), and emits every file in this `kernel/` directory.

## Which File Should I Open First?

- **Want the interactive visual version?** Follow the [explorer guide](../explorer/README.md) to browse the results locally.
- **Want to see profile verdicts, Hinge odds, and the registered theorems?** Open `conclusions.md` (includes a plain-English Reader Guide at the top).
- **Want to check raw Hebrew/Greek texts or why a reading was ruled out?** Open `philology.md` and `sources.md`.
- **Want to inspect corpus morphology and the SAT solver?** Open `meaning-extraction.md`.

## Rebuilding

Run from the research directory.

```bash
npm run compile:kernel
```
