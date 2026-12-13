# Research library

[Browse the twelve areas](library/README.md) · [Findings and open questions](findings.md) · [Run an investigation](../../tools/research/README.md)

Start with a question. Which words carry a conclusion? Which observation could distinguish two explanations? Could one device or one decision work in every case under consideration? Each area guide opens with a dependency on another field, a way to test it and the registered results in that field.

The [four-theorem reading route](methods/shared-proofs.md) visits every subject through actual references in compiled proofs. It also shows why a widely reused catalog check appears in every shorter route.

Two short experiments show how to test a proposed connection. [Reverse a reading implication](http://localhost:8765/explorer/library.html#compare?from=tl:ch5:opening_arc&to=tl:ch5:assisted_attention&via=readings) and inspect a switch that makes just one claim follow. Then [add a fifth reader](../../explorer/panels.html) to an experiment whose smaller panels all work. Each study gives both the assumptions and a way to check the answer.

## Choose a collection

| Inquiry | What you can inspect or reuse |
| :-- | :-- |
| [Eight routes into metaphysics](theology/metaphysics.md) | [Try the trail-map experiment](../../explorer/metaphysics.html) or [hold the foundation fixed](../../explorer/aseity.html) while changing the attributes. |
| [History and testimony](history/README.md) | [Timeline](../../explorer/history.html), miracle reports, historical puzzles, [language tests](history/speakers.md) and [coverage gaps](../../explorer/history.html#register) |
| [Systems theology and metaphysics](theology/README.md) | [Divine knowledge and human freedom](theology/divine-knowledge.md), grounding, modal switches, divine attributes, identity and finality |
| [Scripture and TextLogic](text-to-logic/README.md) | Witnesses, languages, readings, dossiers and [independent replay](text-to-logic/REUSE.md) |
| [Mathematics](math/README.md) | Threshold graphs, union-closed families, causal orders, exact calculators and open endpoints |
| [Physics](physics/README.md) | Protocols, device constructions, joint constraints, access and history |
| [Formal methods](methods/README.md) | Premise extraction, shared failures, scoring rules, decision and observation models |
| [Applied research](applied/README.md) | Protocols, archived observations, synthetic controls and transport between settings |
| [Sources and evidence](sources/README.md) | Establish the date, coverage and evidential role of a witness |
| [Review and prior work](review/README.md) | Earlier A, P and B identifiers, extensions, external Lean libraries, overlap and outstanding checks |

## Choose an artifact

| I need to | Start here |
| :-- | :-- |
| Read a sustained argument | [Eight working papers and their extensions](../../papers/README.md) |
| Cite a registered conclusion | [Area index](library/README.md) → [compiled statement and boundary](../../kernel/conclusions.md) → linked Lean source |
| Check a proof or import one module | [Lean verification](../../formal/ddf-lean/README.md) and [architecture](../../formal/ddf-lean/ARCHITECTURE.md) |
| Test a claim across possible readings | [Missing comparisons](text-to-logic/COMPLETION.md), [joint dossier tests](text-to-logic/ALIGNMENT.md), [profile compilation](text-to-logic/COMPILATION.md) and [sensitivity to faulty answers](methods/robust-interviews.md) |
| Reconstruct a reading | [Trace a claim](text-to-logic/REUSE.md) and [inspect the corpus check](../../formal/ddf-lean/TEXTLOGIC.md) |
| Find a lead across fields | [Query the graph](../../tools/research/README.md) or [explore the kernel](../../explorer/README.md) |
| Continue unfinished mathematics | [Three-problem catalog](../../formal/ddf-explorations/ThreeProblems/README.md) or [twenty independent studies](../../formal/ddf-explorations/README.md) |

## Use the local explorer

From the research directory run the following in PowerShell. Python 3.10 or newer is sufficient for the library.

```powershell
python -B tools/research/library.py serve
```

Open [the research library](http://localhost:8765/explorer/library.html#guide:README) in a browser. Try [a joint reading experiment](http://localhost:8765/explorer/library.html#study:scope), [a textual claim](http://localhost:8765/explorer/library.html#tl:ch5:assisted_attention) or [a quantum construction](http://localhost:8765/explorer/library.html#study:cells). Follow a connection, reverse direction to find later uses, or export a record with its immediate neighbors. Each record has a stable ID. The search box accepts Greek, Hebrew, module names and phrases from the indexed text. The Markdown guides work without the server.

To follow a proof across disciplines, choose **Compare** and select a second record. Try a [directed proof trail](http://localhost:8765/explorer/library.html#compare?from=K.MND.007&to=K.MAT.031&via=proof), [shared evidence](http://localhost:8765/explorer/library.html#compare?from=K.HNG.042&to=K.MAT.072&via=evidence) or [shared theorems](http://localhost:8765/explorer/library.html#compare?from=K.ONT.033&to=K.PER.005&via=theorem). The exported comparison records the route, underlying links and graph size.

For a first query try `python -B tools/research/library.py path K.MND.051 K.MAT.005 --via proof`. Then inspect each result with `show`. For a different kind of connection, run `python -B tools/research/library.py leads --area HIS`. A shared source suggests a comparison. Proof dependencies, structural dependencies and editorial connections have separate labels.

## Where new work belongs

1. **State the question and evidence.** Put the study in the collection that owns its method. Link to original material in place. Record edition, observation unit, inclusion decisions and a serious competing explanation.
2. **Keep one implementation.** Place production proofs under [DDF](../../formal/ddf-lean/DDF/), experiments under [explorations](../../formal/ddf-explorations/), reusable code with tests under [tools](../../tools/research/) and a working paper with its metadata under [papers](../../papers/). Keep a replication packet with its study when paths or edition history matter.
3. **Name the boundary.** Identify the assumptions that make the result true. Include a counterexample, held-out comparison or altered reading. Label a written derivation, finite enumeration, model prediction, registered result and independent observation distinctly.
4. **Link by question.** For an audited study, add its theorem, paper and related IDs to [collection.json](collection.json). Run `python -B tools/research/library.py index` and `python -B tools/research/library.py check`. Add a link to the owning collection. Keep the generated [area pages](library/) and kernel exports reproducible.
5. **Merge a revision.** Carry useful derivations, old citation IDs, unresolved objections and reproduction steps into the current study. Update incoming links before removing duplicates. Preserve dated inputs needed for replay. A claim of publication priority needs an independent literature comparison at the level of the theorem and its assumptions.
