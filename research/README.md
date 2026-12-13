# Research

Start with [a question in your field](docs/research/library/README.md), [a working paper](papers/README.md) or [a problem still open in this project](docs/research/review/extensions.md).

## Find a study

| Area | Where to start |
| :-- | :-- |
| Mathematics | [Finite orders and extremal sets](docs/research/math/README.md) · [Four-set proof](papers/frankl-four-set-threshold/FourSetProof/) · [Local search](papers/kemeny-conjecture-3-13/) |
| Physics and information | [Quantum records](docs/research/physics/README.md) · [Common measurements](docs/research/physics/joint-records.md) · [Lossless reporting](papers/lossless-repeated-reports/) |
| Learning and decisions | [Optimizing a proxy](papers/goodhart-comonotonicity-minimax-hall/) · [Transfer to a different setting](docs/research/applied/transfer.md) · [Reproduce an experiment](studies/README.md) |
| Metaphysics | [Paths into the subject](docs/research/theology/metaphysics.md) · [Aseity](docs/research/theology/aseity-connections.md) · [Meaning, freedom and divine knowledge](docs/research/theology/divine-knowledge.md) |
| History and testimony | [From the early universe to the present](docs/research/history/README.md) · [Unresolved reports](docs/research/history/mysteries.md) · [Source chronology](docs/research/sources/source-chronology.md) |
| Biblical studies | [Read a passage](docs/research/text-to-logic/START.md) · [TextLogic](docs/research/text-to-logic/README.md) · [Trace an interpretation](docs/research/text-to-logic/REUSE.md) · [Jeremiah 43](papers/computational-biblical-philology-sheaves/) |
| Research methods | [Connections between proofs](docs/research/methods/shared-proofs.md) · [Study designs](docs/research/applied/README.md) · [Results and open questions](docs/research/findings.md) |

## Open the local explorer

From the repository root, run these commands with Python 3.10 or newer.

~~~powershell
cd research
python -B tools/research/library.py serve
~~~

Open [the library](http://localhost:8765/explorer/library.html) while the command is running. Search for a claim and follow its connections to a source, a formal statement or another study. You can also open the [timeline](http://localhost:8765/explorer/history.html) or [measurement panels](http://localhost:8765/explorer/panels.html). Press Ctrl+C to stop the local server.

For a terminal search, run `python -B tools/research/library.py search grounding --limit 5` from this directory. The [tools guide](tools/research/README.md) explains how to distinguish a proof dependency from a suggested research connection.

## Check a result

* **Calculations.** Run the [sensor example](papers/lossless-repeated-reports/sensor.py) or [Jeremiah calculation](papers/computational-biblical-philology-sheaves/jeremiah.py). Both use the Python standard library.
* **Standalone Lean proofs.** The [four-policy](papers/goodhart-comonotonicity-minimax-hall/TurnsProof/), [four-set](papers/frankl-four-set-threshold/FourSetProof/) and [repeated-report](papers/lossless-repeated-reports/RepeatedReportProof/) projects each include their own build instructions.
* **Shared Lean library.** The [Divine Design Framework](formal/ddf-lean/) contains the formal models and their dependencies. [TextLogic](docs/research/text-to-logic/lean/) can also be built separately. The [explorations](formal/ddf-explorations/) provide independent problems and search programs.
* **Interpretation.** Read the statement and its assumptions before applying it to a witness, a physical system or a theological claim. A proof verifies the inference inside its model. The fit between the model and its subject needs its own evidence.

[Contribute a result or correction](../CONTRIBUTING.md) · [Cite a paper](papers/CITATIONS.bib) · [Licenses](../LICENSE.md)
