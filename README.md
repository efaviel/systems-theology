# Systems Theology research

**Elijah Faviel** · [Systems Theology Research Division](https://systemstheology.com/papers/) · [Cite a paper](CITATIONS.bib) · [Releases](https://github.com/efaviel/systems-theology-research/releases) · [Reuse](LICENSE.md)

These working papers connect questions in mathematics, physics, learning, logic and biblical studies. Each paper has a PDF for reading, editable source and an account of the evidence for its claims. Select a title to read it or open its source to inspect the argument.

## Working papers

| No. | Area | Read | Reproduce |
| :-- | :-- | :-- | :-- |
| 1 | Graph theory | [Local ascent for Kemeny’s constant on threshold graphs](papers/kemeny-conjecture-3-13/paper.pdf) | [Source](papers/kemeny-conjecture-3-13/) |
| 2 | Finite orders | [Five-card reconstruction and time reversal in finite orders](papers/causal-set-higher-decks/paper.pdf) | [Source](papers/causal-set-higher-decks/) |
| 3 | Quantum measurement | [Paired binary quantum records](papers/quantum-binary-records-ports/paper.pdf) | [Source](papers/quantum-binary-records-ports/) |
| 4 | Philosophical logic | [When does grounding determine a unique source?](papers/grounding-gl-modal-collapse/paper.pdf) · [Focused article](papers/grounding-gl-modal-collapse/article.pdf) | [Source](papers/grounding-gl-modal-collapse/) |
| 5 | Machine learning | [When proxy optimization reverses a gain](papers/goodhart-comonotonicity-minimax-hall/paper.pdf) · [Focused article](papers/goodhart-comonotonicity-minimax-hall/article.pdf) | [Source](papers/goodhart-comonotonicity-minimax-hall/) |
| 6 | Biblical philology | [Formal Non-Interference in Biblical Philology](papers/computational-biblical-philology-sheaves/paper.pdf) · [Focused article](papers/computational-biblical-philology-sheaves/article.pdf) | [Source](papers/computational-biblical-philology-sheaves/) |
| 7 | Extremal combinatorics | [The Frankl-complete threshold for four-sets](papers/frankl-four-set-threshold/paper.pdf) | [Source](papers/frankl-four-set-threshold/) |
| 8 | Information theory | [How many reports preserve a repeated binary decision?](papers/lossless-repeated-reports/paper.pdf) | [Source](papers/lossless-repeated-reports/) |

## Where to begin

* For an engineering question, [try the sensor example](papers/lossless-repeated-reports/sensor.py). It compares the best decision from the raw observations with a one-bit summary of each reading.
* To check a short mathematical claim, [inspect the four-policy proof](papers/goodhart-comonotonicity-minimax-hall/TurnsProof/). Then compare the model's hypotheses with the published statement discussed in paper 5.
* For a combinatorics problem, [follow the four-set proof](papers/frankl-four-set-threshold/FourSetProof/). The target is a specific threshold question for four-sets. The general union-closed sets conjecture remains open in this work.
* For a textual question, [recalculate the Jeremiah example](papers/computational-biblical-philology-sheaves/jeremiah.py). A change in the coding can change the set of compatible trees.

## What changed in revision 2?

* **[1. Local ascent for Kemeny’s constant on threshold graphs](papers/kemeny-conjecture-3-13/paper.pdf)** The asymptotics give the leading residual profile. Earlier work already addressed the global extremal problem.
* **[2. Five-card reconstruction and time reversal in finite orders](papers/causal-set-higher-decks/paper.pdf)** The construction gives collisions across larger orders. A Python census checks the finite cutoff.
* **[3. Paired binary quantum records](papers/quantum-binary-records-ports/paper.pdf)** The resource count depends on the allowed amplitudes and classical randomization.
* **[4. When does grounding determine a unique source?](papers/grounding-gl-modal-collapse/paper.pdf)** The focused paper studies the fixed-root criterion and a boundary of first-order expressibility.
* **[5. When proxy optimization reverses a gain](papers/goodhart-comonotonicity-minimax-hall/paper.pdf)** A four-policy example tests a published single-turn claim. The focused paper treats the finite and continuous cases separately.
* **[6. Formal Non-Interference in Biblical Philology](papers/computational-biblical-philology-sheaves/paper.pdf)** A focused study of Jeremiah 43 includes code that varies the direction and costs of textual changes.
* **[7. The Frankl-complete threshold for four-sets](papers/frankl-four-set-threshold/paper.pdf)** The four-set threshold argument now includes a packing of pairs and degree estimates.
* **[8. How many reports preserve a repeated binary decision?](papers/lossless-repeated-reports/paper.pdf)** A ladder algorithm for two observations gives way to a graph reduction for three or more. An exact one-bit sensor example illustrates the difference.

## How to evaluate and cite the work

These are provisional working papers. They have not undergone journal peer review. AI tools contributed to the research, including development of arguments, computation, formalization and drafting. The manuscripts describe their use. Each Lean proof concerns a precise statement under its own assumptions. Check separately how those statements support an application or interpretation. Written arguments, source readings and claims of novelty remain open to scrutiny.

Use [the BibTeX entries](CITATIONS.bib) for the version you read. [The first release](https://github.com/efaviel/systems-theology-research/releases/tag/papers-v1) preserves the original downloads and checksums. A release documents the material available at that time. A later argument has its own public date.

To report an error or share an earlier result, [open an issue](https://github.com/efaviel/systems-theology-research/issues) with the paper number, version, page or theorem, and the evidence or counterexample. Include a minimal example for code.

Original writing and figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Original code and Lean proofs use the [MIT License](LICENSE-CODE). Retain the [applicable notices](LICENSE.md) for third-party material.
