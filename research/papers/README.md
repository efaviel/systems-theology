# Research papers

Elijah Faviel · [Systems Theology Research Division](https://systemstheology.com/research/) · [BibTeX citations](CITATIONS.bib)

Open a topic for its results, sources and examples. Edit the manuscripts here. To find an earlier publication, see the [release archives](releases/README.md).

| Paper | Question | Full study | Lean records |
| :-- | :-- | :-- | :-- |
| 1. [Local search on threshold graphs](kemeny-conjecture-3-13/README.md) | Can a single extra move rescue a search that would otherwise stall? | [PDF](kemeny-conjecture-3-13/paper.pdf) | [Statements](kemeny-conjecture-3-13/declarations.txt) |
| 2. [Reconstructing a finite order](causal-set-higher-decks/README.md) | When do all the five-point views identify the whole order? | [PDF](causal-set-higher-decks/paper.pdf) | [Statements](causal-set-higher-decks/declarations.txt) |
| 3. [The cost of quantum records](quantum-binary-records-ports/README.md) | How does a measurement’s implementation change the resources it needs? | [PDF](quantum-binary-records-ports/paper.pdf) | [Statements](quantum-binary-records-ports/declarations.txt) |
| 4. [A unique source of grounding](grounding-gl-modal-collapse/README.md) | Can a local condition rule out a second source, even along an infinite chain? | [PDF](grounding-gl-modal-collapse/paper.pdf) | [Statements](grounding-gl-modal-collapse/declarations.txt) |
| 5. [Optimizing a proxy reward](goodhart-comonotonicity-minimax-hall/README.md) | Can true reward change direction more than once as a proxy improves? | [PDF](goodhart-comonotonicity-minimax-hall/paper.pdf) | [Statements](goodhart-comonotonicity-minimax-hall/declarations.txt) · [Dependencies](goodhart-comonotonicity-minimax-hall/Proof-dependencies.txt) |
| 6. [Testing readings of Jeremiah](computational-biblical-philology-sheaves/README.md) | Which assumptions change whether a set of readings fits a tree? | [PDF](computational-biblical-philology-sheaves/paper.pdf) | [Statements](computational-biblical-philology-sheaves/declarations.txt) |
| 7. [Frankl-complete four-sets](frankl-four-set-threshold/README.md) | How many four-sets force a frequent element? | [PDF](frankl-four-set-threshold/paper.pdf) · [Hexagon 2612.13118](https://hexagonmath.org/2612.13118v1) · [aiXiv 2612.13298](https://aixiv.online/abs/2612.13298) | [Statements](frankl-four-set-threshold/declarations.txt) · [Dependencies](frankl-four-set-threshold/Proof-dependencies.txt) |
| 8. [Compressing repeated reports](lossless-repeated-reports/README.md) | Can a sensor keep the best decision with one bit per observation? | [PDF](lossless-repeated-reports/paper.pdf) | [Statements](lossless-repeated-reports/declarations.txt) · [Dependencies](lossless-repeated-reports/Proof-dependencies.txt) |
| 9. [Reconstructing quantum measurements](quantum-panel-reconstruction/README.md) | Which pairs of output bits determine a quantum detector? | [PDF](quantum-panel-reconstruction/paper.pdf) · [IBM data](quantum-panel-reconstruction/ibm-experiment.md) | [Modules](quantum-panel-reconstruction/metadata.json) |
| 10. [The exact Frankl-complete threshold for four-sets and all extremal families](frankl-four-sets/README.md) | What is the exact threshold, and which largest families still fail to force abundance? | [PDF](frankl-four-sets/paper.pdf) · [Hexagon 2701.00259v1](https://hexagonmath.org/2701.00259) · [aiXiv 2701.00051](https://aixiv.online/abs/2701.00051) | [Lean proofs](frankl-four-sets/lean/) · [Computational checks](frankl-four-sets/checks/) |

## Focused articles

Each article develops one question from the longer study.

* **4.** [When does a single root cover a grounding order?](grounding-gl-modal-collapse/article.pdf) · [TeX](grounding-gl-modal-collapse/article.tex)
* **5.** [When proxy optimization reverses a gain](goodhart-comonotonicity-minimax-hall/article.pdf) · [TeX](goodhart-comonotonicity-minimax-hall/article.tex)
* **6.** [Which readings fit a tree? Testing the direction of change in Jeremiah 43](computational-biblical-philology-sheaves/article.pdf) · [TeX](computational-biblical-philology-sheaves/article.tex)

## Editing and releasing

Edit `main.tex` for the full study and `article.tex` for a focused article. Keep each PDF, `metadata.json`, [citation](CITATIONS.bib) and example current with its source. Follow the [export guide](../tools/papers/README.md) to prepare selected papers for review. Keep prior releases intact.

The [December 13 archives](releases/README.md) cover papers 1 to 8. The current manuscripts use different revision wording and paper 6 corrects a source link. Paper 7 now includes the 31 December revision, its updated Lean proofs and a separate integer checker. The statement lists refer to the full studies. Check the current proofs when revising a claim. Paper 9 is available here separately.

## Reading and reproducing the results

Compile paper 7 with pdfLaTeX twice to resolve the references. The other papers use XeLaTeX with GNU FreeSerif. The focused article for paper 6 also requires the Oxford University Press authoring template (`oup-authoring-template.cls`), supplied separately. Run each Python example from its paper directory with Python 3.10 or newer. The independent Lean projects include build instructions. For shared results, see the [main Lean project](../formal/ddf-lean/README.md).

AI tools contributed to mathematical arguments, software, formalization, searches and writing. Each paper explains that assistance and identifies the parts checked in Lean. Read the hypotheses of each formal statement alongside its interpretation. To report an error or an earlier result, [open an issue](https://github.com/efaviel/systems-theology/issues) identifying the paper and page or theorem.
