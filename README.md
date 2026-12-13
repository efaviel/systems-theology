# Systems Theology

What has to be true for a conclusion to follow? Our [research library](research/) brings together mathematical proofs, models of physical observations and studies of how we interpret texts. Each line of inquiry begins with a concrete question. You can examine the assumptions, test an example and propose a correction.

**[Browse the research](research/README.md)** · [Read the papers](research/papers/README.md) · [Explore the Lean library](research/formal/ddf-lean/) · [Contribute](CONTRIBUTING.md)

[Read a Hebrew or Greek passage](research/docs/research/text-to-logic/START.md) · [Download the reading tables for all 66 books](https://systemstheology.com/downloads/research/textlogic.zip)

## Try a question

| Question | Try it | Read the argument |
| :-- | :-- | :-- |
| What does a sensor lose by sending just one bit? | [Run the exact comparison](research/papers/lossless-repeated-reports/sensor.py) | [Repeated observations](research/papers/lossless-repeated-reports/) |
| Can a better proxy give a worse outcome? | [Check four policies in Lean](research/papers/goodhart-comonotonicity-minimax-hall/TurnsProof/) | [Reversals in optimization](research/papers/goodhart-comonotonicity-minimax-hall/) |
| Which readings of Jeremiah 43 fit a tree of transmission? | [Change the coding of a reading](research/papers/computational-biblical-philology-sheaves/jeremiah.py) | [Compare the witnesses](research/papers/computational-biblical-philology-sheaves/) |
| When can a chain of dependence lead to a single source? | [Examine the grounding conditions](research/docs/research/theology/aseity-connections.md) | [The logic of a proposed source](research/papers/grounding-gl-modal-collapse/) |

## Your first experiment

[Download the repository](https://github.com/efaviel/systems-theology/archive/refs/heads/main.zip) and extract it, or clone it with [Git](https://git-scm.com/downloads) if you plan to contribute. Open a terminal in the folder that contains `research`. This example uses only [Python 3.10 or newer](https://www.python.org/downloads/) and its standard library.

~~~powershell
python -B research/papers/lossless-repeated-reports/sensor.py
~~~

Compare the rows for seven, eight and nine readings. With eight readings, one bit per reading preserves the best decision in this example. With seven or nine, it loses information the decision needs. The probabilities are illustrative. Try changing them and check which rows still agree.

## Use the work

[Elijah Faviel](https://github.com/efaviel) · [Systems Theology](https://systemstheology.com/) · [Cite a paper](research/papers/CITATIONS.bib)

Original papers and figures are available under CC BY 4.0. Original software and Lean proofs use the MIT License. See [reuse and attribution](LICENSE.md) for third-party material. The papers describe how AI contributed and what has been checked.

Found a missing assumption or a counterexample? [Open an issue](https://github.com/efaviel/systems-theology/issues/new) or [submit a pull request](CONTRIBUTING.md).
