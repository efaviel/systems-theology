# Contributing to Systems Theology

A counterexample, an earlier reference or a smaller set of assumptions can improve a paper as much as a new theorem. You can [open an issue](https://github.com/efaviel/systems-theology/issues/new) without preparing a patch. Name the paper, file or declaration, state the question and show what would change.

## Propose a change

1. Fork this repository and edit the relevant study, proof, test or source file. For a paper, change its TeX source and explain any change to the claims.
2. Give a small example that another person can reproduce. If you used an AI tool for a substantive contribution, describe what it did and how you checked it.
3. Run the relevant check below. Include the command and the outcome in your pull request. Mention anything you could not check.
4. [Open a pull request](https://github.com/efaviel/systems-theology/compare) against `main`. Explain the result, its assumptions and the evidence. Link related work and credit the people who contributed.

## Choose a check

Run these examples from the `research` directory. You only need the tools relevant to your change.

| Change | Check |
| :-- | :-- |
| Sensor model | `python -B papers/lossless-repeated-reports/sensor.py` |
| Jeremiah coding | `python -B papers/computational-biblical-philology-sheaves/jeremiah.py` |
| Research graph and calculators | `python -B -m unittest discover -s tools/research` |
| TextLogic | `python -B -m unittest discover -s docs/research/text-to-logic/tools` |
| Formal theorem | In `formal/ddf-lean` run `lake build` followed by the module name, or use the relevant standalone project. Include the statement and any changed assumptions. |
| A new reading | Identify the witness, edition, passage, alternative reading and effect on the inference. [See the examples](research/docs/research/text-to-logic/REUSE.md). |

Keep proofs free of new unchecked axioms and placeholders. In a computation, distinguish exhaustive tests from examples or sampled cases. In a historical claim, separate the source from the interpretation. Contributions should be yours to share under the [applicable license](LICENSE.md). Keep personal information, credentials and restricted source material out of patches.
