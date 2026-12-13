# Testing a proposed explanation

The [twenty studies](README.md) ask how observations constrain rival explanations of a biblical event. A successful derivation explains which assumptions do the work. It can also show why the observations leave more than one answer open.

## Build a model

1. State the question and cite the passage or measurement. Distinguish the event, its physical traces, a witness’s access and the witness’s report.
2. Define what an observer could distinguish before encoding a proposed answer. State any interpretive premise that connects the observation to a theological reading.
3. Locate an existing [DDF result](../ddf-lean/README.md) and check its hypotheses. If a hypothesis lacks support here, say what evidence would establish it.
4. Prove a consequence and try to break it. Construct a second model with the same observations and a different conclusion, or show why that construction fails. Identify the weakest additional observation that would settle the difference.

## Check the inference

In the Lean module, give the question, the exact claim, the proof or counterexample and the remaining gap. Verify the dependencies with `#print axioms`. The accepted foundations are `propext`, `Classical.choice` and `Quot.sound`. A successful check establishes the conditional result. The evidence for the premises and the question of novelty need separate evaluation.

See [how to replay the studies](README.md) and [how to propose a change](../../../CONTRIBUTING.md).
