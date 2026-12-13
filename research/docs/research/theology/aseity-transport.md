# Can a necessary being lose its role as source?

[The shape of divinity](divinity.md) · [Aseity and infinite descent](aseity-coverage.md) · [Lean proofs](../../../tools/research/AseityTransport.lean)

Imagine two possible worlds. Read an arrow here from a ground to the being that depends on it. Both worlds have a single source from which every present being can be reached.

| World | Direct grounding order | Source |
| :-- | :-- | :-- |
| Actual | $0\to1\to2\to3\to4$ | $0$ |
| Alternative | $2\to3\to0\to1$, with $4$ absent | $2$ |

Both 0 and 2 exist in both worlds. The contingent being 4 has a ground where it exists. No direct arrow reverses. Yet **0 grounds 2 through 1 here, and 2 grounds 0 through 3 there**. The actual source can exist necessarily while depending on another necessary being elsewhere. In this model 0 even retains the formal attributes of non-composition and pure act in both worlds (`Switch.role_changes`).

## The exact test

The [modal model](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/GroundingUnityNecessityAndCausalAdequacy.lean#L316) tracks the same individuals across worlds. Let $g$ be present and ungrounded in actuality, prior to every other actual resident by a finite path, and present in every world. For each accessible alternative assume a universal source and the following explanation principle.

> Each resident absent from at least one world has a ground in the world where it resides.

This principle is equivalent to necessary presence of every root of that world (`explains_iff`). The quantifier covers all worlds in the supplied model. The test of the source's role ranges over the alternatives accessible from actuality.

Write $x\prec_w^+ y$ for a grounding path of positive length. **The same $g$ is the universal source in every accessible alternative exactly when there is no accessible $w$ and necessarily present $h$ with**

$$
g\prec_{\rm actual}^+ h
\quad\text{and}\quad
h\prec_w^+ g.
$$

If an alternative has a different source $h$, the explanation principle puts $h$ in actuality. The universality of each source now supplies one direction of the reversal. Conversely, the incoming path to $g$ precludes its aseity in that alternative (`switch_iff_reversal`, `scope_iff_no_reversal`). The two paths live in different worlds. Neither world needs a cycle.

Only reversals involving $g$ matter here. Two always-present dependents can exchange priority while retaining one common source (`Dependents.harmless_reversal`).

## Which premises do the work?

If an alternative may have multiple roots or none, the reversal test alone leaves two questions unsettled. Does every resident reach a root when we trace dependence backward? Does every root of that alternative ground $g$, allowing equality? Together with absence of reversal, affirmative answers in each accessible world are necessary and sufficient for the same source to ground the whole (`scope_iff_three_conditions`).

The [single-root test](aseity-coverage.md) supplies actual universality without requiring every descending chain to terminate (`source_of_loss_equation`). Apply the same test separately in each alternative, allowing a different candidate each time (`rooted_of_loss_equations`). That establishes the local starting points. The reversal test then determines whether they agree.

In the alternatives, root coverage suffices to equate a local explanation of every resident distinct from $g$ with universal ancestry of $g$ (`explanation_iff_complete`). The example `infinite_rigid` keeps the same source despite infinite descent in each world.

Under each world's constitutive laws, preserved aseity carries non-composition and pure act with it (`necessary_attributes_iff_no_reversal`). The reversal test makes the extra metaphysical commitment explicit. A claim that the actual source could never depend on one of its own necessary dependents still needs an argument. The mathematical result identifies exactly where that argument enters.

From `formal/ddf-lean` run `lake --no-cache env lean -DwarningAsError=true ../../tools/research/AseityTransport.lean`.
