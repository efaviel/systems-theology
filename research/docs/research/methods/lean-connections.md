# How far does a theorem reach?

[Methods](README.md) · [Search program](../../../tools/research/lean_connections.py) · [Find a reused proof](shared-proofs.md) · [Metaphysics map](../theology/metaphysics.md)

The source inventory covers Lean files visible to Git including untracked, nonignored work. Some studies build independently. The theorem inventory uses compiled declarations in the DDF extraction. A header match also needs a source position and a matching short name. Generated terms, private names and some unusual syntax do not get separate rows. The search is a way to discover work to inspect.

The column for a registered proof follows references between theorem bodies. The route to Aseity includes **both type and body references through all kinds of declaration**. This distinction matters in three examples.

* [The modal characterization](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean#L1552) directly compares aseity and presence with an empty strict ancestor set. It is useful in a new proof of the [difference test](../theology/divine-knowledge.md#the-first-difference).
* [Grounding and intrinsic gain](../../../formal/ddf-lean/DDF/UnifiedReality/JusticeAndInstitutions/RootedDecisionAndIntrinsicGain.lean#L426) mentions aseity alongside a saturation hypothesis. Varying what may be received while maintaining full active power leads to the [split-ceiling result](../theology/attribute-independence.md). A reader can inspect which premise actually rules out gain.
* [The focusing panel](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/RaychaudhuriFocusingAndCovariantHorizonEntropy.lean#L1279) and [a vacuum witness](../../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHorizonWaitingTimeAndVariational.lean#L184) lead back through a common panel construction whose fields include the grounding data. The route gives no physical evidence for aseity. A connection worth testing independently is how much variation a bounded channel can transmit. Compare [probe dynamics](../physics/record-dynamics.md) with [the path product test](../../../tools/research/AseityInformation.lean#L324).

## Repeat the search

~~~powershell
python -B tools/research/proofs.py build
python -B tools/research/lean_connections.py --focus Aseity --limit 10
~~~

The candidate pairs share a definition or inductive type in theorem statements, come from different families, and have no observed direct reference between their modules. Each shared declaration found in two to forty modules contributes the reciprocal of the number of other modules using it. Inspect both example statements and the shared names. The last column identifies examples with a reference route to the focus. The score orders reading suggestions. It has no evidential weight. Repeating the command with a different focus replaces the local exports.

The standalone research files appear in the source inventory. Validate them using [the research checks](../../../tools/research/README.md). They are outside the compiled production declaration counts. A proof here may inform a registered conclusion only after explicit integration and review.
