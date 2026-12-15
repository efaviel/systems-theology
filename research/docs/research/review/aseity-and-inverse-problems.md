# Aseity and inverse problems in systems theology

What can we recover about a source from the things that depend on it? A precise answer requires us to say what stays visible when we change the proposed source. A grounding relation can determine a set of roots. Two interpretations can agree about every grounding fact and disagree about whether the root knows anything. Even if both interpreters grant a knowing giver, they can disagree about why a creature was given life.

The [grounding reconstruction study](grounding-incidence.md) tests how much of the order survives when we count shared causes. It gives a sharp finite threshold and examines the case of countably many causes.

This review compares the claims in [AseityCoverage](../../../formal/ddf-lean/DDF/Reality/AseityCoverage.lean), [SourceDiscrimination](../../../formal/ddf-lean/DDF/Reality/SourceDiscrimination.lean) and [FullnessAndGift](../../../formal/ddf-lean/DDF/Reality/FullnessAndGift.lean) with their closest antecedents. The papers below already contain the central mathematical ideas. The specific contribution to examine in the Divine Design Framework is how the formalizations connect those ideas and expose the premises needed at each transition.

## The recursive equation already has a name in graph theory

Write `x → y` when `G.prior y x`. An arrow points from a dependent to a ground. Let `R` be reachability by one or more arrows, exactly [`groundAccess`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDimensionHomologyAndGroundingGL.lean). Let `E` be the set of present beings. The law under review is

$$
S(x) \iff E(x) \land \forall y\,(xRy \Rightarrow \neg S(y)).
$$

Form the graph on `E` with edges `R` between its members. **Take reachability before restricting to present vertices.** A path through an absent intermediate can still give an edge. Cycles in the original relation give loops in its transitive closure.

The equation forces every absent vertex out of `S`. On the remaining graph, it says that no member of `S` points to another member, including itself, and every vertex outside `S` points to some member. These are exactly the conditions for a **kernel**. Conversely any kernel, extended by false off `E`, solves the equation. This translation works even before using transitivity. See Bezem, Grabmayer and Walicki, [*Expressive Power of Digraph Solvability*, §2, equations (2.1) to (2.3)](https://walickimichal.github.io/michal.github.io/graph-revMath.pdf#page=3), which give the Boolean equation, kernel and propositional readings together.

Transitivity now does all the work of identifying the candidate. Every sink belongs to every kernel. If a kernel member `x` had a successor `y`, independence would put `y` outside the kernel. Some kernel member `z` would then be a successor of `y`. Transitivity gives `xRz`, contradicting independence. Thus the only possible kernel is the set of sinks. It exists precisely when every nonsink points to a sink.

Chang and Chang already give this last argument with arrows reversed in [*An existence theorem for abstract stable sets* (1991), §2, pp. 469 to 470](https://doi.org/10.1017/S1446788700034625). Read their definition and the final paragraph of the proof together. Their stated existence theorem assumes an upper bound condition on chains. Their uniqueness argument uses only transitivity and the two stability clauses. The exact coverage criterion follows by substituting their set of maximal elements back into those clauses. It would overstate the result to claim a new general fixed point principle here.

### Which sinks count as roots?

| Lean statement | What it determines |
| :-- | :-- |
| `solution_eq_minimum`, `unique_iff` | Every solution consists of the sinks among present vertices. A solution exists exactly when these sinks cover the present graph. |
| `minimum_eq_aseity_iff` | A present sink is always an absolute root precisely when every present dependent has **some** present ancestor along a nonempty path. Requiring every immediate ground to be present suffices. |
| `aseity_solves_iff` | Testing the proposed set of absolute present roots directly requires exactly coverage by those roots. |
| `fixed_iff` | With presence preserved on steps toward grounds, existence, unique solvability and coverage by absolute present roots coincide. |

For a present `x` whose only ground is an absent `y` with no further grounds, the solution is `{x}` and the set of present absolute roots is empty. This tiny example explains the extra hypothesis in the original research proof. Two isolated present vertices give a different warning. Their full two-element set is the unique solution. With no present vertices the unique solution is empty.

The iteration time also depends on which roots count. [Bezem, Grabmayer and Walicki, §3.1, Proposition 3.3](https://walickimichal.github.io/michal.github.io/graph-revMath.pdf#page=6) repeatedly remove sinks and their predecessors in a general graph. Here transitivity and coverage let one such removal exhaust the present graph. Synchronous evaluation from an arbitrary initial predicate is a different operation. Absolute roots turn true on the first update and all their dependents turn false by the second (`two_steps_iff`). A merely present sink can first be suppressed by an absent vertex in the initial guess. For present `x → y` followed by `y → z` with absent `z`, starting at `{z}` gives `∅`, then `{x,y}`, then `{y}`. Three updates suffice whenever present sinks cover the graph (`three_steps_iff`).

## A fixed choice of presence and Löb's axiom

There is a direct way to see what changes when the range of presence assignments changes. Write `◇` for existence of an `R`-successor. At the valuation `q = ¬E`, contraposition and modal duality turn Löb's axiom into

$$
\Box(\Box q\to q)\to\Box q
\quad\Longleftrightarrow\quad
\Diamond E\to\Diamond(E\land\Box\neg E).
$$

For the standard box form see Shamkanov, [*Circular Proofs for Gödel-Löb Logic*, §2, axiom (iii)](https://arxiv.org/pdf/1401.4002#page=2). The following argument uses its truth at every vertex for **one valuation**. If a present vertex has a present successor, the right-hand formula gives it a present sink as successor. A present sink covers itself. Conversely, suppose present sinks cover every present vertex. If any vertex `x`, even an absent one, points to a present `y`, take a present sink covering `y`. Either that sink is `y` or transitivity makes it a successor of `x`. This proves the formula everywhere.

The quantifiers now separate three questions.

1. **One fixed presence set.** Its induced graph must have a kernel. Equivalently, the displayed Löb instance must hold throughout this model, as in `guarded_loeb_iff`.
2. **Every presence set closed under taking grounds.** Coverage of the full carrier suffices, since a root reached from a member stays inside the set. Testing the full carrier gives necessity. This is `closed_uniform_iff`.
3. **Every subset, without a closure restriction.** Every induced subgraph must have a kernel, the graph-theoretic property called [kernel perfection](https://www.sciencedirect.com/science/article/pii/S0012365X08000484). On this transitive graph, every nonempty subset must therefore have a sink. Conversely, well-foundedness of `prior` supplies a sink within the chosen subset below each of its members. This is the content of `uniform_iff_wellFounded` and `uniform_iff_loeb`.

The third test recovers full frame validity. The first test alone leaves other valuations open. In particular, the result gives no license to use arbitrary modal recursion on a frame that fails the third test.

## Three ways to read the infinite chain

Take positive integers with an arrow from each integer to every larger one. Add a point `0` with no successors and an arrow to it from every positive integer. All vertices are present.

**Paradox semantics.** Remove `0`. The equations on the remaining vertices are the two-valued pattern of [Yablo's *Paradox without Self-Reference*, sentences S1 onward](https://www.mit.edu/~yablo/pwsr.pdf). If one sentence holds, all later ones fail, making the next one true. If none holds, each holds. Restoring `0` gives a forced true value that makes every other vertex false. [Bezem, Grabmayer and Walicki, Proposition 5.9 and Example 5.10](https://walickimichal.github.io/michal.github.io/graph-revMath.pdf#page=20) settle this total-order case. The smaller unsolvable graph also witnesses failure of kernel perfection in the larger one.

**Grounding.** Rabin and Rabern's [*Well Founding Grounding Grounding*, accepted manuscript, §§4.1 to 4.4](https://www.pure.ed.ac.uk/ws/files/21548574/RabinRabern_Well_Founding_Grounding_Grounding_preprint_JPL_2015.pdf#page=10) already gives this order shape. Figure 4 places one fundamental fact about points beneath the facts about successive divisions of a sphere. Theorem 3 separates bounded descent from termination. Definitions 12 and 13 give exactly the coverage condition when the domain is closed, facts are the vertices and the transitive relation represents full grounding by single facts. Figure 5 and Theorems 6, 7 and 9 distinguish a foundation from a common lower bound for each chain. For example, give level `i` access to roots `rⱼ` for all `j ≥ i`. Each level has roots, yet no one root serves the entire chain. Compare the example following Chang and Chang's proof.

The restriction to full grounds matters. If two facts jointly suffice for a third, replacing the pair with two edges makes each look individually sufficient. A root reachable through one branch can coexist with an unexplained requirement on the other. A theological claim of complete dependence needs an account of that conjunction. A binary reachability proof alone cannot supply it.

**Rewriting.** With presence preserved along arrows, coverage is weak normalization on the present domain. Each vertex admits a finite route to a normal form. Termination requires every reduction to end. For precise definitions and Newman's lemma see Ivanov, [*Generalized Newman's Lemma for Discrete and Continuous Systems*, Definitions 2 to 4 and Corollary 29](https://drops.dagstuhl.de/storage/00lipics/lipics-vol260-fscd2023/LIPIcs.FSCD.2023.9/LIPIcs.FSCD.2023.9.pdf).

Local joining of immediate steps can fail to give a unique root under weak normalization. Give each `xₙ` a step to `xₙ₊₁` and a second step to terminal `a` at even indices or terminal `b` at odd indices. Every immediate fork rejoins because two steps along the chain restore the same exit. Yet `x₀` reaches both distinct terminals. Its transitive graph has the unique kernel `{a,b}`. With full confluence, any two reachable terminals must coincide. Coverage then assigns a unique terminal to each vertex, adjacent vertices agree, and connectedness of the underlying undirected graph propagates agreement. Global uniqueness also needs a nonempty domain.

The formal statements are `alternating_example` and `unity_iff_of_covers`. In the latter the converse also holds. If there is one root and it covers every present vertex, that root joins every fork and connects every pair.

## Does a unique root identify a person?

Three earlier arguments help locate the disputed inference.

| Source | What carries the inference | What remains open |
| :-- | :-- | :-- |
| Fuenmayor, Benzmüller, Steen and Wisniewski, [*Formalization and Assessment of Lowe's Modal Ontological Argument*, pp. 1 to 2](https://www.mi.fu-berlin.de/inf/groups/ag-ki/publications/Lowe_s-Argument/C63.pdf) | In the first-order reconstruction, P2 supplies a necessary abstract being. P3 makes it dependent. P4 supplies an independent being on which it depends. P5 transfers necessity to that being, which must be concrete by P3. | P4 has the shape of root coverage. The necessity step needs its own premise. The conclusion of this reconstruction says nothing about the exercise of intellect or will. |
| Aquinas, [*Summa theologiae* I, q. 4, a. 2](https://www.newadvent.org/summa/1004.htm#article2) and [q. 14, a. 11](https://www.newadvent.org/summa/1014.htm#article11) | An efficient cause contains the perfection of its effect in the same form or in a higher way. Aquinas applies this reasoning to knowledge of individuals. | Why should a path of ontological dependence carry the powers of an efficient cause? What makes a higher causal capacity count as knowledge of a particular creature? |
| Hume, [*Dialogues Concerning Natural Religion*, Part V](https://www.gutenberg.org/files/4583/4583-h/4583-h.htm) | Philo grants the analogy with human design for argument's sake. A single artifact may still be the work of several designers. | An inference from visible coordination to one designer needs independent grounds for ruling out cooperation. Even a unique ultimate ground could sustain many proximate designers. |

The [DDF countermodel](../../../formal/ddf-lean/DDF/UnifiedReality/MetaphysicsAndTheology/GroundingUnityNecessityAndCausalAdequacy.lean) tests a stronger observation than the mere existence of a root. In `brute_impersonal_unique_necessary_foundation_countermodel`, two interpretations share the entire modal grounding structure. One assigns the source zero on all three coordinates of intelligence, intentionality and moral goodness. The other assigns one on each. An actual creature meets all three thresholds in both. Any rule reading only the shared structure must return the same answer twice and so must err once.

The strongest objection is that the first interpretation violates causal adequacy. The proof itself records that failure. A proponent of adequacy can challenge the permitted interpretations and argue for a transfer principle. The test then changes to whether that principle has independent support and whether its conclusion reaches actual knowledge or only sufficient productive power. The formal result locates the disagreement precisely.

### What observation could break the tie?

Rothenberg's [*Identification in Parametric Models*, §2, Definitions 1′ and 2′, p. 578](https://doi.org/10.2307/1913267) compares structures by their distributions of observations. The [DDF solver](../../../formal/ddf-lean/DDF/Reality/InverseDivinitySolver.lean) poses a deterministic version. It compares answers to specified questions. Equality of answers prevents recovery of any trait on which two candidates differ. It supplies no likelihood ratio.

The six constraints leave two of eight candidates because their stipulated profiles agree on all six tests. The normative standing and common-root premises do real work. The impersonal order already honors each bearer, so adding a second test of anonymous aggregation misses this rival. `separate_observations_need_one_policy` also shows why successful separate fits may fail jointly. The stronger result in [SourceDiscrimination](../../../formal/ddf-lean/DDF/Reality/SourceDiscrimination.lean), `adaptive_equivalence_iff_same_class`, checks all eighteen mode and constraint pairs. Even an interviewer choosing each next question from earlier answers cannot split the surviving pair using that vocabulary.

Suppose new predictions are scores indexed by an intervention and a response. Each model can adjust one offset per row and column and tolerate absolute error $\varepsilon$ per cell. Write $D=F-G$ for the difference of two forecasts. Along a closed walk with $a_{n+1}=a_1$, form

$$
w=\sum_{i=1}^n\bigl(D(a_i,b_i)-D(a_{i+1},b_i)\bigr).
$$

Each subtraction removes the column offset. Closing the walk removes the row offsets. A common report allows a discrepancy of $2\varepsilon$ in each of $2n$ terms. Thus $|w|>4n\varepsilon$ rules out overlap. Reversing a walk reverses the sign. The converse in `separation_iff_no_common_report` constructs offsets from infima of path costs when no walk exceeds the bound.

The normalized quantity $|w|/(2n)$ is the classical alternating sum in Diliberto and Straus, [*On the Approximation of a Function of Several Variables by the Sum of Functions of Fewer Variables* (1951), §3, Lemma 1 and Theorem 1](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p04-p.pdf#page=4). Their [§4, Theorem 3*, and §5](https://msp.org/pjm/1951/1-2/pjm-v1-n2-p04-p.pdf#page=9) discuss bounded functions and arbitrary factor sets. The comparison here concerns two factors only. The Lean proof deals directly with arbitrary real panels on nonempty index sets and attains the allowed bound, including equality. Its application in `survivor_recovery_iff` requires separation for **every** pair of permitted forecasts across the two survivors. One shared report defeats uniform recovery. No prediction of a divine response is supplied by this theorem.

Two distinctions affect the design of a test. Diliberto and Straus observe after Lemma 1 that rectangles determine exact equality up to additive effects. At positive error, `rectangles_insufficient` gives a three-by-three panel where every four-cell contrast stays within budget and a six-cell walk exceeds it. Also, a different finite witness for each pair may leave every preselected finite experiment inconclusive. In `recovery_without_finite_design` the distinguishing signal can occur beyond any last measured row. Compact forecast families in the topology of pointwise convergence suffice for one finite design, because the strict inequalities give an open cover with a finite subcover (`compact_recovery_iff_finite`).

## Can a full source give freely?

[Acts 17:24 to 25](https://biblehub.com/sbl/acts/17.htm) denies that service by human hands supplies a divine need. The participles *προσδεόμενός* and *διδοὺς* put need and giving in view together. [John 17:5 and 24](https://biblehub.com/sbl/john/17.htm) speaks of glory with the Father before the world existed and of the Father's love for the Son *πρὸ καταβολῆς κόσμου*. These texts give the Christian account positive content. In [*Against Heresies* IV.14.1](https://www.newadvent.org/fathers/0103414.htm), Irenaeus already connects the making of Adam for Adam's benefit with the prior glory of the Father and the Word. The suggestion that creation benefits its recipient while divine love precedes creation has a direct patristic antecedent.

The disputed modal step is especially clear in [Aquinas, *Summa theologiae* I, q. 19, aa. 2 and 3](https://www.newadvent.org/summa/1019.htm#article2). He argues that God wills to communicate goodness and distinguishes the necessity of willing divine goodness from the necessity that follows given a particular divine willing. [Spinoza, *Ethics* I, propositions 16 and 33](https://www.gutenberg.org/files/3800/3800-h/3800-h.htm), supplies a serious rival. Production follows from divine nature, and a different order of things is impossible. A source can lack nothing while its effects follow necessarily. Rejecting gain as a motive leaves the question of alternatives open.

There is a formal precedent for testing the premises behind that question. Benzmüller and Fuenmayor, [*Computer-Supported Analysis of Positive Properties, Ultrafilters and Modal Collapse*, §§4 to 6](https://arxiv.org/pdf/1910.08955#page=11), derive modal collapse in Scott's reconstruction and report two-world countermodels to collapse in Anderson's and Fitting's variants. See Figures 3, 5 and 6 and the discussions of lines 23 to 29, 20 and 25 respectively. A countermodel to universal collapse shows that something can vary. Elective creation requires the particular variation between giving and refraining with the relevant divine perfection maintained.

### Recovering reasons from possible acts

In [FullnessAndGift](../../../formal/ddf-lean/DDF/Reality/FullnessAndGift.lean), a warrant is a rule saying which profiles of reasons make an act fitting. The assumed order says which improvements preserve fittingness. At perfect alternatives, effectiveness, soundness and realizability connect fittingness to **possible** occurrence. A feasible proposal that never occurs in any accessible alternative supplies a negative case. Mere absence from the actual world cannot do that work.

Once those premises have supplied positive and negative cases, `explains_iff_bounds` has a classical order-theoretic core. Compare Dovgoshey, [*Isotone Extension of Mappings*, Theorem 2.1, equations (2.2) and (2.5), Corollary 2.1](https://arxiv.org/pdf/1306.1209#page=5). Identify mutually comparable profiles $x\le y\le x$ to pass from a preorder to a partial order. Take the target lattice to be false below true. The smallest monotone extension accepts everything above a positive case. The largest rejects everything below a negative case and accepts the rest. A positive case below a negative one makes extension impossible. Every monotone rule between the bounds otherwise fits those labels.

The theological question is which differences survive **all** such rules.

- In `control_rival`, a benefit, an external end of control, and a rule requiring both fit the same possible acts. Intrinsic fullness alone leaves that external end available.
- In `fullness_and_gift`, the argument also bounds the other ends and excludes a proposal yielding neither gain nor recipient good. This exclusion concerns an empty act of production. Refraining is a separate option. Under the remaining agency premises, removing recipient goods defeats the warrant and retaining them at the baseline for other ends suffices.
- In `collective_without_individual`, a rule accepting any nonempty benefit set allows either of two benefits to be removed. `distinct_refusals` shows what it costs to establish that each benefit is indispensable. Each omission needs a distinct refused profile. A refusal covering two different omissions would already cover the whole accepted set, violating monotonicity.

There are two levels of inference even here. A profile can be essential to every admissible rule of fittingness. To infer that the giver acted **because of** that profile, one still needs an account connecting permission, intention and the choice of this actual gift among other fitting possibilities.

## What would change the conclusion?

An argument for a personal, freely giving source must defend how complete dependence works when several grounds contribute together, which features of an effect require knowledge in its ultimate cause, and why the proposed alternatives genuinely remain open. Each question admits an independently assessable objection. A proof that merely repeats the same observations in another vocabulary leaves the rival interpretations intact.

[Aquinas, I, q. 32, a. 1, especially reply 2](https://www.newadvent.org/summa/1032.htm#article1), anticipates the final identification problem with an astronomical example. More than one theory can account for the same appearances. He treats creation as common to the divine persons and denies that the observed effects suffice to distinguish them. This leaves a clear role for a revealed identification of the Father, Son and Spirit. Its historical and textual warrants must be assessed in their own right.

The defensible research claim is a set of explicit translations, conditional proofs and rival interpretations in one formal setting. This targeted comparison establishes substantial overlap with earlier work. It cannot establish publication priority or certify that no equivalent proof exists elsewhere.
