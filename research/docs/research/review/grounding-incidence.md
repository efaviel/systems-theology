# How much of a grounding order can we recover?

Two models can agree that exactly one source exists. They can agree on the answer to every modal question about the levels of dependence. They can even agree on how many intermediate causes every pair of events shares. One can still have a cause shared by **all three** events where the other has none.

Once we know how many causes there can be, we can put a sharp upper bound on the size of the groups we need to examine. A separate bound applies when only the number of causes of each event is finite.

[Lean model and counterexample](../../../formal/ddf-lean/DDF/Reality/GroundingIncidence.lean) · [Lean reconstruction theorems](../../../formal/ddf-lean/DDF/Reality/GroundingReconstruction.lean) · [Aseity and inverse problems](aseity-and-inverse-problems.md)

## What an observer can ask

Use three levels. One source grounds every intermediate cause and every event. Each event also depends on a nonempty set of intermediate causes. These are all the strict comparisons. A cause can support several events. Two causes can have the same profile, meaning they support exactly the same events.

| Event | First order | Second order |
| :-- | :-- | :-- |
| 1 | A, D | B, C |
| 2 | B, D | A, C |
| 3 | C, D | A, B |

In each order there are four intermediates. D in the second is grounded but supports none of the listed events. Each event has two intermediates. Each pair shares one. In the first order the witness is D every time. In the second it changes with the pair. The single question “Does some intermediate support all three?” distinguishes them. The ultimate source remains common to all three in both models.

The familiar graph behind this example is the star and triangle exception in [Whitney's line graph theorem](https://mathworld.wolfram.com/LineGraph.html). Compare the [PaperLib formalization](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SimpleGraph/WhitneyLineGraph/Lifting.lean). Here a fourth vertex balances the populations, and a least element fixes the source.

Three Lean results separate the questions.

* `unique_ground` proves that the source is unique and that the grounding equation has exactly one solution in every model of this form.
* `indistinguishable` proves agreement at equal levels at every formula depth in the DDF downward modal language **when atom valuations are constant on each level and shared across models**. Going down from any point reaches exactly the lower levels. A formula that can remember and compare witnesses from different events would change the test.
* `recovery` proves that an isomorphism of these orders is equivalent to matching the incidence relations up to permutations of causes and events. The order alone identifies the three levels by the lengths of chains below each point. `same_pairs`, `triple_separates` and `different` verify the example.

## The sharp finite threshold

Give the events stable names. For a finite set of events $T$, let $C(T)$ count the intermediates supporting **every** event in $T$. In particular $C(\varnothing)=N$ counts the whole population, including unused intermediates. We have access to each count separately. Aggregating the counts into an unlabeled distribution discards essential information.

**Theorem (`reconstruct`).** If $N<2^k$, agreement on every $C(T)$ for $|T|\le k$ determines the order up to isomorphism. The events can form an arbitrary set. For $N\ge 2$ and sufficiently many events, the worst-case group size is $1+\lfloor\log_2 N\rfloor$. With one intermediate, the assumption that each event has a supporter already fixes every comparison.

| Intermediates | Sufficient observations, including the total |
| --: | :-- |
| 1 | No further observations |
| 2 or 3 | Through pairs |
| 4 to 7 | Through triples |
| 8 to 15 | Through groups of four |

**Why the bound works.** Split the population by whether it supports an event $e$. One side contains fewer than $2^{k-1}$ members. Counts on the yes side come from adding $e$ to a query. Counts on the no side come from subtracting that answer from the original one. Either way we have all queries of size at most $k-1$ on the smaller side. Induction recovers all its counts. For a larger query containing $e$, the count with $e$ removed and the count on the smaller side now give the answer. This is a second induction on query size.

Subtraction gives counts for tests mixing required and forbidden events. Any given profile can be separated from all the other profiles in the two finite populations by picking one differing event per rival. Thus its multiplicity is determined even when the event set is infinite. Pair the causes separately within each profile.

**Why fewer can fail.** Take $m=k+1$ events with $k\ge1$. Give one model a cause for each even subset of events and the other a cause for each odd subset. A cause supports precisely its subset. Each population has $2^k$ members. For any proper test set, toggling one omitted event pairs the causes without changing their answers on the test. Exactly one model has a cause supporting all $m$ events. Adding the same number of unused intermediates preserves this difference. The table above is the first case where every pair can be compared.

After identical profiles cancel, the remaining two lists are what combinatorial design theory calls a $[k]$-trade. The minimum volume $2^k$ is classical. See [Ghorbani, Kamali, Khosrovshahi and Krotov](https://arxiv.org/abs/1810.02296). The Lean proof here gives the reconstruction implication directly for the DDF orders, including repeated profiles. The general lower-bound constructions in this note are paper proofs. The three-event instance is checked in Lean.

## If some counts are missing

There is a different question when the only observations are that certain named event pairs have **no** intermediate in common. Can three intermediates realize all the observations? Draw a graph joining exactly the pairs required to be disjoint. The answer is yes precisely when the graph admits a proper three-coloring. From a realization, choose one supporter per event. Adjacent events must receive distinct choices. In the reverse direction use the color itself as the only supporter. Unobserved pairs are free.

For example, require all six disjointness relations among four events. Every triple can be realized on three intermediates. All four cannot. The unique source below the intermediates is unchanged. This separates feasibility with partial data from reconstruction with complete counts.

The updated PEqualNP collection gives a [polynomial encoding of three-coloring](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Defs/ProofComplexityPC3.lean). Over the field of three elements, each event gets a variable $x_e$. The equation $(x_e-x_f)^2=1$ enforces disjointness of the chosen colors on each required pair. This gives a concrete use for a proof of infeasibility of the polynomial system. The reduction here is elementary and independent of any general claim about P versus NP.

## When only the neighborhood of each event is finite

**Theorem (`reconstruct_local`).** Allow arbitrarily many events and intermediates. Assume that every intermediate supports at least one event. For each event $e$, let $d_e$ be the finite number of causes supporting it. Choose $k_e$ with $d_e<2^{k_e}$. For each $e$ it suffices to know $C(\{e\}\cup T)$ for all sets of **at most $k_e$ other events**. The bounds can differ from event to event.

Fix $e$. The previous proof determines the exact multiplicity of each global profile among the $d_e$ causes of $e$. Any nonempty profile has an event we can use as its anchor. This gives its full multiplicity without summing over anchors or counting a shared cause twice. Pair causes by their profiles. Unused causes need a separate count because they have no anchor.

**A sharp example without unused causes.** For $m\ge3$, use the even and odd binary strings of length $m$ as before. For each position give the observer three named events, two asking whether its value is 1 and one asking whether it is 0. Every event now has $2^{m-2}$ supporters. Every cause is active. Any group of at most $m-1$ events misses a position, so toggling it still pairs the observations. The events with a duplicate are exactly the positive tests. Indeed any two distinct positions realize all four possible bit pairs. Hence the order itself identifies the positive tests even after names are removed. Only one order has a common intermediate below all of them. This proves that the worst-case bound of $m$ events is attained for degree $2^{m-2}$.

For example, in a network of any size with at most two causes per event and no unused causes, triples suffice. Pairs can fail even under these restrictions.

## What breaks at countably infinite degree?

The following construction is a mathematical argument, separate from the Lean files. Its models agree on more than downward modal formulas. They have the same first-order theory and identical counts for every finite pattern of required **and** forbidden named events. Nevertheless there is a continuous family of pairwise nonisomorphic countable orders, indexed by all infinite binary sequences.

**Construction.** Partition the same countable set of events into countably infinite blocks $E_n$, one for each $n\ge1$. Fix an infinite subset $A_n$ of each block whose complement in the block is infinite. Choose a binary sequence $b$.

* In block $n$ put exactly $n$ causes for every finite nonempty subset of $E_n$. A cause supports exactly that subset.
* If $b_n=1$, also put exactly $n$ causes for each set $A_n\mathbin{\triangle}F$ with $F$ a finite subset of $E_n$. These differ from $A_n$ in finitely many places.
* Put one source below everything as before. Each cause belongs to a single block.

**The finite records coincide.** A test requiring the same event both present and absent is impossible, as is one requiring events in distinct blocks. Every other finite pattern occurs countably infinitely often. The finite nonempty supports already supply infinitely many examples by adding fresh events outside the tested set. In particular every event has infinite degree.

**The orders are different.** A cause has exactly $n$ copies, counting itself, with its full profile. An isomorphism preserves this number. There is a cause with $n$ copies and infinitely many events above it exactly when $b_n=1$. Hence we can read the whole sequence from the order. To see continuity, reserve the same countably many cause slots for each block in every model. Choose two enumerations for each block, one for each bit. Each comparison in the order depends on at most one bit. The continuous injection from Cantor space has perfect image in the space of coded orders on a fixed countable domain.

**Why a first-order sentence cannot tell them apart.** Play any finite number of rounds of the Ehrenfeucht-Fraïssé game. Match blocks by index and the source to itself. Within a block, the selected cause profiles partition the events into cells by their membership bits. Match the selected events individually. With $r$ rounds left, keep the numbers of remaining events in corresponding cells equal below $2^r$, or both at least $2^r$. The cell outside every selected profile is always infinite, since a finite union of allowed profiles still leaves infinitely many events.

A new event can be matched inside its cell. A new profile splits each cell in two. Copy sizes below $2^{r-1}$ exactly and leave at least $2^{r-1}$ elements on each side that reaches the threshold. Equal small cells can simply copy the split. This is possible in the other model because every old cell and every finite union of cells **inside the selected profiles** is an allowed set or empty. The family there is closed under union and difference with the empty set adjoined. Inside such a cell we can take a finite piece or remove a finite piece. In the outside cell take just a finite piece, since the remaining outside must stay infinite. Include the already matched events according to their specified bits.

These choices preserve whether two selected profiles coincide, since a nonempty difference has a matched witness or a remaining cell of positive size. When a new copy of an existing profile is chosen, the same number of copies is available on both sides. This maintains a partial isomorphism through the last round. The same argument works with finitely many named event constants matched at the start. Each first-order sentence uses only finitely many such constants.

## What changes if we measure probability?

In the infinite example, counting all witnesses often gives exactly the same answer in every model. A probability measurement carries additional information. Suppose every intermediate has strictly positive weight and the total is finite. For each finite set $T$ of named events we can measure the mass of causes supporting all of $T$.

**Theorem.** Those measurements determine the total weight of each exact profile, even if its full description names infinitely many events. When distinct causes have distinct profiles, this determines the order up to isomorphism. The [Lean proof](../../../formal/ddf-lean/DDF/Reality/GroundingWeights.lean) proves the mass identity for absolutely summable values in a complete normed additive group and the order result for strictly positive real weights.

First, subtracting observations recovers the weight of each finite yes/no pattern. Fix an entire profile. As the test set grows, a cause with that profile always passes. Every other cause is eventually excluded by a particular event. Summability lets us pass from the individual answers to their aggregate by dominated convergence. The index runs through finite sets ordered by inclusion, so even an uncountable set of events is allowed.

In the infinite family above, assign each enumerated cause $v_1,v_2,\ldots$ weight $2^{-j}$ at $v_j$. A profile containing infinitely many events in $E_n$ can have positive mass exactly when $b_n=1$. Thus no two different codes can agree on **all** the new measurements under the fixed event names. They still agree on the original first-order sentences. Probability is extra data. This argument provides no uniform bound on how many observations distinguish a given pair or how accurately one must measure them.

Copies with identical profiles remain inseparable by weight alone. For instance, replacing one cause with two identical copies of half its weight preserves every probability. Only the total weight of that profile can be inferred.

For finite populations the [quantum reconstruction theorem](../physics/panel-reconstruction.md) supplies a quantitative version. In dimension one a nonzero measurement effect has rank one. Fewer than $2^k$ active profiles on one side suffice to recover all profile masses from groups of at most $k$ named events. With distinct profiles on both sides the Lean theorem `weighted_order` recovers the order. Unlike the original unweighted argument this allows unequal unknown weights.

## What Vaught's conjecture contributes

[Ackerman, Freer and Knight](https://arxiv.org/abs/2610.15217) constructed an infinitary sentence with exactly $\aleph_1$ countable models up to isomorphism and no perfect family of pairwise nonisomorphic models. [Conant, Freitag, Harrison-Trainor and Terry](https://hexagonmath.org/pdf/2612.01919v1) report a transfer to a complete first-order theory. Their [Lean entry point](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/VaughtSolution.lean) belongs to a separate project. We inspected the statement and did not rebuild that project. A strict numerical gap below the continuum additionally depends on $2^{\aleph_0}>\aleph_1$.

This distinction matters here. The finite example has a first-order separator. The infinite construction has a **perfect** family inside one complete theory. It illustrates the many-model side of the question. It supplies no counterexample to Vaught's conjecture. The relevant lesson is to specify separately what is expressible, what is observable, and which structures are isomorphic.

The new Open Math Agents files answer narrower questions. [The Morley bound](https://github.com/lefttosolve2/open-math-agents/blob/127d4493795786fcd82bb9c285493baf1eae4110/proofs/VaughtConjecture.vaught_conjecture.R1.H1.lean) (`morley_bound`) allows at most $\aleph_1$ or continuum many models. The [type count](https://github.com/lefttosolve2/open-math-agents/blob/127d4493795786fcd82bb9c285493baf1eae4110/proofs/VaughtConjecture.vaught_conjecture.R1.H2.R1.H1.lean) bounds the number of complete finite-tuple types by the number of countable models times $\aleph_0$. Each file handles a subproblem. Neither establishes the first-order transfer.

Two parts of the refreshed library help put sharper questions to DDF. TauCeti relates [countable type spectra to fragments](https://github.com/TauCetiProject/TauCeti/blob/36fd72e0129c1a9ead2fb1e4776c0d09e9d170cf/TauCeti/ModelTheory/Counting/Scattered/FragmentSpectrum.lean) and [full back-and-forth systems to countable isomorphism](https://github.com/TauCetiProject/TauCeti/blob/36fd72e0129c1a9ead2fb1e4776c0d09e9d170cf/TauCeti/ModelTheory/BackAndForth/Countable.lean). In the example one can match every fixed finite number of rounds. A single system that could keep extending indefinitely would force isomorphism.

For systems theology, uniqueness of the ultimate ground, recovery of intermediate dependence and knowledge of a particular act are three separate claims. The results above handle the first two in the specified orders. [Divine knowledge](../theology/divine-knowledge.md) asks what additional relation carries meaning. The [qubit reconstruction study](../physics/panel-reconstruction.md) realizes exactly the star and triangle probability mixtures on a physical detector. It also proves the weighted reconstruction implication by specializing a quantum rank bound to dimension one. Neither identification assigns mental states to an ultimate ground.

## Check the formal results

From `research/formal/ddf-lean` run `lake build DDF.Reality.GroundingIncidence DDF.Reality.GroundingReconstruction DDF.Reality.GroundingWeights`. The modules use the existing DDF toolchain. The counts, order equivalence, three-event example and two reconstruction implications can be checked without an external index. The general extremal examples and the infinite first-order argument above still need formalization.
