# Connected Five-Invariant Causal-Set Reconstruction and Linear Higher-Deck Bounds

**Author:** Elijah Faviel  
**MSC 2020:** 06A07, 05C60, 83C27, 68V20  
**Keywords:** finite posets, causal set theory, Benincasa-Dowker action, $k$-deck reconstruction, bipartite complements, Lucas independence polynomials, Lean 4 formalization

The original linear bounds below have exact refinements. For the current lower bounds, read [the five-card range](README.md#exact-range-for-a-single-five-deck). The added results live in a separately checked exploration library.

## Abstract

For each integer $k \ge 0$, let $N_k$ (respectively $N_k^{\mathrm{conn}}$) denote the least cardinality $n$ admitting two bounded finite causal sets on $n$ events that are neither order-isomorphic nor time-dual, agree on all five standard discrete-gravity global invariants (chain histogram, open-interval abundance, antichain histogram, full directed `(outDeg, inDeg)` degree profile, and all five directed 3-event induced subposet counts), and have identical directed induced $j$-decks for every $0 \le j \le k$ (with both interiors nonempty and Hasse-connected in the case of $N_k^{\mathrm{conn}}$). Because every linear Benincasa-Dowker discrete Einstein-Hilbert action is determined by the event count and open-interval abundance, any such pair is indistinguishable by every linear Benincasa-Dowker action across all coupling vectors $(v, c)$.

We prove unconditionally, and formalize completely in Lean 4 (`v4.36.0`, standard axioms `{propext, Classical.choice, Quot.sound}`, zero `sorry`, zero `native_decide`), the uniform linear window

$$\max(8,\, k + 3) \le N_k \le N_k^{\mathrm{conn}} \le \max(8,\, 2k + 2) \qquad (\forall k \in \mathbb{N}),$$

together with exact collapse $N_k = N_k^{\mathrm{conn}} = 8$ for all $k \le 3$. For the upper bound, we introduce an explicit family $(P_k, Q_k)$ of bounded bipartite-complement causal sets on $2k + 2$ events whose missing cross-rank comparabilities form two disjoint alternating paths of orders $(k, k)$ versus $(k - 1, k + 1)$. We construct an explicit involutive first-gap swap bijection proving directed $j$-deck equality for all $0 \le j \le k$, establish uniform interior Hasse connectedness for all $k \ge 4$, derive exact closed forms for four global invariant families (`chainHistogram`, `intervalAbundance`, `antichainHistogram`, and `degreeProfile`) while equating all five bins of `subposet3Count` via the matched directed 3-deck for all $k \ge 3$, and prove the exact $(k + 1)$-card comparability generating polynomial separation

$$F_{Q_k}^{(k+1)}(X) - F_{P_k}^{(k+1)}(X) = X^{\lfloor (k - 1)^2 / 4 \rfloor}(1 - X)^k \qquad (k \ge 1).$$

Evaluating at $X = -1$ yields an exact difference of $2^{k - 1}$ in the number of even-comparability $(k + 1)$-cards, certifying both non-equality of $(k + 1)$-decks and non-equivalence under isomorphism or time reversal. The boundary regime $k \le 3$ is closed by an explicit connected 8-event bounded witness whose 4-decks separate by $2$ versus $3$ on one-edge 4-cards, while the universal lower bound $k + 3 \le N_k$ is established by inductive bounded-to-interior deck subtraction combined with exact five-invariant minimality at $n = 8$. Finally, we pair the three-variable transfer-matrix enumerator for alternating crowns with a cleared-denominator polynomial substitution proving that products of Lucas cycle independence polynomials in $\mathbb{Z}[X]$ uniquely determine the multiset of crown lengths ($\ge 2$), explaining why disjoint unions of pure crowns cannot achieve five-invariant collisions and why passing to bipartite complements overcomes that obstruction.

## 1. Introduction and Motivation in Causal-Set Reconstruction

In causal set theory, a spacetime is modeled discretely as a locally finite strict partial order $(C, \prec)$, where $x \prec y$ encodes causal precedence and every open Alexandrov interval $\{z \in C : x \prec z \prec y\}$ is finite. Dynamics in discrete quantum gravity is frequently governed by the Benincasa-Dowker family of discrete Einstein-Hilbert actions (Benincasa and Dowker 2010; Dowker and Glaser 2013; Glaser and Surya 2013), which evaluate on a finite $n$-element causal set as linear combinations of the cardinality $n$ and the **open-interval abundances** $I_m(C)$ counting strictly comparable pairs $(x, y)$ whose open interval has size $m$:

$$S_{v, c}(C) = v \cdot n + \sum_{m=0}^{n} c(m)\, I_m(C).$$

A central mathematical question bridging causal set theory and the Kelly-Ulam finite poset reconstruction program (Kelly 1957) is to determine how much combinatorial information is required to reconstruct a finite bounded causal set up to order isomorphism or time reversal (`IsoOrDual`). Global summaries such as chain counts and interval abundances fail early: inside our machine-checked hierarchy ([CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean)), every bounded causal set on $n \le 6$ events is uniquely determined up to `IsoOrDual` by `(chainHistogram, intervalAbundance)` alone, while at $n = 7$ a unique graded height-4 pair $(P_{7a}, P_{7b})$ collides on chains and intervals yet is separated by antichains, degree profiles, and 3-event subposets (`exact_global_minimum_chains_intervals_is_seven`). Adding any one of antichain counts, degree profiles, or 3-event subposet counts restores uniqueness through $n \le 7$, and adding `degreeProfile` even eliminates time-reversal ambiguity (`bounded_le_seven_unique_strict_iso`). At $n = 8$, the explicit graded height-3 pair $(P_{8a}, P_{8b})$ matches all five global invariants simultaneously while differing on the 4-event crown/square $K_{2,2}$ (`squareCount` $0$ vs. $1$), establishing exact five-invariant minimality at $n = 8$ (`exact_global_minimum_five_invariants_is_eight`); pairing this with the kernel-checked 3-deck equality `P8a_P8b_sameDeck_le_three` ([CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean#L5183)) yields $N_3 = 8$.

Once all five global invariants are fixed, the natural next refinement is to fix all **directed induced $j$-decks** (the multisets of isomorphism classes of $j$-element induced subposets) for $0 \le j \le k$. Let $\mathrm{CollisionSizes}(k)$ be the set of cardinalities $n$ admitting two bounded causal sets on $\mathrm{Fin}\, n$ that are neither order-isomorphic nor time-dual, satisfy all five global invariants (`SameFiveInvariants`), and agree on all directed $j$-decks for $0 \le j \le k$; let $\mathrm{ConnectedCollisionSizes}(k)$ additionally require nonempty Hasse-connected interiors on both posets, and set

$$N_k = \inf \mathrm{CollisionSizes}(k), \qquad N_k^{\mathrm{conn}} = \inf \mathrm{ConnectedCollisionSizes}(k).$$

Earlier formalizations left a structural gap between small-order finite witnesses and all-$k$ constructions:

1. **Finite witnesses at $k = 4, 5$** ([OpenCombinatoricsCausalDecksAndKemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean)): explicit bounded pairs (`tenLeft`/`tenRight` on $10$ events and graded `twelveLeft`/`twelveRight` on $12$ events) proved $8 \le N_4 \le 10$ and $8 \le N_5 \le 12$, alongside the elementary deck-exhaustion bound $k < n$ (`collisionSizes_lt_size`) and a connected-segment orientation-cancellation lemma (`alternating_path_cancellation_core`) for disconnected alternating-path unions.
2. **All-$m$ alternating-crown collisions** ([CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean)): for every $m \ge 2$, comparing a bounded single alternating $4m$-cycle (`cycleSinglePoset m`) with a bounded disjoint union of two alternating $2m$-cycles (`cycleSplitPoset m`) on $4m + 2$ events yields matching chains, intervals, Benincasa-Dowker actions, degree profiles, 3-event subposets, and directed $j$-decks for all $j < 2m$. However, this construction exhibits two essential obstructions: (a) the split side has a **disconnected** interior, and (b) the pair **fails** `SameFiveInvariants` because its $2m$-antichain counts split ($2$ vs. $4$, proved in `cycle_pair_not_isoOrDual_and_not_sameFiveInvariants`), placing it only in the weaker Benincasa-Dowker collision set `BDDeckCollisionSizes (2 * m - 1)` rather than `CollisionSizes (2 * m - 1)`.

This paper resolves both obstructions simultaneously. By passing from sparse alternating graphs to their **bipartite complements** with missing-edge forests given by pairs of disjoint paths, we obtain connected interiors, exact equality of all five global invariants (including antichains of *every* size), exact directed $j$-deck equality through $k$ via a direct first-gap swap bijection, an exact signed comparability polynomial certifying separation at $k + 1$, a sharper universal lower bound $k + 3 \le N_k$ via bounded-to-interior deck subtraction, and a pure polynomial rigidity theorem showing why disjoint unions of pure crowns can never yield five-invariant collisions.

**Provenance Note.** All machine-checked definitions and theorems cited in this manuscript reside in the Lean 4 (`v4.36.0`) formal verification repository `formal/ddf-lean/` (specifically the modules listed in Section 7.2); throughout this paper we maintain a strict boundary between unconditionally kernel-proved Lean theorems and external finite enumerations performed in Python.

## 2. Definitions and Exact Five-Invariant and Directed-Deck Signature

All formal statements below mirror the exact definitions in [SpacetimeCausalSetReconstructionAndDiscreteness.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/SpacetimeCausalSetReconstructionAndDiscreteness.lean), [CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean), [OpenCombinatoricsCausalDecksAndKemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean), [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean), and [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean).

### 2.1 Bounded Causal Sets, Time Reversal, and Interior Connectedness

**Definition 2.1 (Causal Set and Bounded Causal Set).** A *causal set* (`CausalSet α`) on a type $\alpha$ consists of an irreflexive, transitive binary relation $\prec$ (`before`) whose open Alexandrov intervals $\mathrm{openDiamond}(\prec, x, y) = \{z \in \alpha : x \prec z \prec y\}$ are finite for all $x, y \in \alpha$. A *bounded causal set* (`BoundedCausalSet α`) additionally specifies distinguished elements $\bot$ (`bot`) and $\top$ (`top`) satisfying $\bot \prec x$ for all $x \ne \bot$ and $x \prec \top$ for all $x \ne \top$. Whenever $|\alpha| \ge 2$, asymmetry forces $\bot \ne \top$ (`BoundedCausalSet.bot_ne_top_of_nontrivial`).

A cover (Hasse edge or *link*, `CausalSet.Link`) is a comparable pair $a \prec b$ with $\mathrm{openDiamond}(\prec, a, b) = \emptyset$. A bounded causal set is *graded of height $h$* (`IsGraded`) if there exists a rank function $\mathrm{rank} : \alpha \to \mathbb{N}$ with $\mathrm{rank}(\bot) = 0$, $\mathrm{rank}(\top) = h$, and $\mathrm{rank}(b) = \mathrm{rank}(a) + 1$ across every cover.

**Definition 2.2 (Time Reversal and `IsoOrDual`).** Given a binary relation $r$ on $\alpha$, its *time reversal* (order dual) is `flipRel r` $(a, b) := r(b, a)$. Two relations $r$ on $\alpha$ and $s$ on $\beta$ are equivalent up to order isomorphism or time reversal, written `IsoOrDual r s`, if there exists a relational isomorphism $r \simeq_r s$ or a relational isomorphism $r \simeq_r \mathrm{flipRel}(s)$.

**Definition 2.3 (Interior and Interior Hasse Connectedness).** For a bounded causal set $P$ on $\alpha$, an event $x \in \alpha$ is an *interior event* (`IsInterior P x`) if $x \ne P.\mathrm{bot}$ and $x \ne P.\mathrm{top}$. Define the symmetric interior comparability adjacency

$$\mathrm{interiorAdj}_P(x, y) \iff \mathrm{IsInterior}(P, x) \land \mathrm{IsInterior}(P, y) \land (x \prec_P y \lor y \prec_P x).$$

We say $P$ has a *connected interior* (`InteriorConnected P`) if the interior is **nonempty** and every pair of interior events is connected by a finite path of interior comparabilities:

$$\mathrm{InteriorConnected}(P) \iff (\exists u \in \alpha,\; \mathrm{IsInterior}(P, u)) \;\land\; \forall x, y \in \alpha,\; \mathrm{IsInterior}(P, x) \to \mathrm{IsInterior}(P, y) \to \mathrm{ReflTransGen}(\mathrm{interiorAdj}_P)(x, y).$$

*Remark 2.4.* Requiring the nonempty interior conjunct $\exists u,\, \mathrm{IsInterior}(P, u)$ excludes degenerate empty-interior orders ($n \le 2$) from being vacuously connected. Moreover, because every strict comparability $x \prec_P y$ between interior events factors into a finite directed path of interior covers (any intermediate element $z$ with $x \prec_P z \prec_P y$ automatically satisfies $z \ne \bot$ and $z \ne \top$; see `CausalSet.before_iff_link_path`), connectedness under $\mathrm{interiorAdj}_P$ is strictly equivalent to connectedness of the undirected Hasse diagram of the interior poset.

### 2.2 The Five Global Invariants and Linear Benincasa-Dowker Actions

Let $A$ be a finite bounded causal set on $\mathrm{Fin}\, n$ with decidable relation $r = A.\mathrm{before}$.

1. **Chain histogram (`chainHistogram r m`):** The number of strictly increasing sequences (`chainWords r m`) $w_0 \prec w_1 \prec \cdots \prec w_{m-1}$ of length $m$.
2. **Open-interval abundance (`intervalAbundance r m`):** The number of ordered pairs $(x, y) \in (\mathrm{Fin}\, n)^2$ with $x \prec y$ and $|\{z : x \prec z \prec y\}| = m$. Notice $m = 0$ counts Hasse links.
   - **Linear Benincasa-Dowker action (`intervalAction A v c`):** For any volume weight $v \in \mathbb{R}$ and interval coupling function $c : \mathbb{N} \to \mathbb{R}$,
     $$\mathrm{intervalAction}(A, v, c) = v \cdot n + \sum_{m = 0}^{n} c(m)\, \mathrm{intervalAbundance}(A.\mathrm{before}, m).$$
     Agreement of `intervalAbundance` at all $m$ on equal-order posets immediately equates `intervalAction` for every $(v, c)$.
3. **Antichain histogram (`antichainHistogram r m`):** The number of $m$-element subsets $S \subseteq \mathrm{Fin}\, n$ that are pairwise incomparable (`IsAntichain r S`).
4. **Full directed degree profile (`degreeProfile r`):** The multiset of ordered degree pairs $(\mathrm{outDeg}_r(x), \mathrm{inDeg}_r(x))$ over all $x \in \mathrm{Fin}\, n$, where $\mathrm{outDeg}_r(x) = |\{y : x \prec y\}|$ and $\mathrm{inDeg}_r(x) = |\{y : y \prec x\}|$.
5. **Directed 3-event subposet counts (`subposet3Count r t`):** For each of the five isomorphism classes $t \in \mathrm{Subposet3} = \{\mathrm{antichain3},\, \mathrm{chain2Plus1},\, \mathrm{vee},\, \mathrm{wedge},\, \mathrm{chain3}\}$, the number of 3-element subsets $S \subseteq \mathrm{Fin}\, n$ inducing a poset isomorphic to $t$. Here $\mathrm{vee}$ has one minimal element below two incomparable maxima ($\Lambda$-dual / future fork), $\mathrm{wedge}$ has two incomparable minima below one maximal element (past fork), and `isSubposet3Type_iff_relIso` proves that the decidable edge-count classifier `IsSubposet3Type` matches exact induced order isomorphism on every `CausalSet`.

Two bounded causal sets $A, B$ satisfy `SameFiveInvariants A B` when all five observables above coincide identically (for every $m \in \mathbb{N}$ and every $t \in \mathrm{Subposet3}$). Although `degreeProfile` and the directed pair `(vee, wedge)` are sensitive to time orientation, symmetry of these observables does not force self-duality: for example, $Q_4 = \mathrm{pathPoset}\; 4\; \mathrm{true}$ has a symmetric degree profile and equal `vee` and `wedge` counts ($26$ each), yet its two missing-edge path components have distinct odd orders $3$ and $5$ (with $(|L|, |U|)$ rank-splits $(1, 2)$ and $(3, 2)$), so swapping $L$ and $U$ cannot preserve the missing-edge forest and $Q_4$ is non-self-dual. Consequently, `IsoOrDual` is refuted directly either by exhibiting a time-reversal-invariant separator or by ruling out order isomorphism and anti-isomorphism separately.

### 2.3 Directed Induced $j$-Decks and Collision Threshold Sets

Let `eventCards n j` be the duplicate-free list of all $\binom{n}{j}$ strictly increasing length-$j$ sublists of $[0, 1, \dots, n - 1]$. For a relation $r$ on $\mathrm{Fin}\, n$ and a vertex list $l$, `cardMatrix r l` is the $j \times j$ Boolean adjacency matrix $(r(l_a, l_b))_{a,b}$.

**Definition 2.5 (Exact Directed $j$-Deck Equality, `SameDeck`).** Two decidable relations $r, s$ on $\mathrm{Fin}\, n$ have the same directed $j$-deck, written `SameDeck r s j`, if there exist card-wise vertex reordering maps $f, g : \mathrm{List}(\mathrm{Fin}\, n) \to \mathrm{List}(\mathrm{Fin}\, n)$ such that $f(l) \sim_{\mathrm{Perm}} l$ and $g(l) \sim_{\mathrm{Perm}} l$ for every list $l$, and the list of matrices `(eventCards n j).map (fun l => cardMatrix r (f l))` is a permutation of `(eventCards n j).map (fun l => cardMatrix s (g l))`.

By `same_deck_preserves_induced_counts`, `SameDeck r s j` forces identical counts for *every* relabeling-invariant Boolean predicate on $j \times j$ adjacency matrices, and in particular identical multiplicities for every directed $j$-element isomorphism class (`sameDeck_preserves_bounded_isoCount`).

**Definition 2.6 (Collision Sets and Thresholds).** For every $k \in \mathbb{N}$, define three subsets of $\mathbb{N}$:

- `CollisionSizes k`: cardinalities $n$ admitting $A, B : \mathrm{BoundedCausalSet}(\mathrm{Fin}\, n)$ with `SameFiveInvariants A B`, $\forall i \in \mathrm{Fin}(k + 1),\, \mathrm{SameDeck}(A, B, i)$, and $\neg \mathrm{IsoOrDual}(A, B)$.
- `ConnectedCollisionSizes k`: the subset of `CollisionSizes k` additionally requiring `InteriorConnected A` and `InteriorConnected B`.
- `BDDeckCollisionSizes k` (in `CausalSetUniversalHigherDeck.lean`): cardinalities $n$ admitting $A, B$ matching `chainHistogram`, `intervalAbundance`, all linear `intervalAction`, `degreeProfile`, `subposet3Count`, all $\le k$ directed decks, and $\neg \mathrm{IsoOrDual}(A, B)$, **without** requiring `antichainHistogram` agreement above size $k$.

We denote the natural-number infima (`sInf`, from `InfSet.sInf`) by

$$N_k := \inf(\mathrm{CollisionSizes}\, k), \qquad N_k^{\mathrm{conn}} := \inf(\mathrm{ConnectedCollisionSizes}\, k).$$

Clearly $\mathrm{ConnectedCollisionSizes}\, k \subseteq \mathrm{CollisionSizes}\, k \subseteq \mathrm{BDDeckCollisionSizes}\, k$, so $N_k \le N_k^{\mathrm{conn}}$ whenever $\mathrm{ConnectedCollisionSizes}\, k$ is nonempty.

## 3. The Missing-Path Bipartite-Complement Family $(P_k, Q_k)$ and Exact First-Gap Swap Bijection

### 3.1 Construction on $2k + 2$ Events

Fix $k \in \mathbb{N}$ and work on the slot carrier $\mathrm{Fin}(k + 1) \times \mathrm{Bool}$, identified with $\mathrm{Fin}(2k + 2)$ via the bijection `slotEquiv k` sending $(l, r) \mapsto 2l + \mathbf{1}_{r = \mathrm{true}}$. Write $a_l = (l, \mathrm{false})$ and $b_l = (l, \mathrm{true})$ for the two rows at **level** $l \in \{0, 1, \dots, k\}$. For each side parameter $\mathrm{side} \in \{\mathrm{false}, \mathrm{true}\}$ (with $\mathrm{side} = \mathrm{false}$ denoting $P_k$ and $\mathrm{side} = \mathrm{true}$ denoting $Q_k$), reserve two global bound slots:

$$\mathrm{botSlot}(k, \mathrm{side}) = (0, \neg\mathrm{side}), \qquad \mathrm{topSlot}(k, \mathrm{side}) = \begin{cases} (0, \mathrm{side}) & \text{if } k = 0, \\ (k, \mathrm{false}) & \text{if } k \ge 1. \end{cases}$$

The remaining $2k$ slots form the interior predicate `IsSlotInterior k side`. For $k \ge 1$:

- In $P_k$ ($\mathrm{side} = \mathrm{false}$), the bounds are $b_0$ and $a_k$; the interior consists of row $a_0, a_1, \dots, a_{k-1}$ ($k$ vertices) and row $b_1, b_2, \dots, b_k$ ($k$ vertices).
- In $Q_k$ ($\mathrm{side} = \mathrm{true}$), the bounds are $a_0$ and $a_k$; the interior consists of row $a_1, \dots, a_{k-1}$ ($k - 1$ vertices) and row $b_0, b_1, \dots, b_k$ ($k + 1$ vertices).

Partition the interior by level parity into the lower rank $L = \{v \in \mathrm{Int} : l(v) \equiv 0 \pmod 2\}$ and upper rank $U = \{v \in \mathrm{Int} : l(v) \equiv 1 \pmod 2\}$. For both parities of $k \ge 1$, removing $\mathrm{botSlot}$ (at even level $0$) and $\mathrm{topSlot}$ (at level $k$) leaves exact rank sizes $|L| = |U| = k$ (`lowerSlots_card`, `upperSlots_card`).

Define the symmetric **missing-edge forest** $H$ (`pathMissingEdge`) joining consecutive levels in the same row:

$$\mathrm{pathMissingEdge}(x, y) \iff r(x) = r(y) \;\land\; |l(x) - l(y)| = 1.$$

Thus $H$ on the interior of $P_k$ consists of two disjoint paths of orders $(k, k)$, whereas $H$ on the interior of $Q_k$ consists of two disjoint paths of orders $(k - 1, k + 1)$. Because every edge of $H$ connects an even level to an odd level, $H$ is a bipartite subgraph of $L \times U$. The strict partial order `pathSlotRel k side` declares global bounds $\mathrm{botSlot} \prec y$ ($y \ne \mathrm{botSlot}$) and $x \prec \mathrm{topSlot}$ ($x \ne \mathrm{topSlot}$), and on interior vertices takes the **bipartite complement** of $H$:

$$x \prec y \iff x \in L \;\land\; y \in U \;\land\; \neg \mathrm{pathMissingEdge}(x, y).$$

Transporting `pathSlotRel k side` along `slotEquiv k` defines the bounded causal sets `pathPoset k false` ($P_k$) and `pathPoset k true` ($Q_k$) on $\mathrm{Fin}(2k + 2)$. For $k \ge 3$, every vertex in $L$ has $k - 1 \ge 2$ or $k - 2 \ge 1$ interior upper neighbors, and every vertex in $U$ has $k - 1$ or $k - 2$ interior lower neighbors, so $P_k$ and $Q_k$ are graded bounded posets of height $3$ (four ranks: $\bot, L, U, \top$).

### 3.2 Uniform Interior Hasse Connectedness for $k \ge 4$ and the $k = 3$ Boundary

**Theorem 3.1 (`pathPoset_interior_connected`).** *For every $k \ge 4$ and every $\mathrm{side} \in \{\mathrm{false}, \mathrm{true}\}$, `InteriorConnected (pathPoset k side)` holds: the interior is nonempty and every interior event reaches the level-0 anchor $u_0 = (0, \mathrm{side})$ in at most three interior Hasse steps.*

*Proof.* Since $k \ge 4$, the slots $u_0 = (0, \mathrm{side}) \in L$, $w_1 = (1, \neg\mathrm{side}) \in U$, $v_2 = (2, \neg\mathrm{side}) \in L$, and $w_3(b) = (3, b) \in U$ ($b \in \mathrm{Bool}$) are all strictly interior (none equals $(0, \neg\mathrm{side})$ or $(k, \mathrm{false})$). Because $u_0$ and $w_1$ lie in opposite rows, $u_0 \prec w_1$; because $|3 - 0| = 3 \ne 1$, $u_0 \prec w_3(b)$ for both $b$; because $v_2$ and $w_3(\mathrm{side})$ lie in opposite rows, $v_2 \prec w_3(\mathrm{side})$. Now let $v = (l, r)$ be any interior slot:

1. If $l$ is even and $l = 0$, then $v = u_0$ (distance $0$).
2. If $l$ is even and $l = 2$, then $v \prec w_3(\neg r)$ (opposite rows), giving the 2-step path $u_0 \prec w_3(\neg r) \succ v$.
3. If $l$ is even and $l \ge 4$, then $|l - 1| \ge 3 > 1$, so $v \prec w_1$, giving the 2-step path $u_0 \prec w_1 \succ v$.
4. If $l$ is odd and $(l, r) \ne (1, \mathrm{side})$, then either $r \ne \mathrm{side}$ or $l \ge 3$, so $\neg\mathrm{pathMissingEdge}(u_0, v)$ and $u_0 \prec v$ directly (distance $1$).
5. If $(l, r) = (1, \mathrm{side})$, then $v_2 = (2, \neg\mathrm{side}) \prec (1, \mathrm{side}) = v$ (opposite rows), yielding the 3-step path $u_0 \prec w_3(\mathrm{side}) \succ v_2 \prec v$.

Hence every interior event connects to $u_0$, and symmetry of `interiorAdj` connects every pair of interior events. $\square$

*Remark 3.2 (Exact Anatomy of the Boundary Case $k = 3$).* At $k = 3$, the connectedness proof fails strictly on one side: in $P_3 = \mathrm{pathPoset}\; 3\; \mathrm{false}$, the bounds map under `slotEquiv 3` to $\bot = 1$ and $\top = 6$, and the 6-vertex interior splits into **two** Hasse components:

- $\{2, 5\}$, corresponding to slots $\{(1, \mathrm{false}), (2, \mathrm{true})\}$, which forms a single isolated cover link $(2, \mathrm{true}) \prec (1, \mathrm{false})$ (since $(2, \mathrm{true})$ misses both $(1, \mathrm{true})$ and $(3, \mathrm{true})$, while $(1, \mathrm{false})$ misses both $(0, \mathrm{false})$ and $(2, \mathrm{false})$);
- $\{0, 3, 4, 7\}$, corresponding to slots $\{(0, \mathrm{false}), (2, \mathrm{false})\} \prec \{(1, \mathrm{true}), (3, \mathrm{true})\}$, which induces a $K_{2,2}$ square.

By contrast, the interior of $Q_3 = \mathrm{pathPoset}\; 3\; \mathrm{true}$ ($\bot = 0$, $\top = 6$) is a single connected 6-vertex alternating fence. Direct finite verification shows that $P_3 \cong P_{8b}$ (via $i \mapsto [1, 0, 6, 3, 2, 5, 7, 4]_i$) and $Q_3 \cong P_{8a}$ (via $i \mapsto [0, 2, 3, 6, 4, 1, 7, 5]_i$) from [CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean). Thus $(P_k, Q_k)$ naturally generalizes the minimal order-8 collision $(P_{8b}, P_{8a})$ to every $k \ge 3$, while `ConnectedCollisionSizes 3` requires a distinct connected 8-event witness (Section 5.1).

### 3.3 Exact First-Gap Swap Bijection for All Directed $j$-Decks ($j \le k$)

For $k, g \in \mathbb{N}$, define the involutive slot permutation `swapBelow k g` on $\mathrm{Fin}(k + 1) \times \mathrm{Bool}$ by

$$\mathrm{swapBelow}_{k, g}(l, r) = \begin{cases} (l, \neg r) & \text{if } l < g \text{ or } l = 0, \\ (l, r) & \text{otherwise.} \end{cases}$$

Observe that $\mathrm{swapBelow}_{k, g}$ is always an involution, flips level $0$ regardless of whether $g = 0$ (sending $\mathrm{botSlot}(k, \mathrm{side}) = (0, \neg\mathrm{side})$ to $\mathrm{botSlot}(k, \neg\mathrm{side}) = (0, \mathrm{side})$), and fixes $\mathrm{topSlot}(k, \mathrm{side}) = (k, \mathrm{false})$ whenever $1 \le k$ and $g \le k$. Consequently, $\mathrm{swapBelow}_{k, g}$ maps interior slots of side $\mathrm{side}$ bijectively onto interior slots of side $\neg\mathrm{side}$ while preserving the level coordinate $l$ of every slot.

Given a subset $T \subseteq \mathrm{Fin}(k + 1) \times \mathrm{Bool}$, define its set of occupied interior levels

$$\mathrm{occupiedLevels}(k, \mathrm{side}, T) = \{l(v) : v \in T,\; \mathrm{IsSlotInterior}(k, \mathrm{side}, v)\} \subseteq \mathrm{Fin}(k + 1),$$

and let `firstGap k side T` be the least element of $\mathrm{Fin}(k + 1) \setminus \mathrm{occupiedLevels}(k, \mathrm{side}, T)$ (defaulting to $0$ when all $k + 1$ levels are occupied). Because $\mathrm{swapBelow}_{k, g}$ preserves levels and maps `IsSlotInterior k side` onto `IsSlotInterior k (!side)`, it preserves `occupiedLevels` and therefore leaves `firstGap` invariant (`swapBelow_firstGap`).

For any card $S \subseteq \mathrm{Fin}(2k + 2)$ with slot image $T = (\mathrm{slotEquiv}\; k)^{-1}(S)$ and gap $g = \mathrm{firstGap}(k, \mathrm{side}, T)$, define the card map `gapSwapCard k side S` as the image of $S$ under the vertex bijection `gapSwapVert k side S` $= \mathrm{slotEquiv}_k \circ \mathrm{swapBelow}_{k, g} \circ \mathrm{slotEquiv}_k^{-1}$.

**Theorem 3.3 (`bounded_path_decks`).** *For every $k \in \mathbb{N}$ and every $0 \le j \le k$,*

$$\mathrm{SameDeck}\big((P_k).\mathrm{before},\; (Q_k).\mathrm{before},\; j\big).$$

*Proof.* The case $k = 0, j = 0$ is trivial (both 0-decks consist of the single empty matrix). For $k \ge 1$, the invariance of `firstGap` and involutivity of `swapBelow` immediately give `gapSwapCard k (!side) (gapSwapCard k side S) = S` for every subset $S$ (`gapSwapCard_involutive`). Now let $|S| = j \le k$. Then $|\mathrm{occupiedLevels}(k, \mathrm{side}, T)| \le |T| = j < k + 1$, so the gap level $g = \mathrm{firstGap}(k, \mathrm{side}, T)$ contains no interior vertex of $T$. For any two interior vertices $x, y \in T$, we have $l(x) \ne g$ and $l(y) \ne g$:

- If $|l(x) - l(y)| = 1$, then $l(x)$ and $l(y)$ cannot straddle the forbidden level $g$. When $g = 0$, neither $l(x)$ nor $l(y)$ is $0$ and neither is $< g$, so $\mathrm{swapBelow}_{k, 0}$ fixes the rows of both $x$ and $y$. When $g \ge 1$, either both $l(x), l(y) < g$ (so both rows flip) or both $l(x), l(y) > g$ (so neither row flips).
- Thus $\mathrm{pathMissingEdge}(\mathrm{swapBelow}_{k, g}(x), \mathrm{swapBelow}_{k, g}(y)) \iff \mathrm{pathMissingEdge}(x, y)$ (`swapBelow_preserves_pathSlotRel`).

Since $\mathrm{swapBelow}_{k, g}$ also preserves level parity and sends $\mathrm{botSlot}$ to $\mathrm{botSlot}$ and $\mathrm{topSlot}$ to $\mathrm{topSlot}$, `gapSwapVert k false S` restricts to an order isomorphism from the induced subposet $P_k[S]$ onto $Q_k[\mathrm{gapSwapCard}(k, \mathrm{false}, S)]$. Passing from mutually inverse card bijections with per-card vertex isomorphisms to the exact permutation-of-matrices definition `SameDeck` in `OpenCombinatoricsCausalDecksAndKemeny.lean` (`sameDeck_of_card_bijection`) completes the proof. $\square$

*Remark 3.4.* For $k \ge 2$, undirected $k$-deck agreement of the underlying unlabeled missing-edge path forests (paths of orders $(k, k)$ vs. $(k - 1, k + 1)$; at $k = 1$ the missing graphs have $0$ and $1$ edges respectively) is a special case of Spinoza and West's characterization of $k$-decks for graphs of maximum degree $2$ (Spinoza and West 2019, Theorem 4.2 and its path-forest Corollary 4.9). Our first-gap swap bijection strengthens this to a constructive, color-preserving (rank-preserving), bound-preserving bijection on full directed adjacency matrices, simultaneously pairing disconnected cards, cards with isolated vertices, and cards containing $\bot$ or $\top$.

### 3.4 Exact Closed Forms for Four Invariant Families and Full Five-Invariant Equality ($k \ge 3$)

Assume $k \ge 3$. In both $P_k$ and $Q_k$, each of the two interior missing-edge paths has order at least $k - 1 \ge 2$ (equivalently, length at least $k - 2 \ge 1$ edges), so the missing-edge forest $H$ has exactly four pairwise distinct degree-$1$ endpoints (`missNeighbors_card`):

$$\{ (0, \mathrm{side}),\; (1, \neg\mathrm{side}),\; (k - 1, \mathrm{false}),\; (k, \mathrm{true}) \},$$

of which exactly two lie in $L$ (`lowerEndpoints`, since $0$ is even and exactly one of $k - 1, k$ is even) and two lie in $U$ (`upperEndpoints`), while the remaining $k - 2$ vertices in $L$ and $k - 2$ vertices in $U$ each have missing degree $2$. Hence every lower endpoint has $k - 1$ interior upper neighbors and every non-endpoint in $L$ has $k - 2$ interior upper neighbors (and symmetrically for $U$), giving total interior comparabilities

$$E := 2(k - 1) + (k - 2)^2 = k^2 - 2k + 2$$

(`interiorEdges_card`), independent of $\mathrm{side}$.

| Global Invariant | Exact Common Value for $P_k$ and $Q_k$ ($k \ge 3$) | Lean Theorem (`ConnectedFiveInvariantCausalDecks.lean`) |
| :-- | :-- | :-- |
| `degreeProfile` `(outDeg, inDeg)` | $(2k+1, 0), (0, 2k+1)$ once each; $(k, 1), (1, k)$ twice each; $(k-1, 1), (1, k-1)$ each $k - 2$ times | `pathPoset_degreeProfile` |
| `intervalAbundance` (g.f.) | $(k^2 + 2) + (2k - 4) X^{k-2} + 4 X^{k-1} + X^{2k}$ | `pathPoset_intervalAbundance` |
| `chainHistogram` (g.f.) | $(1 + X)^2 \big(1 + 2k X + (k^2 - 2k + 2) X^2\big)$ | `pathPoset_chainHistogram` |
| `antichainHistogram` (g.f.) | $2(1 + X)^k - 1 + 2X + (2k - 2) X^2 + (2k - 4) X^3$ | `pathPoset_antichainHistogram` |
| `subposet3Count` (all 5 bins) | Equal across all $t \in \mathrm{Subposet3}$ via directed 3-deck | `sameDeck_three_preserves_subposet3Count` |

**Theorem 3.5 (`pathPoset_same_five_invariants`, `pathPoset_all_bd_actions_agree`).** *For every $k \ge 3$, `SameFiveInvariants (pathPoset k false) (pathPoset k true)` holds: the four global invariant families `degreeProfile`, `intervalAbundance`, `chainHistogram`, and `antichainHistogram` match the exact closed forms in the table above, while all five directed bins of `subposet3Count` agree via the matched directed 3-deck. Consequently, for every $k \ge 3$, every bounded causal set $Q$ order-isomorphic to $P_k$, every $v \in \mathbb{R}$, and every $c : \mathbb{N} \to \mathbb{R}$,*

$$\mathrm{intervalAction}(Q, v, c) = \mathrm{intervalAction}(Q_k, v, c).$$

*Proof.* We verify each of the five invariants independently of $\mathrm{side}$:

1. **Degree profile (`pathPoset_degreeProfile`).** The bounds $\bot, \top$ have degree pairs $(2k + 1, 0)$ and $(0, 2k + 1)$. Each $u \in L$ has $\mathrm{inDeg}(u) = 1$ (only $\bot$) and $\mathrm{outDeg}(u) = 1 + (k - \deg_H(u))$, which equals $k$ on the $2$ vertices of `lowerEndpoints` and $k - 1$ on the $k - 2$ remaining vertices of $L$. Symmetrically, each $w \in U$ has $\mathrm{outDeg}(w) = 1$ (only $\top$) and $\mathrm{inDeg}(w) \in \{k, k - 1\}$ with multiplicities $2$ and $k - 2$.
2. **Interval abundance (`pathPoset_intervalAbundance`).** The strictly related pairs partition into six disjoint blocks:
   - $\{(\bot, \top)\}$: open interval is the entire interior $L \cup U$ of size $2k$ (count $1$).
   - $\{\bot\} \times L$, $U \times \{\top\}$, and the $E = k^2 - 2k + 2$ interior edges $L \times U \setminus H$: all are Hasse covers with open-interval size $0$, contributing $k + k + (k^2 - 2k + 2) = k^2 + 2$ to bin $m = 0$.
   - $\{\bot\} \times U$ and $L \times \{\top\}$: for $w \in U$, the open interval $(\bot, w)$ consists precisely of the interior lower neighbors of $w$, of cardinality $k - 1$ on the $2$ upper endpoints and $k - 2$ on the $k - 2$ remaining upper vertices; symmetrically for $(u, \top)$ with $u \in L$. Together these contribute $4$ to bin $m = k - 1$ and $2k - 4$ to bin $m = k - 2$ (all four bin indices $0, k - 2, k - 1, 2k$ are distinct since $k \ge 3$).
   Equality of every linear Benincasa-Dowker action follows immediately from equality of `intervalAbundance` (`pathPoset_all_bd_actions_agree`).
3. **Chain histogram (`pathPoset_chainHistogram`).** Every strict chain maps injectively to strictly increasing ranks in $\{0, 1, 2, 3\}$, so `chainHistogram` vanishes for $m \ge 5$. For $m = 0, 1, 2, 3, 4$, the counts are: $1$; $2k + 2$; $(k^2 + 2) + (2k - 4) + 4 + 1 = k^2 + 2k + 3$ (summing `intervalAbundance`); $k + k + E + E = 2k^2 - 2k + 4$ (chains on rank patterns $(0,1,3)$, $(0,2,3)$, $(0,1,2)$, $(1,2,3)$); and $E = k^2 - 2k + 2$ (chains on $(0,1,2,3)$). These are precisely the coefficients of $(1 + X)^2(1 + 2k X + E X^2)$.
4. **Antichain histogram (`pathPoset_antichainHistogram`).** Size $0$ contributes $1$ and size $1$ contributes $2k + 2$ (all singletons, including $\bot$ and $\top$). For any size $m \ge 2$, neither $\bot$ nor $\top$ can belong to an antichain, so every $m$-antichain $A$ lies in $L \cup U$ and falls into one of three disjoint classes:
   - Pure lower ($A \subseteq L$): $\binom{k}{m}$ subsets;
   - Pure upper ($A \subseteq U$): $\binom{k}{m}$ subsets;
   - Mixed ($A \cap L \ne \emptyset$ and $A \cap U \ne \emptyset$): every pair $(u, w) \in (A \cap L) \times (A \cap U)$ must be incomparable in `pathSlotRel`, hence must be a **missing edge** in $H$. Thus $(A \cap L, A \cap U)$ induces a complete bipartite subgraph $K_{r, s}$ ($r, s \ge 1$) of the path forest $H$. Because $\Delta(H) \le 2$ and $H$ is acyclic (in particular $C_4$-free), we have $r \le 2$, $s \le 2$, and $(r, s) \ne (2, 2)$ (`mixed_antichain_structure`). Therefore:
     - For $m = 2$, $(r, s) = (1, 1)$: mixed 2-antichains biject with edges of $H$, of which there are $2 \cdot 1 + (k - 2) \cdot 2 = 2k - 2$.
     - For $m = 3$, $(r, s) \in \{(1, 2), (2, 1)\}$: mixed 3-antichains biject with 2-edge stars in $H$, uniquely identified by their center of missing degree $2$, of which there are $(k - 2) + (k - 2) = 2k - 4$.
     - For every $m \ge 4$, there are **zero** mixed antichains, leaving $2\binom{k}{m}$.
   Summing over all $m$ yields $2(1 + X)^k - 1 + 2X + (2k - 2) X^2 + (2k - 4) X^3$.
5. **Directed 3-event subposets (`sameDeck_three_preserves_subposet3Count`).** Because $k \ge 3$, Theorem 3.3 gives `SameDeck (P_k).before (Q_k).before 3`. Expressing each of the five classifiers `IsSubposet3Type` as a permutation-invariant Boolean matrix predicate `matIsSubposet3 t` (tracking edge count, existence of a row of sum $\ge 2$ for `vee`, and existence of a column of sum $\ge 2$ for `wedge`) and applying `same_deck_preserves_induced_counts` equates `subposet3Count` across all five classes. $\square$

## 4. Exact Signed Comparability Polynomial and $(k + 1)$-Deck Separation

To prove that $P_k$ and $Q_k$ are neither order-isomorphic nor time-dual and separate sharply at deck size $k + 1$, we track the exact distribution of strict comparable pairs across all $(k + 1)$-element cards.

For any decidable relation $r$ on $\mathrm{Fin}\, n$ and any card size $m \in \mathbb{N}$, define the **$m$-card comparability generating polynomial** (`cardCompPoly`) in $\mathbb{Z}[X]$ and the **even-comparability $m$-card count** (`evenCompCardCount`):

$$F_r^{(m)}(X) := \sum_{\substack{S \subseteq \mathrm{Fin}\, n \\ |S| = m}} X^{e_r(S)} \in \mathbb{Z}[X], \qquad \mathrm{evenCompCardCount}(r, m) := \big|\{S \subseteq \mathrm{Fin}\, n : |S| = m,\; e_r(S) \equiv 0 \pmod 2\}\big|,$$

where $e_r(S) = |\{(x, y) \in S \times S : r(x, y)\}|$ (`subsetEdgeCount r S`).

**Theorem 4.1 (`cardCompPoly_pathPoset_diff`).** *For every integer $k \ge 1$,*

$$F_{Q_k}^{(k+1)}(X) - F_{P_k}^{(k+1)}(X) = X^{\lfloor (k - 1)^2 / 4 \rfloor} (1 - X)^k \in \mathbb{Z}[X].$$

*Proof.* Partition the $\binom{2k + 2}{k + 1}$ cards of size $k + 1$ on each side into **non-transversals** ($|\mathrm{occupiedLevels}(k, \mathrm{side}, T)| < k + 1$) and **transversals** ($|\mathrm{occupiedLevels}(k, \mathrm{side}, T)| = k + 1$).

1. **Exact cancellation of non-transversals.** On every non-transversal $(k + 1)$-card, at least one interior level is unoccupied, so the exact same first-gap swap bijection `gapSwapCard` from Theorem 3.3 pairs non-transversal $(k + 1)$-cards of $Q_k$ bijectively with non-transversal $(k + 1)$-cards of $P_k$ while preserving the induced order and hence $e(S)$. Their contributions to $F_{Q_k}^{(k+1)}(X) - F_{P_k}^{(k+1)}(X)$ cancel identically.
2. **Characterization of transversals.** A $(k + 1)$-card $S$ is a transversal iff its slot image $T$ consists entirely of interior slots and contains exactly one slot $(j, \mathrm{row}(j))$ at every level $j \in \{0, 1, \dots, k\}$. Because the unique interior slot at level $k$ is $(k, \mathrm{true})$ and the unique interior slot at level $0$ is $(0, \mathrm{side})$, every transversal must satisfy $\mathrm{row}(k) = \mathrm{true}$ and $\mathrm{row}(0) = \mathrm{side}$. Let

   $$C(T) := \{i \in \{0, \dots, k - 1\} : \mathrm{row}(i) \ne \mathrm{row}(i + 1)\}$$

   be the set of row-change positions. Since $\mathrm{row}(k) = \mathrm{true}$, working backward from $k$ to $0$ determines $\mathrm{row}$ uniquely from $C$ via $\mathrm{row}(j) = \mathbf{1}_{|\{i \in C : j \le i\}| \equiv 0 \pmod 2}$ (`rowOfChanges`), and the boundary condition $\mathrm{row}(0) = \mathrm{side}$ holds if and only if $|C|$ is **even** for $Q_k$ ($\mathrm{side} = \mathrm{true}$) and **odd** for $P_k$ ($\mathrm{side} = \mathrm{false}$). Thus transversals of $Q_k$ biject with even-cardinality subsets $C \subseteq \mathrm{Fin}\, k$, and transversals of $P_k$ biject with odd-cardinality subsets $C \subseteq \mathrm{Fin}\, k$.
3. **Exact edge count of a transversal (`transversal_subsetEdgeCount`).** Every transversal contains $\lfloor k/2 \rfloor + 1$ vertices at even levels (in $L$) and $\lfloor (k + 1)/2 \rfloor$ vertices at odd levels (in $U$), yielding $(\lfloor k/2 \rfloor + 1)\lfloor (k + 1)/2 \rfloor$ potential cross-rank pairs. An elementary parity check gives the identity

   $$\left(\left\lfloor \frac{k}{2} \right\rfloor + 1\right)\left\lfloor \frac{k + 1}{2} \right\rfloor = \left\lfloor \frac{(k - 1)^2}{4} \right\rfloor + k \qquad (\forall k \ge 1).$$

   Of these potential pairs, the missing edges are precisely the consecutive level pairs $\{i, i + 1\}$ with $\mathrm{row}(i) = \mathrm{row}(i + 1)$, i.e., the indices $i \in \{0, \dots, k - 1\} \setminus C$, of which there are $k - |C|$. Subtracting gives

   $$e(S) = \left(\left\lfloor \frac{(k - 1)^2}{4} \right\rfloor + k\right) - (k - |C|) = \left\lfloor \frac{(k - 1)^2}{4} \right\rfloor + |C|.$$

4. **Summation.** Subtracting the odd-$|C|$ sum ($P_k$) from the even-$|C|$ sum ($Q_k$) combines into a single binomial sum over all $C \subseteq \mathrm{Fin}\, k$:

   $$F_{Q_k}^{(k+1)}(X) - F_{P_k}^{(k+1)}(X) = X^{\lfloor (k - 1)^2 / 4 \rfloor} \sum_{C \subseteq \mathrm{Fin}\, k} (-X)^{|C|} = X^{\lfloor (k - 1)^2 / 4 \rfloor} (1 - X)^k. \qquad \square$$

**Corollary 4.2 (`pathPoset_exact_k_plus_1_separation`, `no_all_k_signature_readout_of_next_deck_parity`).** *For every integer $k \ge 1$:*

1. *The counts of even-comparability $(k + 1)$-cards differ by exactly $2^{k - 1}$:*
   $$\big|\mathrm{evenCompCardCount}((Q_k).\mathrm{before}, k + 1) - \mathrm{evenCompCardCount}((P_k).\mathrm{before}, k + 1)\big| = 2^{k - 1}.$$
2. *Neither $(k + 1)$-deck equality nor order-isomorphism/time-duality holds:*
   $$\neg \mathrm{SameDeck}((P_k).\mathrm{before}, (Q_k).\mathrm{before}, k + 1) \quad \text{and} \quad \neg \mathrm{IsoOrDual}((P_k).\mathrm{before}, (Q_k).\mathrm{before}).$$
3. *For every $k \ge 3$, no predicate on the combined $\le k$ signature (`pathCombinedSignature`: all five global invariants, every linear Benincasa-Dowker action, and all directed $\le k$-card isomorphism multiplicities) can determine $\mathrm{evenCompCardCount}(\cdot, k + 1)$.*

*Proof.* Evaluating $F_r^{(k+1)}$ at $X = -1$ counts $+1$ for each even-comparability $(k + 1)$-card and $-1$ for each odd-comparability $(k + 1)$-card, giving

$$F_r^{(k+1)}(-1) = 2 \cdot \mathrm{evenCompCardCount}(r, k + 1) - \binom{2k + 2}{k + 1}.$$

Applying Theorem 4.1 at $X = -1$ cancels $\binom{2k + 2}{k + 1}$ and yields

$$2 \cdot \big(\mathrm{evenCompCardCount}((Q_k).\mathrm{before}, k + 1) - \mathrm{evenCompCardCount}((P_k).\mathrm{before}, k + 1)\big) = (-1)^{\lfloor (k - 1)^2 / 4 \rfloor} 2^k.$$

Taking absolute values and dividing by $2$ gives exact gap $2^{k - 1} \ge 1$. Because $e_r(S)$ is invariant under order isomorphism, time reversal ($e_{\mathrm{flipRel}\, s}(S) = e_s(S)$), and card-matrix permutations (`evenCompCardCount_of_sameDeck`, `evenCompCardCount_of_isoOrDual`), this nonzero gap certifies both $\neg \mathrm{SameDeck}(\cdot, \cdot, k + 1)$ and $\neg \mathrm{IsoOrDual}$. Part (3) follows immediately from Theorems 3.3 and 3.5 since $P_k$ and $Q_k$ share identical `pathCombinedSignature` while differing on `evenCompCardCount` (`no_all_k_signature_readout_of_next_deck_parity`). $\square$

*Example ($k = 3$).* At $k = 3$, Theorem 4.1 yields $F_{Q_3}^{(4)}(X) - F_{P_3}^{(4)}(X) = X(1 - X)^3 = X - 3X^2 + 3X^3 - X^4$, with parity gap $2^2 = 4$. The $-X^4$ term reflects the unique $4$-edge induced square $K_{2,2}$ occurring in $P_3 \cong P_{8b}$ and absent from $Q_3 \cong P_{8a}$.

## 5. Connected Order-8 Witness, Universal $k + 3$ Lower Bound, and Main Linear Window Theorem

### 5.1 Connected Order-8 Witness for $k \le 3$

Because `pathPoset 3 false` has two interior Hasse components (Remark 3.2), the regime $k \le 3$ for `ConnectedCollisionSizes k` is closed by a dedicated connected 8-event bounded pair `conn8Left` and `conn8Right` on $\mathrm{Fin}\, 8$ with $\bot = 0$ and $\top = 7$, specified by the bounded successor bitmasks (`conn8LeftRows`, `conn8RightRows`):

$$\mathrm{conn8LeftRows} = [254, 240, 160, 192, 192, 128, 128, 0], \qquad \mathrm{conn8RightRows} = [254, 240, 192, 192, 160, 128, 128, 0],$$

corresponding on the 0-based 6-vertex interior $\{0, \dots, 5\}$ to successor masks `[56, 16, 32, 32, 0, 0]` and `[56, 32, 32, 16, 0, 0]`. Writing the interior on labels $\{1, \dots, 6\}$, both orders contain the edges $(1, 4), (1, 5), (1, 6), (3, 6)$ and differ by a single cross-switch on vertices $2$ and $4$:

- `conn8Left` interior edges: $\{(1, 4), (1, 5), (1, 6), (2, 5), (3, 6), (4, 6)\}$, whose Hasse diagram is the connected 6-vertex tree with covers $\{1 \prec 4,\; 4 \prec 6,\; 1 \prec 5,\; 2 \prec 5,\; 3 \prec 6\}$ (here $1 \prec 4 \prec 6$ makes $(1, 6)$ transitive).
- `conn8Right` interior edges: $\{(1, 4), (1, 5), (1, 6), (2, 6), (3, 6), (4, 5)\}$, whose Hasse diagram is the connected 6-vertex tree with covers $\{1 \prec 4,\; 4 \prec 5,\; 1 \prec 6,\; 2 \prec 6,\; 3 \prec 6\}$ (here $1 \prec 4 \prec 5$ makes $(1, 5)$ transitive).

**Theorem 5.1 (`conn8_connected_deck3_collision`).** *Both `conn8Left` and `conn8Right` satisfy `InteriorConnected` (nonempty interior witnessed by vertex $1$), agree on all five global invariants (`SameFiveInvariants`), and agree on all directed $j$-decks for $0 \le j \le 3$. At card size $4$, the count of 4-cards containing exactly one comparable pair (`oneEdgeCardCount`) equals $2$ in `conn8Left` versus $3$ in `conn8Right`, certifying $\neg \mathrm{SameDeck}(\mathrm{conn8Left}, \mathrm{conn8Right}, 4)$ and $\neg \mathrm{IsoOrDual}(\mathrm{conn8Left}, \mathrm{conn8Right})$.*

*Direct finite-mask statistics (external check on the explicit masks).* Both bounded orders have height $4$ (non-graded), width $3$, chain histogram $(1, 8, 19, 19, 8, 1)$, open-interval abundance $(10, 5, 1, 2, 0, 0, 1)$, antichain histogram $(1, 8, 9, 3)$, degree profile $\{(7,0), (0,7), (4,1), (2,2), (2,1), (2,1), (1,4), (1,3)\}$, and 3-event subposet counts $(\mathrm{antichain3}, \mathrm{chain2Plus1}, \mathrm{vee}, \mathrm{wedge}, \mathrm{chain3}) = (3, 11, 11, 12, 19)$. Their 4-card comparability-count histograms on the $\binom{8}{4} = 70$ four-cards are $\{1: 2,\; 2: 7,\; 3: 10,\; 4: 24,\; 5: 19,\; 6: 8\}$ versus $\{1: 3,\; 2: 4,\; 3: 13,\; 4: 23,\; 5: 19,\; 6: 8\}$, giving `evenCompCardCount` $39$ versus $35$ at $m = 4$.

### 5.2 Universal $k + 3$ Lower Bound via Bounded-to-Interior Deck Subtraction

Earlier work in `OpenCombinatoricsCausalDecksAndKemeny.lean` proved the elementary bound $k < n$ (`collisionSizes_lt_size`, i.e., $k + 1 \le n$) by noting that when $n \le k$, the $n$-deck contains the single full $n$-vertex card. For **bounded** causal sets, we improve this lower bound universally by $+2$ to $k + 3 \le n$.

For a bounded causal set $P$ on $\mathrm{Fin}\, n$, a subset $S \subseteq \mathrm{Fin}\, n$, and a target $j$-vertex directed relation $H$ on $\mathrm{Fin}\, j$, write `relIsoCardCount P.before S H` for the number of $j$-element subsets $u \subseteq S$ whose induced subposet $P[u]$ is order-isomorphic to $H$. Denote the interior vertex set by $I(P) = \{x \in \mathrm{Fin}\, n : \mathrm{IsInterior}(P, x)\}$ (`interiorFinset P`).

**Lemma 5.2 (`interior_decks_eq_of_bounded_decks`).** *Let $A, B$ be bounded causal sets on $\mathrm{Fin}\, n$ with $A.\mathrm{bot} \ne A.\mathrm{top}$ and $B.\mathrm{bot} \ne B.\mathrm{top}$. If `SameDeck A.before B.before i` holds for every $0 \le i \le k$, then for every $0 \le j \le k$ and every binary relation $H$ on $\mathrm{Fin}\, j$,*

$$\mathrm{relIsoCardCount}(A.\mathrm{before}, I(A), H) = \mathrm{relIsoCardCount}(B.\mathrm{before}, I(B), H).$$

*Proof.* We proceed by strong induction on $j \le k$. By `sameDeck_preserves_bounded_isoCount`, the total bounded counts on $\mathrm{Fin}\, n$ coincide: $\mathrm{relIsoCardCount}(A, \mathrm{Fin}\, n, H) = \mathrm{relIsoCardCount}(B, \mathrm{Fin}\, n, H)$. Partition the $H$-isomorphic $j$-cards of a bounded poset $P$ into four disjoint boundary classes (`bounded_isoCount_split`):

$$U_{00}(P, H) \;(\bot, \top \notin u), \quad U_{10}(P, H) \;(\bot \in u,\, \top \notin u), \quad U_{01}(P, H) \;(\bot \notin u,\, \top \in u), \quad U_{11}(P, H) \;(\bot, \top \in u).$$

Here $|U_{00}(P, H)| = \mathrm{relIsoCardCount}(P, I(P), H)$. For the three boundary classes:

- **$\bot$-only ($U_{10}$):** When $j = 0$, $U_{10}$ is empty. When $j = m + 1$, if $H$ lacks a strict minimum (`IsStrictMin`), no $H$-card can contain $\bot$, so $|U_{10}(P, H)| = 0$ on both sides. If $H$ has a (necessarily unique) strict minimum $b$, any isomorphism $P[u] \simeq_r H$ with $\bot \in u$ must send $\bot \mapsto b$; erasing $\bot$ bijects $U_{10}(P, H)$ with interior $m$-cards isomorphic to $H \setminus \{b\}$ (`iso_insert_bot_iff`), whose counts match between $A$ and $B$ by the induction hypothesis at $m < j$.
- **$\top$-only ($U_{01}$):** Symmetrically by order duality (`iso_insert_top_iff`), $|U_{01}(P, H)|$ vanishes unless $H$ has a unique strict maximum $t$, in which case it equals the interior $(j - 1)$-card count of $H \setminus \{t\}$, which matches by the induction hypothesis.
- **Both bounds ($U_{11}$):** For $j \le 1$, $|U_{11}(P, H)| = 0$ (using $P.\mathrm{bot} \ne P.\mathrm{top}$ at $j = 1$). For $j = m + 2$, $|U_{11}(P, H)| = 0$ unless $H$ has distinct unique strict minimum $b$ and strict maximum $t$; in that case, erasing $\bot$ and $\top$ bijects $U_{11}(P, H)$ with interior $m$-cards isomorphic to $H \setminus \{b, t\}$, which matches by the induction hypothesis at $m = j - 2 < j$.

Subtracting the three matched boundary terms from the matched bounded total gives $|U_{00}(A, H)| = |U_{00}(B, H)|$. $\square$

**Theorem 5.3 (`collisionSizes_ge_k_add_three`, `connected_collision_sizes_global_floor`).** *For every $k, n \in \mathbb{N}$, if $n \in \mathrm{CollisionSizes}(k)$ (and in particular if $n \in \mathrm{ConnectedCollisionSizes}(k)$), then*

$$\max(8,\, k + 3) \le n.$$

*Proof.* First, `exact_global_minimum_five_invariants_is_eight` implies $8 \le n$, which in particular guarantees $A.\mathrm{bot} \ne A.\mathrm{top}$, $B.\mathrm{bot} \ne B.\mathrm{top}$, and $|I(A)| = |I(B)| = n - 2$. Suppose for contradiction that $n \le k + 2$, so $n - 2 \le k$. Let $H_A$ be a relation on $\mathrm{Fin}(n - 2)$ isomorphic to the induced interior $A[I(A)]$. Clearly $\mathrm{relIsoCardCount}(A, I(A), H_A) \ge 1$ (witnessed by $u = I(A)$ itself). By Lemma 5.2 at $j = n - 2 \le k$, we obtain $\mathrm{relIsoCardCount}(B, I(B), H_A) \ge 1$, so there exists an $(n - 2)$-element subset $u \subseteq I(B)$ with $B[u] \simeq_r H_A$. Since $|I(B)| = n - 2$, we have $u = I(B)$, yielding an interior isomorphism $A[I(A)] \simeq_r B[I(B)]$. Extending this bijection by $A.\mathrm{bot} \mapsto B.\mathrm{bot}$ and $A.\mathrm{top} \mapsto B.\mathrm{top}$ produces a global order isomorphism $A \simeq_r B$, contradicting $\neg \mathrm{IsoOrDual}(A, B)$. $\square$

### 5.3 Main Linear Window Theorem and Summary of Small-$k$ Bounds

Combining Theorems 3.1, 3.3, 3.5, 4.2, 5.1, and 5.3 yields our main theorem.

**Theorem 5.4 (`connected_five_invariant_causal_deck_linear_bounds`).** *For every integer $k \in \mathbb{N}$:*

1. **Uniform linear bounds:**
   $$\max(8,\, k + 3) \le N_k \le N_k^{\mathrm{conn}} \le \max(8,\, 2k + 2).$$
   *(For $k \ge 5$, the open window $[k + 3,\, 2k + 2]$ has width $k - 1$.)*
2. **Exact collapse for $k \le 3$:** For every $k \le 3$, $8 \in \mathrm{ConnectedCollisionSizes}(k)$ and $N_k = N_k^{\mathrm{conn}} = 8$.
3. **Explicit family membership:** $2k + 2 \in \mathrm{ConnectedCollisionSizes}(k)$ for every $k \ge 4$, and $2k + 2 \in \mathrm{CollisionSizes}(k)$ for every $k \ge 3$.
4. **Small decks after the follow-up proofs.** The two minima agree through five. They equal 8 at three, 10 at four and 12 at five. Since any collision at six is also one at five, $12 \le N_6 \le N_6^{\mathrm{conn}} \le 14$.

This table distinguishes the original construction, the production lower bounds and the independently checked exploration results.

| Deck order $k$ | Lower bound on $N_k$ | Upper bound on $N_k^{\mathrm{conn}}$ | Witness | Verification and scope |
| :-: | --: | --: | :-- | :-- |
| $0, 1, 2$ | $8$ | $8$ | `conn8Left` / `conn8Right` | Exact $N_k = N_k^{\mathrm{conn}} = 8$ (already proved in Lean) |
| $3$ | $8$ | $8$ | `conn8Left` / `conn8Right` (conn.); `P8a` / `P8b` (unrest.) | Exact $N_3 = N_3^{\mathrm{conn}} = 8$ (already proved in Lean) |
| $4$ | $10$ | $10$ | `pathPoset 4`, `tenLeft` and `tenRight` | [Production proof](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean). The external census found 48 connected pairs at ten events, nine of width three and 39 of width four. |
| $5$ | $12$ | $12$ | `pathPoset 5`, `twelveLeft` and `twelveRight` | [FiveExact](../../../formal/ddf-explorations/ThreeProblems/Core/FiveExact.lean) proves both minima and directed reconstruction through eleven using only the five-deck. |
| $6$ | $12$ | $14$ | `pathPoset 6` | Lower bound by inclusion of the five-card requirements. The first collision at six remains open. |
| $k \ge 7$ | $k + 3$ | $2k + 2$ | `pathPoset k` (`ConnectedFiveInvariantCausalDecks.lean`) | Independent Python canonicalization verified the matched decks and the gap through $k=9$. The package `CausalDeckLimits/` refutes equality with $2k + 2$ at $k = 7, 8, 9$ and proves $N_k / k \to 1$ |

For concrete illustration, the external Python verification of the missing-path family `(pathPoset k false, pathPoset k true)` across $k = 3, \dots, 9$ records the following exact $k$-card counts (note that the $(k + 1)$-card parity gap $2^{k - 1}$ is proved for all $k \ge 1$ in Lean by Corollary 4.2, while the distinct directed $k$-card type count is from the Python canonicalization):

| Parameter $k$ | Bounded order $2k + 2$ | Total $k$-cards $\binom{2k+2}{k}$ | Distinct directed $k$-card types (Python) | Exact $(k+1)$-card parity gap $2^{k-1}$ (Lean) |
| --: | --: | --: | --: | --: |
| $3$ | $8$ | $56$ | $5$ | $4$ |
| $4$ | $10$ | $210$ | $15$ | $8$ |
| $5$ | $12$ | $792$ | $38$ | $16$ |
| $6$ | $14$ | $3{,}003$ | $84$ | $32$ |
| $7$ | $16$ | $11{,}440$ | $157$ | $64$ |
| $8$ | $18$ | $43{,}758$ | $260$ | $128$ |
| $9$ | $20$ | $167{,}960$ | $410$ | $256$ |

(For comparison, the graded order-12 witness `twelveLeft`/`twelveRight` in `OpenCombinatoricsCausalDecksAndKemeny.lean` has $39$ distinct directed 5-card types, whereas `pathPoset 5` has $38$, confirming they are inequivalent order-12 5-deck collision pairs.)

## 6. Pure-Crown Lucas Rigidity and How Bipartite Complements Overcome It

Why did the alternating-crown construction (`cycleSinglePoset m` vs. `cycleSplitPoset m` in `CausalSetUniversalHigherDeck.lean`) fail `SameFiveInvariants`, and could a cleverer disjoint union of pure alternating crowns ever cancel out its antichain discrepancy? We show via two Lean-formalized algebraic results that the answer is **no**: full antichain-polynomial equality is completely rigid on pure crown unions, ruling out that family (while non-crown constructions such as the three-level interior of `conn8` in Theorem 5.1 remain possible) and motivating the passage to bipartite complements.

### 6.1 Three-Variable Transfer-Matrix Enumerator for Alternating Crowns

In [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean), for any commutative ring $R$ and weights $x_b, x_t, y \in R$, define the $2 \times 2$ bipartite transfer matrix and its independent-set (Lucas) specialization:

$$B(x_b, x_t, y) := \begin{pmatrix} 1 + x_b & x_t(1 + x_b y) \\ 1 + x_b y & x_t(1 + x_b y^2) \end{pmatrix}, \qquad M(x) := \begin{pmatrix} 1 & x \\ 1 & 0 \end{pmatrix}.$$

Every $2 \times 2$ matrix $A$ over $R$ satisfies the universal Cayley-Hamilton trace-doubling identity $(\mathrm{tr}(A^m))^2 - \mathrm{tr}(A^{2m}) = 2 (\det A)^m$ (`matrix_two_trace_double`). Since $\det B(x_b, x_t, y) = x_b x_t (1 - y)^2$ (`bipartiteTransferMatrix_det`) and $\det M(x) = -x$ (`lucasTransferMatrix_det`), we obtain for every $m \in \mathbb{N}$:

$$\big(\mathrm{tr}(B^m)\big)^2 - \mathrm{tr}(B^{2m}) = 2 x_b^m x_t^m (1 - y)^{2m}, \qquad \big(\mathrm{tr}(M^{2m})\big)^2 - \mathrm{tr}(M^{4m}) = 2 x^{2m}$$

(`bipartite_transfer_trace_identity`, `lucas_transfer_trace_identity`).

Combinatorially, for $L \ge 2$, $\mathrm{tr}(B(x_b, x_t, y)^L)$ equals the three-variable induced-subgraph enumerator `bipartiteCycleSum` of the alternating $2L$-cycle weighting each subset $S$ by $x_b$ per lower vertex, $x_t$ per upper vertex, and $y$ per induced directed edge (`bipartite_trace_eq_bipartiteCycleSum`). Consequently, for every $m \ge 2$, the difference between the split interior (two disjoint $2m$-cycles, `doubledRotation m`) and the single interior (one $4m$-cycle, `finRotate (2 * m)`) satisfies

$$Z_{\mathrm{split}}(x_b, x_t, y) - Z_{\mathrm{single}}(x_b, x_t, y) = 2 x_b^m x_t^m (1 - y)^{2m}$$

over every commutative ring $R$ (`cycle_bipartite_subgraph_sum_difference`; note that the factor $2$ causes the difference to vanish identically in characteristic $2$). Because every term on the right-hand side has total vertex degree $2m$ in $(x_b, x_t)$, all `(lower vertices, upper vertices, induced edges)` subset-census counts on fewer than $2m$ vertices cancel identically. Full directed induced $j$-deck equality for every $j < 2m$, `SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before j`, is proved separately by canonical key counting, strong induction on `(vertex count, component count)`, and bound-adjoining lift in `cycle_sameDeck_lt` ([CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean#L3290)), giving the linear upper bounds for `BDDeckCollisionSizes` (`bd_deck_collision_size_bounds`):

$$\inf(\mathrm{BDDeckCollisionSizes}\, 3) = 8, \qquad 8 \le \inf(\mathrm{BDDeckCollisionSizes}\, k) \le \begin{cases} 2k + 4 & (k \ge 3 \text{ odd}), \\ 2k + 6 & (k \ge 4 \text{ even}). \end{cases}$$

Specializing to independent sets ($x_b = x_t = X$, $y = 0$) satisfies the exact matrix identity $B(X, X, 0) = M(X)^2$ (hence $\mathrm{tr}(B(X, X, 0)^L) = \mathrm{tr}(M(X)^{2L})$), and `lucas_trace_eq_antichainPoly` identifies $\mathrm{tr}(M(X)^{2L}) \in \mathbb{Z}[X]$ with the antichain generating polynomial of the alternating $2L$-cycle `altCycleRel L`. Adjoining $\bot$ and $\top$ adds $2X$ to both sides, yielding

$$I\big((\mathrm{cycleSplitPoset}\, m).\mathrm{before};\, X\big) - I\big((\mathrm{cycleSinglePoset}\, m).\mathrm{before};\, X\big) = 2 X^{2m}$$

(`cycle_antichain_poly_difference`), so `antichainHistogram` splits $2$ versus $4$ at size $2m$ (`cycle_antichain_exact_separation`), forcing $\neg \mathrm{SameFiveInvariants}(\mathrm{cycleSinglePoset}\, m,\, \mathrm{cycleSplitPoset}\, m)$ (`cycle_pair_not_isoOrDual_and_not_sameFiveInvariants`).

### 6.2 Pure-Crown Lucas Rigidity Theorem

Define the $r$-th Lucas cycle independence polynomial $L_r(X) := \mathrm{tr}(M(X)^r) \in \mathbb{Z}[X]$ (`lucasPoly r`). It satisfies $L_0(X) = 2$, $L_1(X) = 1$, $L_{r+2}(X) = L_{r+1}(X) + X L_r(X)$, $\deg(L_r) \le r/2$, and for $r \ge 2$ has low-order expansion $L_r(X) = 1 + rX + O(X^2)$. Since the antichain generating polynomial of a disjoint union of alternating crowns with cycle vertex counts $r_1, \dots, r_t$ (each even $r_i = 2 L_i \ge 4$) is $\prod_{i=1}^t L_{r_i}(X)$ (plus $2X$ after adjoining global bounds), asking whether two disjoint unions of pure crowns can match `antichainHistogram` reduces to asking whether $\prod_{r \in S} L_r(X) = \prod_{r \in T} L_r(X)$ can hold for distinct multisets $S \ne T$.

To answer this in pure polynomial algebra over $\mathbb{Z}[X]$ without introducing fractions, define for any $N \in \mathbb{N}$ and $p \in \mathbb{Z}[X]$ the cleared-denominator substitution (`lucasSubst N p`) using truncated natural subtraction (`Nat.sub`, denoted $\dot{-}$):

$$\mathrm{lucasSubst}_N(p) := \sum_{j} p_j (-X)^j (1 + X)^{N \dot{-} 2j} \in \mathbb{Z}[X].$$

Whenever $2 \deg(p) \le N$, no truncation occurs and $\mathrm{lucasSubst}_N(p)$ realizes $(1 + X)^N p(-X / (1 + X)^2)$ identically. The operator is additive in $p$ (`lucasSubst_add`) and satisfies the exact multiplicative law $\mathrm{lucasSubst}_{N_1 + N_2}(p q) = \mathrm{lucasSubst}_{N_1}(p)\,\mathrm{lucasSubst}_{N_2}(q)$ under both degree hypotheses $2 \deg(p) \le N_1$ and $2 \deg(q) \le N_2$ (`lucasSubst_mul`).

**Theorem 6.1 (`lucasPoly_subst_identity`, `lucas_cycle_product_determines_multiset`).**

1. *For every $r \in \mathbb{N}$,*
   $$\mathrm{lucasSubst}_r\big(L_r\big) = 1 + X^r \in \mathbb{Z}[X].$$
2. *Let $S, T$ be finite multisets of integers with $r \ge 2$ for every $r \in S \cup T$. If*
   $$\prod_{r \in S} L_r(X) = \prod_{r \in T} L_r(X) \quad \text{in } \mathbb{Z}[X],$$
   *then $S = T$.*

*Proof.* For (1), the base cases $r = 0$ ($L_0 = 2 \mapsto 2 = 1 + X^0$) and $r = 1$ ($L_1 = 1 \mapsto 1 + X$) are immediate. For $r + 2$, applying $\mathrm{lucasSubst}_{r + 2}$ to $L_{r + 2} = L_{r + 1} + X L_r$ yields

$$(1 + X)\,\mathrm{lucasSubst}_{r+1}(L_{r+1}) + (-X)\,\mathrm{lucasSubst}_r(L_r) = (1 + X)(1 + X^{r+1}) - X(1 + X^r) = 1 + X^{r+2}$$

by strong induction.

For (2), because every $r \in S \cup T$ satisfies $r \ge 2$, the product $\prod_{r \in S} L_r(X)$ has constant term $1$ and linear coefficient $\sum_{r \in S} r$ (`coeff_zero_one_prod_lucasPoly`). Comparing coefficients of $X^1$ gives $N := \sum_{r \in S} r = \sum_{r \in T} r$. Since $2 \deg(\prod_{r \in S} L_r) \le N$, applying $\mathrm{lucasSubst}_N$ to both sides and using multiplicativity together with part (1) produces the polynomial identity

$$\prod_{r \in S} (1 + X^r) = \prod_{r \in T} (1 + X^r) \quad \text{in } \mathbb{Z}[X].$$

We deduce $S = T$ by strong induction on $|S|$ (`prod_one_add_X_pow_inj`). If $S = \emptyset$ and $T \ne \emptyset$, the minimum element $m = \min(T) \ge 1$ has positive multiplicity $\mathrm{count}_T(m) > 0$ as the $X^m$ coefficient on the right, contradicting $0$ on the left. If $S \ne \emptyset$, then similarly $T \ne \emptyset$; comparing the smallest positive degree with nonzero coefficient forces $\min(S) = \min(T) =: m \ge 1$, so $m \in S \cap T$. Cancelling the nonzero factor $(1 + X^m)$ in the integral domain $\mathbb{Z}[X]$ reduces $|S|$ by $1$ and finishes the induction. $\square$

### 6.3 Structural Moral: Sparse Crowns Versus Bipartite Complements

Theorem 6.1 rules out nontrivial five-invariant collisions among pure disjoint unions of alternating crowns (for all cycle lengths $r \ge 2$), while leaving non-crown constructions open. In any bounded poset whose interior comparability graph is a disjoint union of pure alternating crowns, large antichains are independent sets of the sparse 2-regular graph, so their generating polynomial $\prod L_{2L_i}(X)$ remembers every crown length $2L_i$ uniquely. Passing to the **bipartite complement** inverts this antichain obstruction: the sparse maximum-degree-2 graph $H$ (a path forest in $(P_k, Q_k)$, or a disjoint union of cycles in a bipartite-complement crown variant) becomes the *missing-edge* graph. Every mixed antichain must now be a complete bipartite subgraph of $H$, which forces every mixed antichain to have size at most $3$ whenever $\Delta(H) \le 2$ and $H$ is $C_4$-free (girth $> 4$), completely erasing global component lengths from `antichainHistogram`.

Interior Hasse connectedness of the bipartite complement on equal-size ranks $|L| = |U| = k$ requires an additional rank-size threshold beyond $\Delta(H) \le 2$ and $C_4$-freeness alone (indeed, $P_3$ has $|L| = |U| = 3$ and acyclic missing forest $P_3 \sqcup P_3$ of infinite girth, yet its bipartite complement disconnects into $\{2, 5\}$ and $\{0, 3, 4, 7\}$). Specifically, if the bipartite complement splits into nonempty parts $(L_1, U_1)$ and $(L_2, U_2)$ with $L_1 \times U_2 \subseteq H$ and $L_2 \times U_1 \subseteq H$, then $\Delta(H) \le 2$ forces $|L_1|, |U_2|, |L_2|, |U_1| \le 2$ whenever all four sets are nonempty (and $k \le 2$ if one side of a part is empty). Consequently, connectedness of the bipartite complement is guaranteed whenever $k \ge 5$ (for any $\Delta(H) \le 2$), and at $k = 4$ precisely when $H \not\cong C_4 \sqcup C_4$ (in particular, whenever $H$ is $C_4$-free).

*Remark 6.2 (Bipartite Complements of Alternating Crowns).* As a non-Lean mathematical comparison, taking the bipartite complements of the alternating crowns (`cycleSinglePoset m` vs. `cycleSplitPoset m` in `CausalSetUniversalHigherDeck.lean`) for $m \ge 3$ likewise yields five-invariant collisions on $4m + 2$ events with connected interiors (since $|L| = |U| = 2m \ge 6 \ge 5$) and matched directed $< 2m$-decks. Proving $< 2m$-deck equality after complementation requires a **rank-preserving** (color-preserving) card bijection (realizing both crowns as two-sheeted covers of $C_{2m}$ that differ only across one fixed closing edge between levels $2m - 1$ and $0$; since any $(2m - 1)$-card omits at least one base level, interchanging sheets from that fixed closing edge up to the first missed base level yields a rank-preserving involution on all cards of size $< 2m$), because an uncolored poset isomorphism on an induced card containing isolated vertices need not preserve the $(L, U)$ bipartition; complementing across ranks preserves the induced directed order cleanly once the bijection respects $(L, U)$ ranks (just as `gapSwapVert` preserves level parity in Theorem 3.3). Because the missing graph is $2$-regular and $C_4$-free, mixed antichains are again capped at edges and 2-edge stars, giving full antichain equality. However, that crown-complement family gives upper bounds $2k + 4$ (odd $k$) and $2k + 6$ (even $k$), strictly weaker than the uniform bound $2k + 2$ achieved for every $k \ge 4$ by the missing-path family $(P_k, Q_k)$.

## 7. Open Problems, Lean 4 Verification Crosswalk, and References

### 7.1 Open Problems and Promoted Follow-Up Extensions

Theorem 5.4 confines both $N_k$ and $N_k^{\mathrm{conn}}$ to the linear strip $[\max(8, k + 3),\, \max(8, 2k + 2)]$, raising four natural combinatorial questions (several of which have subsequently been tightened or resolved in the promoted 47-module sub-package `DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/` and the opt-in archival handoff `CompactN9`):

1. **Exact thresholds from six onward.** The [four-card proof](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean) and [five-card proof](../../../formal/ddf-explorations/ThreeProblems/Core/FiveExact.lean) give the last two exact minima. For nine the remaining range is $16 \le N_9 \le 18$. See [CompactN9](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean) and the [seventeen-event reduction](open-problems-frankl-causal-decks-kemeny.md#compact-nine-card-handoff).
2. **Connected interiors.** Does $N_k^{\mathrm{conn}}=N_k$ continue to hold for every $k\ge6$? If equality fails, is the difference bounded independently of $k$? [FiveSpectrum](../../../formal/ddf-explorations/ThreeProblems/Core/FiveSpectrum.lean) supplies a connected interior example at every size starting at twelve for five-card data.
3. **Asymptotic slope in $[1, 2]$.** Does the limit $\lim_{k \to \infty} N_k / k$ (or $\lim_{k \to \infty} N_k^{\mathrm{conn}} / k$) exist in $[1, 2]$, and is $2k + 2$ sharp? The promoted follow-up sub-package resolves both in Lean: [`CausalDeckLimits/DeckGraphs/Collisions.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean) strictly refutes equality with $2k + 2$ at $k = 7$ ($\le 15 < 16$), $k = 8$ ($\le 16 < 18$), and $k = 9$ ($\le 18 < 20$), while [`CausalDeckLimits/DeckPaths/FoldAsymptotic.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean) (`causal_deck_minimum_ratios`) and [`CausalDeckLimits/DeckPaths/FoldRate.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldRate.lean) (`causal_deck_minimum_log_rates`) prove the exact unit limit $\lim_{k \to \infty} N_k / k = \lim_{k \to \infty} N_k^{\mathrm{conn}} / k = 1$ with quantitative logarithmic excess decay.
4. **Separation between `BDDeckCollisionSizes` and `CollisionSizes`.** For $k \ge 4$, does relaxing full `antichainHistogram` equality (moving from `CollisionSizes k` to `BDDeckCollisionSizes k`) ever reduce the minimum collision cardinality below $N_k$?

### 7.2 Lean 4 Verification Crosswalk

All machine-checked results compile under `leanprover/lean4:v4.36.0` with standard axioms `{propext, Classical.choice, Quot.sound}` only, zero `sorry`, and zero `native_decide` (all finite decidable checks execute in the Lean kernel via `decide` or `decide +kernel`).

| Paper Result / Definition | Lean 4 Declaration | Source Module and Line |
| :-- | :-- | :-- |
| `CausalSet`, `Link`, `before_iff_link_path` | `CausalSet`, `CausalSet.before_iff_link_path` | [SpacetimeCausalSetReconstructionAndDiscreteness.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/SpacetimeCausalSetReconstructionAndDiscreteness.lean#L25-L72) |
| `chainHistogram`, `intervalAbundance`, `HasSquare` | `chainWords`, `chainHistogram`, `intervalAbundance`, `HasSquare` | [SpacetimeCausalSetReconstructionAndDiscreteness.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/SpacetimeCausalSetReconstructionAndDiscreteness.lean#L437-L607) |
| `BoundedCausalSet`, `IsoOrDual`, five invariants | `IsoOrDual`, `BoundedCausalSet`, `antichainHistogram`, `degreeProfile`, `Subposet3`, `subposet3Count`, `isSubposet3Type_iff_relIso` | [CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean#L51-L535) |
| Minimal witnesses $(P_{7a}, P_{7b})$, $(P_{8a}, P_{8b})$ | `P7a`, `P7b`, `P8a`, `P8b` | [CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean#L818-L998) |
| Exact global minimality $n = 7$ and $N_3 = 8$ | `bounded_le_seven_unique_strict_iso`, `SameFiveInvariants`, `exact_global_minimum_chains_intervals_is_seven`, `exact_global_minimum_five_invariants_is_eight` | [CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean#L3668-L3771) |
| `SameDeck`, `intervalAction`, `tenLeft`/`twelveLeft` | `tenLeft`, `twelveLeft`, `eventCards`, `cardMatrix`, `SameDeck`, `same_deck_preserves_induced_counts`, `intervalAction` | [OpenCombinatoricsCausalDecksAndKemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean#L1116-L1345) |
| Order-10 / order-12 witnesses and $8 \le N_4 \le 10$, $8 \le N_5 \le 12$ | `causal_n10_deck4_collision`, `causal_n12_deck5_collision`, `CollisionSizes`, `collisionSizes_lt_size`, `causal_deck_threshold_bounds`, `causal_minimum_deck_sizes` | [OpenCombinatoricsCausalDecksAndKemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean#L1358-L1870) |
| $2 \times 2$ transfer matrices and trace-doubling identities | `matrix_two_trace_double`, `bipartiteTransferMatrix`, `lucasTransferMatrix`, `bipartite_transfer_trace_identity`, `lucas_transfer_trace_identity` | [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean#L116-L155) |
| All-$m$ alternating crowns, 3-variable enumerator, Lucas bridge | `cycleSinglePoset`, `cycleSplitPoset`, `cycle_sameDeck_lt`, `lucas_trace_eq_antichainPoly`, `cycle_antichain_poly_difference`, `bipartite_trace_eq_bipartiteCycleSum`, `cycle_bipartite_subgraph_sum_difference` | [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean#L244-L4415) |
| Crown separation, `P8a`/`P8b` 3-deck, and `BDDeckCollisionSizes` bounds | `cycle_antichain_exact_separation`, `cycle_pair_not_isoOrDual_and_not_sameFiveInvariants`, `cycle_frontier`, `BDDeckCollisionSizes`, `P8a_P8b_sameDeck_le_three`, `bd_deck_collision_size_bounds` | [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean#L4416-L5265) |
| Missing-path family $(P_k, Q_k)$, `InteriorConnected`, connectedness ($k \ge 4$) | `slotEquiv`, `pathSlotRel`, `pathPoset`, `IsInterior`, `InteriorConnected`, `ConnectedCollisionSizes`, `pathPoset_interior_connected` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L106-L380) |
| First-gap swap bijection and all-$k$ directed $\le k$-decks | `swapBelow`, `occupiedLevels`, `firstGap`, `gapSwapCard`, `bounded_path_decks` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L383-L750) |
| Four closed-form profiles and five-invariant equality ($k \ge 3$) | `pathPoset_degreeProfile`, `pathPoset_intervalAbundance`, `pathPoset_chainHistogram`, `pathPoset_antichainHistogram`, `sameDeck_three_preserves_subposet3Count`, `pathPoset_same_five_invariants` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L1392-L2885) |
| Exact $(k+1)$-card comparability polynomial and $2^{k-1}$ parity gap | `cardCompPoly`, `evenCompCardCount`, `cardCompPoly_pathPoset_diff`, `pathPoset_exact_k_plus_1_separation` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L2889-L3630) |
| Connected order-8 witness for $k \le 3$ | `conn8Left`, `conn8Right`, `oneEdgeCardCount`, `conn8_connected_deck3_collision` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L3645-L3860) |
| Universal $k + 3$ lower bound via deck subtraction | `collisionSizes_ge_k_add_three` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L4559-L4690) |
| Pure-crown Lucas rigidity in $\mathbb{Z}[X]$ | `lucasPoly`, `lucasSubst`, `lucasPoly_subst_identity`, `lucas_cycle_product_determines_multiset` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L4700-L5085) |
| Main linear bounds, no-readout, and BD-action agreement | `connected_five_invariant_causal_deck_linear_bounds`, `no_all_k_signature_readout_of_next_deck_parity`, `connected_collision_sizes_global_floor`, `pathPoset_all_bd_actions_agree`, `wave18_connected_five_invariant_causal_decks_master` | [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean#L5120-L5500) |
| Follow-up: Exact $N_4 = N_4^{\mathrm{conn}} = 10$, strict $k = 7, 8, 9$ bounds, unit limit $N_k / k \to 1$, and sharp 5-card reversal | `two_moments_reconstruct`, `exact_four_deck`, `strict_seven`, `strict_eight`, `strict_nine`, `causal_deck_minimum_ratios`, `selfDual_iff_threeReadings` | [DeckFour/Exact.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean#L19-L80), [DeckGraphs/Collisions.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean#L99-L170), [DeckPaths/FoldAsymptotic.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean#L30), [FiveCardReversal.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean#L1134) (opt-in 17-event reductions in [CompactN9.lean](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean)) |

### 7.3 References

1. D. M. T. Benincasa and F. Dowker, *The Scalar Curvature of a Causal Set*, Physical Review Letters **104** (2010), 181301, arXiv:1001.2725 [gr-qc].
2. G. Brinkmann and B. D. McKay, *Posets on up to 16 Points*, Order **19** (2002), 147-179.
3. F. Dowker and L. Glaser, *Causal set d'Alembertians for various dimensions*, Classical and Quantum Gravity **30** (2013), 195016, arXiv:1305.2588 [gr-qc].
4. L. Glaser and S. Surya, *Towards a Definition of Locality in a Manifoldlike Causal Set*, Physical Review D **88** (2013), 124026, arXiv:1309.3403 [gr-qc].
5. P. J. Kelly, *A congruence theorem for trees*, Pacific Journal of Mathematics **7** (1957), no. 1, 961-968.
6. H. Spinoza and D. B. West, *Reconstruction from the deck of $k$-vertex induced subgraphs*, Journal of Graph Theory **90** (2019), no. 4, 497-522 (preprint *Reconstruction from $k$-decks for graphs with maximum degree 2*, arXiv:1609.00284 [math.CO], 2016).
