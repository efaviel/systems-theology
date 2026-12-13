# Three studies in combinatorics, causal-set reconstruction and spectral graph theory

For the current results read the [mathematics guide](README.md) and the [publication assessment](../../../papers/kemeny-conjecture-3-13/README.md). The four-set limit now has an unconditional Lean proof with a linear error. Public manuscripts also establish the global Kemeny classification. The algorithmic question concerns local moves from every code.

## Compact nine-card handoff

The proved five-card reversal threshold is available in the default DDF library. For any finite strict order with no four-element chain, exactly two minima, exactly two maxima and disjoint sets of extrema, every admissible deck size at least five detects reversal. A single fourteen-point order witnesses failure at each smaller size. The reusable lemma `FastChiral.TwoEnds.Observes.mono` lets any proof about smaller weighted observations use a larger deck directly. The upper proof applies it at five. The lower proof checks sizes zero through four on the same witness. The production module imports one existing DDF module. [FiveCardReversal.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean)

The seventeen-event reductions build as the separate Lake target `CompactN9`. It uses four current DDF imports. All finite witness tables and proofs are in its Lean source. Both the original moment theorem and the stronger theorem starting directly from an ordinary nine-deck are included. [CompactN9.lean](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean)

| Result | Additional files in original import closure | Additional Lean sources from the 206-module baseline |
| --- | ---: | ---: |
| Sharp five-card reversal threshold | 270 | 1 |
| Quotient reversal and height-two rank | 224 | 2 |
| Bounded four-row moments | 202 | 2 |
| Comparability graphs and forcing | 195 | 2 |
| Final seventeen-event disjunction | 339 | 2 |
| Eight-class separation on fifteen interior points | 110 | 2 |

The six original closures share files. Their union adds 368 archive modules, or 377 when the stronger raw-deck moment theorem is included. The compact version adds one module to the default audit and one opt-in module for the whole handoff. The latter checks the 16,999 eight-point order representatives used for the quotient cases. All 249 packed numerical tables were also compared with their original literals by kernel definitional equality. The range checks use Lean's kernel.

Lean replayed both sources and the transitive axiom audit checked all 4,824 declarations, including 3,539 theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. All 47 archived public declaration types and all 12 public mathematical definition bodies matched their compact counterparts.

The exact value remains open at `16 ≤ N₉ ≤ 18`. In the unconditional `ThreeProblems.Core.SeventeenFrontier.remaining_iff`, a collision at seventeen is equivalent to a residual pair at an order from 12 through 17 or a residual order that differs from its reversal at an order from 10 through 14. The pair conditions at seventeen require at least nine neighborhood classes in each interior. The tighter `remaining_with_ten` raises the lower endpoints to 13 and 11 under its explicit `TenPointReducedReconstruction` hypothesis.

### Three measurements that detect reversal

Write $d(x)$ for the number of strict successors of $x$. For distinct $y,z$, let $p(x,y,z)$ count the points $m$ satisfying $x<m$, $m<y$ and $m<z$. For every order in the two-ended class described above, self-duality is equivalent to equality of the following triple for the order and its reversal.

$$
\left(\sum_{x,\,y\ne z} p(x,y,z)^2,\quad
      \sum_{x,\,y\ne z} p(x,y,z)d(x),\quad
      \sum_x d(x)^2\right)
$$

The first star count is the total number of directed comparisons and therefore agrees under reversal. A second redundancy follows from the degree-balance and mixed-moment identities for the two extrema on each side. They force the linear common-successor counts to agree whenever the three displayed statistics agree across reversal. The general criterion has a structural proof. [FiveCardReversal.lean, theorem `selfDual_iff_threeReadings`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean)

| Order size | Forward triple | Reverse triple | Distinguishing coordinate |
| ---: | --- | --- | --- |
| 6 | (0, 0, 22) | (0, 0, 20) | Squared outdegrees |
| 8 | (2, 10, 48) | (2, 8, 48) | Mixed count |
| 10 | (8, 24, 84) | (4, 24, 84) | Quadratic common-successor count |
| 14, the four-deck witness | (8, 32, 144) | (4, 32, 144) | Quadratic common-successor count |

The first three examples certify that every coordinate is necessary if measurements are chosen from this particular triple. The fourth gives a numerical explanation of the sharp five-card threshold. Both orientations have the same four-deck, while the quadratic count separates them at five. [CompactN9.lean, theorems `threeReadings_irredundant` and `fourteen_readings`](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean)

From `research/formal/ddf-lean`, build the desired target with native PowerShell.

```powershell
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.FiveCardReversal
lake build CompactN9
```


**Discipline: Systems Theology | Elijah Faviel**

**Lean 4 Formalizations (`leanprover/lean4:v4.36.0`, Standard Axioms `{propext, Classical.choice, Quot.sound}` Only, Zero Custom Axioms, Zero `sorry`, Zero `native_decide`):**

Core top-level modules under [`formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/):
- [OpenCombinatoricsCausalDecksAndKemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/OpenCombinatoricsCausalDecksAndKemeny.lean) (conclusion `K.MAT.096`, `2,035` lines, `36` public + `66` private audited non-vacuous theorems)
- [ThresholdKemenyFourRunElimination.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean) (conclusion `K.MAT.097`, `2,534` lines, `32` public + `41` private audited non-vacuous theorems)
- [KemenyTheorem38AndAllRunsElimination.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean) (conclusion `K.MAT.098`, `3,149` lines, `39` public + `48` private audited non-vacuous theorems)
- [CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean) (conclusion `K.MAT.099`, `5,577` lines, `33` public + `88` private audited non-vacuous theorems)
- [KemenyConjecture313CompleteProof.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean) (conclusion `K.MAT.100`, `3,530` lines, `44` public + `50` private audited non-vacuous theorems)
- [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean) (conclusion `K.MAT.101`, `5,558` lines, `29` public + `121` private audited non-vacuous theorems)
- [KemenyCaptureAndSingleBitConvexity.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean) (conclusion `K.MAT.102`, `3,418` lines, `23` public + `45` private audited non-vacuous theorems)
- [CombinatorialGovernanceAndEpistemicLimits.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CombinatorialGovernanceAndEpistemicLimits.lean) (conclusion `K.MAT.103`, `1,370` lines: downstream cross-layer synthesis coupling all three promoted sub-packages into DDF governance, epistemic-readout, and anti-capture limits)

Promoted `207`-module combinatorics sub-packages under `DDF/UnifiedReality/CombinatoricsAndGraphs/` (`219` total files, `67,748` lines across `12` top-level modules plus `207` sub-package modules):
- **`CausalDeckLimits/` (`47` files):** includes [FiveCardReversal.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean), [DeckFour/Exact.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean) (`N_4 = N_4^conn = 10`), [DeckGraphs/Collisions.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean) (strict `k = 7, 8, 9` improvements over `2k + 2`), [DeckPaths/FoldAsymptotic.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean) (`N_k / k -> 1`), [DeckPaths/FoldRate.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldRate.lean), and [DeckLocal/IdealRigidity.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckLocal/IdealRigidity.lean).
- **`FranklFourSets/` (`65` files):** includes [FCAsym/Quadratic.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/Quadratic.lean) (`Theta(n^2)` universal `fcFour` growth), [FCAsym/QuarterLimit.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/QuarterLimit.lean) (conditional `1/4` asymptotic interface), and [FCPositive/Survivors.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCPositive/Survivors.lean) (`75` certified 20-block `Fin 10` survivors).
- **`KemenyAscent/` (`95` files):** includes [KSearch/Kemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean) (`all_orders_strict_ascent`, `all_orders_terminal_iff_global`, `all_orders_greedy_path`, `every_maximal_greedy_path_is_global` for all `01`-prefixed connected threshold codes of order `n >= 4`).
- **Opt-In Archival Seventeen-Event Replay (Outside Default `DDF`):** [CompactN9.lean](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean) (Lake target `CompactN9`, paired with the compressed archival handoff bundle `.build/handoff/N9-Lean-handoff.tar.xz` outside the default `DDF` build).

**Standalone Local Pure-Mathematics Drafts:**
- **Kemeny's Constant (Breen et al. 2025 Conjecture 3.13 Complete All-Orders Proof):** [breen-conjecture-3-13-complete-lean4-proof.md](breen-conjecture-3-13-complete-lean4-proof.md)
- **Connected All-`k` Five-Invariant Causal-Set Reconstruction:** [connected-five-invariant-causal-set-decks.md](connected-five-invariant-causal-set-decks.md)

The three studies apply finite incidence, budgeted exclusion, causal orders and spectral methods from DDF's systems theology project to mathematical questions. See the [discipline charter](https://systemstheology.com/research/), [production audit](../../../formal/ddf-lean/README.md), [exploration inventory](../../../formal/ddf-explorations/ThreeProblems/README.md) and [recent search theorem](README.md). Check the target and the theorem hypotheses before citing a result.

**Priority and Scope Discipline (Strictly Local Draft):** Throughout this companion overview and its two linked standalone local pure-mathematics drafts (with no external publication or release claims), we strictly separate (a) theorems proved unconditionally inside Lean 4's kernel, (b) explicitly conditioned Lean reductions whose external assumptions sit visibly in the theorem's type signature, (c) external Python exhaustive censuses and computational checks (explicitly labeled as non-Lean computations), and (d) remaining open conjectures and comparisons against identified publications whose latest priority requires standard literature verification before any external submission.

## 1. Frankl's Union-Closed Sets Conjecture: General Recurrence `fcFour(n + 4) >= fcFour(n) + 2n + 1`, Certified Lower Bounds, and Quadratic `FC(4, n)` Scaling

### 1.1 Background and Open Problem

For `n : ℕ`, let `fcFour(n)` denote one plus the maximum cardinality of a non-Frankl-complete (non-FC) 4-uniform family on `Fin n`. Pulaj and Wood (*Experimental Mathematics*, arXiv:2301.01331, §1) define the classical threshold `FC(4, n)` for `n > 4`; `fcFour(n)` agrees with `FC(4, n)` wherever non-FC 4-uniform families exist and stays cleanly defined for every `n : ℕ`. A family `G` of distinct 4-element subsets of `Fin n` is **Frankl-complete (FC)** if every finite union-closed extension (even one introducing arbitrary auxiliary elements) contains at least one original element `x ∈ Fin n` occurring in at least half of its sets (Pulaj and Wood, arXiv:2301.01331; Liu's V1 certificate repository `michaeliu4/frankl-complete-four-sets`). Determining exact `FC(4, n)` for `n >= 10` remains open in Lean (`20 <= FC(4, 10) <= 26`, where the upper bound follows by deletion from `FC(4, 9) = 16`).

### 1.2 Kernel-Proved Theorems (`OpenCombinatoricsCausalDecksAndKemeny.lean`)

1. **Two-Sided Poonen Obstruction Criterion (`frankl_poonen_obstruction_criterion`, `poonen_nonFC_iff_strict_separator`, `deficient_extension_iff_strict_separator`):** Formalizes `HasDeficientExtension G` (existence of a finite union-closed family `A : Family (T ⊕ Fin n)` containing every `g ∈ G` without auxiliary points in which every original element `x : Fin n` satisfies $2\,\mathrm{occ}_A(x) < |A|$) and proves its full two-sided equivalence with `HasStrictSeparator G` (nonnegative natural-number multipliers `m : Fin t → ℕ` over block-stable union-closed test families whose weighted coordinate sums are strictly negative in every coordinate) and with `PoonenNonFC G`.
2. **General All-`n` Prepend-Four Recurrence (`frankl_nonFC4_prepend_four_recurrence`, `frankl_fc_four_threshold_recurrence`, `prepend_four_preserves_deficient_extension`):** Given *any* non-FC 4-uniform family `G` of `m` distinct 4-blocks on `n` points (`n : ℕ`), adjoining four fresh points `{a, b, c, d}` with the internal block `{a, b, c, d}` and all `2n` mixed blocks `{a, b, c, x}`, `{a, b, d, x}` (`x ∈ Fin n`) adds **exact `2n + 1` distinct 4-blocks** (`m + 2n + 1` blocks on `n + 4` points) and remains non-FC.
   * *Proof mechanism:* On the 4 prefix points alone, the four core-stable test families `prefixTest i` weighted by `(5, 5, 2, 2)` sum to raw coordinate imbalance `(-2, -2, -2, -2)`. Pairing with the full tail cube scales each prefix coordinate to `-2 * 2^n` with exact `0` tail margins. Every tail test family `B` lifts via `tailLift B` (placing `B` on the `13` prefix subsets containing neither `{a, b, c}` nor `{a, b, d}`, and placing the full tail cube on the `3` core-containing subsets), preserving union-closure and block stability while scaling every tail imbalance by exact factor `13`. Scaling the prefix weights crushes any positive prefix drift while leaving all tail margins strictly negative, yielding:
   $$\mathrm{fcFour}(n + 4) \ge \mathrm{fcFour}(n) + 2n + 1 \qquad (\forall n \in \mathbb{N}).$$
   * *Comparative gadget illustration:* Among three concrete star-core attachments we tested, `k = 3, c = 1` gives `F(n + 3) >= F(n) + n` (slope `1/3`), `k = 4, c = 2` gives `F(n + 4) >= F(n) + 2n + 1` (slope `1/2`, prefix margin `-2 < 0`), and `k = 5, c = 3` (`{0, 1, 2}, {0, 1, 3}, {0, 1, 4}`) hits exact zero net discriminant (`(-2M + 12) + (2M - 12) = 0`), illustrating why the 4-point two-core attachment works cleanly without claiming a general optimality theorem over arbitrary gadget classes.
3. **Exact `n = 13`, `34`-Block Certificate (`frankl_n13_34blocks_nonFC_certified`, `frankl_34blocks_has_deficient_extension`):** Certifies in pure Lean kernel arithmetic (zero `native_decide`) that `blocks13` has `34` distinct 4-subsets of `Fin 13`, all `13` test families are union-closed and block-stable, and nonnegative integer multipliers `[280, 280, 112, 112, 3, 3, 3, 3, 13, 13, 5, 35, 35]` achieve exact coordinate margins `[-929, -929, -38539, -38539, -169, -169, -169, -169, -741, -741, -845, -65, -65]`, with maximum coordinate **`-65`** attained at coordinates `11` and `12`. Two separate downstream certificates record strictly positive incidence Dirichlet energy (`certificate_incidence_energy`) and total coordinate-deficit sum `82,069` (`certificate_budget_exclusion`).
4. **Unconditional Kernel-Certified Lower Bounds (`frankl_five_certified_lower_bounds`, `frankl_table_implications`):** Whereas `frankl_table_implications` takes small-`n` seed hypotheses explicitly, `frankl_five_certified_lower_bounds` discharges the seeds at **`6`, `7`, and `8`** inside the Lean kernel, derives the bounds at `10` and `11` via the recurrence, and pairs them with the direct `13`-point certificate built from nine-point data `seedNine` to prove unconditionally **five lower bounds strictly exceeding Liu's V1 published finite table**:

| Ground-set size `n` | Liu V1 Finite Table Lower Bound | Kernel-Proved Lower Bound (`OpenCombinatoricsCausalDecksAndKemeny.lean`) | Gain |
| --: | --: | --: | --: |
| `12` | `27` | **`29`** | `+2` |
| `13` | `31` | **`35`** | `+4` |
| `14` | `35` | **`41`** | `+6` |
| `15` | `39` | **`48`** | `+9` |
| `16` | `52` | **`54`** | `+2` |

### 1.3 Pure-Kernel `20 <= fcFour 10`, Quadratic `Theta(n^2)` Scaling, 75 Certified Survivors, and Conditional `fcFour 10 <= 24` Reduction (`KemenyCaptureAndSingleBitConvexity.lean`, `FranklFourSets/`, `CombinatorialGovernanceAndEpistemicLimits.lean`)

Extending `OpenCombinatoricsCausalDecksAndKemeny.lean` directly to the first open ground-set size `n = 10` and to asymptotic scaling, [KemenyCaptureAndSingleBitConvexity.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L2504-L3250) (`K.MAT.102`), the promoted `65`-file `FranklFourSets/` sub-package, and [CombinatorialGovernanceAndEpistemicLimits.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CombinatorialGovernanceAndEpistemicLimits.lean) (`K.MAT.103`) add the following machine-checked advances while keeping the remaining open interval cleanly scoped:

1. **Pure-Kernel Certification of Liu's 19-Block `Fin 10` Family (`frankl_fc4_10_ge_20_and_recurrence_lifts`):** Certifies in pure Lean kernel arithmetic (zero external hypotheses, zero `native_decide`) that `blocks10_19` has cardinality `19` and is `FourUniform` on `Fin 10`, that all `10` test families `test10 i` are `StableTest`, and that the weighted coordinate sums equal exact `margin10Values`:
   $$(-910,\ -910,\ -986,\ -986,\ -910,\ -1066,\ -1014,\ -884,\ -1066,\ -1066),$$
   every coordinate satisfying `margin10 x <= -884 < 0`. This proves `PoonenNonFC blocks10_19`, `HasDeficientExtension blocks10_19`, the unconditional lower bound **`20 <= fcFour 10`**, and by three applications of `frankl_fc_four_threshold_recurrence`, the unconditional kernel lower bounds **`41 <= fcFour 14`**, **`70 <= fcFour 18`**, and **`107 <= fcFour 22`**.
2. **Exact Vertex-Deletion Minimum-Degree Reduction `24 -> 15 -> {9, 10, 11}` (`subfamily_and_vertex_deletion_preserve_nonFC`, `fourUniform_degree_sum_and_min_degree`, `frankl_24_block_min_degree_exact_nine_and_reduction`):** Proves unconditionally that subfamilies and single-vertex deletions (`deleteVertexFamily v H`) preserve `FourUniform` and `HasStrictSeparator` with exact block count `H.card - vertexDegree H v`, and proves by double counting (`∑ v, vertexDegree H v = 4 * H.card`) that:
   - Assuming `fcFour 9 <= 16`, every non-FC 4-uniform 24-block family `H` on `Fin 10` has minimum vertex degree **exactly `9`**, and deleting a minimum-degree vertex yields a non-FC 4-uniform family of **exactly `15` blocks on `Fin 9`**.
   - Assuming `fcFour 8 <= 12`, every non-FC 4-uniform 15-block family `H'` on `Fin 9` has minimum vertex degree in **`{4, 5, 6}`**, and deleting a minimum-degree vertex yields a non-FC 4-uniform family of **`9`, `10`, or `11` blocks on `Fin 8`**.
3. **Unconditional Quadratic `Theta(n^2)` Growth, 75 Certified 20-Block Survivors, and the `1/4` Limit (`FranklFourSets/`):**
   - [FCAsym/Quadratic.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/Quadratic.lean) proves the unconditional quadratic lower bound `n^2 + 4 <= 4 * fcFour n + 3 * n` (`fcFour_lower`), quadratic upper bound `fcFour n <= 18 * n * (n - 1) + 1` (`fcFour_upper`), and exact `Theta(n^2)` scaling (`fcFour_theta`), coupled in `CombinatorialGovernanceAndEpistemicLimits.lean` (`K.MAT.103`) to show that every linear budget `L * n` admits failing 4-uniform charter families at all `n >= 4 * L + 4`.
   - [FCPositive/Survivors.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCPositive/Survivors.lean) (`all_survivors_positive`) unconditionally certifies in Lean that all **`75`** distinct listed 20-block 4-uniform survivor families on `Fin 10` are Frankl-complete (`¬ HasDeficientExtension`).
   - [FCAsym/QuarterLimit.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCAsym/QuarterLimit.lean) (`fcFour_tendsto_quarter_of_counts`) exports the conditional `fcFour n / n^2 -> 1/4` asymptotic interface under an explicit heavy-component counting hypothesis.
4. **Honestly Scoped Conditional Upper Bound (`frankl_fc4_10_le_24_conditional`, `wave18_honest_open_frontier_bounds`):** Explicitly conditioned on the three named hypotheses `fcFour 9 <= 16`, `fcFour 8 <= 12`, and `No24BlockAugmentationFrom8`, proves **`fcFour 10 <= 24`**.
5. **Current scope.** Exact certification of `FC(4,10)` in the production kernel still needs the complete coverage or exclusion argument. The [production endpoint](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/FranklFourSets/FCProjection/Quarter.lean) supplies the finite scores and satellite bounds, proves a linear error and establishes `last_point_profile` for near-extremal families.

## 2. Causal-Set / Benincasa-Dowker Higher-Deck Reconstruction

### 2.1 Background and Open Problem

In discrete quantum gravity (causal set theory), Benincasa-Dowker discrete Einstein-Hilbert actions depend linearly on finite **interval abundances** (Glaser and Surya, arXiv:1309.3403). Earlier DDF work ([CausalSetGlobalMinimalityAndFourEventInvariants.lean](../../../formal/ddf-lean/DDF/FrontierDiscovery/CausalSetGlobalMinimalityAndFourEventInvariants.lean)) proved inside Lean that `N_3 = 8` is the exact global minimum order for two bounded causal sets (inequivalent even under time reversal, `¬ IsoOrDual`) matching the five-invariant signature `(chainHistogram, intervalAbundance, antichainHistogram, degreeProfile, all 3-event induced subposets)`.

Let `N_k` be the least size of two non-isomorphic, non-time-dual bounded finite posets agreeing on all five global invariants (hence all Benincasa-Dowker actions for every coefficient vector) **and** on every induced subposet multiset of size `i` through `i <= k` events.

### 2.2 Kernel-Proved Upper Bounds and Infinite Hierarchy Core (`OpenCombinatoricsCausalDecksAndKemeny.lean`)

1. **4-Deck Collision at `n = 10` (`causal_n10_deck4_collision`, `no_action_readout_of_five_card_count`):** Constructs explicit bounded posets `tenLeft` and `tenRight` on `Fin 10`, proves they match all five global invariants, all Benincasa-Dowker actions `intervalAction`, and all **`210`** induced 4-event subposets (`SameDeck` checked via genuine directed poset isomorphisms on exact `k x k` adjacency matrices), while separating at 5-event subposets (`5` vs. `6` induced 5-cards with undirected degree sequence `[0, 0, 0, 1, 1]`), certifying `¬ IsoOrDual` and `8 <= N_4 <= 10`.
2. **Graded 5-Deck Collision at `n = 12` (`causal_n12_deck5_collision`):** Constructs explicit bounded graded posets `twelveLeft = bounded([7, 29, 6, 28, 24])` and `twelveRight = bounded([19, 3, 30, 28, 24])` on `Fin 12` (two-level interiors yielding four levels, rank `3`, after adjoining bottom and top), proves they match all five global invariants, all Benincasa-Dowker actions, and all **`792`** induced 5-event subposets (`SameDeck` via genuine directed poset isomorphisms), while separating at 6-event subposets (`1` vs. `0` induced 6-cards with degree sequence `[0, 0, 1, 1, 1, 1]`), certifying `¬ IsoOrDual` and `8 <= N_5 <= 12`.
3. **Combined-Signature Infimum Bounds (`causal_deck_threshold_bounds`, `causal_minimum_deck_sizes`):** Proves `8 <= sInf (CollisionSizes 4) <= 10` and `8 <= sInf (CollisionSizes 5) <= 12`.
   * The previous lower-bound question is settled. [DeckFour/Exact](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean) gives both minima at ten for four-card data. In the exploration library [FiveExact](../../../formal/ddf-explorations/ThreeProblems/Core/FiveExact.lean) gives both at twelve for five-card data. The lower bound holds even when only the directed five-deck is retained. [FiveSpectrum](../../../formal/ddf-explorations/ThreeProblems/Core/FiveSpectrum.lean) gives collisions at all larger sizes.
4. **Infinite Odd-`a` Orientation-Cancellation Core (`alternating_path_cancellation_core`):** For every odd `a >= 5`, considers alternating-path interiors with two levels (hence four levels, rank `3`, when bounded by bottom and top) built from disjoint alternating paths with vertex-count parameters `(a, a + 2, 3)` (giving `2a + 5` interior vertices and `2a + 7` bounded events). Inside Lean, `alternating_path_cancellation_core` proves exact connected odd-segment orientation-count equality through `k <= a + 1`, strict separation at `k = a + 2` (`1` vs. `0`), even-segment self-duality under index reflection, and inequality of orientation-tagged component multisets via the fixed 3-vertex component. Full all-`k` bounded causal-set constructions, linear bounds, and exact asymptotic unit-ratio theorems are established in Subsections 2.3 through 2.5 below.

### 2.3 All-`m` Alternating-Crown Higher-Deck Collisions and Exact 3-Variable Bipartite Enumerator (`CausalSetUniversalHigherDeck.lean`, `K.MAT.099`)

[CausalSetUniversalHigherDeck.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalSetUniversalHigherDeck.lean) (`K.MAT.099`) constructs the first unconditional all-`k` family inside Lean 4:

1. **All-`m >= 2` Alternating-Crown Collisions on `4m + 2` Events (`cycleSinglePoset`, `cycleSplitPoset`, `cycle_sameDeck_lt`):** Compares the bounded single alternating `4m`-cycle (`cycleSinglePoset m`) against the bounded disjoint union of two alternating `2m`-cycles (`cycleSplitPoset m`) on `4m + 2` events for every `m >= 2`. Proves exact equality of all Benincasa-Dowker interval actions, chain histograms, degree profiles, 3-event subposet counts, and all directed induced `j`-decks for `j < 2m`.
2. **Exact 3-Variable Bipartite Transfer-Matrix Enumerator (`bipartite_transfer_trace_identity`, `cycle_bipartite_subgraph_sum_difference`, `cycle_antichain_poly_difference`):** Over any commutative ring `R`, the `2 x 2` transfer matrix `bipartiteTransferMatrix x_b x_t y` satisfies exact trace doubling and gives the induced-subgraph generating-function difference
   $$Z_{\mathrm{split}}(x_b, x_t, y) - Z_{\mathrm{single}}(x_b, x_t, y) = 2 x_b^m x_t^m (1 - y)^{2m}.$$
   Specializing to independent sets (`x_b = x_t = X`, `y = 0`) recovers the Lucas antichain polynomial difference $2 X^{2m}$, certifying exact separation at size `2m` (`2` vs. `4` antichains and `0` vs. `2` two-regular cards) and honestly proving `¬ IsoOrDual` together with `¬ SameFiveInvariants` (`cycle_antichain_exact_separation`, `cycle_pair_not_isoOrDual_and_not_sameFiveInvariants`).
3. **Exact `BDDeckCollisionSizes` Thresholds (`P8a_P8b_sameDeck_le_three`, `bd_deck_collision_size_bounds`):** Certifies exact `sInf (BDDeckCollisionSizes 3) = 8` and proves the all-`k` linear upper bounds `8 <= sInf (BDDeckCollisionSizes k) <= 2k + 4` (for odd `k >= 3`) and `<= 2k + 6` (for even `k >= 4`).

### 2.4 Complete Connected All-`k` Five-Invariant Linear Window and Pure-Crown Lucas Rigidity (`ConnectedFiveInvariantCausalDecks.lean`, `K.MAT.101`)

For the complete self-contained prose proof, exact closed-form tables, and full Lean 4 crosswalk, see the standalone local pure-mathematics draft [connected-five-invariant-causal-set-decks.md](connected-five-invariant-causal-set-decks.md). [ConnectedFiveInvariantCausalDecks.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ConnectedFiveInvariantCausalDecks.lean) (`K.MAT.101`) simultaneously resolves both obstructions left by `CausalSetUniversalHigherDeck.lean` (disconnected interiors and failed `SameFiveInvariants`):

1. **Missing-Path Bipartite-Complement Family and Connected Linear Window (`connected_five_invariant_causal_deck_linear_bounds`):** For every `k >= 3`, defines bounded graded posets `pathPoset k false` (`P_k`) and `pathPoset k true` (`Q_k`) on `2k + 2` events whose missing cross-rank comparabilities form two disjoint alternating paths of orders `(k, k)` vs. `(k - 1, k + 1)`. Proves uniform interior Hasse connectedness for all `k >= 4` (`pathPoset_interior_connected`), closes `k <= 3` via the explicit connected 8-event bounded witness `conn8Left`/`conn8Right` (`conn8_connected_deck3_collision`, separating `2` vs. `3` on one-edge 4-cards), and establishes unconditionally for every `k ∈ ℕ`:
   $$\max(8,\, k + 3) \le N_k \le N_k^{\mathrm{conn}} \le \max(8,\, 2k + 2),$$
   with exact collapse **`N_k = N_k^conn = 8` for all `k <= 3`**.
2. **First-Gap Swap Bijection and Full Five-Invariant Equality (`bounded_path_decks`, `pathPoset_same_five_invariants`, `pathPoset_all_bd_actions_agree`):** An involutive first-unoccupied-level row swap (`swapBelow`, `gapSwapCard`) equates all directed induced `j`-decks for `0 <= j <= k`, while exact closed forms for `degreeProfile`, `intervalAbundance`, `chainHistogram`, and `antichainHistogram` (plus `sameDeck_three_preserves_subposet3Count`) establish full `SameFiveInvariants` and identical linear Benincasa-Dowker actions for every `k >= 3`.
3. **Exact `(k + 1)`-Card Separating Polynomial and `2^(k - 1)` Parity Gap (`cardCompPoly_pathPoset_diff`, `pathPoset_exact_k_plus_1_separation`, `no_all_k_signature_readout_of_next_deck_parity`):** Proves in `ℤ[X]` for every `k >= 1`:
   $$F_{Q_k}^{(k+1)}(X) - F_{P_k}^{(k+1)}(X) = X^{\lfloor (k - 1)^2 / 4 \rfloor} (1 - X)^k,$$
   whose evaluation at `X = -1` yields an exact gap of **`2^(k - 1)`** in even-comparability `(k + 1)`-cards, certifying `¬ SameDeck (k + 1)` and `¬ IsoOrDual`.
4. **Universal `k + 3` Lower Bound (`interior_decks_eq_of_bounded_decks`, `collisionSizes_ge_k_add_three`):** Strong induction stripping `bot` and `top` from bounded `<= k`-decks reconstructs all interior `<= k`-decks, proving `max(8, k + 3) <= n` for every `n ∈ CollisionSizes k`.
5. **Pure-Crown Lucas Rigidity in `ℤ[X]` (`lucasPoly_subst_identity`, `lucas_cycle_product_determines_multiset`):** Fraction-free cleared-denominator substitution `lucasSubst` satisfies `lucasSubst r (lucasPoly r) = 1 + X^r` in `ℤ[X]` and proves that products of Lucas cycle independence polynomials (all `r >= 2`) uniquely determine the multiset of crown lengths, explaining why disjoint unions of pure crowns can never match `antichainHistogram` and why passing to bipartite complements overcomes that obstruction.

### 2.5 Exact `N_4 = 10`, Strict `k = 7, 8, 9` Improvements, Unit Limit `N_k / k -> 1`, and Local Crossing Rigidity (`CausalDeckLimits/`, `CombinatorialGovernanceAndEpistemicLimits.lean`)

The promoted `47`-file `CausalDeckLimits/` sub-package (together with the compact nine-card handoff above and [CombinatorialGovernanceAndEpistemicLimits.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CombinatorialGovernanceAndEpistemicLimits.lean), `K.MAT.103`) resolves several of the open thresholds from Subsection 2.4 unconditionally inside Lean 4:

1. **Two-Moment Small-Order Reconstruction and Exact `N_4 = N_4^conn = 10` ([DeckFour/Exact.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckFour/Exact.lean)):** Proves `two_moments_reconstruct` (through `n <= 9`, two scalar moments `degreeMoment` and `deckMoment` already force `IsoOrDual` on bounded causal orders) and `exact_four_deck`, certifying **`sInf (CollisionSizes 4) = 10`** and **`sInf (ConnectedCollisionSizes 4) = 10`** unconditionally in Lean.
2. **Strict Refutation of Equality with `2k + 2` at `k = 7, 8, 9` ([DeckGraphs/Collisions.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckGraphs/Collisions.lean)):** Proves `strict_seven` (`N_7^conn <= 15 < 16`), `strict_eight` (`N_8^conn <= 16 < 18`), and `strict_nine` (`N_9^conn <= 18 < 20`).
3. **Asymptotic Unit Ratio `N_k / k -> 1` and Logarithmic Excess Decay ([DeckPaths/FoldAsymptotic.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldAsymptotic.lean), [DeckPaths/FoldRate.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckPaths/FoldRate.lean)):** Proves `causal_deck_minimum_ratios` ($\lim_{k \to \infty} N_k / k = \lim_{k \to \infty} N_k^{\mathrm{conn}} / k = 1$) and quantitative logarithmic excess decay `causal_deck_minimum_log_rates`. Coupled in `CombinatorialGovernanceAndEpistemicLimits.lean`, this establishes that for *every* observation fraction `α < 1` (including `99%`), there exist connected non-isomorphic `N`-event causal histories indistinguishable on all `<= k`-decks with `k > α * N`.
4. **Local `2 + 2` Crossing Rigidity ([DeckLocal/IdealRigidity.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/DeckLocal/IdealRigidity.lean)):** Proves `iso_of_single_two_chain_card` (every finite causal history with at most one induced `2 + 2` parallel-branch crossing is uniquely reconstructed from `degreeProfile` and `chainHistogram _ 4` alone) and `collision_two_chain_floor` (every five-invariant collision carries at least two `2 + 2` crossings on both sides).
5. **Sharp Five-Card Reversal and Archival Seventeen-Event Handoff:** [FiveCardReversal.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/FiveCardReversal.lean) proves the sharp five-card reversal threshold and `selfDual_iff_threeReadings`, while the opt-in Lake target [CompactN9.lean](../../../formal/ddf-explorations/ThreeProblems/CompactN9.lean) (paired with the compressed archive `.build/handoff/N9-Lean-handoff.tar.xz` outside default `DDF`) packages the seventeen-event reductions leaving `16 <= N_9 <= 18`.
6. **Open questions.** Determine the exact minima for $k\ge6$, including $16\le N_9\le18$, and whether the connected and unrestricted minima always agree. See [the current five-card range](README.md#exact-range-for-a-single-five-deck).

## 3. Breen-Kim-Low Fung-Mann-Parfeni-Tedesco (2025) Pineapple Conjecture for Kemeny's Constant

### 3.1 Background and Open Problem

A connected threshold graph of order `n >= 2` is specified uniquely by its binary creation code `c ∈ {0, 1}^n` (`c_0 = 0`, `c_{n-1} = 1`), where `0` inserts an isolated vertex and `1` inserts a dominating vertex adjacent to all earlier vertices. **Jane Breen, Sooyeong Kim, Alexander Low Fung, Amy Mann, Andrei A. Parfeni, and Giovanni Tedesco** (*"Threshold graphs, Kemeny's constant, and related random walk parameters"*, *Linear Algebra and its Applications*, 2025, doi:10.1016/j.laa.2024.12.022, arXiv:2310.08552, Theorem 3.8) proved an exact rational creation-code formula for Kemeny's constant `K(G)` of simple random walks on threshold graphs, verified exhaustively through `n = 30` that a **pineapple graph** `P(n, r)` (creation code `0 1^{r-1} 0^{n-1-r} 1`, i.e., clique `K_{r+1}` with `n - 1 - r` pendant leaves attached to one hub) maximizes `K(G)`, and posed **Conjecture 3.13** (that some pineapple maximizes `K(G)` over all connected threshold graphs of order `n`) together with a refined parameter clause in **Conjecture 3.16**.

### 3.2 Structural Generalization: Arbitrary-Run Telescoping and Universal Bit-Sign Separation (`ThresholdKemenyFourRunElimination.lean`)

Working directly on the recursive creation-code functional `kemenyCode (code : List Bool) : ℚ` (using positive tail indices `idx >= 1`, identified with random-walk Kemeny's constant by Breen et al., Theorem 3.8), `ThresholdKemenyFourRunElimination.lean` generalizes Breen et al.'s Lemma 3.14 (which already employed runwise constants and telescoping on pineapples) to **every connected threshold graph of arbitrary order and arbitrary run count**:

1. **Exact Arbitrary-Run Telescoping (`kemenyLoop_replicate_false`, `kemenyLoop_replicate_true`):** Across every maximal constant `0`-run *and* every maximal constant `1`-run, **both** step parameters `z` and `w` are strictly invariant. Specifically, along any `1`-run starting at positive tail index `L` with remaining `1`-count `rem` and prior index sum `pref`, the algebraic identity `2 * (pref + i) - (i + 1) * i = 2 * pref - i * (i - 1)` keeps `w = 2 * pref - L(L - 1)` and `z = L + rem` constant at every step, collapsing the entire `1`-run (and likewise every `0`-run) by harmonic telescoping $\sum_{i=L}^{R} \frac{1}{i(i+1)} = \frac{1}{L} - \frac{1}{R+1}$ into a **single elementary rational term per maximal run** (taking `O(#runs)` arithmetic operations given run-length input, versus linear time to scan an expanded `List Bool`).
2. **Universal Bit-Sign Separation (`kemeny_prefix_double_bound_and_eq_iff`, `kemeny_one_bit_nonpositive_w`, `kemeny_bit_sign_separation`):** At every positive tail index `i >= 1`, `2 * pref <= i * (i - 1)` holds universally (with equality iff every earlier tail bit is `1`). Consequently, for **every `1`-bit in every connected threshold graph**, `w <= 0` and the step contribution to `K(G) - (n - 1)` is **strictly negative** (`<= -1 / (i + rem) < 0`), whereas every `0`-bit has `0 <= w < V` and contributes **non-negatively** (strictly positive iff at least one earlier tail bit is `1`).

### 3.3 Complete All-Orders Elimination of All 2-Run and 4-Run Threshold Graphs (`OpenCombinatoricsCausalDecksAndKemeny.lean` & `ThresholdKemenyFourRunElimination.lean`)

Combining exact derived closed forms (`kemenyCode_twoRun_exact`, `kemenyCode_star_exact`, `kemenyCode_fourRun_exact`, proved directly from `kemenyCode` with zero postulated formulas) with **41** auxiliary polynomial definitions (of which **19** provide the final strictly positive-coefficient Horner and degree-4 Bernstein polynomials, while intermediate signed decompositions such as `smallOddC4` serve algebraic reorganization), `ThresholdKemenyFourRunElimination.lean` proves:

* **2-Run Elimination (`kemenyCode_twoRun_q2_dominated_by_star`, `kemenyCode_twoRun_ge3_dominated_by_fourRun`):**
  - For every `p >= 1`, `K(0^{p+1} 1) - K(0^p 1^2) = 3p / (2(p + 2)(2p + 1)) > 0`.
  - For every `p >= 1, q >= 3`, `K(0^p 1^q) < K(0^p 1^{q-2} 0 1)` (33-term positive-coefficient polynomial certificate).
* **4-Run `t`-Reduction (`kemenyCode_fourRun_t_reduction`):** For every `p, q, s >= 1` and `t >= 2`,
  $$K(0^p 1^q 0^s 1^t) < K(0^p 1^q 0^{s+1} 1^{t-1})$$
  (exact `S^0..S^5` slice decomposition of the 620-term positive-coefficient numerator polynomial).
* **4-Run `p`-Reduction (`kemenyCode_fourRun_p_reduction_large_s`, `kemenyCode_fourRun_p_reduction_small_s`):** For every `p >= 2, q >= 1, s >= 1`, let `M = p * q + q * (q - 1) / 2` (exact integer half-edge-volume of the first `1`-run), `P = p - 2 >= 0`, and write `q = 2K + 1` (odd parity) or `q = 2K + 2` (even parity) with `K >= 0`:
  - If `s >= M`: `K(0^p 1^q 0^s 1) < K(0^{p-1} 1^{q+1} 0^s 1)` (135-term positive-coefficient polynomials for odd and even `q`).
  - If `1 <= s <= M`: let $F(u)$ denote the cleared-denominator numerator of $K(0^{p-1} 1^q 0^{s+1} 1) - K(0^p 1^q 0^s 1)$ written in $u = s - 1 \ge 0$, with $v = M - s \ge 0$ and $L = M - 1 \ge 1$. Then $K(0^p 1^q 0^s 1) < K(0^{p-1} 1^q 0^{s+1} 1)$ is certified by the exact degree-4 Bernstein identity
    $$L^4 F(u) = \sum_{k=0}^{4} B_k(P, K)\, u^k v^{4-k} \qquad (u = s - 1 \ge 0,\ v = M - s \ge 0,\ L = M - 1 \ge 1),$$
    where all five final polynomials `B_0..B_4` (`42` to `63` terms each) have strictly positive coefficients for both parities of `q`.
* **Grand All-Orders Domination Theorem (`all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple`, `four_named_threshold_subfamilies_strictly_dominated_by_pineapple`):** By induction on `t` down to `1` and then `p` down to `1`, **every non-pineapple connected threshold graph of order `n >= 4` with at most 4 alternating maximal runs is strictly dominated in `kemenyCode` by a pineapple `pineappleCode n r` (`1 <= r <= n - 2`) of the exact same order `n`**. This strictly subsumes four infinite named competitor families across all orders:
  1. All non-star **complete split graphs** `K_q ∨ K̄_p` (`0^p 1^q`, `p + q >= 3` with `q >= 2`; non-threshold split graphs such as `P_4` with `K(P_4) = 19/6` lie outside threshold graphs).
  2. All **one-missing-internal-clique-edge pineapple competitors** `G_{r, b}` for every `r >= 3` and every `b >= 0` (also proved independently in `OpenCombinatoricsCausalDecksAndKemeny.lean` via `kemeny_one_missing_edge_strictly_dominated_by_pineapple`, with order-42 exact gap `17915/414 - 8213/190 = 917/19665`).
  3. All **missing-`K_p` clique competitors** (`0^p 1^q 0^s 1`, `p >= 2, q >= 1, s >= 1`).
  4. All **multi-hub pineapples** (`0 1^q 0^s 1^t`, `q, s >= 1, t >= 2`).

### 3.4 Exact Fundamental Matrix Cross-Checks, `n = 8` arXiv v1 Refutation, 6-Run Obstruction, and Computational Mechanism

1. **Exact Order-4 Fundamental Matrix Cross-Check (`kemeny_order4_fundamental_matrix_crosscheck`):** Explicitly constructs `P`, `W = 1 π^T`, and `Z = (I - P + W)^{-1}` over `ℚ` and verifies `(I - P + W) * Z = I` and `tr(Z) - 1 = kemenyCode` for all four connected threshold graphs of order 4: `K_4` (`0111`, `9/4`), Diamond (`0011`, `47/20`), Star `S_4` (`0001`, `5/2`, with walk-Laplacian eigenmodes `(1, 1, 2)` derived directly from `I - P_{S_4}`), and Paw (`0101`, `61/24`).
2. **Version-Specific Refutation of arXiv v1 Conjecture 3.16's Finite Parameter Clause at `n = 8` (`kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample`, `kemeny_order8_unique_maximizer_pineapple3`):** At `n = 8`, Breen et al. arXiv:2310.08552 v1 Proposition 3.15 / Conjecture 3.16 print initial-one exponents `3` and `4`, corresponding to local parameters `pineappleCode 8 4` (`01110001`, `887/130 ≈ 6.8231`) and `pineappleCode 8 5` (`01111001`, `673/102 ≈ 6.5980`). Inside Lean, `ThresholdKemenyFourRunElimination.lean` proves the strict chain among these four named order-8 codes: `673/102 < 887/130 < 137/20 < 139/20`, showing the 6-run threshold code `sixRunWitness8 = 01010001` (`137/20 = 6.8500`) strictly beats both arXiv v1 candidates while `pineappleCode 8 3` (`01100001`, `139/20 = 6.9500`) beats `sixRunWitness8`, and `kemeny_order8_unique_maximizer_pineapple3` certifies inside Lean (matched independently by Section 4's Python replay) that `pineappleCode 8 3` is the unique order-8 maximizer across all `64` normalized connected codes. Under the machine-checked Theorem 3.8 random-walk identification in `KemenyTheorem38AndAllRunsElimination.lean`, this refutes arXiv v1's **finite parameter clause** at order `8` while confirming its structural pineapple prediction at order `8`.
3. **Why Naive Interior-Zero Local Ascent Breaks at 6 Runs:** On the 34-vertex 6-run code `sixRunCounterexample34 = 0 1^20 0^10 1 0 1` (`13650173/415932`), the general rightmost-interior-zero selector `lastInteriorZero` picks index `30`, and *both* flipping index `30` (`655621/20064`) and sliding index `30` (`2197945/66976`) strictly *decrease* `kemenyCode`, whereas `pineappleCode 34 21` (`58825/1782`) strictly exceeds it. Both structural **Conjecture 3.13** for `>= 6` alternating runs and the general-`n` Lean formalization of Breen et al.'s Markov hitting-time Theorem 3.8 are completely resolved inside Lean 4 in Subsection 3.5 below.
4. **Falsification of Stronger Local `01`-Window Reductions at `n >= 329` (Replayed in Section 4 and Kernel-Verified in `KemenyTheorem38AndAllRunsElimination.lean`):** Two natural local strengthenings of the 4-run reductions are (a) **Penultimate-1 Flip** (flipping `c[n - 2]` from `1` to `0` whenever `c` ends in `11`, agreeing with 4-run `t`-reduction when `t = 2`) and (b) **All-Windows (or Last-Window) 2-Bit Interior `01` Sub-Maximality** (`max(K(c_{10}), K(c_{11}), K(c_{00})) > K(c_{01})` at every interior `(c_i, c_{i+1}) = (0, 1)` with `1 <= i <= n - 3`). Remarkably, both (a) and (b) pass with **zero failures across all `32,764` connected threshold codes of orders `n = 4..16`** (`16,382` penultimate flips and `98,305` interior `01` pairs in external Python census), **yet both are false at larger `n`**:
   * At `n = 329`, the 6-run code `0 1^{149} 0^{72} 1 0^{104} 1^2` fails **both** penultimate-`1` flip and all three 2-bit edits `(10, 11, 00)` at its last interior `01` boundary (`idx = 326`; exact `Fraction` assertions in Section 4, also kernel-verified in `KemenyTheorem38AndAllRunsElimination.lean`).
   * Even restricting to codes with a unique dominating vertex (ending in `01`), at `n = 341`, the 8-run code `0 1^{156} 0^{77} 1 0^{103} 1 0 1` fails all three 2-bit edits `(10, 11, 00)` at its last interior `01` window (`idx = 337`; exact `Fraction` assertions in Section 4, also kernel-verified in `KemenyTheorem38AndAllRunsElimination.lean`).
   * Asymptotically, the explicit 6-run family `c_t = 0 1^{4t^2} 0^{4t} 1 0^{t^3} 1^2` (and its unique-dominating-vertex variant ending in `101`) proves the failure persists for arbitrarily large `n`: at its last interior `01` window, $(t^2 d_{10}, d_{11}, d_{00}) \to (-1/4, -1/48, -1/48)$, governed by the strict interior maximum of $g(k) = \frac{k}{2(k+1)} - \frac{k}{16}$ at $k = 2$ ($g(1) = g(3) = 3/16 < 5/24 = g(2)$).
   * Even the weaker **existential** interior-`01` 2-bit hypothesis (that *some* interior `01` window admits a strictly improving 2-bit edit) is refuted in `KemenyTheorem38AndAllRunsElimination.lean` at `n = 48,363` (`code48363`, which has a unique interior `01` window at index `1783`), confirming why Conjecture 3.13 required the nonlocal whole-code telescoping and prefix-shift convexity proof of `KemenyConjecture313CompleteProof.lean` rather than localized `01`-window edits.

### 3.5 Complete All-Orders Machine-Checked Resolution of Conjecture 3.13 and All-Orders Single-Bit Ascent (`KemenyTheorem38AndAllRunsElimination.lean`, `KemenyConjecture313CompleteProof.lean`, `KemenyCaptureAndSingleBitConvexity.lean`, `KemenyAscent/`)

For the complete self-contained mathematical proof, exact derivations, small-order tables, and full Lean 4 theorem crosswalk, see the standalone local pure-mathematics draft [breen-conjecture-3-13-complete-lean4-proof.md](breen-conjecture-3-13-complete-lean4-proof.md). Across four layered modules and the promoted `95`-file `KemenyAscent/` sub-package, **Breen et al. (2025) Conjecture 3.13 and the `01`-prefixed single-bit ascent problem are completely proved for every vertex order `n >= 4` and every connected threshold graph**:

1. **[KemenyTheorem38AndAllRunsElimination.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean) (`K.MAT.098`): Constructive Theorem 3.8, Hitting-Time Uniqueness, All-Runs Leading-`00` Elimination, and `n = 48,363` Refutation:**
   * **Haar-mode `ℚ`-matrix proof of Breen et al. Theorem 3.8 (`thresholdGraph_laplacian_haarMode`, `thresholdFundInv_mul_and_inv`, `graphK_thresholdGraph_eq_kemenyCode`):** Proves that the `n - 1` orthogonal integer Haar vectors $h_i = (1, \dots, 1, -i, 0, \dots, 0)$ are exact eigenvectors of the combinatorial Laplacian $L = D - A$ with integer eigenvalues $z_i = d_i + b_i > 0$, constructs the explicit rational inverse $Z = U R = (I - P + W)^{-1}$ over `ℚ`, and proves `graphK (thresholdGraph code) = kemenyCode code` for every connected threshold code of order `n >= 2`.
   * **Hitting-time uniqueness (`thresholdGraph_firstHit_recurrence_unique_and_kemeny`):** Proves that $M_{uv} = (Z_{vv} - Z_{uv})/\pi_v$ is the unique solution of the first-passage recurrence and that $\sum_v \pi_v M_{uv} = K(G(c))$ is independent of starting vertex `u`.
   * **All-runs leading-`00` elimination (`leading_zero_zero_Q_cancelling_combo_pos`, `kemenyCode_pineapple2_sub_star_exact`, `every_kemeny_maximizer_second_bit_true`):** Cancels the arbitrary-run suffix scalar `Q` identically across the `(10)` and `(11)` edits at the first `01` transition, pairs this with the exact star gap $(4n - 15)/(6n) > 0$ (`n >= 4`), and proves `c_1 = 1` for every global maximizer of order `n >= 4`.
   * **Run-length evaluator and local 2-bit refutations (`kemenyCode_expandRuns`, `local_two_bit_interior_window_refutations_and_open_six_run_frontier`):** Kernel-verifies all-three-edit failures at `n = 329`, `n = 341`, `n = 48,061`, and `n = 48,363` (`code48363 = 0 1^{1384} 0^{399} 1^{382} 0^{46196} 1`, whose unique interior `01` window is index `1783`).
2. **[KemenyConjecture313CompleteProof.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean) (`K.MAT.100`): Whole-Code Telescoping, Chord Convexity, Complete Proof of Conjecture 3.13, Exact Optimal Selector, and `n = 21` Tie:**
   * **Whole-code telescoping Equation (1) (`combinedPotential`, `whole_code_telescoping_identity`, `whole_code_telescoping_identity_in_graphK`):** Via $\Phi(S, j, k, s) = 2s(S - s)/(Skj)$, collapses the entire creation-code sum to a `1`-bit-indexed identity in half-volume $S = V/2$:
     $$S\bigl(K(G(c)) - (n - 1)\bigr) = -\frac{S}{2} + \frac{R(R - 1)}{4} + \sum_{h = 1}^{R - 1} \frac{1}{p_h + k_h}\left(\frac{2 D_h (S - D_h)}{k_h(k_h - 1)} - S\right).$$
   * **Chord-convexity Equations (2) and (3) (`shiftPrefixCode_equation2`, `shiftPrefixCode_chord_gap_and_strict_ascent`, `six_or_more_runs_strict_two_run_elimination`, `six_or_more_runs_local_two_bit_shift_ascent`):** Sliding the first interior `0^b` block between its flanking `1`-runs makes $S(k) = U + D + bk$ affine and $S(k)(K(G(c(k))) - (n - 1)) = A + Bk + (\frac{1}{X} - \frac{1}{X + b})(b k^2 + \frac{2UD}{k})$ strictly convex, forcing strict endpoint dominance that preserves `(n, R)` and reduces the alternating run count by `2`. Strong induction down to `<= 4` runs combines with `ThresholdKemenyFourRunElimination.lean` and `KemenyTheorem38AndAllRunsElimination.lean` to strictly eliminate every non-pineapple connected threshold graph for **all `n >= 4`** (`breen_conjecture_3_13_strict_domination_all_orders`, `breen_conjecture_3_13_global_maximizer_is_pineapple`).
   * **Relabeled graph transport (`thresholdGraph_head_invariance`, `graphK_iso_invariant`, `breen_conjecture_3_13_relabeled_threshold_graphs`):** Transports the global maximum and maximizer classification to arbitrarily vertex-relabeled connected threshold graphs on `n >= 4` vertices.
   * **Exact all-orders optimal pineapple selector and `n = 21` tie (`breen_conjecture_3_13_exact_optimal_pineapple_selector`, `pineapple_global_maximizer_tie_at_n21`):** Proves every global maximizer of order `n >= 4` is isomorphic to $\mathrm{PA}(n, r' + 1)$ with $r' \in \{\lfloor\sqrt{2(n - 1)}\rfloor - 1, \lfloor\sqrt{2(n - 1)}\rfloor\}$ (unique up to isomorphism away from ties), and certifies the exact non-isomorphic global-maximum tie at **`n = 21`**: `PA(21, 6)` (`30` edges, `V = 60`) and `PA(21, 7)` (`35` edges, `V = 70`) both attain exact **`K = 21`**.
   * **Sharpness and boundary-move refutations (`fixed_n_R_maximizer_at_most_four_runs`, `fixed_n_R_counterexample_n20_R3`, `fixed_n_V_six_run_dominance_n6_V18`, `single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine`):** Certifies fixed-`(n, R)` (`n = 20, R = 3`) and fixed-`(n, V)` (`n = 6, V = 18`) sharpness counterexamples, and falsifies boundary single-bit moves `M1..M4` on explicit 10-run witnesses at `n = 390`, `n = 604`, and `n = 10^9`.
3. **[KemenyCaptureAndSingleBitConvexity.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean) (`K.MAT.102`): Two-Sided `Theta(sqrt(n))` Band, Run-Interior Single-Bit Theory, and `n = 10^9` Improving Flip:**
   * **Two-sided `Theta(sqrt(n))` band and `n = 28` benchmark (`complete_quorum_star_and_pineapple_latency_ordering`, `pineapple_capture_excess_grows_unbounded_sqrt`, `edge_volume_cannot_readout_capture_ceiling_at_n21`, `governance_benchmark_n28_federation_scale`):** Proves $K(K_n) < K(S_n) < K(\mathrm{PA}(n, q^*(n)))$ and the uniform two-sided band over $S_n$:
     $$\frac{k}{2} - \frac{9}{4} < K(\mathrm{PA}(n, q^*(n))) - K(S_n) < \frac{k}{2} - \frac{1}{3} \qquad (k = \lfloor\sqrt{2(n - 1)}\rfloor,\; n \ge 4),$$
     with exact `n = 28` uniqueness (`K(PA(28, 8)) = 911/32 > 797/28 = K(PA(28, 7))`) and `n = 21` volume-vs-Kemeny separation (`6539/315 < 21`).
   * **Single-bit run-interior convexity, quadratic test, asymptotic ascent, and `10^9` flip (`one_deletion_run_interior_strict_convexity`, `discrete_quadratic_max_at_four_points`, `zero_insertion_quadratic_test`, `six_run_0101_0d_1_single_bit_ascent_all_d`, `asymptotic_first_gap_insertion_positive`, `ten_to_nine_bit_19103203_improves`):** Proves strict convexity of `(S - j) * Delta_j` across every `1`-run deletion, reduces every `0`-run insertion to an exact degree-`<= 2` sign test at at most `4` points (`quadTestPoints`), proves all-`d` single-bit ascent on `01010^d1` and unrestricted asymptotic first-gap gain $\ge \frac{1}{u} - \frac{u + 1}{(R + 1)(R + 2)} > 0$, and kernel-certifies that flipping 0-based bit **`19,103,203`** (first bit of the second `1`-run) on the order-`10^9` `M1..M4` witness strictly increases `K`.
4. **All-Orders Strict Single-Bit Ascent on `01`-Prefixed Connected Threshold Codes (`KemenyAscent/`, `CombinatorialGovernanceAndEpistemicLimits.lean`, `K.MAT.103`):**
   * The promoted `95`-file `KemenyAscent/` sub-package ([KSearch/Kemeny.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean)) resolves the `01`-prefixed single-bit local-maximum problem unconditionally for **every `n >= 4`**: every non-pineapple `01`-prefixed connected threshold code admits a strictly Kemeny-increasing single-bit flip preserving the `01`-prefix (`all_orders_strict_ascent`), terminal codes coincide exactly with global maximizers (`all_orders_terminal_iff_global`), and every maximal greedy single-bit trajectory terminates at a global maximizer (`all_orders_greedy_path`, `every_maximal_greedy_path_is_global`).
   * The `c_1 = 1` condition remains essential: under bare normalization (`c_0 = 0, c_{n-1} = 1`), `00101` at **`n = 5`** (`K = 85/24`, Remark 6.2 of [breen-conjecture-3-13-complete-lean4-proof.md](breen-conjecture-3-13-complete-lean4-proof.md)) is a strict single-bit local maximum over all three interior neighbors (`01101` at `7/2`, `00001` at `7/2`, and `00111` at `49/15`), proving why `KemenyTheorem38AndAllRunsElimination.lean`'s global leading-`00` elimination is essential prior to single-bit ascent.
   * [CombinatorialGovernanceAndEpistemicLimits.lean](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CombinatorialGovernanceAndEpistemicLimits.lean) (`K.MAT.103`) couples `every_maximal_greedy_path_is_global` directly into `ExecutionLevelRealization` (`graphRoutedSystem`), proving that above explicit scale `N = (2 * M + 7)^2 + 1` every unguarded greedy centralization path breaks covenantal redress beyond arbitrary fixed deadline slack `M`.

## 4. Self-Contained Python 3.10+ Replay Script (Standard Library Only)

Run the following script with **Python 3.10 or later** (`int.bit_count()`) to independently reproduce and assert every headline finite witness (`Frankl n=13`, `Causal n=12`, `Kemeny n=42`, `Kemeny n=8` against both arXiv v1 candidates plus exhaustive unique order-8 maximization, programmatic `last_interior_zero` selection on `Kemeny n=34`, and exact rational falsifications of penultimate-`1` flip and all-windows 2-bit sub-maximality at `n = 329` and `n = 341`):

```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations

# 1. Frankl FC(4, 13): 34-block Poonen obstruction certificate (max margin -65)
seed = [71, 75, 77, 78, 401, 402, 404, 408, 417, 418, 420, 424, 432, 464, 480]
cores = [7, 11]
old = [[g for g in seed if g & (1 << i)] for i in range(7)] + [[400, 416]] * 2
basis = [cores, cores, [7], [11]]
blocks = [g << 4 for g in seed] + [15]
for i, generators in enumerate(old, 4):
    mixed = [core | (1 << i) for core in cores]
    blocks.extend(mixed)
    basis.append([g << 4 for g in generators] + mixed)
weights = [280, 280, 112, 112, 3, 3, 3, 3, 13, 13, 5, 35, 35]
margin = [0] * 13
assert len(set(blocks)) == 34 and all(g.bit_count() == 4 for g in blocks)
for i, (row, weight) in enumerate(zip(basis, weights)):
    family = [s for s in range(8192) if not (s & (1 << i)) or any((s & k) == k for k in row)]
    for j in range(13):
        count = sum((s >> j) & 1 for s in family)
        margin[j] += weight * (2 * count - len(family))
assert max(margin) == -65 and sum(-m for m in margin) == 82069
print("Frankl n=13:", len(blocks), max(margin), sum(-m for m in margin))

# 2. Causal-Set n=12 graded 5-deck collision (all 792 5-cards match, 6-cards 1 vs 0)
def bounded(rows):
    interior = [x << 5 for x in rows] + [0] * 5
    return [4094] + [2048 | (x << 1) for x in interior] + [0]

def deck5(order):
    def enc(t):
        return tuple(sum(((order[i] >> j) & 1) << k for k, j in enumerate(t)) for i in t)
    return Counter(min(map(enc, permutations(s))) for s in combinations(range(12), 5))

def sep6(order):
    def degs(s):
        return sorted(sum(((order[i] >> j) | (order[j] >> i)) & 1 for j in s) for i in s)
    return sum(degs(s) == [0, 0, 1, 1, 1, 1] for s in combinations(range(12), 6))

left, right = bounded([7, 29, 6, 28, 24]), bounded([19, 3, 30, 28, 24])
same5, c6_left, c6_right = deck5(left) == deck5(right), sep6(left), sep6(right)
assert same5 and (c6_left, c6_right) == (1, 0)
print("Causal n=12 deck5:", same5, c6_left, c6_right)

# 3. Kemeny creation-code witnesses (n=42 gap, n=8 arXiv v1 refutation, n=34 6-run, n=329/341 breaks)
def kemeny(code):
    volume = 2 * sum(i * bit for i, bit in enumerate(code))
    remaining, prefix, value = sum(code), 0, Fraction(len(code) - 1)
    for i, bit in enumerate(code[1:], 1):
        remaining -= bit
        z = (i + 1) * bit + remaining
        w = 2 * prefix - i * (i - 1) * bit
        value += Fraction(w * (volume - w), volume * i * (i + 1) * z) - Fraction(bit, z)
        prefix += i * bit
    return value

def kemeny_runs(runs):
    n = sum(L for _, L in runs)
    V, idx = 0, 0
    for b, L in runs:
        if b == 1:
            V += 2 * L * idx + L * (L - 1)
        idx += L
    V, rem, pref, total, idx, first = Fraction(V), sum(L for b, L in runs if b == 1), 0, Fraction(n - 1), 1, True
    for b, L in runs:
        Le = L - 1 if first else L
        first = False
        if Le == 0:
            continue
        if b == 1:
            w, z = Fraction(2 * pref - idx * (idx - 1)), Fraction(idx + rem)
            total += (w * (V - w)) / (V * z) * (Fraction(1, idx) - Fraction(1, idx + Le)) - Fraction(Le, z)
            pref += Le * idx + (Le * (Le - 1)) // 2
            rem -= Le
        else:
            w, z = Fraction(2 * pref), Fraction(rem)
            total += (w * (V - w)) / (V * z) * (Fraction(1, idx) - Fraction(1, idx + Le))
        idx += Le
    return total

def pineapple_code(n, r):
    return [0] + [1] * (r - 1) + [0] * (n - 1 - r) + [1]

def last_interior_zero(code):
    last_early_one = max((i for i in range(1, len(code) - 1) if code[i] == 1), default=-1)
    return max((i for i in range(1, last_early_one) if code[i] == 0), default=None)

p42, g42 = pineapple_code(42, 8), [0] * 2 + [1] * 7 + [0] * 32 + [1]
gap42 = kemeny(p42) - kemeny(g42)
assert gap42 == Fraction(917, 19665)
print("Kemeny n=42 gap:", gap42)

w8 = [0, 1, 0, 1, 0, 0, 0, 1]
kw8 = kemeny(w8)
kv1_a, kv1_b, kp8_3 = kemeny(pineapple_code(8, 4)), kemeny(pineapple_code(8, 5)), kemeny(pineapple_code(8, 3))
assert kw8 == Fraction(137, 20) and kv1_a == Fraction(887, 130) and kv1_b == Fraction(673, 102)
assert kp8_3 == Fraction(139, 20) and kv1_b < kv1_a < kw8 < kp8_3
all8 = [kemeny([0] + [(m >> (5 - j)) & 1 for j in range(6)] + [1]) for m in range(64)]
assert max(all8) == kp8_3 and all8.count(kp8_3) == 1
print("Kemeny n=8:", kw8, kv1_a, kv1_b, kp8_3)

c34 = [0] + [1] * 20 + [0] * 10 + [1, 0, 1]
idx34 = last_interior_zero(c34)
assert idx34 == 30
c34_flip = c34[:idx34] + [1] + c34[idx34 + 1:]
c34_slide = c34[:idx34] + c34[idx34 + 1:-1] + [0, 1]
k34, k34_flip, k34_slide, kp34 = kemeny(c34), kemeny(c34_flip), kemeny(c34_slide), kemeny(pineapple_code(34, 21))
assert k34 == Fraction(13650173, 415932) and k34_flip == Fraction(655621, 20064)
assert k34_slide == Fraction(2197945, 66976) and kp34 == Fraction(58825, 1782)
assert k34_flip < k34 and k34_slide < k34 and k34 < kp34
print("Kemeny n=34:", idx34, k34, k34_flip, k34_slide, kp34)

# Exact rational falsifications of penultimate-1 flip and all-windows 2-bit sub-maximality at n=329 & n=341
def edit_01(runs, j):
    def clean(rs):
        out = []
        for b, L in rs:
            if L <= 0: continue
            if out and out[-1][0] == b: out[-1] = (b, out[-1][1] + L)
            else: out.append((b, L))
        return out
    L0, L1 = runs[j][1], runs[j + 1][1]
    return (clean(runs[:j] + [(0, L0 - 1), (1, 1), (0, 1), (1, L1 - 1)] + runs[j + 2:]),
            clean(runs[:j] + [(0, L0 - 1), (1, L1 + 1)] + runs[j + 2:]),
            clean(runs[:j] + [(0, L0 + 1), (1, L1 - 1)] + runs[j + 2:]))

r329 = [(0, 1), (1, 149), (0, 72), (1, 1), (0, 104), (1, 2)]
k329 = kemeny_runs(r329)
d329 = [kemeny_runs(x) - k329 for x in edit_01(r329, 4)]
assert all(d < 0 for d in d329) and kemeny_runs(edit_01(r329, 2)[2]) > k329  # d329[2] is also the penultimate-1 flip!
r341 = [(0, 1), (1, 156), (0, 77), (1, 1), (0, 103), (1, 1), (0, 1), (1, 1)]
k341 = kemeny_runs(r341)
d341 = [kemeny_runs(x) - k341 for x in edit_01(r341, 4)]
assert all(d < 0 for d in d341) and kemeny_runs(edit_01(r341, 2)[2]) > k341
print("Kemeny n=329 & n=341 2-bit breaks verified:", all(d < 0 for d in d329), all(d < 0 for d in d341))
```
