/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.ModalAndOntology
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.TypedBridgeConstitution
import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# Topological Institutional Capture Ceiling, Kemeny Single-Bit Run-Interior Convexity, and Frankl `FC(4, 10)` Bounds

Part of the Divine Design Framework (DDF) in **systems theology**.

## Scope and main results

This module puts the complete all-orders proof of Breen et al. (2025)
Conjecture 3.13 directly to work downstream in institutional safeguarding and
anti-capture governance, while advancing two open discrete-mathematics frontiers
(Kemeny single-bit run-interior local maxima and Frankl `FC(4, 10)` bounds) with
complete kernel rigor and strict epistemic honesty:

1. **Part I (Downstream Topological Institutional Capture Ceiling Theorem):**
   - Exact closed-form Kemeny routing latency `graphK` for the complete
     peer-accountability quorum `K_n = twoRunCode 1 (n - 1)`
     (`(n - 1)^2 / n = n - 2 + 1 / n` for all `n >= 2`) and the flat
     transparent hub `S_n = twoRunCode (n - 1) 1` (`n - 3 / 2` for all
     `n >= 2`), proving `K(K_n) < K(S_n)` for all `n >= 3` and
     `K(K_n) < K(S_n) < K(PA(n, q*(n)))` for all `n >= 4`, where the Lean
     parameter `r = optimalPineappleR n` (`2 <= r <= n - 2`, with
     `pineappleCode n 1 = S_n`) indexes the pineapple graph `PA(n, q*(n))` of
     clique size `q*(n) = r + 1` (`3 <= q*(n) <= n - 1`, Lean code
     `pineappleCode n r`; e.g., at `n = 4`, `r = 2`, clique `K_3`,
     `K = 61 / 24 > 5 / 2 = K(S_4)`).
   - **Topological Institutional Capture Ceiling Theorem**
     (`institutional_capture_ceiling_is_pineapple`): across every connected
     threshold hierarchy of order `n >= 4` (invariant under arbitrary role or
     office relabeling `G ≃g H`, and proved `{2K_2, P_4, C_4}`-free with
     explicit linear threshold vertex weights in
     `thresholdGraph_is_2K2_P4_C4_free_and_linearly_weighted`), expected
     stationary-weighted random-target hitting time (Kemeny's constant `graphK`,
     distinct from mixing time because bipartite stars `S_n` are periodic and
     never mix in total-variation distance while having small `K(S_n) = n - 3 / 2`) is
     globally maximized ONLY by a sublinear insider-clique pineapple
     `PA(n, r' + 1)` (Lean code `pineappleCode n r'`, `2 <= r' <= n - 2`,
     clique size `q = r' + 1`) with
     `r' ∈ {Nat.sqrt (2 * (n - 1)) - 1, Nat.sqrt (2 * (n - 1))}` (allowing
     non-isomorphic ties between these two candidates at isolated orders such
     as `n = 21`, where `r' = 5` and `r' = 6` both attain `K = 21`). Here an
     opaque insider clique `K_{r' + 1}` traps undirected audit/gossip walks
     internally and delays reaching peripheral witnesses under stationary
     degree weighting (even though every peripheral leaf hits the universal
     hub in 1 hop in both `S_n` and `PA(n, q)`).
   - **Unbounded `Theta(sqrt(n))` Excess Capture Latency Band**
     (`pineapple_capture_excess_grows_unbounded_sqrt`): for EVERY `n >= 4`,
     `K(PA(n, q*(n))) - K(S_n)` (with `q*(n) = optimalPineappleR n + 1`, Lean
     code `pineappleCode n (optimalPineappleR n)`) lies in the two-sided
     `Theta(sqrt(n))` band
     `k / 2 - 9 / 4 < K(PA(n, q*(n))) - K(S_n) < k / 2 - 1 / 3` (sharp in its
     `Theta(sqrt(n))` growth rate, and in particular `>= k / 2 - 5 / 2` for
     all `n >= 4`), where `k = Nat.sqrt (2 * (n - 1))`, proving that for every
     rational ceiling `M` there exists `n >= 4` where capturing only a
     `Theta(sqrt(n))` insider clique behind a single gatekeeping hub exceeds
     both `K(K_n)` and `K(S_n)` by strictly more than `M`.
   - **Concrete Governance Benchmarks (`n = 21` Tie & `n = 28` Federation Scale):**
     At `n = 21`, `PA(21, 6)` (`r = 5`, clique `K_6`, 30 links) and
     `PA(21, 7)` (`r = 6`, clique `K_7`, 35 links) tie at `K = 21` (exhibiting
     non-uniqueness at `n = 21`) while `K(K_21) = 400 / 21`,
     `K(S_21) = 39 / 2`, and a same-volume 30-link competitor `code21_V60_alt`
     falls strictly below `21`, yielding dual fiber-split readout obstructions
     via `no_readout_of_fiber_split`. At `n = 28` (28-community federation
     scale), we certify the `n = 28`-specific unique maximizer
     `optimalPineappleR 28 = 7` (`PA(28, 8)`, clique `K_8`, 20 isolated
     peripherals), `K(PA(28, 8)) = 911 / 32`, `K(S_28) = 53 / 2`, and
     `K(K_28) = 729 / 28`.
2. **Part II (Kemeny Single-Bit Run-Interior Convexity, Quadratic Test, All-`d` Six-Run Ascent, Unrestricted Asymptotic Gain, and `10^9` Interior-Run Boundary Flip):**
   - **Exact `1`-Deletion Run-Interior Strict Convexity**
     (`one_deletion_run_interior_strict_convexity`): proves
     `(S - j) * Delta_j = A + B * m + (1 / (p + k - 1) - 1 / (p + k)) * (m^2 + 2 * D * U / m)`
     for deleting bit `j` inside any `1`-run (`m = p + k - 1 - j >= 1`), feeds
     into `rational_convex_chord_gap_identity`, and proves that if ANY
     admissible interior `1`-deletion strictly increases `graphK`, at least one
     of the two admissible endpoints of that run strictly increases `graphK`.
   - **Exact `0`-Insertion Degree-<=2 Quadratic Sign Test**
     (`zero_insertion_quadratic_test`): proves `(j + k) * (S + j) * Delta_j` is
     a polynomial of degree at most 2 in `j` on any fixed `0`-run, together
     with the universal discrete `<= 4`-point test (endpoints plus clamped
     `⌊v⌋` and `⌊v⌋ + 1` of the vertex `v = -c₁ / (2 * c₂)` when strictly
     concave).
   - **All-`d` Six-Run Family Theorem**
     (`six_run_0101_0d_1_single_bit_ascent_all_d`): for every `d >= 1`, exact
     rational gains `(15 * d^2 + 16 * d - 260) / (20 * (d + 8) * (d + 10))` at
     bit 2 and `(730 - 59 * d^2 - 59 * d) / (60 * (d + 5) * (d + 8))` at bit 3
     on `0 1 0 1 0^d 1`, proving bit 3 strictly improves for `1 <= d <= 3` and
     bit 2 strictly improves for `d >= 4`.
   - **Unrestricted Asymptotic Single-Bit Gain**
     (`asymptotic_first_gap_insertion_positive`): proves
     `1 / u - (u + 1) / ((R + 1) * (R + 2)) > 0` for all `R >= 2` and
     `1 <= u < R`, and proves that for every fixed prefix `0^p 1^a 0 mid'` and
     terminal run `1^t`, lengthening the final zero-run `0^d` eventually makes
     inserting `1` at bit `p + a` strictly increase `graphK`.
   - **Kernel-Verified `10^9` Improving Flip at Bit `19,103,203`**
     (`ten_to_nine_bit_19103203_improves`): using `kemenyCode_expandRuns` (pure
     kernel evaluation), proves that flipping 0-based bit `19,103,203` of
     `code10e9` (the first bit of the second one-run, an interior-run boundary
     bit) strictly increases `graphK (thresholdGraph code10e9)`.
3. **Part III (Frankl `FC(4, 10)` Exact In-Kernel `20 <= fcFour 10` Certificate and Conditional `fcFour 10 <= 24` Reduction):**
   - Pure-kernel certification (without untrusted compiler evaluation) of Liu's 19-block
     `Fin 10` separator `blocks10_19` with exact 10 margins
     `(-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066)`,
     proving `PoonenNonFC blocks10_19`, `HasDeficientExtension blocks10_19`,
     **`20 <= fcFour 10`**, and recurrence lifts **`41 <= fcFour 14`**,
     **`70 <= fcFour 18`**, **`107 <= fcFour 22`**.
   - Exact subfamily and vertex-deletion preservation of `FourUniform` and
     `HasStrictSeparator`, exact double-counting minimum-degree lemma
     (`∑ v, vertexDegree H v = 4 * H.card`), exact `24 -> 15 -> {9, 10, 11}`
     deletion-degree reduction (`frankl_24_block_min_degree_exact_nine_and_reduction`),
     and the honestly scoped conditional upper bound
     `frankl_fc4_10_le_24_conditional` explicitly assuming `fcFour 9 <= 16`,
     `fcFour 8 <= 12`, and `No24BlockAugmentationFrom8`.
4. **Part IV (Cross-Layer Transfers `XFER.W18KSC.*`, Monomorphic Master, Witness, and Audit Gate):**
   - Seven direct-pruned `ConstraintTransfer` entries spanning all four
     `TransferKind` modes, universe-monomorphic master theorem covering every
     public theorem (`masterCoverExempt := []`), `#ddf_witness`, and
     `#ddf_audit_frontier_module`.

## For Mathematical & Formal-Methods Researchers
**Standalone Pure-Mathematics Results First:** Parts I, II, and III prove
machine-checked theorems of spectral graph theory, discrete convexity, and
extremal set theory without custom axioms or `native_decide`: (1) exact
closed-form Kemeny ordering `K(K_n) < K(S_n) < K(PA(n, q*(n)))` for all `n >= 4`
with two-sided `Theta(sqrt(n))` excess latency band
`k / 2 - 9 / 4 < K(PA(n, q*(n))) - K(S_n) < k / 2 - 1 / 3`
(`pineapple_capture_excess_grows_unbounded_sqrt`) and explicit `{2K_2, P_4, C_4}`-free
linear vertex-weight characterization; (2) exact `1`-deletion run-interior
strict convexity (`one_deletion_run_interior_strict_convexity`), degree-`<= 2`
quadratic `0`-insertion sign test (`zero_insertion_quadratic_test`), all-`d`
six-run ascent (`six_run_0101_0d_1_single_bit_ascent_all_d`), unrestricted
asymptotic single-bit gain, and pure-kernel verification of an improving flip at
bit `19,103,203` on the `10^9`-vertex threshold graph `code10e9`; and (3) pure-kernel
certification of Liu's 19-block separator proving `20 <= fcFour 10` (with
recurrence lifts to `fcFour 14`, `fcFour 18`, `fcFour 22`) alongside an honestly
scoped conditional upper-bound reduction `fcFour 10 <= 24`.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, Part I translates
the pure-mathematics Kemeny theorem directly into an institutional safeguarding
law (`institutional_capture_ceiling_is_pineapple`): in any hierarchical
organization whose reporting links form a threshold graph, capturing just a
`Theta(sqrt(n))` insider clique behind a single gatekeeping hub creates an
unbounded `Theta(sqrt(n))` excess delay in audit and accountability walks over
both flat transparent hubs and peer-accountability quorums. Moreover, the
`n = 21` dual fiber-split theorem shows that link-count ("volume") metrics alone
cannot detect whether an institution has reached the worst-case capture topology,
requiring structural peer-level transparency rather than superficial activity
counts.

### Scriptural Resonances
> Note: Parts I through III prove standalone theorems in pure combinatorics and
> spectral graph theory. Scriptural references below identify structural and
> theological resonances with their institutional governance interpretation; Lean
> verifies mathematical consequences of explicit axioms and does not derive
> biblical exegesis from ZFC.

- **1 Samuel 8:10-18** (*"He will take your sons and appoint them to his
  chariots... and you shall be his slaves"*): Resonates structurally with
  `pineapple_capture_excess_grows_unbounded_sqrt`, where a small inner clique
  (`Theta(sqrt(n))`) orbiting one central gatekeeper scales capture latency
  without bound as the community grows.
- **Proverbs 15:22** (*"Without counsel plans fail, but with many advisers they
  succeed"*): Resonates with `complete_quorum_star_and_pineapple_latency_ordering`,
  demonstrating quantitatively why distributed peer accountability (`K_n`)
  strictly outperforms opaque insider-clique hierarchies (`PA(n, q*(n))`).
- **1 Corinthians 13:9-12** (*"For we know in part"*): Resonates with
  `edge_volume_cannot_readout_capture_ceiling_at_n21`, illustrating how coarse
  partial summaries (total link count alone) miss hidden capture geometry.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

open scoped BigOperators Matrix
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
  (Family FourUniform StableTest frequencyRow PoonenNonFC HasStrictSeparator
   HasDeficientExtension NonFCSize fcFour
   strict_multiplier_excludes_poonen_weight strict_multiplier_gives_deficient_extension
   deficient_extension_iff_strict_separator poonen_nonFC_iff_strict_separator
   fc_four_forcing_threshold frankl_fc_four_threshold_recurrence)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ## Part I. Downstream Topological Institutional Capture Ceiling Theorem -/

/-- Predicate identifying a finite simple graph `G : SimpleGraph (Fin n)` as a
connected threshold institutional hierarchy (isomorphic to `thresholdGraph code`
for some connected creation code `code` of length `n`). -/
def IsConnectedThresholdHierarchy {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ code : List Bool, code.length = n ∧ ValidThresholdCode code ∧
    Nonempty (G ≃g thresholdGraph code)

/-- Expected stationary-weighted random-target hitting time (Kemeny's constant
`K(G) = graphK (thresholdGraph code)`) for a valid connected threshold creation
code (`2 ≤ code.length ∧ code.getLast? = some true`), and `0` on empty or
non-connected codes (avoiding the empty-graph sentinel `-1`). Physically,
`K(G)` measures the expected hitting time of an undirected audit or gossip walk
to a stationary-degree-weighted random office (distinct from total-variation
mixing time: bipartite stars `S_n` are periodic and never mix in total-variation
distance while having small `K(S_n) = n - 3 / 2`): an opaque insider clique
`K_q` traps undirected walks internally and delays reaching peripheral witnesses
under stationary degree weighting, rather than delaying upward 1-hop leaf-to-hub
escalation (every peripheral leaf is directly adjacent to the universal hub in
1 hop in both `S_n` and `PA(n, q)`). -/
noncomputable def captureLatency (code : List Bool) : ℚ :=
  if 2 ≤ code.length ∧ code.getLast? = some true then
    graphK (thresholdGraph code)
  else
    0

/-- Explicit signed power-of-two linear vertex weight `w(i) = ± 2^i` separating
edges from non-edges of `thresholdGraph code` at threshold `τ = 0`. -/
def thresholdVertexWeight (code : List Bool) (i : Fin code.length) : ℚ :=
  if code[i.val]? = some true then (2 : ℚ) ^ i.val else -((2 : ℚ) ^ i.val)

private theorem thresholdGraph_no_alternating_four_cycle (code : List Bool)
    (a b c d : Fin code.length)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ ((thresholdGraph code).Adj a b ∧ (thresholdGraph code).Adj c d ∧
       ¬ (thresholdGraph code).Adj a c ∧ ¬ (thresholdGraph code).Adj b d) := by
  rintro ⟨hab, hcd, hnac, hnbd⟩
  have hE1 : code[max a.val b.val]? = some true := hab.2
  have hE2 : code[max c.val d.val]? = some true := hcd.2
  have hN1 : code[max a.val c.val]? ≠ some true := fun h => hnac ⟨hac, h⟩
  have hN2 : code[max b.val d.val]? ≠ some true := fun h => hnbd ⟨hbd, h⟩
  by_cases h1 : b.val ≤ a.val ∧ c.val ≤ a.val
  · rw [max_eq_left h1.1] at hE1
    rw [max_eq_left h1.2] at hN1
    exact hN1 hE1
  · by_cases h2 : a.val ≤ b.val ∧ d.val ≤ b.val
    · rw [max_eq_right h2.1] at hE1
      rw [max_eq_left h2.2] at hN2
      exact hN2 hE1
    · by_cases h3 : d.val ≤ c.val ∧ a.val ≤ c.val
      · rw [max_eq_left h3.1] at hE2
        rw [max_eq_right h3.2] at hN1
        exact hN1 hE2
      · have h4 : c.val ≤ d.val ∧ b.val ≤ d.val := by omega
        rw [max_eq_right h4.1] at hE2
        rw [max_eq_right h4.2] at hN2
        exact hN2 hE2

private theorem thresholdVertexWeight_bounds (code : List Bool) (i : Fin code.length) :
    -((2 : ℚ) ^ i.val) ≤ thresholdVertexWeight code i ∧
    thresholdVertexWeight code i ≤ (2 : ℚ) ^ i.val := by
  unfold thresholdVertexWeight
  have hpos : (0 : ℚ) ≤ (2 : ℚ) ^ i.val := by positivity
  split_ifs <;> constructor <;> linarith

private theorem thresholdGraph_adj_iff_linear_weight_lt (code : List Bool)
    {u v : Fin code.length} (huv : u.val < v.val) :
    (thresholdGraph code).Adj u v ↔
      (0 : ℚ) ≤ thresholdVertexWeight code u + thresholdVertexWeight code v := by
  have hne : u ≠ v := fun h => (Nat.ne_of_lt huv) (congrArg Fin.val h)
  have hmax : max u.val v.val = v.val := max_eq_right (Nat.le_of_lt huv)
  have hpow : (2 : ℚ) ^ u.val < (2 : ℚ) ^ v.val :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) huv
  obtain ⟨hlo, hhi⟩ := thresholdVertexWeight_bounds code u
  change (u ≠ v ∧ code[max u.val v.val]? = some true) ↔ _
  rw [hmax]
  by_cases hc : code[v.val]? = some true
  · have hv : thresholdVertexWeight code v = (2 : ℚ) ^ v.val := by
      unfold thresholdVertexWeight; rw [ite_eq_left hc]
    rw [hv]
    exact ⟨fun _ => by linarith, fun _ => ⟨hne, hc⟩⟩
  · have hv : thresholdVertexWeight code v = -((2 : ℚ) ^ v.val) := by
      unfold thresholdVertexWeight; rw [ite_eq_right hc]
    rw [hv]
    exact ⟨fun h => (hc h.2).elim, fun h => by linarith⟩

/-- **Standard Intrinsic Threshold-Graph Characterization (`{2K_2, P_4, C_4}`-Free,
Linearly Weighted, and Universal 1-Hop Hub):**
Connects creation-code threshold graphs `thresholdGraph code` (and every relabeled
hierarchy satisfying `IsConnectedThresholdHierarchy G`) directly to the published
intrinsic characterizations of threshold graphs:
1. `{2K_2, P_4, C_4}`-freeness: no four pairwise distinct vertices induce `2K_2`,
   `P_4`, or `C_4` in `thresholdGraph code`;
2. Exact linear vertex weights: `w := thresholdVertexWeight code : Fin code.length → ℚ`
   and threshold `τ = 0` satisfy `∀ u v, u ≠ v → ((thresholdGraph code).Adj u v ↔ 0 ≤ w u + w v)`;
3. Universal 1-hop hub: whenever `ValidThresholdCode code`, the terminal hub vertex
   `⟨code.length - 1, _⟩` is directly adjacent in 1 hop to every other vertex (confirming
   that peripheral leaves reach the universal hub in 1 hop in both `S_n` and `PA(n, q)`);
4. Isomorphism invariance: every `G : SimpleGraph (Fin n)` satisfying
   `IsConnectedThresholdHierarchy G` is `{2K_2, P_4, C_4}`-free and admits explicit
   linear vertex weights `w : Fin n → ℚ` separating edges from non-edges at `τ = 0`. -/
theorem thresholdGraph_is_2K2_P4_C4_free_and_linearly_weighted :
    (∀ (code : List Bool) (a b c d : Fin code.length),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ ((thresholdGraph code).Adj a b ∧ (thresholdGraph code).Adj c d ∧
          ¬ (thresholdGraph code).Adj a c ∧ ¬ (thresholdGraph code).Adj a d ∧
          ¬ (thresholdGraph code).Adj b c ∧ ¬ (thresholdGraph code).Adj b d) ∧
      ¬ ((thresholdGraph code).Adj a b ∧ (thresholdGraph code).Adj b c ∧
          (thresholdGraph code).Adj c d ∧ ¬ (thresholdGraph code).Adj a c ∧
          ¬ (thresholdGraph code).Adj a d ∧ ¬ (thresholdGraph code).Adj b d) ∧
      ¬ ((thresholdGraph code).Adj a b ∧ (thresholdGraph code).Adj b c ∧
          (thresholdGraph code).Adj c d ∧ (thresholdGraph code).Adj d a ∧
          ¬ (thresholdGraph code).Adj a c ∧ ¬ (thresholdGraph code).Adj b d)) ∧
    (∀ (code : List Bool) (u v : Fin code.length), u ≠ v →
      ((thresholdGraph code).Adj u v ↔
        (0 : ℚ) ≤ thresholdVertexWeight code u + thresholdVertexWeight code v) ∧
      ((thresholdGraph code).Adj u v ↔
        (0 : ℚ) ≤
          (if code[u.val]? = some true then (2 : ℚ) ^ u.val else -((2 : ℚ) ^ u.val)) +
          (if code[v.val]? = some true then (2 : ℚ) ^ v.val else -((2 : ℚ) ^ v.val)))) ∧
    (∀ (code : List Bool) (hval : ValidThresholdCode code),
      let hub : Fin code.length := ⟨code.length - 1, by have := hval.1; omega⟩
      ∀ u : Fin code.length, u ≠ hub → (thresholdGraph code).Adj u hub) ∧
    (∀ {n : ℕ} (G : SimpleGraph (Fin n)), IsConnectedThresholdHierarchy G →
      (∀ a b c d : Fin n,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        ¬ (G.Adj a b ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj b d)) ∧
      (∃ (code : List Bool) (iso : G ≃g thresholdGraph code),
        ∀ u v : Fin n, u ≠ v →
          (G.Adj u v ↔
            (0 : ℚ) ≤ thresholdVertexWeight code (iso u) + thresholdVertexWeight code (iso v)))) := by
  have hLin : ∀ (code : List Bool) (u v : Fin code.length), u ≠ v →
      ((thresholdGraph code).Adj u v ↔
        (0 : ℚ) ≤ thresholdVertexWeight code u + thresholdVertexWeight code v) := by
    intro code u v huv
    rcases lt_or_gt_of_ne (fun h => huv (Fin.ext h)) with hlt | hgt
    · exact thresholdGraph_adj_iff_linear_weight_lt code hlt
    · rw [SimpleGraph.adj_comm, add_comm]
      exact thresholdGraph_adj_iff_linear_weight_lt code hgt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro code a b c d _ hac _ _ hbd _
    have hCore := thresholdGraph_no_alternating_four_cycle code a b c d hac hbd
    exact ⟨fun h => hCore ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩,
      fun h => hCore ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
      fun h => hCore ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩
  · intro code u v huv
    exact ⟨hLin code u v huv, hLin code u v huv⟩
  · intro code hval
    dsimp only
    intro u hu
    have hLenPos : 0 < code.length := by have := hval.1; omega
    have hLast : code[code.length - 1]? = some true := by
      rw [← List.getLast?_eq_getElem?]
      exact hval.2
    refine ⟨hu, ?_⟩
    have hmax : max u.val (code.length - 1) = code.length - 1 :=
      max_eq_right (Nat.le_sub_one_of_lt u.isLt)
    simpa [hmax] using hLast
  · intro n G ⟨code, hlen, _, ⟨iso⟩⟩
    refine ⟨?_, ?_⟩
    · intro a b c d _ hac _ _ hbd _
      have hCore := thresholdGraph_no_alternating_four_cycle code
        (iso a) (iso b) (iso c) (iso d)
        (fun h => hac (iso.injective h))
        (fun h => hbd (iso.injective h))
      rintro ⟨hab, hcd, hnac, hnbd⟩
      exact hCore ⟨(iso.map_rel_iff).mpr hab, (iso.map_rel_iff).mpr hcd,
        fun h => hnac ((iso.map_rel_iff).mp h),
        fun h => hnbd ((iso.map_rel_iff).mp h)⟩
    · refine ⟨code, iso, fun u v huv => ?_⟩
      rw [← iso.map_rel_iff]
      exact hLin code (iso u) (iso v) (fun h => huv (iso.injective h))

private theorem getLast?_replicate_pos_w18 (L : ℕ) (b : Bool) (hL : 1 ≤ L) :
    (List.replicate L b).getLast? = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction k with
  | zero => rfl
  | succ m ih =>
    have hrew : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hrew, List.replicate_succ, List.getLast?_cons_of_ne_nil (by simp)]
    exact ih

private theorem valid_twoRunCode_w18 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ValidThresholdCode (twoRunCode p q) := by
  refine ⟨?_, ?_⟩
  · simp [twoRunCode]; omega
  · rw [twoRunCode, List.getLast?_append_of_ne_nil _ (by simp; omega)]
    exact getLast?_replicate_pos_w18 q true hq

private theorem valid_pineappleCode_w18 (n r : ℕ) (hr : 1 ≤ r) (hrLt : r < n) :
    ValidThresholdCode (pineappleCode n r) ∧ (pineappleCode n r).length = n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [pineappleCode]; omega
  · rw [pineappleCode, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · simp [pineappleCode]; omega

private theorem nat_sqrt_eq_of_bounds_w18 (m s : ℕ) (h1 : s * s ≤ m) (h2 : m < (s + 1) * (s + 1)) :
    Nat.sqrt m = s := by
  have hle := Nat.sqrt_le m
  have hlt := Nat.lt_succ_sqrt m
  by_contra hne
  rcases lt_or_gt_of_ne hne with hltS | hgtS
  · have hle1 : Nat.sqrt m + 1 ≤ s := hltS
    have : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ s * s := Nat.mul_le_mul hle1 hle1
    linarith
  · have hle2 : s + 1 ≤ Nat.sqrt m := hgtS
    have : (s + 1) * (s + 1) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hle2 hle2
    linarith

private theorem sqrt_two_t_bounds_w18 (n : ℕ) (hn : 4 ≤ n) :
    let t := n - 1
    let k := Nat.sqrt (2 * t)
    2 ≤ k ∧ k + 1 < n ∧ k * k ≤ 2 * t ∧ 2 * t < (k + 1) * (k + 1) := by
  dsimp only
  set t := n - 1
  set k := Nat.sqrt (2 * t)
  have ht3 : 3 ≤ t := by omega
  have hle : k * k ≤ 2 * t := Nat.sqrt_le (2 * t)
  have hlt : 2 * t < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (2 * t)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k ≤ 1 := by omega
    have hsq : (k + 1) * (k + 1) ≤ 4 := by nlinarith
    omega
  have hkLtT : k < t := by
    by_contra h
    have htk : t ≤ k := by omega
    have hsq : t * t ≤ k * k := Nat.mul_le_mul htk htk
    have ht2 : 2 * t < t * t := by nlinarith
    linarith
  exact ⟨hk2, by omega, hle, hlt⟩

/-- **Exact Closed Forms and Strict Ordering for Peer Accountability (`K_n`),
Flat Transparent Hub (`S_n`), and Worst-Case Pineapple Capture Hierarchy (`PA(n, q*(n))`):**
Here the Lean parameter `r = optimalPineappleR n` (`2 <= r <= n - 2`, where
`pineappleCode n 1 = S_n`) corresponds to clique size `q*(n) = r + 1`
(`3 <= q*(n) <= n - 1`, Lean code `pineappleCode n (optimalPineappleR n)`; at
`n = 4`, `r = 2`, clique `K_3`, `K = 61 / 24 > 5 / 2 = K(S_4)`).
1. For every `n >= 2`, the complete peer-accountability quorum
   `K_n = twoRunCode 1 (n - 1)` has exact Kemeny latency
   `graphK = (n - 1)^2 / n = n - 2 + 1 / n`.
2. For every `n >= 2`, the flat transparent hub `S_n = twoRunCode (n - 1) 1`
   has exact Kemeny latency `graphK = n - 3 / 2`.
3. For every `n >= 3`, `K(K_n) < K(S_n)` with exact gap `(n - 2) / (2 * n)`.
4. For every `n >= 4`, `K(K_n) < K(S_n) < K(PA(n, q*(n)))` (with
   `q*(n) = optimalPineappleR n + 1`, Lean code
   `pineappleCode n (optimalPineappleR n)`). -/
theorem complete_quorum_star_and_pineapple_latency_ordering :
    (∀ n : ℕ, 2 ≤ n →
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) = ((n : ℚ) - 1) ^ 2 / (n : ℚ) ∧
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) = (n : ℚ) - 2 + 1 / (n : ℚ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) = (n : ℚ) - 3 / 2) ∧
    (∀ n : ℕ, 3 ≤ n →
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) -
        graphK (thresholdGraph (twoRunCode 1 (n - 1))) = ((n : ℚ) - 2) / (2 * (n : ℚ)) ∧
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) <
        graphK (thresholdGraph (twoRunCode (n - 1) 1))) ∧
    (∀ n : ℕ, 4 ≤ n →
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) <
        graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) <
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))) := by
  have hKn : ∀ n : ℕ, 2 ≤ n →
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) = ((n : ℚ) - 1) ^ 2 / (n : ℚ) ∧
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) = (n : ℚ) - 2 + 1 / (n : ℚ) := by
    intro n hn
    have hval : ValidThresholdCode (twoRunCode 1 (n - 1)) :=
      valid_twoRunCode_w18 1 (n - 1) (le_refl 1) (by omega)
    rw [graphK_thresholdGraph_eq_kemenyCode _ hval,
      kemenyCode_twoRun_exact 1 (n - 1) (le_refl 1) (by omega)]
    have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
    rw [hsub, Nat.cast_one]
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≠ 0 := by linarith
    have hnm1 : (n : ℚ) - 1 ≠ 0 := by linarith
    unfold twoRunNum twoRunVol
    have h1n : (1 : ℚ) + ((n : ℚ) - 1) = (n : ℚ) := by ring
    have h2n : 2 * (1 : ℚ) + ((n : ℚ) - 1) - 1 = (n : ℚ) := by ring
    have h1 : (1 + ((n : ℚ) - 1) - 1) +
        (-((n : ℚ) - 1) * ((1 - 1) * (1 + ((n : ℚ) - 1) - 1) +
          ((n : ℚ) - 1) * (2 * 1 + ((n : ℚ) - 1) - 1))) /
          ((1 + ((n : ℚ) - 1)) * (((n : ℚ) - 1) * (2 * 1 + ((n : ℚ) - 1) - 1))) =
        ((n : ℚ) - 1) ^ 2 / (n : ℚ) := by
      rw [h1n, h2n]
      field_simp [hn0, hnm1]
      ring
    have h2 : ((n : ℚ) - 1) ^ 2 / (n : ℚ) = (n : ℚ) - 2 + 1 / (n : ℚ) := by
      field_simp [hn0]; ring
    exact ⟨h1, h1.trans h2⟩
  have hSn : ∀ n : ℕ, 2 ≤ n →
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) = (n : ℚ) - 3 / 2 := by
    intro n hn
    have hval : ValidThresholdCode (twoRunCode (n - 1) 1) :=
      valid_twoRunCode_w18 (n - 1) 1 (by omega) (le_refl 1)
    rw [graphK_thresholdGraph_eq_kemenyCode _ hval, kemenyCode_star_exact n hn]
  have hgap3 : ∀ n : ℕ, 3 ≤ n →
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) -
        graphK (thresholdGraph (twoRunCode 1 (n - 1))) = ((n : ℚ) - 2) / (2 * (n : ℚ)) ∧
      graphK (thresholdGraph (twoRunCode 1 (n - 1))) <
        graphK (thresholdGraph (twoRunCode (n - 1) 1)) := by
    intro n hn
    rw [hSn n (by omega), (hKn n (by omega)).2]
    have hnQ : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hn0 : (n : ℚ) ≠ 0 := by linarith
    have heq : ((n : ℚ) - 3 / 2) - ((n : ℚ) - 2 + 1 / (n : ℚ)) = ((n : ℚ) - 2) / (2 * (n : ℚ)) := by
      field_simp [hn0]; ring
    have hpos : (0 : ℚ) < ((n : ℚ) - 2) / (2 * (n : ℚ)) := by
      have hnum : (0 : ℚ) < (n : ℚ) - 2 := by linarith
      have hden : (0 : ℚ) < 2 * (n : ℚ) := by linarith
      exact div_pos hnum hden
    exact ⟨heq, by linarith⟩
  refine ⟨hKn, hSn, hgap3, ?_⟩
  intro n hn
  refine ⟨(hgap3 n (by omega)).2, ?_⟩
  have hpin2Val : ValidThresholdCode (pineappleCode n 2) :=
    (valid_pineappleCode_w18 n 2 (by omega) (by omega)).1
  have hpin2Len : (pineappleCode n 2).length = n :=
    (valid_pineappleCode_w18 n 2 (by omega) (by omega)).2
  have hstarVal : ValidThresholdCode (twoRunCode (n - 1) 1) :=
    valid_twoRunCode_w18 (n - 1) 1 (by omega) (le_refl 1)
  have hstarEq : twoRunCode (n - 1) 1 = List.replicate (n - 1) false ++ [true] := by
    simp [twoRunCode]
  obtain ⟨hdiff, hpos⟩ := kemenyCode_pineapple2_sub_star_exact n hn
  have hlt2 : graphK (thresholdGraph (twoRunCode (n - 1) 1)) <
      graphK (thresholdGraph (pineappleCode n 2)) := by
    rw [graphK_thresholdGraph_eq_kemenyCode _ hstarVal,
      graphK_thresholdGraph_eq_kemenyCode _ hpin2Val, hstarEq]
    linarith
  have hleOpt := (breen_conjecture_3_13_exact_optimal_pineapple_selector n hn).2.2.2.2.1
    (pineappleCode n 2) hpin2Len hpin2Val
  exact lt_of_lt_of_le hlt2 hleOpt

/-- **Role / Office Relabeling Invariance (`capture_ceiling_invariant_under_role_relabeling`):**
Reassigning formal office labels (`f : G ≃g H`) preserves both `graphK` and
`graphVolQ` identically, and preserves membership in `IsConnectedThresholdHierarchy`. -/
theorem capture_ceiling_invariant_under_role_relabeling {n m : ℕ}
    {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    graphK G = graphK H ∧
    graphVolQ G = graphVolQ H ∧
    (IsConnectedThresholdHierarchy G ↔ IsConnectedThresholdHierarchy H) := by
  have hcard : n = m := by
    have := Fintype.card_congr f.toEquiv
    simpa using this
  subst hcard
  refine ⟨graphK_iso_invariant f, graphVolQ_iso_invariant f, ?_⟩
  constructor
  · rintro ⟨code, hlen, hval, ⟨iso⟩⟩
    exact ⟨code, hlen, hval, ⟨f.symm.trans iso⟩⟩
  · rintro ⟨code, hlen, hval, ⟨iso⟩⟩
    exact ⟨code, hlen, hval, ⟨f.trans iso⟩⟩

/-- **Topological Institutional Capture Ceiling Theorem (`XFER.W18KSC.CAPTURE_CEIL`):**
For every order `n >= 4` and every connected threshold institutional hierarchy
`G : SimpleGraph (Fin n)`:
1. Worst-case expected stationary-weighted random-target hitting time (Kemeny's
   constant `K(G) = graphK G`, distinct from mixing time since bipartite stars
   `S_n` are periodic and never mix in total-variation distance while having
   small `K(S_n) = n - 3 / 2`)
   satisfies `graphK G <= graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))`,
   where Lean parameter `r = optimalPineappleR n` (`2 <= r <= n - 2`) indexes
   clique size `q*(n) = r + 1` (`3 <= q*(n) <= n - 1`, `PA(n, q*(n))`).
2. Equality is attained if and only if `G` is graph-isomorphic to a sublinear
   insider-clique pineapple `PA(n, r' + 1)` (Lean code `pineappleCode n r'`,
   `2 <= r' <= n - 2`, clique size `q = r' + 1`) with
   `r' ∈ {Nat.sqrt (2 * (n - 1)) - 1, Nat.sqrt (2 * (n - 1))}` attaining the
   same global maximum, consisting of an opaque insider clique `K_{r' + 1}`
   that traps undirected audit/gossip walks internally and delays reaching the
   `n - r' - 1` isolated peripheral witnesses under stationary degree weighting
   (even though every peripheral leaf still hits the universal hub in 1 hop in
   both `S_n` and `PA(n, q)`; allowing non-isomorphic ties between those two
   candidates at isolated orders such as `n = 21`, where `r' = 5` and `r' = 6`
   both attain `K = 21`). -/
theorem institutional_capture_ceiling_is_pineapple {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hH : IsConnectedThresholdHierarchy G) :
    graphK G ≤ graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ∧
    (graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤ graphK G ↔
      ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧
        (r' = Nat.sqrt (2 * (n - 1)) - 1 ∨ r' = Nat.sqrt (2 * (n - 1))) ∧
        graphK (thresholdGraph (pineappleCode n r')) =
          graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ∧
        Nonempty (G ≃g thresholdGraph (pineappleCode n r')) ∧
        (Finset.univ.filter (fun u : Fin (pineappleCode n r').length =>
          u.val < r' ∨ u.val = n - 1)).card = r' + 1 ∧
        (Finset.univ.filter (fun u : Fin (pineappleCode n r').length =>
          r' ≤ u.val ∧ u.val < n - 1)).card = n - r' - 1) := by
  obtain ⟨hle, hclass⟩ := breen_conjecture_3_13_relabeled_threshold_graphs hn G hH
  refine ⟨hle, ?_⟩
  constructor
  · intro hge
    obtain ⟨r', hr'2, hr'Lt, hcand, ⟨iso⟩⟩ := hclass hge
    have hKeq : graphK (thresholdGraph (pineappleCode n r')) =
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) := by
      have h1 := graphK_iso_invariant iso
      linarith
    have hadj := thresholdGraph_pineappleCode_adj n r' hr'2 hr'Lt
    exact ⟨r', hr'2, hr'Lt, hcand, hKeq, ⟨iso⟩, hadj.2.1.1, hadj.2.2.1.1⟩
  · rintro ⟨r', _, _, _, hKeq, ⟨iso⟩, _, _⟩
    have h1 := graphK_iso_invariant iso
    linarith

private theorem pineappleK_excess_over_star_bounds (n : ℕ) (hn : 4 ≤ n) :
    let t := n - 1
    let k := Nat.sqrt (2 * t)
    ((k : ℚ) / 2 - 9 / 4 <
      pineappleK (t : ℚ) (k : ℚ) - ((n : ℚ) - 3 / 2)) ∧
    (∀ r : ℕ, 2 ≤ r → r + 1 < n →
      pineappleK (t : ℚ) (r : ℚ) - ((n : ℚ) - 3 / 2) < (k : ℚ) / 2 - 1 / 3) := by
  dsimp only
  set t := n - 1
  set k := Nat.sqrt (2 * t)
  obtain ⟨hk2, hkLt, hksqLe, hksqLt⟩ := sqrt_two_t_bounds_w18 n hn
  have ht3 : 3 ≤ t := by omega
  have htCast : (t : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
  have htPos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  have hkPos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hk2)
  have hk2Q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
  have hksqLeQ : (k : ℚ) ^ 2 ≤ 2 * (t : ℚ) := by
    have h : ((k * k : ℕ) : ℚ) ≤ ((2 * t : ℕ) : ℚ) := by exact_mod_cast hksqLe
    push_cast at h
    linarith
  have hksqLtQ : 2 * (t : ℚ) < ((k : ℚ) + 1) ^ 2 := by
    have h : ((2 * t : ℕ) : ℚ) < (((k + 1) * (k + 1) : ℕ) : ℚ) := by exact_mod_cast hksqLt
    push_cast at h
    linarith
  constructor
  · unfold pineappleK
    have hnSub : (n : ℚ) - 3 / 2 = (t : ℚ) - 1 / 2 := by linarith
    rw [hnSub]
    set Dk : ℚ := 2 * (t : ℚ) + (k : ℚ) * ((k : ℚ) - 1)
    have hdenPos : (0 : ℚ) < Dk := by dsimp only [Dk]; nlinarith
    have hratio : (2 * (k : ℚ) + 1) / 4 < (t : ℚ) * (2 * (k : ℚ) + 1) / Dk := by
      have hgap : (t : ℚ) * (2 * (k : ℚ) + 1) / Dk - (2 * (k : ℚ) + 1) / 4 =
          (2 * (k : ℚ) + 1) * (2 * (t : ℚ) - (k : ℚ) ^ 2 + (k : ℚ)) / (4 * Dk) := by
        field_simp [ne_of_gt hdenPos]
        dsimp only [Dk]
        ring
      have hnumPos : (0 : ℚ) < (2 * (k : ℚ) + 1) * (2 * (t : ℚ) - (k : ℚ) ^ 2 + (k : ℚ)) := by
        have h1 : (0 : ℚ) < 2 * (k : ℚ) + 1 := by linarith
        have h2 : (0 : ℚ) < 2 * (t : ℚ) - (k : ℚ) ^ 2 + (k : ℚ) := by linarith
        exact mul_pos h1 h2
      have hden4 : (0 : ℚ) < 4 * Dk := by linarith
      have hpos := div_pos hnumPos hden4
      linarith
    have h2div : (0 : ℚ) < 2 / ((k : ℚ) + 1) := by positivity
    linarith
  · intro r hr2 _
    unfold pineappleK
    have hnSub : (n : ℚ) - 3 / 2 = (t : ℚ) - 1 / 2 := by linarith
    rw [hnSub]
    have hr2Q : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr2
    have hdenPos : (0 : ℚ) < 2 * (t : ℚ) + (r : ℚ) * ((r : ℚ) - 1) := by nlinarith
    have h2le : 2 / ((r : ℚ) + 1) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    set s : ℚ := (k : ℚ) + 1
    have hs3 : (3 : ℚ) ≤ s := by dsimp only [s]; linarith
    have hratioLt : (t : ℚ) * (2 * (r : ℚ) + 1) / (2 * (t : ℚ) + (r : ℚ) * ((r : ℚ) - 1)) <
        (s + 2) / 2 := by
      rw [div_lt_div_iff₀ hdenPos (by norm_num)]
      -- Want 2 * t * (2 * r + 1) < (s + 2) * (2 * t + r * (r - 1))
      -- i.e. 0 < 2 * t * (s + 1 - 2 * r) + (s + 2) * r * (r - 1)
      by_cases hsign : 0 ≤ s + 1 - 2 * (r : ℚ)
      · have h1 : (0 : ℚ) ≤ 2 * (t : ℚ) * (s + 1 - 2 * (r : ℚ)) := by positivity
        have h2 : (0 : ℚ) < (s + 2) * (r : ℚ) * ((r : ℚ) - 1) := by
          have : (0 : ℚ) < (r : ℚ) - 1 := by linarith
          positivity
        nlinarith
      · have hneg : s + 1 - 2 * (r : ℚ) < 0 := lt_of_not_ge hsign
        have hstep : s ^ 2 * (s + 1 - 2 * (r : ℚ)) < 2 * (t : ℚ) * (s + 1 - 2 * (r : ℚ)) := by
          nlinarith
        have hquad : 0 < s ^ 2 * (s + 1 - 2 * (r : ℚ)) + (s + 2) * (r : ℚ) * ((r : ℚ) - 1) := by
          set u : ℚ := (r : ℚ) - s
          have hident :
              4 * (s + 2) * (s ^ 2 * (s + 1 - 2 * (r : ℚ)) + (s + 2) * (r : ℚ) * ((r : ℚ) - 1)) =
                (2 * (s + 2) * u + (3 * s - 2)) ^ 2 + (8 * s ^ 3 - s ^ 2 - 4 * s - 4) := by
            dsimp only [u]; ring
          have hcub : 0 < 8 * s ^ 3 - s ^ 2 - 4 * s - 4 := by
            have : 8 * s ^ 3 - s ^ 2 - 4 * s - 4 =
                (s - 3) * (8 * s ^ 2 + 23 * s + 65) + 191 := by ring
            rw [this]
            have hsm3 : 0 ≤ s - 3 := by linarith
            have hq : 0 ≤ 8 * s ^ 2 + 23 * s + 65 := by positivity
            nlinarith
          have hprodPos : 0 < 4 * (s + 2) *
              (s ^ 2 * (s + 1 - 2 * (r : ℚ)) + (s + 2) * (r : ℚ) * ((r : ℚ) - 1)) := by
            rw [hident]
            have : 0 ≤ (2 * (s + 2) * u + (3 * s - 2)) ^ 2 := sq_nonneg _
            linarith
          have hfacPos : (0 : ℚ) < 4 * (s + 2) := by linarith
          nlinarith
        nlinarith
    have hsEq : (s + 2) / 2 = (k : ℚ) / 2 + 3 / 2 := by dsimp only [s]; ring
    linarith

/-- **Unbounded `Theta(sqrt(n))` Excess Capture Latency Band Theorem:**
Here `q*(n) = optimalPineappleR n + 1` (`2 <= optimalPineappleR n <= n - 2`,
Lean code `pineappleCode n (optimalPineappleR n)`).
1. For EVERY `n >= 4`, with `k = Nat.sqrt (2 * (n - 1))`, the excess
   `K(PA(n, q*(n))) - K(S_n)` satisfies the two-sided `Theta(sqrt(n))` band
   `k / 2 - 9 / 4 < K(PA(n, q*(n))) - K(S_n) < k / 2 - 1 / 3` (sharp in its
   `Theta(sqrt(n))` growth rate), and in particular
   `K(PA(n, q*(n))) - K(S_n) >= k / 2 - 5 / 2`.
2. For EVERY rational ceiling `M : ℚ`, there exists `n >= 4` such that the
   worst-case sublinear insider-clique pineapple `PA(n, q*(n))` exceeds BOTH
   `K(K_n)` and `K(S_n)` by strictly more than `M`. -/
theorem pineapple_capture_excess_grows_unbounded_sqrt :
    (∀ n : ℕ, 4 ≤ n →
      let k := Nat.sqrt (2 * (n - 1))
      (k : ℚ) / 2 - 9 / 4 <
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      (k : ℚ) / 2 - 5 / 2 ≤
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) <
        (k : ℚ) / 2 - 1 / 3) ∧
    (∀ M : ℚ, ∃ n : ℕ, 4 ≤ n ∧
      M < graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
        graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      M < graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
        graphK (thresholdGraph (twoRunCode 1 (n - 1)))) := by
  have hband : ∀ n : ℕ, 4 ≤ n →
      let k := Nat.sqrt (2 * (n - 1))
      (k : ℚ) / 2 - 9 / 4 <
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      (k : ℚ) / 2 - 5 / 2 ≤
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) ∧
      graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
          graphK (thresholdGraph (twoRunCode (n - 1) 1)) <
        (k : ℚ) / 2 - 1 / 3 := by
    intro n hn
    dsimp only
    set k := Nat.sqrt (2 * (n - 1))
    obtain ⟨hk2, hkLt, _, _⟩ := sqrt_two_t_bounds_w18 n hn
    obtain ⟨hopt2, hoptLt, _, _, hmax, _, _⟩ :=
      breen_conjecture_3_13_exact_optimal_pineapple_selector n hn
    have hKopt : graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) =
        pineappleK ((n - 1 : ℕ) : ℚ) (optimalPineappleR n : ℚ) :=
      (kemenyCode_pineapple_eq_pineappleK n (optimalPineappleR n) hopt2 hoptLt).2
    have hKk : graphK (thresholdGraph (pineappleCode n k)) =
        pineappleK ((n - 1 : ℕ) : ℚ) (k : ℚ) :=
      (kemenyCode_pineapple_eq_pineappleK n k hk2 hkLt).2
    have hS : graphK (thresholdGraph (twoRunCode (n - 1) 1)) = (n : ℚ) - 3 / 2 :=
      complete_quorum_star_and_pineapple_latency_ordering.2.1 n (by omega)
    have hgeK : graphK (thresholdGraph (pineappleCode n k)) ≤
        graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) :=
      hmax (pineappleCode n k) (valid_pineappleCode_w18 n k (by omega) (by omega)).2
        (valid_pineappleCode_w18 n k (by omega) (by omega)).1
    obtain ⟨hlo, hhi⟩ := pineappleK_excess_over_star_bounds n hn
    have hhiOpt := hhi (optimalPineappleR n) hopt2 hoptLt
    rw [hS]
    refine ⟨?_, ?_, ?_⟩
    · rw [hKk] at hgeK; linarith
    · rw [hKk] at hgeK; linarith
    · rw [hKopt]; exact hhiOpt
  refine ⟨hband, ?_⟩
  intro M
  obtain ⟨m0, hm0⟩ := exists_nat_gt (M + 3)
  let m : ℕ := max m0 2
  let n : ℕ := 2 * m * m + 1
  have hm2 : 2 ≤ m := le_max_right m0 2
  have hn4 : 4 ≤ n := by dsimp only [n]; nlinarith
  have h2t : 2 * (n - 1) = (2 * m) * (2 * m) := by dsimp only [n]; ring_nf; omega
  have hsqrt : Nat.sqrt (2 * (n - 1)) = 2 * m := by
    rw [h2t]
    exact nat_sqrt_eq_of_bounds_w18 ((2 * m) * (2 * m)) (2 * m) (le_refl _) (by nlinarith)
  have hlo := (hband n hn4).1
  rw [hsqrt] at hlo
  have hmGt : M + 3 < (m : ℚ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 2)
  have hMltS : M < graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) -
      graphK (thresholdGraph (twoRunCode (n - 1) 1)) := by
    have hcast : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
    rw [hcast] at hlo
    linarith
  have hKS := (complete_quorum_star_and_pineapple_latency_ordering.2.2.1 n (by omega)).2
  exact ⟨n, hn4, hMltS, by linarith⟩

/-- **Transfer Target `XFER.W18KSC.CAPTURE_BUDGET` (`.prices`):**
Combines the two-sided `Theta(sqrt(n))` pineapple capture excess band with
hitting-time budget exclusion (`KemenyTheorem38AndAllRunsElimination`): for every order `n >= 4`, every
starting node `u`, and every safeguarding/monitoring budget strictly below
`K(S_n) + (Nat.sqrt (2 * (n - 1))) / 2 - 9 / 4` (a fortiori strictly below the
pineapple capture ceiling `K(PA(n, q*(n)))` where
`q*(n) = optimalPineappleR n + 1`, Lean code
`pineappleCode n (optimalPineappleR n)`), at least one target node `v` has its
stationary-weighted cross-network hitting time `pi(v) * M(u, v)` strictly underfunded. -/
theorem institutional_capture_budget_floor_and_sqrt_excess (n : ℕ) (hn : 4 ≤ n)
    (u : Fin (pineappleCode n (optimalPineappleR n)).length)
    (E : BudgetedEnvelope (Fin (pineappleCode n (optimalPineappleR n)).length))
    (hshort : E.budget <
      ((graphK (thresholdGraph (twoRunCode (n - 1) 1)) +
        (Nat.sqrt (2 * (n - 1)) : ℚ) / 2 - 9 / 4 : ℚ) : ℝ)) :
    ∃ v : Fin (pineappleCode n (optimalPineappleR n)).length,
      E.allocation v <
        (graphStationary (thresholdGraph (pineappleCode n (optimalPineappleR n))) v *
          thresholdFirstHit (pineappleCode n (optimalPineappleR n)) u v : ℝ) := by
  have hval := (breen_conjecture_3_13_exact_optimal_pineapple_selector n hn).2.2.2.1
  have hlo := (pineapple_capture_excess_grows_unbounded_sqrt.1 n hn).1
  have hq : graphK (thresholdGraph (twoRunCode (n - 1) 1)) +
      (Nat.sqrt (2 * (n - 1)) : ℚ) / 2 - 9 / 4 <
      graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) := by linarith
  have hR : ((graphK (thresholdGraph (twoRunCode (n - 1) 1)) +
      (Nat.sqrt (2 * (n - 1)) : ℚ) / 2 - 9 / 4 : ℚ) : ℝ) <
      (graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) : ℝ) := by
    exact_mod_cast hq
  exact threshold_hitting_time_budget_exclusion (pineappleCode n (optimalPineappleR n)) hval u E
    (lt_trans hshort hR)

/-- Order-21 same-volume (`graphVolQ = 60`, 30 links) non-pineapple competitor
`0 1 0 0 1 1 0^14 1` (ones at positions `1, 4, 5, 20`, half-volume `30`). -/
def runs21_V60_alt : List (Bool × ℕ) :=
  [(true, 1), (false, 2), (true, 2), (false, 14), (true, 1)]

noncomputable def code21_V60_alt : List Bool :=
  false :: expandRuns runs21_V60_alt

private theorem expandRuns_append_w18 (rs₁ rs₂ : List (Bool × ℕ)) :
    expandRuns (rs₁ ++ rs₂) = expandRuns rs₁ ++ expandRuns rs₂ := by
  induction rs₁ with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨b, L⟩; simp [expandRuns, ih, List.append_assoc]

private theorem expandRuns_length_w18 (rs : List (Bool × ℕ)) :
    (expandRuns rs).length = runsLen rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨b, L⟩; simp [expandRuns, runsLen, ih]

private theorem valid_expandRuns_snoc_true_w18 (rs : List (Bool × ℕ)) (k : ℕ) :
    ValidThresholdCode (false :: expandRuns (rs ++ [(true, k + 1)])) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_cons, expandRuns_length_w18]
    have hlen : runsLen (rs ++ [(true, k + 1)]) = runsLen rs + (k + 1) := by
      induction rs with
      | nil => simp [runsLen]
      | cons p tl ih => rcases p with ⟨b, L⟩; simp [runsLen, ih]; omega
    omega
  · rw [expandRuns_append_w18]
    have hlast : (expandRuns [(true, k + 1)]).getLast? = some true := by
      simp only [expandRuns, List.append_nil]
      exact getLast?_replicate_pos_w18 (k + 1) true (by omega)
    have hne : expandRuns [(true, k + 1)] ≠ [] := by simp [expandRuns]
    rw [List.getLast?_cons_of_ne_nil (by simp [hne]), List.getLast?_append_of_ne_nil _ hne, hlast]

private theorem graphVolQ_threshold_eq_codeVolume_w18 (code : List Bool)
    (h : ValidThresholdCode code) :
    graphVolQ (thresholdGraph code) = (codeVolume code : ℚ) := by
  have h1 := (threshold_graph_volume_and_kemeny_bridge code h (fun _ => 0)).2.2.2.1
  have h2 := (threshold_graph_laplacian_dirichlet_and_volume code (fun _ => 0)).2.2.2
  have hR : (graphVolQ (thresholdGraph code) : ℝ) = ((codeVolume code : ℚ) : ℝ) := by
    calc (graphVolQ (thresholdGraph code) : ℝ)
        = ∑ i : Fin code.length, (thresholdWeightedGraph code).deg i := h1.symm
      _ = (codeVolume code : ℝ) := h2
      _ = ((codeVolume code : ℚ) : ℝ) := by norm_cast
  exact_mod_cast hR

/-- **Concrete Governance Benchmark at `n = 21` and Dual Fiber-Split Obstructions
(`XFER.W18KSC.VOL_READOUT`):**
At `n = 21` (where `q = r + 1`):
1. Two non-isomorphic pineapples, `PA(21, 6)` (`r = 5`, clique `K_6`, Lean code
   `pineappleCode 21 5`, 30 links, `graphVolQ = 60`) and `PA(21, 7)` (`r = 6`,
   clique `K_7`, Lean code `pineappleCode 21 6`, 35 links, `graphVolQ = 70`),
   tie at the global capture ceiling `graphK = 21` (exhibiting non-uniqueness
   at `n = 21`), strictly exceeding `K(S_21) = 39 / 2` and `K(K_21) = 400 / 21`.
2. Neither `(order, edge volume)` nor `(order, capture latency)` reads out the
   other (`no_readout_of_fiber_split`): `code21_V60_alt` matches `PA(21, 6)` on
   `(order, codeVolume) = (21, 60)` while falling strictly below `graphK = 21`,
   and `PA(21, 6)` vs `PA(21, 7)` match on `(order, graphK) = (21, 21)` while
   splitting `codeVolume = 60` vs `70`. -/
theorem edge_volume_cannot_readout_capture_ceiling_at_n21 :
    graphK (thresholdGraph (pineappleCode 21 5)) = 21 ∧
    graphK (thresholdGraph (pineappleCode 21 6)) = 21 ∧
    graphVolQ (thresholdGraph (pineappleCode 21 5)) = 60 ∧
    graphVolQ (thresholdGraph (pineappleCode 21 6)) = 70 ∧
    graphK (thresholdGraph (twoRunCode 20 1)) = 39 / 2 ∧
    graphK (thresholdGraph (twoRunCode 1 20)) = 400 / 21 ∧
    code21_V60_alt.length = 21 ∧
    graphVolQ (thresholdGraph code21_V60_alt) = 60 ∧
    graphK (thresholdGraph code21_V60_alt) < 21 ∧
    (¬ ∃ readout : ℕ × ℕ → Prop,
      ∀ code : List Bool, readout (code.length, codeVolume code) ↔
        graphK (thresholdGraph code) = 21) ∧
    (¬ ∃ readout : ℕ × ℚ → Prop,
      ∀ code : List Bool, readout (code.length, graphK (thresholdGraph code)) ↔
        codeVolume code = 60) := by
  obtain ⟨_, hK5, hK6, hV5, hV6, _, _⟩ := pineapple_global_maximizer_tie_at_n21
  have hS21 : graphK (thresholdGraph (twoRunCode 20 1)) = 39 / 2 := by
    have h := complete_quorum_star_and_pineapple_latency_ordering.2.1 21 (by omega)
    norm_num at h ⊢; exact h
  have hK21 : graphK (thresholdGraph (twoRunCode 1 20)) = 400 / 21 := by
    have h := (complete_quorum_star_and_pineapple_latency_ordering.1 21 (by omega)).1
    norm_num at h ⊢; exact h
  have hlenAlt : code21_V60_alt.length = 21 := by
    rw [code21_V60_alt, List.length_cons, expandRuns_length_w18]; rfl
  have hvalAlt : ValidThresholdCode code21_V60_alt :=
    valid_expandRuns_snoc_true_w18 [(true, 1), (false, 2), (true, 2), (false, 14)] 0
  have hvolAltN : codeVolume code21_V60_alt = 60 := by
    decide +kernel
  have hvolAlt : graphVolQ (thresholdGraph code21_V60_alt) = 60 := by
    rw [graphVolQ_threshold_eq_codeVolume_w18 _ hvalAlt, hvolAltN]
    norm_num
  have hKaltEq : graphK (thresholdGraph code21_V60_alt) = kemenyRuns runs21_V60_alt := by
    rw [graphK_thresholdGraph_eq_kemenyCode _ hvalAlt, code21_V60_alt, kemenyCode_expandRuns]
  have hKaltLt : graphK (thresholdGraph code21_V60_alt) < 21 := by
    rw [hKaltEq]
    norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs21_V60_alt]
  have hvol5N : codeVolume (pineappleCode 21 5) = 60 := by
    have hv := graphVolQ_threshold_eq_codeVolume_w18 _ (valid_pineappleCode_w18 21 5 (by omega) (by omega)).1
    rw [hV5] at hv
    exact_mod_cast hv.symm
  have hvol6N : codeVolume (pineappleCode 21 6) = 70 := by
    have hv := graphVolQ_threshold_eq_codeVolume_w18 _ (valid_pineappleCode_w18 21 6 (by omega) (by omega)).1
    rw [hV6] at hv
    exact_mod_cast hv.symm
  have hlen5 : (pineappleCode 21 5).length = 21 := (valid_pineappleCode_w18 21 5 (by omega) (by omega)).2
  have hlen6 : (pineappleCode 21 6).length = 21 := (valid_pineappleCode_w18 21 6 (by omega) (by omega)).2
  refine ⟨hK5, hK6, hV5, hV6, hS21, hK21, hlenAlt, hvolAlt, hKaltLt, ?_, ?_⟩
  · refine no_readout_of_fiber_split
      (observe := fun code : List Bool => (code.length, codeVolume code))
      (P := fun code => graphK (thresholdGraph code) = 21)
      (x := pineappleCode 21 5) (y := code21_V60_alt) ?_ hK5 (ne_of_lt hKaltLt)
    ext <;> simp [hlen5, hlenAlt, hvol5N, hvolAltN]
  · refine no_readout_of_fiber_split
      (observe := fun code : List Bool => (code.length, graphK (thresholdGraph code)))
      (P := fun code => codeVolume code = 60)
      (x := pineappleCode 21 5) (y := pineappleCode 21 6) ?_ hvol5N (by omega)
    ext <;> simp [hlen5, hlen6, hK5, hK6]

/-- **Concrete Governance Benchmark at `n = 28` (28-Community Covenant Federation Scale):**
Certifies exact `optimalPineappleR 28 = 7` (`r = 7`, clique `K_8`, `PA(28, 8)`,
Lean code `pineappleCode 28 7`, 20 hub-dependent degree-one peripheral leaves, 48 links)
versus the adjacent candidate `r = 6` (`PA(28, 7)`, clique `K_7`, Lean code
`pineappleCode 28 6`), exact latencies
`K(K_28) = 729 / 28 < K(S_28) = 53 / 2 < K(PA(28, 7)) = 797 / 28 < K(PA(28, 8)) = 911 / 32`,
exact excess gaps `K(PA(28, 8)) - K(S_28) = 63 / 32` and
`K(PA(28, 8)) - K(K_28) = 545 / 224`, and uniqueness of `PA(28, 8)` as the
global capture-latency maximizer up to isomorphism specifically at `n = 28`
(in contrast to the two-maximizer tie at `n = 21`). -/
theorem governance_benchmark_n28_federation_scale :
    optimalPineappleR 28 = 7 ∧
    graphK (thresholdGraph (pineappleCode 28 7)) = 911 / 32 ∧
    graphK (thresholdGraph (pineappleCode 28 6)) = 797 / 28 ∧
    graphK (thresholdGraph (twoRunCode 27 1)) = 53 / 2 ∧
    graphK (thresholdGraph (twoRunCode 1 27)) = 729 / 28 ∧
    graphVolQ (thresholdGraph (pineappleCode 28 7)) = 96 ∧
    graphK (thresholdGraph (pineappleCode 28 7)) -
      graphK (thresholdGraph (twoRunCode 27 1)) = 63 / 32 ∧
    graphK (thresholdGraph (pineappleCode 28 7)) -
      graphK (thresholdGraph (twoRunCode 1 27)) = 545 / 224 ∧
    (∀ code : List Bool, code.length = 28 → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ 911 / 32) ∧
    (∀ code : List Bool, code.length = 28 → ValidThresholdCode code →
      911 / 32 ≤ graphK (thresholdGraph code) →
      false :: code.tail = pineappleCode 28 7 ∧
      Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode 28 7))) := by
  have hsqrt54 : Nat.sqrt 54 = 7 := nat_sqrt_eq_of_bounds_w18 54 7 (by decide) (by decide)
  have hopt28 : optimalPineappleR 28 = 7 := by
    unfold optimalPineappleR
    dsimp only
    have h2t : 2 * (28 - 1) = 54 := rfl
    rw [h2t, hsqrt54]
    norm_num [pineappleK]
  have hK7 : graphK (thresholdGraph (pineappleCode 28 7)) = 911 / 32 := by
    rw [(kemenyCode_pineapple_eq_pineappleK 28 7 (by omega) (by omega)).2]
    norm_num [pineappleK]
  have hK6 : graphK (thresholdGraph (pineappleCode 28 6)) = 797 / 28 := by
    rw [(kemenyCode_pineapple_eq_pineappleK 28 6 (by omega) (by omega)).2]
    norm_num [pineappleK]
  have hS28 : graphK (thresholdGraph (twoRunCode 27 1)) = 53 / 2 := by
    have h := complete_quorum_star_and_pineapple_latency_ordering.2.1 28 (by omega)
    norm_num at h ⊢; exact h
  have hK28 : graphK (thresholdGraph (twoRunCode 1 27)) = 729 / 28 := by
    have h := (complete_quorum_star_and_pineapple_latency_ordering.1 28 (by omega)).1
    norm_num at h ⊢; exact h
  have hV7 : graphVolQ (thresholdGraph (pineappleCode 28 7)) = 96 := by
    rw [(thresholdGraph_pineappleCode_adj 28 7 (by omega) (by omega)).2.2.2]
    norm_num
  obtain ⟨_, _, _, _, hmax28, _, huniq28⟩ :=
    breen_conjecture_3_13_exact_optimal_pineapple_selector 28 (by omega)
  rw [hopt28, hK7] at hmax28
  have hne28 : Nat.sqrt (2 * (28 - 1)) = 2 ∨
      pineappleK ((28 - 1 : ℕ) : ℚ) ((Nat.sqrt (2 * (28 - 1)) - 1 : ℕ) : ℚ) ≠
        pineappleK ((28 - 1 : ℕ) : ℚ) (Nat.sqrt (2 * (28 - 1)) : ℚ) := by
    right
    have h2t : 2 * (28 - 1) = 54 := rfl
    rw [h2t, hsqrt54]
    norm_num [pineappleK]
  have huniq' := huniq28 hne28
  rw [hopt28, hK7] at huniq'
  refine ⟨hopt28, hK7, hK6, hS28, hK28, hV7, by rw [hK7, hS28]; norm_num,
    by rw [hK7, hK28]; norm_num, hmax28, huniq'⟩

/-! ## Part II. Kemeny Single-Bit Run-Interior Convexity, Quadratic Test, Asymptotic Gain, and `10^9` Flip -/

/-! ### Shared prefix-affinity telescoping lemma for `wholeCodeTeleSum` -/

/-- Linear slope of the prefix contribution of `wholeCodeTeleSum (S0 + t) (psPre ++ tail)`
when `tail.length = K >= 1` is fixed and `(tail.sum : ℚ) = s0 + t`. -/
def telePrefixSlope (K : ℕ) (s0 S0 : ℚ) : List ℕ → ℚ
  | [] => 0
  | x :: rest =>
    let k : ℚ := ((rest.length + K + 1 : ℕ) : ℚ)
    let cD : ℚ := (x : ℚ) + (rest.sum : ℚ) + s0 - k * (x : ℚ) - k * (k - 1) / 2
    (2 * (S0 - cD) / (k * (k - 1)) - 1) / ((x : ℚ) + k) + telePrefixSlope K s0 S0 rest

/-- Constant term of the prefix contribution of `wholeCodeTeleSum (S0 + t) (psPre ++ tail)`
when `tail.length = K >= 1` is fixed and `(tail.sum : ℚ) = s0 + t`. -/
def telePrefixConst (K : ℕ) (s0 S0 : ℚ) : List ℕ → ℚ
  | [] => 0
  | x :: rest =>
    let k : ℚ := ((rest.length + K + 1 : ℕ) : ℚ)
    let cD : ℚ := (x : ℚ) + (rest.sum : ℚ) + s0 - k * (x : ℚ) - k * (k - 1) / 2
    (2 * cD * (S0 - cD) / (k * (k - 1)) - S0) / ((x : ℚ) + k) + telePrefixConst K s0 S0 rest

private theorem wholeCodeTeleSum_prefix_affine_in_shift
    (psPre tail : List ℕ) (K : ℕ) (s0 S0 t : ℚ)
    (hK : 1 ≤ K) (hlen : tail.length = K) (hsum : (tail.sum : ℚ) = s0 + t) :
    wholeCodeTeleSum (S0 + t) (psPre ++ tail) =
      telePrefixSlope K s0 S0 psPre * t + telePrefixConst K s0 S0 psPre +
        wholeCodeTeleSum (S0 + t) tail := by
  induction psPre with
  | nil =>
    simp [telePrefixSlope, telePrefixConst]
  | cons x rest ih =>
    have hne : rest ++ tail ≠ [] := by
      intro h
      rcases List.append_eq_nil_iff.mp h with ⟨_, ht⟩
      subst ht; simp at hlen; omega
    cases htl : rest ++ tail with
    | nil => exact absurd htl hne
    | cons y ys =>
      rw [List.cons_append, htl]
      simp only [wholeCodeTeleSum, telePrefixSlope, telePrefixConst]
      rw [← htl, ih]
      have hlenEq : ((rest ++ tail).length + 1 : ℕ) = rest.length + K + 1 := by
        simp [hlen]
      have hsumEq : (((x :: (rest ++ tail)).sum : ℕ) : ℚ) =
          (x : ℚ) + (rest.sum : ℚ) + s0 + t := by
        simp only [List.sum_cons, List.sum_append, Nat.cast_add, hsum]
        ring
      rw [hlenEq, hsumEq]
      set k : ℚ := ((rest.length + K + 1 : ℕ) : ℚ)
      set cD : ℚ := (x : ℚ) + (rest.sum : ℚ) + s0 - k * (x : ℚ) - k * (k - 1) / 2
      have hD : (x : ℚ) + (rest.sum : ℚ) + s0 + t - k * (x : ℚ) - k * (k - 1) / 2 = cD + t := by
        dsimp only [cD]; ring
      have hSD : S0 + t - (cD + t) = S0 - cD := by ring
      rw [hD, hSD]
      ring

private theorem onePositionsFrom_length_w18 (idx : ℕ) (cs : List Bool) :
    (onePositionsFrom idx cs).length = cs.count true := by
  induction cs generalizing idx with
  | nil => simp [onePositionsFrom]
  | cons b rest ih => cases b <;> simp [onePositionsFrom, ih]

private theorem onePositionsFrom_append_w18 (idx : ℕ) (xs ys : List Bool) :
    onePositionsFrom idx (xs ++ ys) =
      onePositionsFrom idx xs ++ onePositionsFrom (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [onePositionsFrom]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [List.cons_append, onePositionsFrom, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      rw [ih (idx + 1), show idx + 1 + rest.length = idx + (rest.length + 1) by omega]
    | true =>
      simp only [List.cons_append, onePositionsFrom, ↓reduceIte, List.length_cons]
      rw [ih (idx + 1), show idx + 1 + rest.length = idx + (rest.length + 1) by omega]

private theorem onePositionsFrom_replicate_false_w18 (idx L : ℕ) :
    onePositionsFrom idx (List.replicate L false) = [] := by
  induction L generalizing idx with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, onePositionsFrom, ite_eq_right (by decide)]; exact ih (idx + 1)

private theorem onePositionsFrom_replicate_true_w18 (idx L : ℕ) :
    onePositionsFrom idx (List.replicate L true) = List.range' idx L := by
  induction L generalizing idx with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, onePositionsFrom, ite_eq_left rfl, List.range'_succ, ih]

private theorem range'_sum_q_w18 (j L : ℕ) :
    ((List.range' j L).sum : ℚ) = (L : ℚ) * (j : ℚ) + (L : ℚ) * ((L : ℚ) - 1) / 2 := by
  induction L generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.sum_cons, Nat.cast_add, ih (j + 1)]
    push_cast; ring

private theorem range'_split_right_w18 (j m : ℕ) :
    List.range' j (m + 1) = List.range' j m ++ [j + m] := by
  induction m generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, ih (j + 1), List.range'_succ, List.cons_append,
      show j + 1 + k = j + (k + 1) by omega]

private theorem wholeCodeTeleSum_range'_only (S : ℚ) (j m : ℕ) (hm : 1 ≤ m) :
    wholeCodeTeleSum S (List.range' j m) =
      -((m : ℚ) - 1) * S / ((j : ℚ) + (m : ℚ)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 m', range'_split_right_w18]
  have h := wholeCodeTeleSum_range'_append S j m' [j + m'] (by simp)
  dsimp only at h
  rw [h]
  simp only [List.length_singleton, List.sum_cons, List.sum_nil, add_zero, wholeCodeTeleSum,
    Nat.cast_one, sub_self, mul_zero, zero_div, sub_zero, add_zero]
  push_cast
  have hD0 : (j : ℚ) + (m' : ℚ) - 1 * ((j : ℚ) + (m' : ℚ)) = 0 := by ring
  rw [hD0]
  ring

private theorem excess_nonneg_of_onePositionsFrom (idx : ℕ) (suf : List Bool) :
    let ps := onePositionsFrom idx suf
    let r : ℚ := (ps.length : ℚ)
    0 ≤ (ps.sum : ℚ) - r * (idx : ℚ) - r * (r - 1) / 2 := by
  induction suf generalizing idx with
  | nil => simp [onePositionsFrom]
  | cons b tl ih =>
    dsimp only
    cases b with
    | false =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte]
      have hr : (0 : ℚ) ≤ ((onePositionsFrom (idx + 1) tl).length : ℚ) := by positivity
      have hidx1 : ((idx + 1 : ℕ) : ℚ) = (idx : ℚ) + 1 := by push_cast; ring
      rw [hidx1] at hih
      nlinarith
    | true =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [onePositionsFrom, ↓reduceIte, List.length_cons, List.sum_cons, Nat.cast_add,
        Nat.cast_one]
      have hidx1 : ((idx + 1 : ℕ) : ℚ) = (idx : ℚ) + 1 := by push_cast; ring
      rw [hidx1] at hih
      linarith

private theorem replicate_split_right_w18 (n : ℕ) (b : Bool) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

private theorem replicate_split_at_w18 (b : Bool) (a L : ℕ) (ha : a < L) :
    List.replicate L b = List.replicate a b ++ b :: List.replicate (L - 1 - a) b := by
  have hL : L = a + (1 + (L - 1 - a)) := by omega
  conv_lhs => rw [hL, List.replicate_add, List.replicate_add, List.replicate_one]
  simp

private theorem flipBitAt_split_w18 (pref suf : List Bool) (b : Bool) :
    flipBitAt (pref ++ b :: suf) pref.length = pref ++ (!b) :: suf := by
  unfold flipBitAt
  have htake : (pref ++ b :: suf).take pref.length = pref := List.take_left
  have hget : (pref ++ b :: suf)[pref.length]? = some b := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hdrop : (pref ++ b :: suf).drop (pref.length + 1) = suf := by
    have hlen : (pref ++ [b]).length = pref.length + 1 := by simp
    rw [show pref ++ b :: suf = (pref ++ [b]) ++ suf by simp, ← hlen, List.drop_left]
  rw [htake, hget, hdrop]; simp

private theorem valid_flipBitAt_oneDel (pref suf : List Bool) (L a : ℕ) (ha : a < L)
    (hsuf : suf.getLast? = some true ∨ (suf = [] ∧ a + 1 < L)) :
    let code := false :: (pref ++ List.replicate L true ++ suf)
    let j := pref.length + 1 + a
    ValidThresholdCode code ∧ ValidThresholdCode (flipBitAt code j) ∧
    (flipBitAt code j).length = code.length ∧
    flipBitAt code j =
      false :: (pref ++ List.replicate a true ++ false :: List.replicate (L - 1 - a) true ++ suf) := by
  dsimp only
  have hrep := replicate_split_at_w18 true a L ha
  have hsplit : false :: (pref ++ List.replicate L true ++ suf) =
      (false :: (pref ++ List.replicate a true)) ++ true :: (List.replicate (L - 1 - a) true ++ suf) := by
    rw [hrep]; simp [List.append_assoc]
  have hprefLen : (false :: (pref ++ List.replicate a true)).length = pref.length + 1 + a := by
    simp; omega
  have hflip : flipBitAt (false :: (pref ++ List.replicate L true ++ suf)) (pref.length + 1 + a) =
      false :: (pref ++ List.replicate a true ++ false :: List.replicate (L - 1 - a) true ++ suf) := by
    rw [hsplit, ← hprefLen, flipBitAt_split_w18]
    simp [List.append_assoc]
  have hlenEq : (flipBitAt (false :: (pref ++ List.replicate L true ++ suf)) (pref.length + 1 + a)).length =
      (false :: (pref ++ List.replicate L true ++ suf)).length := by
    rw [hflip]; simp; omega
  have hvalOrig : ValidThresholdCode (false :: (pref ++ List.replicate L true ++ suf)) := by
    refine ⟨by simp; omega, ?_⟩
    rcases hsuf with hlast | ⟨rfl, _⟩
    · have hne : suf ≠ [] := by intro h; subst h; simp at hlast
      rw [List.getLast?_cons_of_ne_nil (by simp [hne]), List.getLast?_append_of_ne_nil _ hne, hlast]
    · rw [List.append_nil, List.getLast?_cons_of_ne_nil (by simp; omega),
        List.getLast?_append_of_ne_nil _ (by simp; omega)]
      exact getLast?_replicate_pos_w18 L true (by omega)
  have hvalFlip : ValidThresholdCode (flipBitAt (false :: (pref ++ List.replicate L true ++ suf))
      (pref.length + 1 + a)) := by
    rw [hflip]
    refine ⟨by simp; omega, ?_⟩
    rcases hsuf with hlast | ⟨rfl, hlt⟩
    · have hne : suf ≠ [] := by intro h; subst h; simp at hlast
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ hne, hlast]
    · rw [List.append_nil]
      have hne : List.replicate (L - 1 - a) true ≠ [] := by simp; omega
      rw [List.getLast?_cons_of_ne_nil (by simp),
        List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_cons_of_ne_nil hne]
      exact getLast?_replicate_pos_w18 (L - 1 - a) true (by omega)
  exact ⟨hvalOrig, hvalFlip, hlenEq, hflip⟩

/-- **Part II.1: Exact `1`-Deletion Run-Interior Strict Convexity (`XFER.W18KSC.DEL_CONVEX`):**
For any creation code `code = false :: (pref ++ List.replicate L true ++ suf)`
with a `1`-run of length `L` starting at 1-based position `p = pref.length + 1`
and `k = L + suf.count true` ones remaining at `p`:
1. With `P = (onePositionsFrom 1 pref).sum`, `s = (List.range' p L).sum + (onePositionsFrom (p + L) suf).sum`,
   `S = P + s`, `D = s - k * p - k * (k - 1) / 2 >= 0`, and
   `U = P + (k - 1) * p + (k - 1) * (k - 2) / 2 > 0`:
   there exist constants `A, B : ℚ` completely independent of the deleted index
   `j = p + a` such that for EVERY admissible deletion `a < L` with
   `m = p + k - 1 - j >= 1`,
   `(S - j) * (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) = A + B * m + (1 / (p + k - 1) - 1 / (p + k)) * (m^2 + 2 * D * U / m)`.
2. For ANY three admissible positions `a₁ < a < a₂` in the `1`-run, the chord
   gap is strictly positive via `rational_convex_chord_gap_identity`, so if
   deleting bit `p + a` improves (or even ties) `graphK`, at least one of
   `p + a₁` or `p + a₂` STRICTLY increases `graphK`.
3. **Run-Endpoint Sufficiency:** if ANY admissible deletion inside the `1`-run
   strictly increases `graphK`, then at least one of the two admissible run
   endpoints (`p` or `p + L - 1` for a non-terminal run; `p` or `p + L - 2` for
   a terminal run with `L >= 2`) strictly increases `graphK`. -/
theorem one_deletion_run_interior_strict_convexity
    (pref suf : List Bool) (L : ℕ) (hL : 1 ≤ L)
    (hsufValid : suf.getLast? = some true ∨ (suf = [] ∧ 2 ≤ L)) :
    let code := false :: (pref ++ List.replicate L true ++ suf)
    let p := pref.length + 1
    let r := suf.count true
    let k := L + r
    let psPre := onePositionsFrom 1 pref
    let psSuf := onePositionsFrom (p + L) suf
    let P : ℚ := (psPre.sum : ℚ)
    let s : ℚ := ((List.range' p L).sum : ℚ) + (psSuf.sum : ℚ)
    let S : ℚ := P + s
    let D : ℚ := s - (k : ℚ) * (p : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / 2
    let U : ℚ := P + ((k : ℚ) - 1) * (p : ℚ) + ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2
    let jMax := if suf = [] then p + L - 2 else p + L - 1
    0 ≤ D ∧ 0 < U ∧
    (∃ A B : ℚ, ∀ a : ℕ, a < L → (suf = [] → a + 1 < L) →
      let j := p + a
      let m : ℚ := (p : ℚ) + (k : ℚ) - 1 - (j : ℚ)
      0 < m ∧ 0 < S - (j : ℚ) ∧
      (S - (j : ℚ)) *
          (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        A + B * m + (1 / ((p : ℚ) + (k : ℚ) - 1) - 1 / ((p : ℚ) + (k : ℚ))) *
          (m ^ 2 + 2 * D * U / m)) ∧
    (∀ a₁ a a₂ : ℕ, a₁ < a → a < a₂ → a₂ < L → (suf = [] → a₂ + 1 < L) →
      graphK (thresholdGraph code) ≤ graphK (thresholdGraph (flipBitAt code (p + a))) →
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a₁))) ∨
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a₂)))) ∧
    ((∃ a : ℕ, a < L ∧ (suf = [] → a + 1 < L) ∧
        graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a)))) →
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code p)) ∨
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code jMax))) := by
  dsimp only
  set code := false :: (pref ++ List.replicate L true ++ suf)
  set p := pref.length + 1
  set r := suf.count true
  set k := L + r
  set psPre := onePositionsFrom 1 pref
  set psSuf := onePositionsFrom (p + L) suf
  set P : ℚ := (psPre.sum : ℚ)
  set s : ℚ := ((List.range' p L).sum : ℚ) + (psSuf.sum : ℚ)
  set S : ℚ := P + s
  set D : ℚ := s - (k : ℚ) * (p : ℚ) - (k : ℚ) * ((k : ℚ) - 1) / 2
  set U : ℚ := P + ((k : ℚ) - 1) * (p : ℚ) + ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2
  set jMax := if suf = [] then p + L - 2 else p + L - 1
  have hrNe : suf = [] ∨ 1 ≤ r := by
    rcases hsufValid with hlast | ⟨rfl, _⟩
    · right
      have hmem : true ∈ suf := List.mem_of_getLast? hlast
      exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem)
    · left; rfl
  have hk2 : 2 ≤ k := by
    rcases hsufValid with hlast | ⟨rfl, hL2⟩
    · have hmem : true ∈ suf := List.mem_of_getLast? hlast
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem)
      omega
    · omega
  have hp1 : 1 ≤ p := by omega
  have hpsSufLen : psSuf.length = r := onePositionsFrom_length_w18 (p + L) suf
  have hDeq : D = (psSuf.sum : ℚ) - (r : ℚ) * ((p + L : ℕ) : ℚ) - (r : ℚ) * ((r : ℚ) - 1) / 2 := by
    dsimp only [D, s, k]
    rw [range'_sum_q_w18]
    push_cast; ring
  have hDnonneg : 0 ≤ D := by
    rw [hDeq]
    have hex := excess_nonneg_of_onePositionsFrom (p + L) suf
    dsimp only at hex
    rwa [hpsSufLen] at hex
  have hUpos : 0 < U := by
    dsimp only [U]
    have hP0 : (0 : ℚ) ≤ P := by positivity
    have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp1
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    nlinarith
  have hpk1Pos : (0 : ℚ) < (p : ℚ) + (k : ℚ) - 1 := by
    have hpQ : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp1
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  have hpkPos : (0 : ℚ) < (p : ℚ) + (k : ℚ) := by linarith
  have hk1Pos : (0 : ℚ) < (k : ℚ) - 1 := by
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
    linarith
  -- Construct explicit constants A and B independent of j
  set R_del : ℚ := ((psPre.length + (k - 1) : ℕ) : ℚ)
  set s0_del : ℚ := s - ((p : ℚ) + (k : ℚ) - 1)
  set S0_del : ℚ := U + D
  set pSlope : ℚ := telePrefixSlope (k - 1) s0_del S0_del psPre
  set pConst : ℚ := telePrefixConst (k - 1) s0_del S0_del psPre
  set sSlope : ℚ := wholeCodeTeleSlope psSuf
  set sConst : ℚ := wholeCodeTeleConst psSuf
  set K0 : ℚ := graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ)
  -- Right-segment affine terms depend on whether r = 0 or r >= 1 (independent of j)
  set rightA : ℚ :=
    if r = 0 then (U + D) / ((p : ℚ) + (k : ℚ))
    else (2 * D * U / (r : ℚ) - 2 * D + (r : ℚ) * (U + D)) / ((p : ℚ) + (k : ℚ))
  set rightB : ℚ :=
    if r = 0 then (1 - (U + D)) / ((p : ℚ) + (k : ℚ))
    else (2 * D / (r : ℚ) - (U + D) + (r : ℚ)) / ((p : ℚ) + (k : ℚ))
  set A_del : ℚ :=
    -(U + D) / 2 + R_del * (R_del - 1) / 4 + pConst + sSlope * (U + D) + sConst -
      K0 * (U + D) +
    (2 * U - 2 * D * U / ((k : ℚ) - 1) - ((k : ℚ) - 1) * (U + D)) / ((p : ℚ) + (k : ℚ) - 1) +
    rightA
  set B_del : ℚ :=
    -1 / 2 + pSlope + sSlope - K0 +
    (-2 * U / ((k : ℚ) - 1) + (U + D) - ((k : ℚ) - 1)) / ((p : ℚ) + (k : ℚ) - 1) +
    rightB
  have hformula : ∀ a : ℕ, a < L → (suf = [] → a + 1 < L) →
      let j := p + a
      let m : ℚ := (p : ℚ) + (k : ℚ) - 1 - (j : ℚ)
      0 < m ∧ 0 < S - (j : ℚ) ∧
      (S - (j : ℚ)) *
          (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        A_del + B_del * m + (1 / ((p : ℚ) + (k : ℚ) - 1) - 1 / ((p : ℚ) + (k : ℚ))) *
          (m ^ 2 + 2 * D * U / m) := by
    intro a haL haTerm
    dsimp only
    set j := p + a
    set b := L - 1 - a
    set mN := b + r
    have hmNpos : 1 ≤ mN := by
      rcases hrNe with hsufNil | hr1
      · have := haTerm hsufNil; omega
      · omega
    have hmEq : (p : ℚ) + (k : ℚ) - 1 - (j : ℚ) = (mN : ℚ) := by
      dsimp only [mN, b, j, k]
      have h1 : a + 1 ≤ L := by omega
      have hsub : ((L - 1 - a : ℕ) : ℚ) = (L : ℚ) - 1 - (a : ℚ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
      push_cast [hsub]; ring
    have hmPos : (0 : ℚ) < (mN : ℚ) := by exact_mod_cast hmNpos
    have hUDm : U + D + (mN : ℚ) = S - (j : ℚ) := by
      dsimp only [U, D, S]
      rw [← hmEq]
      ring
    have hSjPos : 0 < S - (j : ℚ) := by linarith
    refine ⟨by rw [hmEq]; exact hmPos, hSjPos, ?_⟩
    have hsufCond : suf.getLast? = some true ∨ (suf = [] ∧ a + 1 < L) := by
      rcases hsufValid with hlast | ⟨hsufNil, _⟩
      · exact Or.inl hlast
      · exact Or.inr ⟨hsufNil, haTerm hsufNil⟩
    obtain ⟨hvalOrig, hvalFlip, hlenFlip, hflipEq⟩ := valid_flipBitAt_oneDel pref suf L a haL hsufCond
    obtain ⟨_, _, hteleFlip⟩ := whole_code_telescoping_identity (flipBitAt code j) hvalFlip
    rw [← graphK_thresholdGraph_eq_kemenyCode _ hvalFlip] at hteleFlip
    have hpsFlip : onePositionsFrom 1 (flipBitAt code j).tail =
        psPre ++ (List.range' p a ++ (List.range' (j + 1) b ++ psSuf)) := by
      rw [hflipEq, List.tail_cons]
      simp only [List.append_assoc, onePositionsFrom_append_w18, onePositionsFrom_replicate_true_w18,
        onePositionsFrom, Bool.false_eq_true, ↓reduceIte, List.length_replicate, List.length_cons]
      have h1 : 1 + pref.length = p := by omega
      have h2 : p + a + 1 = j + 1 := by omega
      have h3 : p + a + (L - 1 - a + 1) = p + L := by omega
      rw [h1, h2, h3]
    set psRight := List.range' (j + 1) b ++ psSuf
    set psTail := List.range' p a ++ psRight
    have hpsRightLen : psRight.length = mN := by
      dsimp only [psRight, mN]; simp [hpsSufLen]
    have hpsTailLen : psTail.length = k - 1 := by
      dsimp only [psTail]; simp [hpsRightLen]; omega
    have hpsFlipLen : (onePositionsFrom 1 (flipBitAt code j).tail).length = psPre.length + (k - 1) := by
      rw [hpsFlip, List.length_append, hpsTailLen]
    have hpsSufSum : (psSuf.sum : ℚ) =
        D + (r : ℚ) * ((p + L : ℕ) : ℚ) + (r : ℚ) * ((r : ℚ) - 1) / 2 := by
      rw [hDeq]; ring
    have hpsRightSum : (psRight.sum : ℚ) =
        D + (mN : ℚ) + (mN : ℚ) * ((p + a : ℕ) : ℚ) + (mN : ℚ) * ((mN : ℚ) - 1) / 2 := by
      dsimp only [psRight]
      rw [List.sum_append, Nat.cast_add, range'_sum_q_w18, hpsSufSum]
      have hbEq : (b : ℚ) = (mN : ℚ) - (r : ℚ) := by
        have : mN = b + r := rfl
        have hq : (mN : ℚ) = (b : ℚ) + (r : ℚ) := by exact_mod_cast this
        linarith
      have hL_eq : (L : ℚ) = (a : ℚ) + 1 + (b : ℚ) := by
        have : L = a + 1 + b := by omega
        exact_mod_cast this
      dsimp only [j]
      push_cast
      rw [hL_eq, hbEq]
      ring
    have hpsTailSum : (psTail.sum : ℚ) = s0_del + (mN : ℚ) := by
      dsimp only [psTail, s0_del, s]
      rw [List.sum_append, Nat.cast_add, range'_sum_q_w18, range'_sum_q_w18, hpsRightSum, hpsSufSum]
      have hmCast : (mN : ℚ) = (k : ℚ) - 1 - (a : ℚ) := by
        dsimp only [j] at hmEq; push_cast at hmEq; linarith
      have hkCast : (k : ℚ) = (L : ℚ) + (r : ℚ) := by dsimp only [k]; push_cast; ring
      push_cast
      rw [hmCast, hkCast]
      ring
    have hSflipEq : ((onePositionsFrom 1 (flipBitAt code j).tail).sum : ℚ) = S - (j : ℚ) := by
      rw [hpsFlip, List.sum_append, Nat.cast_add, hpsTailSum]
      dsimp only [P, s0_del, S]
      rw [← hmEq]; ring
    have hSflipUDm : ((onePositionsFrom 1 (flipBitAt code j).tail).sum : ℚ) = S0_del + (mN : ℚ) := by
      rw [hSflipEq, ← hUDm]
    have hlenFlipCast : (((flipBitAt code j).length - 1 : ℕ) : ℚ) = ((code.length - 1 : ℕ) : ℚ) := by
      rw [hlenFlip]
    rw [hSflipEq, hlenFlipCast, hpsFlipLen] at hteleFlip
    have hSub : (S - (j : ℚ)) *
        (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        (S - (j : ℚ)) * (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ)) -
          K0 * (S - (j : ℚ)) := by
      dsimp only [K0]; ring
    rw [hSub, hteleFlip, hpsFlip]
    -- Apply shared prefix-affinity lemma
    have hprefAff := wholeCodeTeleSum_prefix_affine_in_shift psPre psTail (k - 1) s0_del S0_del (mN : ℚ)
      (by omega) hpsTailLen hpsTailSum
    have hSrew : S - (j : ℚ) = S0_del + (mN : ℚ) := hUDm.symm
    rw [hSrew, hprefAff]
    -- Apply wholeCodeTeleSum_range'_append to left segment List.range' p a ++ psRight
    have hleft := wholeCodeTeleSum_range'_append (S0_del + (mN : ℚ)) p a psRight (by rw [hpsRightLen]; exact hmNpos)
    dsimp only at hleft
    rw [hleft, hpsRightLen, hpsRightSum]
    have halm : a + mN = k - 1 := by omega
    have hD1 : D + (mN : ℚ) + (mN : ℚ) * ((p + a : ℕ) : ℚ) + (mN : ℚ) * ((mN : ℚ) - 1) / 2 -
        (mN : ℚ) * ((p + a : ℕ) : ℚ) - (mN : ℚ) * ((mN : ℚ) - 1) / 2 = D + (mN : ℚ) := by ring
    rw [halm, hD1]
    have hcastK1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub (by omega)
    have hcastA : (a : ℚ) = (k : ℚ) - 1 - (mN : ℚ) := by
      dsimp only [j] at hmEq; push_cast at hmEq; linarith
    -- Evaluate right segment wholeCodeTeleSum (S0_del + mN) psRight
    have hright : wholeCodeTeleSum (S0_del + (mN : ℚ)) psRight =
        rightA + rightB * (mN : ℚ) -
          (1 / ((p : ℚ) + (k : ℚ))) * ((mN : ℚ) ^ 2 + 2 * D * U / (mN : ℚ)) +
          (sSlope * (S0_del + (mN : ℚ)) + sConst) := by
      by_cases hr0 : r = 0
      · have hpsSufNil : psSuf = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hDzero : D = 0 := by
          rw [hDeq, hpsSufNil, hr0]; simp
        have hsSlope0 : sSlope = 0 := by dsimp only [sSlope]; rw [hpsSufNil]; rfl
        have hsConst0 : sConst = 0 := by dsimp only [sConst]; rw [hpsSufNil]; rfl
        have hbEqM : b = mN := by omega
        have hpsRightEq : psRight = List.range' (j + 1) mN := by
          dsimp only [psRight]; rw [hpsSufNil, List.append_nil, hbEqM]
        rw [hpsRightEq, wholeCodeTeleSum_range'_only (S0_del + (mN : ℚ)) (j + 1) mN hmNpos]
        have hjm : ((j + 1 : ℕ) : ℚ) + (mN : ℚ) = (p : ℚ) + (k : ℚ) := by
          push_cast; linarith [hmEq]
        rw [hjm, hsSlope0, hsConst0, hDzero]
        dsimp only [rightA, rightB, S0_del]
        simp only [hr0, ↓reduceIte]
        rw [hDzero]
        field_simp [ne_of_gt hpkPos, ne_of_gt hmPos]
        ring
      · have hr1 : 1 ≤ r := by omega
        have hrPos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr1
        have hrt := wholeCodeTeleSum_range'_append (S0_del + (mN : ℚ)) (j + 1) b psSuf
          (by rw [hpsSufLen]; exact hr1)
        dsimp only at hrt
        rw [hrt, hpsSufLen, hpsSufSum, wholeCodeTeleSum_affine (S0_del + (mN : ℚ)) psSuf]
        have hidxR : j + 1 + b = p + L := by omega
        have hbm : b + r = mN := rfl
        rw [hidxR, hbm]
        have hD2 : D + (r : ℚ) * ((p + L : ℕ) : ℚ) + (r : ℚ) * ((r : ℚ) - 1) / 2 -
            (r : ℚ) * ((p + L : ℕ) : ℚ) - (r : ℚ) * ((r : ℚ) - 1) / 2 = D := by ring
        have hjm : ((j + 1 : ℕ) : ℚ) + (mN : ℚ) = (p : ℚ) + (k : ℚ) := by
          push_cast; linarith [hmEq]
        have hbCast : (b : ℚ) = (mN : ℚ) - (r : ℚ) := by
          have hq : (mN : ℚ) = (b : ℚ) + (r : ℚ) := by exact_mod_cast hbm.symm
          linarith
        rw [hD2, hjm, hbCast]
        dsimp only [rightA, rightB, S0_del, sSlope, sConst]
        simp only [hr0, ↓reduceIte]
        field_simp [ne_of_gt hpkPos, ne_of_gt hmPos, ne_of_gt hrPos]
        ring
    rw [hright, hmEq, hcastK1, hcastA]
    dsimp only [A_del, B_del, S0_del, R_del]
    have hden1 : (p : ℚ) + ((k : ℚ) - 1) = (p : ℚ) + (k : ℚ) - 1 := by ring
    rw [hden1]
    field_simp [ne_of_gt hpk1Pos, ne_of_gt hpkPos, ne_of_gt hmPos, ne_of_gt hk1Pos]
    ring
  have hchord : ∀ a₁ a a₂ : ℕ, a₁ < a → a < a₂ → a₂ < L → (suf = [] → a₂ + 1 < L) →
      graphK (thresholdGraph code) ≤ graphK (thresholdGraph (flipBitAt code (p + a))) →
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a₁))) ∨
      graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a₂))) := by
    intro a₁ a a₂ h1 h2 ha₂ ha₂Term hge
    obtain ⟨hm₁Pos, hS₁Pos, hF₁⟩ := hformula a₁ (by omega) (fun h => by have := ha₂Term h; omega)
    obtain ⟨hmPos, hSPos, hF⟩ := hformula a (by omega) (fun h => by have := ha₂Term h; omega)
    obtain ⟨hm₂Pos, hS₂Pos, hF₂⟩ := hformula a₂ ha₂ ha₂Term
    set m₁ : ℚ := (p : ℚ) + (k : ℚ) - 1 - ((p + a₁ : ℕ) : ℚ)
    set m : ℚ := (p : ℚ) + (k : ℚ) - 1 - ((p + a : ℕ) : ℚ)
    set m₂ : ℚ := (p : ℚ) + (k : ℚ) - 1 - ((p + a₂ : ℕ) : ℚ)
    have hm₂lt : m₂ < m := by
      dsimp only [m₂, m]; push_cast
      have : (a : ℚ) < (a₂ : ℚ) := by exact_mod_cast h2
      linarith
    have hmlt₁ : m < m₁ := by
      dsimp only [m, m₁]; push_cast
      have : (a₁ : ℚ) < (a : ℚ) := by exact_mod_cast h1
      linarith
    have hdiffPos : 0 < m₁ - m₂ := by linarith
    set C : ℚ := 1 / ((p : ℚ) + (k : ℚ) - 1) - 1 / ((p : ℚ) + (k : ℚ))
    have hCpos : 0 < C := by
      dsimp only [C]
      have heq : 1 / ((p : ℚ) + (k : ℚ) - 1) - 1 / ((p : ℚ) + (k : ℚ)) =
          1 / (((p : ℚ) + (k : ℚ) - 1) * ((p : ℚ) + (k : ℚ))) := by
        field_simp [ne_of_gt hpk1Pos, ne_of_gt hpkPos]; ring
      rw [heq]; positivity
    have hgap := rational_convex_chord_gap_identity A_del B_del C 1 (2 * D * U) m₂ m m₁
      (ne_of_gt hm₂Pos) (ne_of_gt hmPos) (ne_of_gt hm₁Pos) (ne_of_gt hdiffPos)
    dsimp only at hgap
    simp only [one_mul] at hgap
    have hgapPos : 0 < C * (m - m₂) * (m₁ - m) * (1 + 2 * D * U / (m₂ * m * m₁)) := by
      have h1' : 0 < m - m₂ := by linarith
      have h2' : 0 < m₁ - m := by linarith
      have h3' : 0 ≤ 2 * D * U / (m₂ * m * m₁) := by positivity
      have h4' : 0 < 1 + 2 * D * U / (m₂ * m * m₁) := by linarith
      positivity
    set g₁ : ℚ := (S - ((p + a₁ : ℕ) : ℚ)) *
      (graphK (thresholdGraph (flipBitAt code (p + a₁))) - graphK (thresholdGraph code))
    set g : ℚ := (S - ((p + a : ℕ) : ℚ)) *
      (graphK (thresholdGraph (flipBitAt code (p + a))) - graphK (thresholdGraph code))
    set g₂ : ℚ := (S - ((p + a₂ : ℕ) : ℚ)) *
      (graphK (thresholdGraph (flipBitAt code (p + a₂))) - graphK (thresholdGraph code))
    have hgNonneg : 0 ≤ g := mul_nonneg hSPos.le (sub_nonneg.mpr hge)
    have hcombPos : 0 < ((m₁ - m) * g₂ + (m - m₂) * g₁) / (m₁ - m₂) := by
      rw [← hF₁, ← hF, ← hF₂] at hgap
      linarith
    have hnumPos : 0 < (m₁ - m) * g₂ + (m - m₂) * g₁ := by
      exact (div_pos_iff_of_pos_right hdiffPos).mp hcombPos
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hle₁, hle₂⟩
    have hg₁le : g₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS₁Pos.le (sub_nonpos.mpr hle₁)
    have hg₂le : g₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hS₂Pos.le (sub_nonpos.mpr hle₂)
    have h1' : (m₁ - m) * g₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hg₂le
    have h2' : (m - m₂) * g₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hg₁le
    linarith
  refine ⟨hDnonneg, hUpos, ⟨A_del, B_del, hformula⟩, hchord, ?_⟩
  rintro ⟨a, haL, haTerm, hlt⟩
  set aMax := if suf = [] then L - 2 else L - 1
  have haMaxLe : a ≤ aMax := by
    dsimp only [aMax]
    split_ifs with hs
    · have := haTerm hs; omega
    · omega
  have hjMaxEq : p + aMax = jMax := by
    dsimp only [aMax, jMax]
    split_ifs with hs
    · rcases hsufValid with hlast | ⟨_, hL2⟩
      · subst hs; simp at hlast
      · omega
    · omega
  rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | haPos
  · exact Or.inl (by simpa using hlt)
  · rcases eq_or_lt_of_le haMaxLe with rfl | haLtMax
    · exact Or.inr (by rwa [← hjMaxEq])
    · have haMaxL : aMax < L := by
        dsimp only [aMax]; split_ifs with hs
        · rcases hsufValid with hlast | ⟨_, hL2⟩
          · subst hs; simp at hlast
          · omega
        · omega
      have haMaxTerm : suf = [] → aMax + 1 < L := by
        intro hs
        dsimp only [aMax]; simp only [hs, ↓reduceIte]
        rcases hsufValid with hlast | ⟨_, hL2⟩
        · subst hs; simp at hlast
        · omega
      have hres := hchord 0 a aMax haPos haLtMax haMaxL haMaxTerm hlt.le
      rw [Nat.add_zero, hjMaxEq] at hres
      exact hres

/-! ### Part II.2: Exact `0`-Insertion Degree-<=2 Quadratic Sign Test (`<= 4` Points per Run) -/

/-- The `<= 4`-point discrete test set for maximizing `c₂ * x^2 + c₁ * x + c₀`
over integer positions `j ∈ [a, b]`: `{a, b}` when convex/linear (`0 <= c₂`),
and `{a, b}` plus clamped `⌊v⌋` and `⌊v⌋ + 1` for the vertex
`v = -c₁ / (2 * c₂)` when strictly concave (`c₂ < 0`) (using `⌊v⌋` and
`⌊v⌋ + 1` rather than floor and ceiling, which coincide at integer vertices). -/
def quadTestPoints (c₂ c₁ : ℚ) (a b : ℕ) : Finset ℕ :=
  if c₂ < 0 then
    let v : ℚ := -c₁ / (2 * c₂)
    {a, b, max a (min b (⌊v⌋).toNat), max a (min b (⌊v⌋ + 1).toNat)}
  else
    {a, b}

/-- **Universal Discrete Quadratic Sign Test (`<= 4` Points per Interval):**
For every quadratic `P(x) = c₂ * x^2 + c₁ * x + c₀` on an integer interval
`a <= b`:
1. `(quadTestPoints c₂ c₁ a b).card <= 4` (and `<= 2` whenever `0 <= c₂`).
2. Every `u ∈ quadTestPoints c₂ c₁ a b` lies inside `[a, b]`.
3. For every `j ∈ [a, b]`, there exists `u ∈ quadTestPoints c₂ c₁ a b` with
   `P j <= P u` (so `P j > 0` for some `j ∈ [a, b]` iff `P u > 0` for some
   `u ∈ quadTestPoints c₂ c₁ a b`). -/
theorem discrete_quadratic_max_at_four_points (c₂ c₁ c₀ : ℚ) (a b : ℕ) (hab : a ≤ b) :
    let P : ℚ → ℚ := fun x => c₂ * x ^ 2 + c₁ * x + c₀
    (quadTestPoints c₂ c₁ a b).card ≤ 4 ∧
    (0 ≤ c₂ → (quadTestPoints c₂ c₁ a b).card ≤ 2) ∧
    (∀ u ∈ quadTestPoints c₂ c₁ a b, a ≤ u ∧ u ≤ b) ∧
    (∀ j : ℕ, a ≤ j → j ≤ b → ∃ u ∈ quadTestPoints c₂ c₁ a b, P (j : ℚ) ≤ P (u : ℚ)) := by
  dsimp only
  set P : ℚ → ℚ := fun x => c₂ * x ^ 2 + c₁ * x + c₀
  have hcard4 : (quadTestPoints c₂ c₁ a b).card ≤ 4 := by
    unfold quadTestPoints
    split_ifs
    · exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
          (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)) 1)
    · exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hcard2 : 0 ≤ c₂ → (quadTestPoints c₂ c₁ a b).card ≤ 2 := by
    intro hc
    unfold quadTestPoints
    simp only [not_lt_of_ge hc, ↓reduceIte]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
  have hbounds : ∀ u ∈ quadTestPoints c₂ c₁ a b, a ≤ u ∧ u ≤ b := by
    intro u hu
    unfold quadTestPoints at hu
    split_ifs at hu with hc
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> omega
  refine ⟨hcard4, hcard2, hbounds, ?_⟩
  intro j haj hjb
  by_cases hc : c₂ < 0
  · set v : ℚ := -c₁ / (2 * c₂)
    have hPdiff : ∀ x y : ℚ, P y - P x = (-c₂) * ((y - x) * (2 * v - (x + y))) := by
      intro x y
      dsimp only [P, v]
      field_simp [ne_of_lt hc]
      ring
    have hmc2 : 0 < -c₂ := by linarith
    have haMem : a ∈ quadTestPoints c₂ c₁ a b := by
      simp [quadTestPoints, hc]
    have hbMem : b ∈ quadTestPoints c₂ c₁ a b := by
      simp [quadTestPoints, hc]
    by_cases hva : v ≤ (a : ℚ)
    · refine ⟨a, haMem, ?_⟩
      have h := hPdiff (j : ℚ) (a : ℚ)
      have hjQ : (a : ℚ) ≤ (j : ℚ) := by exact_mod_cast haj
      have h1 : (a : ℚ) - (j : ℚ) ≤ 0 := by linarith
      have h2 : 2 * v - ((j : ℚ) + (a : ℚ)) ≤ 0 := by linarith
      have hprod : 0 ≤ (-c₂) * (((a : ℚ) - (j : ℚ)) * (2 * v - ((j : ℚ) + (a : ℚ)))) :=
        mul_nonneg hmc2.le (mul_nonneg_of_nonpos_of_nonpos h1 h2)
      linarith
    · by_cases hbv : (b : ℚ) ≤ v
      · refine ⟨b, hbMem, ?_⟩
        have h := hPdiff (j : ℚ) (b : ℚ)
        have hjQ : (j : ℚ) ≤ (b : ℚ) := by exact_mod_cast hjb
        have h1 : 0 ≤ (b : ℚ) - (j : ℚ) := by linarith
        have h2 : 0 ≤ 2 * v - ((j : ℚ) + (b : ℚ)) := by linarith
        have hprod : 0 ≤ (-c₂) * (((b : ℚ) - (j : ℚ)) * (2 * v - ((j : ℚ) + (b : ℚ)))) :=
          mul_nonneg hmc2.le (mul_nonneg h1 h2)
        linarith
      · have hav : (a : ℚ) < v := lt_of_not_ge hva
        have hvb : v < (b : ℚ) := lt_of_not_ge hbv
        set fz : ℤ := ⌊v⌋
        have hfz_ge_a : (a : ℤ) ≤ fz := Int.le_floor.mpr (by exact_mod_cast hav.le)
        have hfz_lt_b : fz < (b : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hvb)
        have hfz_nonneg : 0 ≤ fz := le_trans (Int.natCast_nonneg a) hfz_ge_a
        set k₁ : ℕ := fz.toNat
        set k₂ : ℕ := (fz + 1).toNat
        have hk₁Cast : (k₁ : ℚ) = (fz : ℚ) := by
          dsimp only [k₁]; exact_mod_cast Int.toNat_of_nonneg hfz_nonneg
        have hk₂Cast : (k₂ : ℚ) = (fz : ℚ) + 1 := by
          dsimp only [k₂]
          have h1 : ((fz + 1).toNat : ℤ) = fz + 1 := Int.toNat_of_nonneg (by omega)
          exact_mod_cast h1
        have hk₁Eq : max a (min b fz.toNat) = k₁ := by dsimp only [k₁]; omega
        have hk₂Eq : max a (min b (fz + 1).toNat) = k₂ := by dsimp only [k₂]; omega
        have hk₁Mem : k₁ ∈ quadTestPoints c₂ c₁ a b := by
          simp [quadTestPoints, hc, v, fz, hk₁Eq]
        have hk₂Mem : k₂ ∈ quadTestPoints c₂ c₁ a b := by
          simp [quadTestPoints, hc, v, fz, hk₂Eq]
        have hk₁_le_v : (k₁ : ℚ) ≤ v := by rw [hk₁Cast]; exact Int.floor_le v
        have hv_lt_k₂ : v < (k₂ : ℚ) := by rw [hk₂Cast]; exact Int.lt_floor_add_one v
        by_cases hjk₁ : j ≤ k₁
        · refine ⟨k₁, hk₁Mem, ?_⟩
          have h := hPdiff (j : ℚ) (k₁ : ℚ)
          have hjQ : (j : ℚ) ≤ (k₁ : ℚ) := by exact_mod_cast hjk₁
          have hprod : 0 ≤ (-c₂) * (((k₁ : ℚ) - (j : ℚ)) * (2 * v - ((j : ℚ) + (k₁ : ℚ)))) :=
            mul_nonneg hmc2.le (mul_nonneg (by linarith) (by linarith))
          linarith
        · have hk₂_le_j : k₂ ≤ j := by dsimp only [k₁, k₂] at *; omega
          refine ⟨k₂, hk₂Mem, ?_⟩
          have h := hPdiff (j : ℚ) (k₂ : ℚ)
          have hjQ : (k₂ : ℚ) ≤ (j : ℚ) := by exact_mod_cast hk₂_le_j
          have hprod : 0 ≤ (-c₂) * (((k₂ : ℚ) - (j : ℚ)) * (2 * v - ((j : ℚ) + (k₂ : ℚ)))) :=
            mul_nonneg hmc2.le (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          linarith
  · have hc0 : 0 ≤ c₂ := le_of_not_gt hc
    have haMem : a ∈ quadTestPoints c₂ c₁ a b := by
      simp [quadTestPoints, hc]
    have hbMem : b ∈ quadTestPoints c₂ c₁ a b := by
      simp [quadTestPoints, hc]
    rcases eq_or_lt_of_le hab with habEq | habLt
    · have hjEq : j = a := by omega
      subst hjEq; exact ⟨j, haMem, le_refl _⟩
    · have hbaPos : (0 : ℚ) < (b : ℚ) - (a : ℚ) := by
        have : (a : ℚ) < (b : ℚ) := by exact_mod_cast habLt
        linarith
      have hjaNonneg : (0 : ℚ) ≤ (j : ℚ) - (a : ℚ) := by
        have : (a : ℚ) ≤ (j : ℚ) := by exact_mod_cast haj
        linarith
      have hbjNonneg : (0 : ℚ) ≤ (b : ℚ) - (j : ℚ) := by
        have : (j : ℚ) ≤ (b : ℚ) := by exact_mod_cast hjb
        linarith
      have hident : ((b : ℚ) - (j : ℚ)) * P (a : ℚ) + ((j : ℚ) - (a : ℚ)) * P (b : ℚ) -
          ((b : ℚ) - (a : ℚ)) * P (j : ℚ) =
          c₂ * ((b : ℚ) - (a : ℚ)) * ((j : ℚ) - (a : ℚ)) * ((b : ℚ) - (j : ℚ)) := by
        dsimp only [P]; ring
      have hgapNonneg : 0 ≤ ((b : ℚ) - (j : ℚ)) * P (a : ℚ) + ((j : ℚ) - (a : ℚ)) * P (b : ℚ) -
          ((b : ℚ) - (a : ℚ)) * P (j : ℚ) := by
        rw [hident]; positivity
      by_cases hPab : P (a : ℚ) ≤ P (b : ℚ)
      · refine ⟨b, hbMem, ?_⟩
        nlinarith
      · refine ⟨a, haMem, ?_⟩
        nlinarith

/-- **Part II.2: Exact `0`-Insertion Degree-<=2 Quadratic Sign Test:**
On any fixed `0`-run `List.replicate L false` starting at 1-based position
`p = pref.length + 1` followed by a valid suffix `suf` (`suf.getLast? = some true`,
`k = suf.count true + 1 >= 2`):
1. There exist exact rational coefficients `c₂, c₁, c₀ : ℚ` independent of `j`
   such that for every position `j = p + a` (`a < L`) in the `0`-run,
   `((j : ℚ) + k) * (S + j) * (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) = c₂ * j^2 + c₁ * j + c₀`.
2. Consequently, at most four positions in `quadTestPoints c₂ c₁ p (p + L - 1)`
   (and at most two when `0 <= c₂`) completely decide whether ANY interior
   `0`-insertion in the run strictly increases `graphK`! -/
theorem zero_insertion_quadratic_test
    (pref suf : List Bool) (L : ℕ) (hL : 1 ≤ L) (hsuf : suf.getLast? = some true) :
    let code := false :: (pref ++ List.replicate L false ++ suf)
    let p := pref.length + 1
    let r := suf.count true
    let k : ℚ := ((r + 1 : ℕ) : ℚ)
    let S : ℚ := ((onePositionsFrom 1 code.tail).sum : ℚ)
    ∃ c₂ c₁ c₀ : ℚ,
      (∀ a : ℕ, a < L →
        let j := p + a
        ((j : ℚ) + k) * (S + (j : ℚ)) *
            (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
          c₂ * (j : ℚ) ^ 2 + c₁ * (j : ℚ) + c₀) ∧
      ((∃ a : ℕ, a < L ∧
          graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code (p + a)))) ↔
        (∃ u ∈ quadTestPoints c₂ c₁ p (p + L - 1),
          graphK (thresholdGraph code) < graphK (thresholdGraph (flipBitAt code u)))) := by
  dsimp only
  set code := false :: (pref ++ List.replicate L false ++ suf)
  set p := pref.length + 1
  set r := suf.count true
  set k : ℚ := ((r + 1 : ℕ) : ℚ)
  set psPre := onePositionsFrom 1 pref
  set psSuf := onePositionsFrom (p + L) suf
  set S : ℚ := ((onePositionsFrom 1 code.tail).sum : ℚ)
  have hsufNe : suf ≠ [] := by intro h; subst h; simp at hsuf
  have hr1 : 1 ≤ r := Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_of_getLast? hsuf))
  have hpsSufLen : psSuf.length = r := onePositionsFrom_length_w18 (p + L) suf
  have hpsOrig : onePositionsFrom 1 code.tail = psPre ++ psSuf := by
    dsimp only [code, psPre, psSuf]
    rw [List.tail_cons]
    simp only [List.append_assoc, onePositionsFrom_append_w18, onePositionsFrom_replicate_false_w18,
      List.nil_append, List.length_replicate]
    have h1 : 1 + pref.length + L = p + L := by omega
    rw [h1]
  have hSorig : S = (psPre.sum : ℚ) + (psSuf.sum : ℚ) := by
    dsimp only [S]; rw [hpsOrig, List.sum_append, Nat.cast_add]
  have hvalOrig : ValidThresholdCode code := by
    refine ⟨by dsimp only [code]; simp; omega, ?_⟩
    dsimp only [code]
    rw [List.getLast?_cons_of_ne_nil (by simp [hsufNe]), List.getLast?_append_of_ne_nil _ hsufNe, hsuf]
  have hSpos : 0 < S := (whole_code_telescoping_identity code hvalOrig).1
  -- Build affine + quadratic coefficients independent of j
  set R_ins : ℚ := ((psPre.length + (r + 1) : ℕ) : ℚ)
  set pSlope : ℚ := telePrefixSlope (r + 1) (psSuf.sum : ℚ) S psPre
  set pConst : ℚ := telePrefixConst (r + 1) (psSuf.sum : ℚ) S psPre
  set sSlope : ℚ := wholeCodeTeleSlope psSuf
  set sConst : ℚ := wholeCodeTeleConst psSuf
  set K0 : ℚ := graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ)
  set u1 : ℚ := -1 / 2 + pSlope + sSlope - K0
  set u0 : ℚ := -S / 2 + R_ins * (R_ins - 1) / 4 + pConst + sSlope * S + sConst - K0 * S
  -- New-bit numerator over (j + k): 2 * D_new * (S + j - D_new) / (k * (k - 1)) - (S + j)
  -- where D_new = d0 - r * j, S + j - D_new = (S - d0) + k * j
  set d0 : ℚ := (psSuf.sum : ℚ) - k * (k - 1) / 2
  set denK : ℚ := k * (k - 1)
  set q2 : ℚ := -2 * (r : ℚ) * k / denK
  set q1 : ℚ := 2 * (d0 * k - (r : ℚ) * (S - d0)) / denK - 1
  set q0 : ℚ := 2 * d0 * (S - d0) / denK - S
  set c₂ : ℚ := u1 + q2
  set c₁ : ℚ := u1 * k + u0 + q1
  set c₀ : ℚ := u0 * k + q0
  have hquad : ∀ a : ℕ, a < L →
      let j := p + a
      ((j : ℚ) + k) * (S + (j : ℚ)) *
          (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        c₂ * (j : ℚ) ^ 2 + c₁ * (j : ℚ) + c₀ := by
    intro a haL
    dsimp only
    set j := p + a
    have hrep := replicate_split_at_w18 false a L haL
    have hsplit : code =
        (false :: (pref ++ List.replicate a false)) ++ false :: (List.replicate (L - 1 - a) false ++ suf) := by
      dsimp only [code]; rw [hrep]; simp [List.append_assoc]
    have hprefLen : (false :: (pref ++ List.replicate a false)).length = j := by
      dsimp only [j, p]; simp; omega
    have hflip : flipBitAt code j =
        false :: (pref ++ List.replicate a false ++ true :: List.replicate (L - 1 - a) false ++ suf) := by
      rw [hsplit, ← hprefLen, flipBitAt_split_w18]; simp [List.append_assoc]
    have hlenFlip : (flipBitAt code j).length = code.length := by
      rw [hflip]; dsimp only [code]; simp; omega
    have hvalFlip : ValidThresholdCode (flipBitAt code j) := by
      rw [hflip]
      refine ⟨by simp; omega, ?_⟩
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ hsufNe, hsuf]
    have hpsFlip : onePositionsFrom 1 (flipBitAt code j).tail = psPre ++ (j :: psSuf) := by
      rw [hflip, List.tail_cons]
      simp only [List.append_assoc, onePositionsFrom_append_w18, onePositionsFrom_replicate_false_w18,
        onePositionsFrom, ↓reduceIte, List.length_replicate, List.length_cons, List.nil_append,
        List.singleton_append]
      have h1 : 1 + pref.length + a = j := by omega
      have h2 : j + (L - 1 - a + 1) = p + L := by omega
      rw [h1, h2]
    have hpsFlipLen : (onePositionsFrom 1 (flipBitAt code j).tail).length = psPre.length + (r + 1) := by
      rw [hpsFlip, List.length_append, List.length_cons, hpsSufLen]
    have hSflipEq : ((onePositionsFrom 1 (flipBitAt code j).tail).sum : ℚ) = S + (j : ℚ) := by
      rw [hpsFlip, List.sum_append, List.sum_cons, Nat.cast_add, Nat.cast_add, hSorig]
      ring
    obtain ⟨_, _, hteleFlip⟩ := whole_code_telescoping_identity (flipBitAt code j) hvalFlip
    have hlenFlipCast : (((flipBitAt code j).length - 1 : ℕ) : ℚ) = ((code.length - 1 : ℕ) : ℚ) := by
      rw [hlenFlip]
    rw [← graphK_thresholdGraph_eq_kemenyCode _ hvalFlip, hSflipEq, hlenFlipCast, hpsFlipLen, hpsFlip] at hteleFlip
    have hSub : (S + (j : ℚ)) *
        (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        (S + (j : ℚ)) * (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ)) -
          K0 * (S + (j : ℚ)) := by
      dsimp only [K0]; ring
    have hprefAff := wholeCodeTeleSum_prefix_affine_in_shift psPre (j :: psSuf) (r + 1)
      (psSuf.sum : ℚ) S (j : ℚ) (by omega) (by simp [hpsSufLen])
      (by simp [add_comm])
    have hnewTerm : wholeCodeTeleSum (S + (j : ℚ)) (j :: psSuf) =
        (q2 * (j : ℚ) ^ 2 + q1 * (j : ℚ) + q0) / ((j : ℚ) + k) +
          (sSlope * (S + (j : ℚ)) + sConst) := by
      have hne : psSuf ≠ [] := by intro h; rw [h] at hpsSufLen; simp at hpsSufLen; omega
      cases hps : psSuf with
      | nil => exact absurd hps hne
      | cons y ys =>
        simp only [wholeCodeTeleSum]
        rw [← hps, wholeCodeTeleSum_affine (S + (j : ℚ)) psSuf, hpsSufLen]
        have hkCast : ((r + 1 : ℕ) : ℚ) = k := rfl
        have hsumCast : (((j :: psSuf).sum : ℕ) : ℚ) = (j : ℚ) + (psSuf.sum : ℚ) := by
          simp
        rw [hkCast, hsumCast]
        have hDnew : (j : ℚ) + (psSuf.sum : ℚ) - k * (j : ℚ) - k * (k - 1) / 2 =
            d0 - (r : ℚ) * (j : ℚ) := by
          dsimp only [d0, k]; push_cast; ring
        have hSDnew : S + (j : ℚ) - (d0 - (r : ℚ) * (j : ℚ)) = (S - d0) + k * (j : ℚ) := by
          dsimp only [k]; push_cast; ring
        rw [hDnew, hSDnew]
        dsimp only [q2, q1, q0, denK, sSlope, sConst]
        have hkPos : (0 : ℚ) < k := by dsimp only [k]; positivity
        have hk1Pos : (0 : ℚ) < k - 1 := by
          dsimp only [k]
          push_cast
          have hr1Q : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr1
          linarith
        have hdenKpos : (0 : ℚ) < k * (k - 1) := mul_pos hkPos hk1Pos
        have hjkPos : (0 : ℚ) < (j : ℚ) + k := by positivity
        field_simp [ne_of_gt hdenKpos, ne_of_gt hjkPos]
        ring
    have hjkPos : (0 : ℚ) < (j : ℚ) + k := by dsimp only [k]; positivity
    have hstep : (S + (j : ℚ)) *
        (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code)) =
        u1 * (j : ℚ) + u0 + (q2 * (j : ℚ) ^ 2 + q1 * (j : ℚ) + q0) / ((j : ℚ) + k) := by
      rw [hSub, hteleFlip, hprefAff, hnewTerm]
      dsimp only [u1, u0, R_ins, pSlope, pConst, sSlope, sConst]
      ring
    calc ((j : ℚ) + k) * (S + (j : ℚ)) *
            (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code))
        = ((j : ℚ) + k) * ((S + (j : ℚ)) *
            (graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code))) := by ring
      _ = ((j : ℚ) + k) * (u1 * (j : ℚ) + u0 + (q2 * (j : ℚ) ^ 2 + q1 * (j : ℚ) + q0) / ((j : ℚ) + k)) := by
          rw [hstep]
      _ = c₂ * (j : ℚ) ^ 2 + c₁ * (j : ℚ) + c₀ := by
          dsimp only [c₂, c₁, c₀]
          field_simp [ne_of_gt hjkPos]
          ring
  refine ⟨c₂, c₁, c₀, hquad, ?_⟩
  obtain ⟨_, _, hbounds, hmax⟩ :=
    discrete_quadratic_max_at_four_points c₂ c₁ c₀ p (p + L - 1) (by omega)
  constructor
  · rintro ⟨a, haL, hlt⟩
    obtain ⟨u, huMem, hPle⟩ := hmax (p + a) (by omega) (by omega)
    obtain ⟨hpu, hub⟩ := hbounds u huMem
    have huEq : u = p + (u - p) := by omega
    have huLt : u - p < L := by omega
    have hqA := hquad a haL
    have hqU := hquad (u - p) huLt
    rw [← huEq] at hqU
    have hposA : 0 < c₂ * ((p + a : ℕ) : ℚ) ^ 2 + c₁ * ((p + a : ℕ) : ℚ) + c₀ := by
      rw [← hqA]
      have hfac : 0 < (((p + a : ℕ) : ℚ) + k) * (S + ((p + a : ℕ) : ℚ)) := by
        dsimp only [k]; positivity
      exact mul_pos hfac (sub_pos.mpr hlt)
    have hposU : 0 < ((u : ℚ) + k) * (S + (u : ℚ)) *
        (graphK (thresholdGraph (flipBitAt code u)) - graphK (thresholdGraph code)) := by
      rw [hqU]; exact lt_of_lt_of_le hposA hPle
    have hfacU : 0 < ((u : ℚ) + k) * (S + (u : ℚ)) := by dsimp only [k]; positivity
    have hsubPos : 0 < graphK (thresholdGraph (flipBitAt code u)) - graphK (thresholdGraph code) :=
      (mul_pos_iff_of_pos_left hfacU).mp hposU
    exact ⟨u, huMem, sub_pos.mp hsubPos⟩
  · rintro ⟨u, huMem, hlt⟩
    obtain ⟨hpu, hub⟩ := hbounds u huMem
    refine ⟨u - p, by omega, ?_⟩
    have huEq : p + (u - p) = u := by omega
    rwa [huEq]

/-! ### Part II.3: All-`d` Six-Run Family Theorem (`0 1 0 1 0^d 1`) -/

private theorem graphK_expandRuns_snoc_true_eq_w18 (rs pre : List (Bool × ℕ)) (k : ℕ)
    (h : rs = pre ++ [(true, k + 1)]) :
    graphK (thresholdGraph (false :: expandRuns rs)) = kemenyRuns rs := by
  subst h
  rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_expandRuns_snoc_true_w18 pre k),
    kemenyCode_expandRuns]

/-- Six-run infinite family `0 1 0 1 0^d 1` (`d >= 1`). -/
def runsSix0101 (d : ℕ) : List (Bool × ℕ) :=
  [(true, 1), (false, 1), (true, 1), (false, d), (true, 1)]

def codeSix0101 (d : ℕ) : List Bool :=
  false :: expandRuns (runsSix0101 d)

/-- **All-`d` Six-Run Family Theorem (`six_run_0101_0d_1_single_bit_ascent_all_d`):**
For every `d >= 1`, on the six-run code `codeSix0101 d = 0 1 0 1 0^d 1`:
1. Flipping 0-based bit 2 gives exact rational gain
   `(15 * d^2 + 16 * d - 260) / (20 * (d + 8) * (d + 10))`, strictly positive
   for every `d >= 4`.
2. Flipping 0-based bit 3 gives exact rational gain
   `(730 - 59 * d^2 - 59 * d) / (60 * (d + 5) * (d + 8))`, strictly positive
   for every `1 <= d <= 3`.
3. Consequently, EVERY `d >= 1` admits a strictly improving interior single-bit
   flip in `graphK`. -/
theorem six_run_0101_0d_1_single_bit_ascent_all_d (d : ℕ) (hd : 1 ≤ d) :
    graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) -
      graphK (thresholdGraph (codeSix0101 d)) =
      (15 * (d : ℚ) ^ 2 + 16 * (d : ℚ) - 260) / (20 * ((d : ℚ) + 8) * ((d : ℚ) + 10)) ∧
    graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3)) -
      graphK (thresholdGraph (codeSix0101 d)) =
      (730 - 59 * (d : ℚ) ^ 2 - 59 * (d : ℚ)) / (60 * ((d : ℚ) + 5) * ((d : ℚ) + 8)) ∧
    (d ≤ 3 → graphK (thresholdGraph (codeSix0101 d)) <
      graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3))) ∧
    (4 ≤ d → graphK (thresholdGraph (codeSix0101 d)) <
      graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2))) ∧
    (graphK (thresholdGraph (codeSix0101 d)) <
        graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) ∨
      graphK (thresholdGraph (codeSix0101 d)) <
        graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3))) := by
  let runs2 : List (Bool × ℕ) := [(true, 3), (false, d), (true, 1)]
  let runs3 : List (Bool × ℕ) := [(true, 1), (false, d + 2), (true, 1)]
  have hflip2 : flipBitAt (codeSix0101 d) 2 = false :: expandRuns runs2 := by
    have h1 : codeSix0101 d = [false, true] ++ false :: (true :: (List.replicate d false ++ [true])) := by
      simp [codeSix0101, runsSix0101, expandRuns]
    have h2 : false :: expandRuns runs2 =
        [false, true] ++ true :: (true :: (List.replicate d false ++ [true])) := by
      simp [runs2, expandRuns]
    rw [h1, h2]
    exact flipBitAt_split_w18 [false, true] (true :: (List.replicate d false ++ [true])) false
  have hflip3 : flipBitAt (codeSix0101 d) 3 = false :: expandRuns runs3 := by
    have h1 : codeSix0101 d = [false, true, false] ++ true :: (List.replicate d false ++ [true]) := by
      simp [codeSix0101, runsSix0101, expandRuns]
    have h2 : false :: expandRuns runs3 =
        [false, true, false] ++ false :: (List.replicate d false ++ [true]) := by
      simp [runs3, expandRuns, List.replicate_succ]
    rw [h1, h2]
    exact flipBitAt_split_w18 [false, true, false] (List.replicate d false ++ [true]) true
  have hKorig : graphK (thresholdGraph (codeSix0101 d)) = kemenyRuns (runsSix0101 d) :=
    graphK_expandRuns_snoc_true_eq_w18 (runsSix0101 d)
      [(true, 1), (false, 1), (true, 1), (false, d)] 0 rfl
  have hK2 : graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) = kemenyRuns runs2 := by
    rw [hflip2]
    exact graphK_expandRuns_snoc_true_eq_w18 runs2 [(true, 3), (false, d)] 0 rfl
  have hK3 : graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3)) = kemenyRuns runs3 := by
    rw [hflip3]
    exact graphK_expandRuns_snoc_true_eq_w18 runs3 [(true, 1), (false, d + 2)] 0 rfl
  have hdPos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hd5 : (d : ℚ) + 5 ≠ 0 := by linarith
  have hd8 : (d : ℚ) + 8 ≠ 0 := by linarith
  have hd10 : (d : ℚ) + 10 ≠ 0 := by linarith
  have hd4 : (d : ℚ) + 4 ≠ 0 := by linarith
  have hvalOrig : kemenyRuns (runsSix0101 d) = (d : ℚ) + 4 + (23 * (d : ℚ) - 102) / (20 * ((d : ℚ) + 8)) := by
    simp only [runsSix0101, kemenyRuns, runsLen, runsCountTrue, runsVolumeFrom, runsLoop,
      ↓reduceIte, Bool.false_eq_true]
    push_cast
    field_simp [hd4, hd5, hd8]
    ring
  have hval2 : kemenyRuns runs2 = (d : ℚ) + 4 + (19 * (d : ℚ) - 80) / (10 * ((d : ℚ) + 10)) := by
    simp only [runs2, kemenyRuns, runsLen, runsCountTrue, runsVolumeFrom, runsLoop,
      ↓reduceIte, Bool.false_eq_true]
    push_cast
    field_simp [hd4, hd5, hd10]
    ring
  have hval3 : kemenyRuns runs3 = (d : ℚ) + 4 + ((d : ℚ) - 10) / (6 * ((d : ℚ) + 5)) := by
    simp only [runs3, kemenyRuns, runsLen, runsCountTrue, runsVolumeFrom, runsLoop,
      ↓reduceIte, Bool.false_eq_true]
    push_cast
    field_simp [hd4, hd5]
    ring
  have hdiff2 : graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) -
      graphK (thresholdGraph (codeSix0101 d)) =
      (15 * (d : ℚ) ^ 2 + 16 * (d : ℚ) - 260) / (20 * ((d : ℚ) + 8) * ((d : ℚ) + 10)) := by
    rw [hK2, hKorig, hval2, hvalOrig]
    field_simp [hd8, hd10]; ring
  have hdiff3 : graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3)) -
      graphK (thresholdGraph (codeSix0101 d)) =
      (730 - 59 * (d : ℚ) ^ 2 - 59 * (d : ℚ)) / (60 * ((d : ℚ) + 5) * ((d : ℚ) + 8)) := by
    rw [hK3, hKorig, hval3, hvalOrig]
    field_simp [hd5, hd8]; ring
  have himp3 : d ≤ 3 → graphK (thresholdGraph (codeSix0101 d)) <
      graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3)) := by
    intro hle3
    have hpos : 0 < (730 - 59 * (d : ℚ) ^ 2 - 59 * (d : ℚ)) / (60 * ((d : ℚ) + 5) * ((d : ℚ) + 8)) := by
      have hdQ : (d : ℚ) ≤ 3 := by exact_mod_cast hle3
      have hnum : 0 < 730 - 59 * (d : ℚ) ^ 2 - 59 * (d : ℚ) := by nlinarith
      have hden : 0 < 60 * ((d : ℚ) + 5) * ((d : ℚ) + 8) := by positivity
      exact div_pos hnum hden
    linarith
  have himp2 : 4 ≤ d → graphK (thresholdGraph (codeSix0101 d)) <
      graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) := by
    intro hge4
    have hpos : 0 < (15 * (d : ℚ) ^ 2 + 16 * (d : ℚ) - 260) / (20 * ((d : ℚ) + 8) * ((d : ℚ) + 10)) := by
      have hdQ : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hge4
      have hnum : 0 < 15 * (d : ℚ) ^ 2 + 16 * (d : ℚ) - 260 := by nlinarith
      have hden : 0 < 20 * ((d : ℚ) + 8) * ((d : ℚ) + 10) := by positivity
      exact div_pos hnum hden
    linarith
  refine ⟨hdiff2, hdiff3, himp3, himp2, ?_⟩
  by_cases hle3 : d ≤ 3
  · exact Or.inr (himp3 hle3)
  · exact Or.inl (himp2 (by omega))

/-! ### Part II.4: Unrestricted Asymptotic Single-Bit Gain -/

/-- Code family obtained by fixing an initial prefix `0^p 1^a 0 mid'`, a
terminal `1`-run `1^t`, and varying the final zero-run length `d`. -/
def asympGapCode (p a : ℕ) (mid' : List Bool) (t d : ℕ) : List Bool :=
  List.replicate p false ++ List.replicate a true ++ [false] ++ mid' ++
    List.replicate d false ++ List.replicate t true

private theorem telePrefixSlope_mono_S0 (K : ℕ) (s0 S₁ S₂ : ℚ) (ps : List ℕ)
    (hK : 1 ≤ K) (hS : S₁ ≤ S₂) (hpos : ∀ x ∈ ps, 1 ≤ x) :
    telePrefixSlope K s0 S₁ ps ≤ telePrefixSlope K s0 S₂ ps := by
  induction ps with
  | nil => simp [telePrefixSlope]
  | cons x rest ih =>
    simp only [telePrefixSlope]
    have hx1 : 1 ≤ x := hpos x List.mem_cons_self
    have hih := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    have hk2 : 2 ≤ rest.length + K + 1 := by omega
    set k : ℚ := ((rest.length + K + 1 : ℕ) : ℚ)
    have hkQ : (2 : ℚ) ≤ k := by dsimp only [k]; exact_mod_cast hk2
    have hkk1 : 0 < k * (k - 1) := by nlinarith
    have hxk : 0 < (x : ℚ) + k := by
      have : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx1
      linarith
    have hhead : (2 * (S₁ - ((x : ℚ) + (rest.sum : ℚ) + s0 - k * (x : ℚ) - k * (k - 1) / 2)) /
          (k * (k - 1)) - 1) / ((x : ℚ) + k) ≤
        (2 * (S₂ - ((x : ℚ) + (rest.sum : ℚ) + s0 - k * (x : ℚ) - k * (k - 1) / 2)) /
          (k * (k - 1)) - 1) / ((x : ℚ) + k) := by
      apply div_le_div_of_nonneg_right _ hxk.le
      apply sub_le_sub_right
      apply div_le_div_of_nonneg_right _ hkk1.le
      linarith
    linarith

/-- **Unrestricted Asymptotic Single-Bit Gain (`asymptotic_first_gap_insertion_positive`):**
1. Exact limiting initial-run gain positivity: for all `R >= 2` and `1 <= u < R`,
   `0 < 1 / u - (u + 1) / ((R + 1) * (R + 2))`.
2. For EVERY prefix `0^p 1^a 0 mid'` (`p >= 1`, `a >= 1`, arbitrary `mid'`),
   and EVERY terminal `1`-run `1^t` (`t >= 1`), with `u = mid'.count true + t`
   and `R = a + u`:
   - There exist exact constants `L_gap, c_old, c_new, S_0 : ℚ` (independent of `d`)
     with `1 / u - (u + 1) / ((R + 1) * (R + 2)) ≤ L_gap` such that for every `d : ℕ`:
     `graphK (thresholdGraph (flipBitAt (asympGapCode p a mid' t d) (p + a))) - graphK (thresholdGraph (asympGapCode p a mid' t d)) = L_gap + c_new / (S_0 + (p + a) + t * d) - c_old / (S_0 + t * d)`.
   - Consequently, there exists `D₀ : ℕ` such that for ALL `d >= D₀`, inserting
     a `1` at the first zero after the initial `1`-run (`bit p + a`) STRICTLY
     increases `graphK`! -/
theorem asymptotic_first_gap_insertion_positive :
    (∀ R u : ℕ, 2 ≤ R → 1 ≤ u → u < R →
      (0 : ℚ) < 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2))) ∧
    (∀ (p a t : ℕ) (mid' : List Bool), 1 ≤ p → 1 ≤ a → 1 ≤ t →
      let u := mid'.count true + t
      let R := a + u
      (∃ L_gap c_old c_new S_0 : ℚ,
        1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) ≤ L_gap ∧
        0 < S_0 ∧
        ∀ d : ℕ,
          graphK (thresholdGraph (flipBitAt (asympGapCode p a mid' t d) (p + a))) -
            graphK (thresholdGraph (asympGapCode p a mid' t d)) =
          L_gap + c_new / (S_0 + ((p + a : ℕ) : ℚ) + (t : ℚ) * (d : ℚ)) -
            c_old / (S_0 + (t : ℚ) * (d : ℚ))) ∧
      (∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
        graphK (thresholdGraph (asympGapCode p a mid' t d)) <
          graphK (thresholdGraph (flipBitAt (asympGapCode p a mid' t d) (p + a))))) := by
  have hlimPos : ∀ R u : ℕ, 2 ≤ R → 1 ≤ u → u < R →
      (0 : ℚ) < 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) := by
    intro R u _ hu1 huR
    have huPos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu1
    have hR1Pos : (0 : ℚ) < (R : ℚ) + 1 := by positivity
    have hR2Pos : (0 : ℚ) < (R : ℚ) + 2 := by positivity
    have heq : 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) =
        (((R : ℚ) + 1) * ((R : ℚ) + 2) - (u : ℚ) * ((u : ℚ) + 1)) /
          ((u : ℚ) * ((R : ℚ) + 1) * ((R : ℚ) + 2)) := by
      field_simp [ne_of_gt huPos, ne_of_gt hR1Pos, ne_of_gt hR2Pos]
    rw [heq]
    have huLe : (u : ℚ) + 1 ≤ (R : ℚ) := by exact_mod_cast huR
    have hnumPos : 0 < ((R : ℚ) + 1) * ((R : ℚ) + 2) - (u : ℚ) * ((u : ℚ) + 1) := by nlinarith
    have hdenPos : 0 < (u : ℚ) * ((R : ℚ) + 1) * ((R : ℚ) + 2) := by positivity
    exact div_pos hnumPos hdenPos
  refine ⟨hlimPos, ?_⟩
  intro p a t mid' hp ha ht
  dsimp only
  set u := mid'.count true + t
  set R := a + u
  set q0 := p + a + 1 + mid'.length
  set psMid := onePositionsFrom (p + a + 1) mid'
  set sTail0 : ℚ := (t : ℚ) * (q0 : ℚ) + (t : ℚ) * ((t : ℚ) - 1) / 2
  set S0 : ℚ := ((List.range' p a).sum : ℚ) + (psMid.sum : ℚ) + sTail0
  have hS0pos : 0 < S0 := by
    dsimp only [S0, sTail0]
    have ht1 : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
    have hq0 : (1 : ℚ) ≤ (q0 : ℚ) := by dsimp only [q0]; exact_mod_cast (by omega : 1 ≤ p + a + 1 + mid'.length)
    have h1 : (0 : ℚ) ≤ ((List.range' p a).sum : ℚ) := by positivity
    have h2 : (0 : ℚ) ≤ (psMid.sum : ℚ) := by positivity
    nlinarith
  have hpsMidLen : psMid.length = mid'.count true := onePositionsFrom_length_w18 (p + a + 1) mid'
  have hpsMidPos : ∀ x ∈ psMid, 1 ≤ x := by
    have haux : ∀ (i : ℕ) (xs : List Bool), ∀ x ∈ onePositionsFrom i xs, i ≤ x := by
      intro i xs
      induction xs generalizing i with
      | nil => intro x hx; simp [onePositionsFrom] at hx
      | cons b tl ih =>
        intro x hx
        cases b with
        | false =>
          simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte] at hx
          exact le_trans (Nat.le_succ i) (ih (i + 1) x hx)
        | true =>
          simp only [onePositionsFrom, ↓reduceIte, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact le_refl x
          · exact le_trans (Nat.le_succ i) (ih (i + 1) x hx')
    intro x hx
    exact le_trans (by omega) (haux (p + a + 1) mid' x hx)
  set j : ℕ := p + a
  set C_old : ℚ := (R : ℚ) * (p : ℚ) + (R : ℚ) * ((R : ℚ) - 1) / 2
  set C_new : ℚ := ((R + 1 : ℕ) : ℚ) * (p : ℚ) + ((R + 1 : ℕ) : ℚ) * (((R + 1 : ℕ) : ℚ) - 1) / 2
  set L_init_old : ℚ := (2 * C_old * (1 / (u : ℚ) - 1 / (R : ℚ)) - (a : ℚ)) / ((p : ℚ) + (R : ℚ))
  set L_init_new : ℚ := (2 * C_new * (1 / (u : ℚ) - 1 / ((R + 1 : ℕ) : ℚ)) - ((a + 1 : ℕ) : ℚ)) /
      ((p : ℚ) + ((R + 1 : ℕ) : ℚ))
  set mSlope_old : ℚ := telePrefixSlope t sTail0 S0 psMid
  set mConst_old : ℚ := telePrefixConst t sTail0 S0 psMid
  set mSlope_new : ℚ := telePrefixSlope t sTail0 (S0 + (j : ℚ)) psMid
  set mConst_new : ℚ := telePrefixConst t sTail0 (S0 + (j : ℚ)) psMid
  set L_old : ℚ := -1 / 2 + L_init_old + mSlope_old
  set L_new : ℚ := -1 / 2 + L_init_new + mSlope_new
  set c_old : ℚ := (R : ℚ) * ((R : ℚ) - 1) / 4 -
      2 * C_old ^ 2 * (1 / (u : ℚ) - 1 / (R : ℚ)) / ((p : ℚ) + (R : ℚ)) +
      mConst_old - mSlope_old * S0
  set c_new : ℚ := ((R + 1 : ℕ) : ℚ) * (((R + 1 : ℕ) : ℚ) - 1) / 4 -
      2 * C_new ^ 2 * (1 / (u : ℚ) - 1 / ((R + 1 : ℕ) : ℚ)) / ((p : ℚ) + ((R + 1 : ℕ) : ℚ)) +
      mConst_new - mSlope_new * (S0 + (j : ℚ))
  set L_gap : ℚ := L_new - L_old
  have hmidMono : mSlope_old ≤ mSlope_new :=
    telePrefixSlope_mono_S0 t sTail0 S0 (S0 + (j : ℚ)) psMid ht
      (by linarith [Nat.cast_nonneg (α := ℚ) j]) hpsMidPos
  have hLinitGe : 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) ≤
      L_init_new - L_init_old := by
    set x : ℚ := ((p - 1 : ℕ) : ℚ)
    set X : ℚ := (R : ℚ) + 1 + x
    have hpCast : (p : ℚ) = x + 1 := by dsimp only [x]; rw [Nat.cast_sub hp]; norm_num
    have hxNonneg : 0 ≤ x := by dsimp only [x]; positivity
    have huPos : (0 : ℚ) < (u : ℚ) := by dsimp only [u]; exact_mod_cast (by omega : 0 < mid'.count true + t)
    have hRPos : (0 : ℚ) < (R : ℚ) := by dsimp only [R]; exact_mod_cast (by omega : 0 < a + u)
    have hR1Pos : (0 : ℚ) < (R : ℚ) + 1 := by linarith
    have hR2Pos : (0 : ℚ) < (R : ℚ) + 2 := by linarith
    have hXPos : 0 < X := by dsimp only [X]; linarith
    have hX1Pos : 0 < X + 1 := by linarith
    have haCast : (a : ℚ) = (R : ℚ) - (u : ℚ) := by
      have : R = a + u := rfl
      have hq : (R : ℚ) = (a : ℚ) + (u : ℚ) := by exact_mod_cast this
      linarith
    have hLdiff : L_init_new - L_init_old =
        (1 + x * (x + 1) / (X * (X + 1))) / (u : ℚ) - ((u : ℚ) + 1) / (X * (X + 1)) := by
      dsimp only [L_init_new, L_init_old, C_new, C_old]
      push_cast
      rw [hpCast, haCast]
      have h1 : x + 1 + (R : ℚ) = X := by dsimp only [X]; ring
      have h2 : x + 1 + ((R : ℚ) + 1) = X + 1 := by dsimp only [X]; ring
      rw [h1, h2]
      field_simp [ne_of_gt huPos, ne_of_gt hRPos, ne_of_gt hR1Pos, ne_of_gt hXPos, ne_of_gt hX1Pos]
      dsimp only [X]; ring
    rw [hLdiff]
    have h1 : 0 ≤ x * (x + 1) / (X * (X + 1)) / (u : ℚ) := by positivity
    have h2 : ((u : ℚ) + 1) / (X * (X + 1)) ≤ ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      dsimp only [X]; nlinarith
    have h3 : (1 + x * (x + 1) / (X * (X + 1))) / (u : ℚ) =
        1 / (u : ℚ) + x * (x + 1) / (X * (X + 1)) / (u : ℚ) := by ring
    linarith
  have hLgapGe : 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2)) ≤ L_gap := by
    dsimp only [L_gap, L_new, L_old]; linarith
  have hdiffEq : ∀ d : ℕ,
      graphK (thresholdGraph (flipBitAt (asympGapCode p a mid' t d) (p + a))) -
        graphK (thresholdGraph (asympGapCode p a mid' t d)) =
      L_gap + c_new / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) -
        c_old / (S0 + (t : ℚ) * (d : ℚ)) := by
    intro d
    set code := asympGapCode p a mid' t d
    have hflip : flipBitAt code j =
        List.replicate p false ++ List.replicate (a + 1) true ++ mid' ++
          List.replicate d false ++ List.replicate t true := by
      have h1 : code = (List.replicate p false ++ List.replicate a true) ++
          false :: (mid' ++ List.replicate d false ++ List.replicate t true) := by
        dsimp only [code, asympGapCode]; simp [List.append_assoc]
      have hlenP : (List.replicate p false ++ List.replicate a true).length = j := by
        dsimp only [j]; simp
      rw [h1, ← hlenP, flipBitAt_split_w18]
      rw [replicate_split_right_w18 a true]; simp [List.append_assoc]
    have hlenEq : (flipBitAt code j).length = code.length := by
      rw [hflip]; dsimp only [code, asympGapCode]; simp; omega
    have hvalOrig : ValidThresholdCode code := by
      refine ⟨by dsimp only [code, asympGapCode]; simp; omega, ?_⟩
      dsimp only [code, asympGapCode]
      rw [List.getLast?_append_of_ne_nil _ (by simp; omega)]
      exact getLast?_replicate_pos_w18 t true ht
    have hvalFlip : ValidThresholdCode (flipBitAt code j) := by
      rw [hflip]
      refine ⟨by simp; omega, ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (by simp; omega)]
      exact getLast?_replicate_pos_w18 t true ht
    have htailOrig : code.tail =
        List.replicate (p - 1) false ++ List.replicate a true ++ [false] ++ mid' ++
          List.replicate d false ++ List.replicate t true := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
      have hsub : 1 + p' - 1 = p' := by omega
      dsimp only [code, asympGapCode]
      rw [hsub, Nat.add_comm 1 p', List.replicate_succ]
      simp [List.append_assoc]
    have htailFlip : (flipBitAt code j).tail =
        List.replicate (p - 1) false ++ List.replicate (a + 1) true ++ mid' ++
          List.replicate d false ++ List.replicate t true := by
      obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
      have hsub : 1 + p' - 1 = p' := by omega
      rw [hflip, hsub, Nat.add_comm 1 p', List.replicate_succ]
      simp [List.append_assoc]
    set psTailD := List.range' (q0 + d) t
    have hpsOrig : onePositionsFrom 1 code.tail = List.range' p a ++ (psMid ++ psTailD) := by
      rw [htailOrig]
      simp only [List.append_assoc, onePositionsFrom_append_w18, onePositionsFrom_replicate_false_w18,
        onePositionsFrom_replicate_true_w18, onePositionsFrom, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.length_replicate, List.length_cons, List.length_nil]
      have h1 : 1 + (p - 1) = p := by omega
      have h2 : p + a + 1 + mid'.length + d = q0 + d := by omega
      rw [h1, h2]
    have hpsFlip : onePositionsFrom 1 (flipBitAt code j).tail = List.range' p (a + 1) ++ (psMid ++ psTailD) := by
      rw [htailFlip]
      simp only [List.append_assoc, onePositionsFrom_append_w18, onePositionsFrom_replicate_false_w18,
        onePositionsFrom_replicate_true_w18, List.nil_append, List.length_replicate]
      have h1 : 1 + (p - 1) = p := by omega
      have h2 : p + (a + 1) = p + a + 1 := by omega
      have h3 : p + a + 1 + mid'.length + d = q0 + d := by omega
      rw [h1, h2, h3]
    have hpsTailDlen : psTailD.length = t := List.length_range'
    have hpsTailDsum : (psTailD.sum : ℚ) = sTail0 + (t : ℚ) * (d : ℚ) := by
      dsimp only [psTailD, sTail0]
      rw [range'_sum_q_w18]; push_cast; ring
    have hpsRestLen : (psMid ++ psTailD).length = u := by
      simp [hpsMidLen, hpsTailDlen, u]
    have hpsOrigLen : (onePositionsFrom 1 code.tail).length = R := by
      rw [hpsOrig, List.length_append, List.length_range', hpsRestLen]
    have hpsFlipLen : (onePositionsFrom 1 (flipBitAt code j).tail).length = R + 1 := by
      rw [hpsFlip, List.length_append, List.length_range', hpsRestLen]; omega
    set Sd : ℚ := S0 + (t : ℚ) * (d : ℚ)
    have hSdPos : 0 < Sd := by dsimp only [Sd]; positivity
    have hS'Pos : 0 < Sd + (j : ℚ) := by positivity
    have hSorigEq : ((onePositionsFrom 1 code.tail).sum : ℚ) = Sd := by
      rw [hpsOrig, List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add, hpsTailDsum]
      dsimp only [Sd, S0]; ring
    have hSflipEq : ((onePositionsFrom 1 (flipBitAt code j).tail).sum : ℚ) = Sd + (j : ℚ) := by
      rw [hpsFlip, List.sum_append, List.sum_append, Nat.cast_add, Nat.cast_add, hpsTailDsum,
        range'_split_right_w18, List.sum_append, List.sum_singleton, Nat.cast_add]
      dsimp only [Sd, S0, j]; push_cast; ring
    have hRestSum : ((psMid ++ psTailD).sum : ℚ) = Sd - ((List.range' p a).sum : ℚ) := by
      rw [List.sum_append, Nat.cast_add, hpsTailDsum]; dsimp only [Sd, S0]; ring
    have hDold : ((psMid ++ psTailD).sum : ℚ) - (u : ℚ) * ((p + a : ℕ) : ℚ) - (u : ℚ) * ((u : ℚ) - 1) / 2 =
        Sd - C_old := by
      rw [hRestSum, range'_sum_q_w18]
      dsimp only [C_old]
      have hRu : (R : ℚ) = (a : ℚ) + (u : ℚ) := by dsimp only [R]; push_cast; ring
      push_cast; rw [hRu]; ring
    have hDnew : ((psMid ++ psTailD).sum : ℚ) - (u : ℚ) * ((p + (a + 1) : ℕ) : ℚ) - (u : ℚ) * ((u : ℚ) - 1) / 2 =
        Sd + (j : ℚ) - C_new := by
      rw [hRestSum, range'_sum_q_w18]
      dsimp only [C_new, j]
      have hRu : (R : ℚ) = (a : ℚ) + (u : ℚ) := by dsimp only [R]; push_cast; ring
      push_cast; rw [hRu]; ring
    -- Evaluate K(code) and K(flipBitAt code j) via Equation (1)
    obtain ⟨_, _, hteleOrig⟩ := whole_code_telescoping_identity code hvalOrig
    obtain ⟨_, _, hteleFlip⟩ := whole_code_telescoping_identity (flipBitAt code j) hvalFlip
    have hlenEqCast : (((flipBitAt code j).length - 1 : ℕ) : ℚ) = ((code.length - 1 : ℕ) : ℚ) := by
      rw [hlenEq]
    rw [← graphK_thresholdGraph_eq_kemenyCode _ hvalOrig, hSorigEq, hpsOrigLen, hpsOrig] at hteleOrig
    rw [← graphK_thresholdGraph_eq_kemenyCode _ hvalFlip, hSflipEq, hpsFlipLen, hpsFlip, hlenEqCast] at hteleFlip
    have huPosN : 1 ≤ u := by dsimp only [u]; omega
    have hteleOld1 := wholeCodeTeleSum_range'_append Sd p a (psMid ++ psTailD) (by rw [hpsRestLen]; exact huPosN)
    have hteleNew1 := wholeCodeTeleSum_range'_append (Sd + (j : ℚ)) p (a + 1) (psMid ++ psTailD) (by rw [hpsRestLen]; exact huPosN)
    dsimp only at hteleOld1 hteleNew1
    rw [hteleOld1, hpsRestLen, hDold] at hteleOrig
    rw [hteleNew1, hpsRestLen, hDnew] at hteleFlip
    have hprefOld := wholeCodeTeleSum_prefix_affine_in_shift psMid psTailD t sTail0 S0 ((t : ℚ) * (d : ℚ))
      ht hpsTailDlen hpsTailDsum
    have hprefNew := wholeCodeTeleSum_prefix_affine_in_shift psMid psTailD t sTail0 (S0 + (j : ℚ)) ((t : ℚ) * (d : ℚ))
      ht hpsTailDlen hpsTailDsum
    have hS'rew : Sd + (j : ℚ) = (S0 + (j : ℚ)) + (t : ℚ) * (d : ℚ) := by dsimp only [Sd]; ring
    rw [show Sd = S0 + (t : ℚ) * (d : ℚ) from rfl, hprefOld,
      wholeCodeTeleSum_range'_only (S0 + (t : ℚ) * (d : ℚ)) (q0 + d) t ht] at hteleOrig
    rw [hS'rew, hprefNew,
      wholeCodeTeleSum_range'_only ((S0 + (j : ℚ)) + (t : ℚ) * (d : ℚ)) (q0 + d) t ht] at hteleFlip
    have hauR : a + u = R := rfl
    have ha1uR : a + 1 + u = R + 1 := by omega
    rw [hauR] at hteleOrig
    rw [ha1uR] at hteleFlip
    have hKorigEq : graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ) +
        ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ)) = L_old + c_old / Sd := by
      have hmul : Sd * (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ) +
          ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) = Sd * (L_old + c_old / Sd) := by
        have h1 : Sd * (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ) +
            ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) =
            Sd * (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ)) +
              ((t : ℚ) - 1) * Sd / (((q0 + d : ℕ) : ℚ) + (t : ℚ)) := by ring
        rw [h1]
        change (S0 + (t : ℚ) * (d : ℚ)) * _ + _ = _
        rw [hteleOrig]
        dsimp only [Sd, L_old, L_init_old, c_old, mSlope_old, mConst_old]
        have hSdNe : S0 + (t : ℚ) * (d : ℚ) ≠ 0 := ne_of_gt hSdPos
        field_simp [hSdNe]
        ring
      exact mul_left_cancel₀ (ne_of_gt hSdPos) hmul
    have hKflipEq : graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ) +
        ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ)) = L_new + c_new / (Sd + (j : ℚ)) := by
      have hmul : (Sd + (j : ℚ)) * (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ) +
          ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) = (Sd + (j : ℚ)) * (L_new + c_new / (Sd + (j : ℚ))) := by
        have h1 : (Sd + (j : ℚ)) * (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ) +
            ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) =
            (Sd + (j : ℚ)) * (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ)) +
              ((t : ℚ) - 1) * (Sd + (j : ℚ)) / (((q0 + d : ℕ) : ℚ) + (t : ℚ)) := by ring
        rw [h1, hS'rew, hteleFlip]
        dsimp only [L_new, L_init_new, c_new, mSlope_new, mConst_new]
        have hS'Ne : S0 + (j : ℚ) + (t : ℚ) * (d : ℚ) ≠ 0 := by
          have : S0 + (j : ℚ) + (t : ℚ) * (d : ℚ) = Sd + (j : ℚ) := by dsimp only [Sd]; ring
          rw [this]; exact ne_of_gt hS'Pos
        field_simp [hS'Ne]
        ring
      exact mul_left_cancel₀ (ne_of_gt hS'Pos) hmul
    have hsub : graphK (thresholdGraph (flipBitAt code j)) - graphK (thresholdGraph code) =
        (graphK (thresholdGraph (flipBitAt code j)) - ((code.length - 1 : ℕ) : ℚ) +
          ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) -
        (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ) +
          ((t : ℚ) - 1) / (((q0 + d : ℕ) : ℚ) + (t : ℚ))) := by ring
    rw [hsub, hKflipEq, hKorigEq]
    dsimp only [L_gap, Sd]
    have hrew : S0 + (t : ℚ) * (d : ℚ) + (j : ℚ) = S0 + (j : ℚ) + (t : ℚ) * (d : ℚ) := by ring
    rw [hrew]; ring
  refine ⟨⟨L_gap, c_old, c_new, S0, hLgapGe, hS0pos, hdiffEq⟩, ?_⟩
  have hLgapPos : 0 < L_gap :=
    lt_of_lt_of_le (hlimPos R u (by omega) (by omega) (by omega)) hLgapGe
  obtain ⟨D0, hD0⟩ := exists_nat_gt ((|c_new| + |c_old|) / ((t : ℚ) * L_gap) + 1)
  refine ⟨D0, fun d hd => ?_⟩
  have hdGt : (|c_new| + |c_old|) / ((t : ℚ) * L_gap) < (d : ℚ) := by
    have h1 : (D0 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have htPos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have htdPos : 0 < (t : ℚ) * (d : ℚ) := by
    have : 0 < (d : ℚ) := lt_of_le_of_lt (by positivity) hdGt
    exact mul_pos htPos this
  have hDen1 : (t : ℚ) * (d : ℚ) < S0 + (t : ℚ) * (d : ℚ) := by linarith
  have hDen2 : (t : ℚ) * (d : ℚ) < S0 + (j : ℚ) + (t : ℚ) * (d : ℚ) := by
    have : (0 : ℚ) ≤ (j : ℚ) := by positivity
    linarith
  have hb1 : -(|c_old| / ((t : ℚ) * (d : ℚ))) ≤ -(c_old / (S0 + (t : ℚ) * (d : ℚ))) := by
    have h1 : c_old / (S0 + (t : ℚ) * (d : ℚ)) ≤ |c_old| / (S0 + (t : ℚ) * (d : ℚ)) :=
      div_le_div_of_nonneg_right (le_abs_self c_old) (by linarith)
    have h2 : |c_old| / (S0 + (t : ℚ) * (d : ℚ)) ≤ |c_old| / ((t : ℚ) * (d : ℚ)) :=
      div_le_div_of_nonneg_left (abs_nonneg c_old) htdPos hDen1.le
    linarith
  have hb2 : -(|c_new| / ((t : ℚ) * (d : ℚ))) ≤ c_new / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) := by
    have h1 : -|c_new| / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) ≤ c_new / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) :=
      div_le_div_of_nonneg_right (neg_abs_le c_new) (by linarith)
    have h2 : |c_new| / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) ≤ |c_new| / ((t : ℚ) * (d : ℚ)) :=
      div_le_div_of_nonneg_left (abs_nonneg c_new) htdPos hDen2.le
    have h3 : -|c_new| / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ)) =
        -(|c_new| / (S0 + (j : ℚ) + (t : ℚ) * (d : ℚ))) := by ring
    linarith
  have hbound : (|c_new| + |c_old|) / ((t : ℚ) * (d : ℚ)) < L_gap := by
    have hprod := (div_lt_iff₀ (mul_pos htPos hLgapPos)).mp hdGt
    rw [div_lt_iff₀ htdPos]
    linarith
  have hdiff := hdiffEq d
  have hsum : (|c_new| + |c_old|) / ((t : ℚ) * (d : ℚ)) =
      |c_new| / ((t : ℚ) * (d : ℚ)) + |c_old| / ((t : ℚ) * (d : ℚ)) := by ring
  linarith

/-! ### Part II.5: Kernel-Verified `10^9` Improving Flip at Bit `19,103,203` (First Bit of Second One-Run) -/

/-- Run-length specification of `flipBitAt code10e9 19103203` (flipping the
first bit of the second one-run of `code10e9`, an interior-run boundary bit,
from `true` to `false`). -/
def runs10e9_flip19103203 : List (Bool × ℕ) :=
  [(true, 5332471), (false, 13770732), (true, 24590544), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]

private theorem flipBitAt_runs_head_right_w18 (pre post : List (Bool × ℕ)) (b : Bool) (L₁ L₂ : ℕ) :
    flipBitAt (false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post))
        (1 + runsLen pre + L₁) =
      false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post) := by
  let pref := false :: (expandRuns pre ++ List.replicate L₁ b)
  let suf := List.replicate L₂ (!b) ++ expandRuns post
  have hprefLen : pref.length = 1 + runsLen pre + L₁ := by
    simp only [pref, List.length_cons, List.length_append, expandRuns_length_w18, List.length_replicate]
    omega
  have h1 : false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post) = pref ++ (!b) :: suf := by
    simp only [expandRuns_append_w18, expandRuns, List.append_nil, pref, suf]
    rw [List.replicate_succ (n := L₂) (a := !b)]
    simp only [List.cons_append, List.append_assoc]
  have h2 : false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post) = pref ++ (!(!b)) :: suf := by
    simp only [Bool.not_not, expandRuns_append_w18, expandRuns, List.append_nil, pref, suf]
    rw [replicate_split_right_w18 L₁ b]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [h1, ← hprefLen, flipBitAt_split_w18, h2]

/-- **Kernel-Verified `10^9` Improving Flip at Bit `19,103,203` (`XFER.W18KSC.BILLION_FLIP`):**
While all four boundary moves `M1..M4` fail on the billion-vertex witness
`code10e9`, flipping 0-based bit `19,103,203` (the first bit of the second
one-run of `code10e9`, an interior-run boundary bit, not strictly inside the
middle of a run) strictly increases `graphK (thresholdGraph code10e9)`
(verified in exact kernel rational arithmetic via `kemenyCode_expandRuns`, without
untrusted compiler evaluation). -/
theorem ten_to_nine_bit_19103203_improves :
    code10e9.length = 10 ^ 9 ∧
    flipBitAt code10e9 19103203 = false :: expandRuns runs10e9_flip19103203 ∧
    graphK (thresholdGraph code10e9) < graphK (thresholdGraph (flipBitAt code10e9 19103203)) := by
  have hlen : code10e9.length = 10 ^ 9 := by
    rw [code10e9, List.length_cons, expandRuns_length_w18]; rfl
  have hflip : flipBitAt code10e9 19103203 = false :: expandRuns runs10e9_flip19103203 := by
    have h1 : runs10e9 = [(true, 5332471)] ++ [(false, 13770731), (!false, 24590544 + 1)] ++
        [(false, 19623765), (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)] := rfl
    have h2 : runs10e9_flip19103203 = [(true, 5332471)] ++ [(false, 13770731 + 1), (!false, 24590544)] ++
        [(false, 19623765), (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)] := rfl
    have hidx : (19103203 : ℕ) = 1 + runsLen [(true, 5332471)] + 13770731 := rfl
    rw [code10e9, h1, h2, hidx]
    exact flipBitAt_runs_head_right_w18 [(true, 5332471)]
      [(false, 19623765), (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
      false 13770731 24590544
  have hKorig : graphK (thresholdGraph code10e9) = kemenyRuns runs10e9 := by
    have hval10 : ValidThresholdCode (false :: expandRuns runs10e9) :=
      valid_expandRuns_snoc_true_w18
        [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
         (true, 51012), (false, 445851004), (true, 3553), (false, 490776916)] 1
    rw [code10e9, graphK_thresholdGraph_eq_kemenyCode _ hval10, kemenyCode_expandRuns]
  have hKflip : graphK (thresholdGraph (flipBitAt code10e9 19103203)) =
      kemenyRuns runs10e9_flip19103203 := by
    have hvalFlip : ValidThresholdCode (false :: expandRuns runs10e9_flip19103203) :=
      valid_expandRuns_snoc_true_w18
        [(true, 5332471), (false, 13770732), (true, 24590544), (false, 19623765),
         (true, 51012), (false, 445851004), (true, 3553), (false, 490776916)] 1
    rw [hflip, graphK_thresholdGraph_eq_kemenyCode _ hvalFlip, kemenyCode_expandRuns]
  refine ⟨hlen, hflip, ?_⟩
  rw [hKorig, hKflip]
  norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue,
    runs10e9, runs10e9_flip19103203]

/-! ## Part III. Frankl `FC(4, 10)` Exact In-Kernel `20 <= fcFour 10` Certificate & Conditional `fcFour 10 <= 24` Reduction -/

/-! ### Part III.1: Liu's 19-Block `Fin 10` Certificate and Unconditional `20 <= fcFour 10` -/

private def fromMask (n mask : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => mask.testBit i.val

private def maskFamily (n : ℕ) (masks : List ℕ) : Family (Fin n) :=
  (masks.map (fromMask n)).toFinset

private def basisTest {α : Type} [Fintype α] [DecidableEq α] (i : α) (C : Family α) : Family α :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ c ∈ C, c ⊆ s

private theorem basis_stable {α : Type} [Fintype α] [DecidableEq α] (G : Family α)
    (i : α) (C : Family α) (coverage : ∀ g ∈ G, i ∈ g → ∃ c ∈ C, c ⊆ g) :
    StableTest G (basisTest i C) := by
  have join (a b : Finset α) (ha : i ∉ a ∨ ∃ c ∈ C, c ⊆ a)
      (hb : i ∉ b ∨ ∃ c ∈ C, c ⊆ b) : a ∪ b ∈ basisTest i C := by
    simp only [basisTest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rcases ha with ha | ⟨c, hc, hle⟩
    · rcases hb with hb | ⟨c, hc, hle⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨c, hc, hle.trans Finset.subset_union_right⟩
    · exact Or.inr ⟨c, hc, hle.trans Finset.subset_union_left⟩
  constructor
  · intro a ha b hb
    exact join _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  · intro a ha g hg
    exact join _ _ (Finset.mem_filter.mp ha).2 (or_iff_not_imp_left.mpr fun hi =>
      coverage _ hg (not_not.mp hi))

/-- Liu's 19-block 4-uniform non-FC family on `Fin 10` (`nonfc_n10_19blocks.json`). -/
def blocks10_19 : Family (Fin 10) :=
  maskFamily 10 [15, 23, 27, 39, 43, 71, 75, 135, 139, 240, 263, 267, 368, 432, 519, 523, 624, 688, 848]

/-- Generating basis families `K_i` for each of the 10 points of `blocks10_19`. -/
def basis10 (i : Fin 10) : Family (Fin 10) :=
  maskFamily 10 <| match i.val with
    | 0 => [7, 11]
    | 1 => [7, 11]
    | 2 => [7]
    | 3 => [11]
    | 4 => [23, 27, 240, 368, 432, 624, 688, 848]
    | 5 => [39, 43, 240, 368, 432, 624, 688]
    | 6 => [71, 75, 240, 368, 624, 848]
    | 7 => [135, 139, 240, 432, 688]
    | 8 => [263, 267, 368, 432, 848]
    | _ => [519, 523, 624, 688, 848]

/-- The 10 stable test families for `blocks10_19`. -/
def test10 (i : Fin 10) : Family (Fin 10) :=
  basisTest i (basis10 i)

/-- Exact nonnegative integer multipliers for the 10 test families of `blocks10_19`. -/
def multiplier10 (i : Fin 10) : ℕ :=
  ([4770, 4770, 1736, 1736, 752, 545, 395, 267, 256, 256] : List ℕ)[i.val]?.getD 0

/-- Exact weighted frequency margin of `blocks10_19` at coordinate `x : Fin 10`. -/
def margin10 (x : Fin 10) : ℤ :=
  ∑ i : Fin 10, (multiplier10 i : ℤ) * frequencyRow (test10 i) x

/-- Certified exact 10 coordinate margins of `blocks10_19`. -/
def margin10Values (x : Fin 10) : ℤ :=
  ([-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066] : List ℤ)[x.val]?.getD 0

-- Fast kernel fiber decomposition `Fin 4 ⊕ Fin 6 ≃ Fin 10` for exact `frequencyRow` evaluation
private def e46 : Fin 4 ⊕ Fin 6 ≃ Fin 10 := finSumFinEquiv

private def setEquiv46 : (Finset (Fin 4) × Finset (Fin 6)) ≃ Finset (Fin 10) where
  toFun pt := (pt.1.disjSum pt.2).map e46.toEmbedding
  invFun s :=
    let s' := s.map e46.symm.toEmbedding
    (s'.toLeft, s'.toRight)
  left_inv := fun ⟨p, t⟩ => by
    ext i <;> simp [Finset.mem_toLeft, Finset.mem_toRight]
  right_inv := fun s => by
    ext x
    obtain ⟨y, rfl⟩ := e46.surjective x
    cases y <;> simp [Finset.mem_toLeft, Finset.mem_toRight]

private theorem mem_setEquiv46_inl (p : Finset (Fin 4)) (t : Finset (Fin 6)) (i : Fin 4) :
    e46 (.inl i) ∈ setEquiv46 (p, t) ↔ i ∈ p := by
  simp [setEquiv46]

private theorem mem_setEquiv46_inr (p : Finset (Fin 4)) (t : Finset (Fin 6)) (k : Fin 6) :
    e46 (.inr k) ∈ setEquiv46 (p, t) ↔ k ∈ t := by
  simp [setEquiv46]

private def core4A : Finset (Fin 4) := {0, 1, 2}
private def core4B : Finset (Fin 4) := {0, 1, 3}
private def hasCore4 (p : Finset (Fin 4)) : Bool := decide (core4A ⊆ p ∨ core4B ⊆ p)
private def prefTest4 (i : Fin 4) : Family (Fin 4) :=
  Finset.univ.filter fun p => i ∉ p ∨ (i ∈ core4A ∧ core4A ⊆ p) ∨ (i ∈ core4B ∧ core4B ⊆ p)
private def rich4 : Family (Fin 4) := Finset.univ.filter fun p => hasCore4 p
private def seed6 : Family (Fin 6) := maskFamily 6 [15, 23, 27, 39, 43, 53]
private def seed6Test (k : Fin 6) : Family (Fin 6) := basisTest k (seed6.filter (k ∈ ·))

private theorem full_row_w18 {α : Type} [Fintype α] [DecidableEq α] (x : α) :
    frequencyRow (Finset.univ : Family α) x = 0 := by
  open scoped symmDiff in
  let flip : Finset α ≃ Finset α :=
    (show Function.Involutive (fun s : Finset α => s ∆ {x}) from
      fun _ => symmDiff_symmDiff_cancel_right ..).toPerm
  have h (s : Finset α) : (if x ∈ flip s then (1 : ℤ) else -1) = -(if x ∈ s then (1 : ℤ) else -1) := by
    simp only [flip, Function.Involutive.toPerm, Equiv.coe_fn_mk, Finset.mem_symmDiff,
      Finset.mem_singleton, and_false, true_and, not_true_eq_false, false_or]
    split_ifs <;> simp_all
  have eq := flip.sum_comp (fun s => if x ∈ s then (1 : ℤ) else -1)
  simp only [h, Finset.sum_neg_distrib] at eq
  change (∑ s ∈ (Finset.univ : Family α), if x ∈ s then (1 : ℤ) else -1) = 0
  omega

private theorem test10_inl_iff (i : Fin 4) (p : Finset (Fin 4)) (t : Finset (Fin 6)) :
    setEquiv46 (p, t) ∈ test10 (e46 (.inl i)) ↔ p ∈ prefTest4 i := by
  have hsub7 : fromMask 10 7 ⊆ setEquiv46 (p, t) ↔ core4A ⊆ p := by
    constructor
    · intro h x hx
      have hx10 : e46 (.inl x) ∈ fromMask 10 7 := by
        revert x hx; decide +kernel
      exact (mem_setEquiv46_inl p t x).mp (h hx10)
    · intro h y hy
      have hy4 : ∃ x ∈ core4A, e46 (.inl x) = y := by
        revert y hy; decide +kernel
      obtain ⟨x, hx, rfl⟩ := hy4
      exact (mem_setEquiv46_inl p t x).mpr (h hx)
  have hsub11 : fromMask 10 11 ⊆ setEquiv46 (p, t) ↔ core4B ⊆ p := by
    constructor
    · intro h x hx
      have hx10 : e46 (.inl x) ∈ fromMask 10 11 := by
        revert x hx; decide +kernel
      exact (mem_setEquiv46_inl p t x).mp (h hx10)
    · intro h y hy
      have hy4 : ∃ x ∈ core4B, e46 (.inl x) = y := by
        revert y hy; decide +kernel
      obtain ⟨x, hx, rfl⟩ := hy4
      exact (mem_setEquiv46_inl p t x).mpr (h hx)
  have hb0 : basis10 (e46 (.inl 0)) = {fromMask 10 7, fromMask 10 11} := by decide +kernel
  have hb1 : basis10 (e46 (.inl 1)) = {fromMask 10 7, fromMask 10 11} := by decide +kernel
  have hb2 : basis10 (e46 (.inl 2)) = {fromMask 10 7} := by decide +kernel
  have hb3 : basis10 (e46 (.inl 3)) = {fromMask 10 11} := by decide +kernel
  have hcMem : (0 : Fin 4) ∈ core4A ∧ (0 : Fin 4) ∈ core4B ∧ (1 : Fin 4) ∈ core4A ∧ (1 : Fin 4) ∈ core4B ∧
      (2 : Fin 4) ∈ core4A ∧ (2 : Fin 4) ∉ core4B ∧ (3 : Fin 4) ∉ core4A ∧ (3 : Fin 4) ∈ core4B := by
    decide +kernel
  fin_cases i
  · simp only [Fin.zero_eta, test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb0, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, hsub7, hsub11]
    tauto
  · simp only [Fin.mk_one, test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb1, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left, hsub7, hsub11]
    tauto
  · change setEquiv46 (p, t) ∈ test10 (e46 (.inl 2)) ↔ p ∈ prefTest4 2
    simp only [test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb2, Finset.mem_singleton, exists_eq_left, hsub7]
    tauto
  · change setEquiv46 (p, t) ∈ test10 (e46 (.inl 3)) ↔ p ∈ prefTest4 3
    simp only [test10, basisTest, prefTest4, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_setEquiv46_inl, hb3, Finset.mem_singleton, exists_eq_left, hsub11]
    tauto

private theorem test10_inr_iff (k : Fin 6) (p : Finset (Fin 4)) (t : Finset (Fin 6)) :
    setEquiv46 (p, t) ∈ test10 (e46 (.inr k)) ↔ hasCore4 p = true ∨ t ∈ seed6Test k := by
  -- Pre-verify the exact membership structure of basis10 (e46 (.inr k)) on the 19 masks
  have hbasisEq : ∀ c : Finset (Fin 10),
      c ∈ basis10 (e46 (.inr k)) ↔
        c = setEquiv46 (core4A, {k}) ∨ c = setEquiv46 (core4B, {k}) ∨
        ∃ b ∈ seed6.filter (k ∈ ·), c = setEquiv46 (∅, b) := by
    revert k
    decide +kernel
  have hsubEq : ∀ (p0 : Finset (Fin 4)) (t0 : Finset (Fin 6)),
      setEquiv46 (p0, t0) ⊆ setEquiv46 (p, t) ↔ p0 ⊆ p ∧ t0 ⊆ t := by
    intro p0 t0
    constructor
    · intro h
      refine ⟨fun i hi => (mem_setEquiv46_inl p t i).mp (h ((mem_setEquiv46_inl p0 t0 i).mpr hi)),
              fun x hx => (mem_setEquiv46_inr p t x).mp (h ((mem_setEquiv46_inr p0 t0 x).mpr hx))⟩
    · rintro ⟨hp, ht⟩ y hy
      obtain ⟨z, rfl⟩ := e46.surjective y
      cases z with
      | inl i => exact (mem_setEquiv46_inl p t i).mpr (hp ((mem_setEquiv46_inl p0 t0 i).mp hy))
      | inr x => exact (mem_setEquiv46_inr p t x).mpr (ht ((mem_setEquiv46_inr p0 t0 x).mp hy))
  simp only [test10, basisTest, seed6Test, hasCore4, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_setEquiv46_inr]
  constructor
  · rintro (hk | ⟨c, hc, hsub⟩)
    · exact Or.inr (Or.inl hk)
    · rcases (hbasisEq c).mp hc with rfl | rfl | ⟨b, hb, rfl⟩
      · exact Or.inl (Or.inl ((hsubEq _ _).mp hsub).1)
      · exact Or.inl (Or.inr ((hsubEq _ _).mp hsub).1)
      · exact Or.inr (Or.inr ⟨b, Finset.mem_filter.mp hb, ((hsubEq _ _).mp hsub).2⟩)
  · rintro ((hA | hB) | (hk | ⟨b, hb, hbt⟩))
    · by_cases hk : k ∈ t
      · refine Or.inr ⟨setEquiv46 (core4A, {k}), (hbasisEq _).mpr (Or.inl rfl),
          (hsubEq _ _).mpr ⟨hA, Finset.singleton_subset_iff.mpr hk⟩⟩
      · exact Or.inl hk
    · by_cases hk : k ∈ t
      · refine Or.inr ⟨setEquiv46 (core4B, {k}), (hbasisEq _).mpr (Or.inr (Or.inl rfl)),
          (hsubEq _ _).mpr ⟨hB, Finset.singleton_subset_iff.mpr hk⟩⟩
      · exact Or.inl hk
    · exact Or.inl hk
    · exact Or.inr ⟨setEquiv46 (∅, b), (hbasisEq _).mpr (Or.inr (Or.inr ⟨b, Finset.mem_filter.mpr hb, rfl⟩)),
        (hsubEq _ _).mpr ⟨Finset.empty_subset _, hbt⟩⟩

private theorem freq_split_inl (F : Family (Fin 10)) (P : Finset (Fin 4) → Finset (Fin 6) → Prop)
    [∀ p t, Decidable (P p t)]
    (hF : ∀ p t, setEquiv46 (p, t) ∈ F ↔ P p t) (j : Fin 4) :
    frequencyRow F (e46 (.inl j)) =
      ∑ p : Finset (Fin 4), ∑ t : Finset (Fin 6),
        if P p t then (if j ∈ p then (1 : ℤ) else -1) else 0 := by
  have h1 : frequencyRow F (e46 (.inl j)) =
      ∑ s : Finset (Fin 10), if s ∈ F then (if e46 (.inl j) ∈ s then (1 : ℤ) else -1) else 0 := by
    change (∑ s ∈ F, if e46 (.inl j) ∈ s then (1 : ℤ) else -1) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← setEquiv46.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [hF p t, mem_setEquiv46_inl]

private theorem freq_split_inr (F : Family (Fin 10)) (P : Finset (Fin 4) → Finset (Fin 6) → Prop)
    [∀ p t, Decidable (P p t)]
    (hF : ∀ p t, setEquiv46 (p, t) ∈ F ↔ P p t) (x : Fin 6) :
    frequencyRow F (e46 (.inr x)) =
      ∑ p : Finset (Fin 4), ∑ t : Finset (Fin 6),
        if P p t then (if x ∈ t then (1 : ℤ) else -1) else 0 := by
  have h1 : frequencyRow F (e46 (.inr x)) =
      ∑ s : Finset (Fin 10), if s ∈ F then (if e46 (.inr x) ∈ s then (1 : ℤ) else -1) else 0 := by
    change (∑ s ∈ F, if e46 (.inr x) ∈ s then (1 : ℤ) else -1) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, ← setEquiv46.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [hF p t, mem_setEquiv46_inr]

private theorem freq_test10_inl_inl (i j : Fin 4) :
    frequencyRow (test10 (e46 (.inl i))) (e46 (.inl j)) = 64 * frequencyRow (prefTest4 i) j := by
  rw [freq_split_inl _ (fun p _ => p ∈ prefTest4 i) (test10_inl_iff i) j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  change (∑ p : Finset (Fin 4), (64 : ℤ) * (if p ∈ prefTest4 i then (if j ∈ p then (1 : ℤ) else -1) else 0)) = _
  rw [← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  rfl

private theorem freq_test10_inl_inr (i : Fin 4) (x : Fin 6) :
    frequencyRow (test10 (e46 (.inl i))) (e46 (.inr x)) = 0 := by
  rw [freq_split_inr _ (fun p _ => p ∈ prefTest4 i) (test10_inl_iff i) x]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ prefTest4 i
  · simp only [hp, ↓reduceIte]
    exact full_row_w18 x
  · simp [hp]

private theorem freq_test10_inr_inl (k : Fin 6) (j : Fin 4) :
    frequencyRow (test10 (e46 (.inr k))) (e46 (.inl j)) =
      (64 - ((seed6Test k).card : ℤ)) * frequencyRow rich4 j := by
  rw [freq_split_inl _ (fun p t => hasCore4 p = true ∨ t ∈ seed6Test k) (test10_inr_iff k) j]
  have hinner : ∀ p : Finset (Fin 4),
      (∑ t : Finset (Fin 6),
        if hasCore4 p = true ∨ t ∈ seed6Test k then (if j ∈ p then (1 : ℤ) else -1) else 0) =
      (((seed6Test k).card : ℤ) * (if j ∈ p then (1 : ℤ) else -1)) +
        (64 - ((seed6Test k).card : ℤ)) *
          (if p ∈ rich4 then (if j ∈ p then (1 : ℤ) else -1) else 0) := by
    intro p
    cases hc : hasCore4 p with
    | true =>
      have hpr : p ∈ rich4 := by simp [rich4, hc]
      simp only [hpr, true_or, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul]
      change (64 : ℤ) * _ = _
      ring
    | false =>
      have hpr : p ∉ rich4 := by simp [rich4, hc]
      simp only [hpr, Bool.false_eq_true, false_or, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
  have hfull : (∑ p : Finset (Fin 4), if j ∈ p then (1 : ℤ) else -1) = 0 := full_row_w18 j
  rw [hfull, mul_zero, zero_add]
  rfl

private theorem freq_test10_inr_inr (k x : Fin 6) :
    frequencyRow (test10 (e46 (.inr k))) (e46 (.inr x)) = 13 * frequencyRow (seed6Test k) x := by
  rw [freq_split_inr _ (fun p t => hasCore4 p = true ∨ t ∈ seed6Test k) (test10_inr_iff k) x]
  have hinner : ∀ p : Finset (Fin 4),
      (∑ t : Finset (Fin 6),
        if hasCore4 p = true ∨ t ∈ seed6Test k then (if x ∈ t then (1 : ℤ) else -1) else 0) =
      if p ∉ rich4 then frequencyRow (seed6Test k) x else 0 := by
    intro p
    cases hc : hasCore4 p with
    | true =>
      have hpr : p ∈ rich4 := by simp [rich4, hc]
      simp only [hpr, true_or, ↓reduceIte, not_true_eq_false]
      exact full_row_w18 x
    | false =>
      have hpr : p ∉ rich4 := by simp [rich4, hc]
      simp only [hpr, Bool.false_eq_true, false_or, ↓reduceIte, not_false_eq_true]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      rfl
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard13 : (Finset.univ.filter fun p : Finset (Fin 4) => p ∉ rich4).card = 13 := by
    decide +kernel
  rw [hcard13]
  rfl

private theorem margin10_exact (x : Fin 10) : margin10 x = margin10Values x := by
  obtain ⟨y, rfl⟩ := e46.surjective x
  unfold margin10
  rw [← e46.sum_comp, Fintype.sum_sum_type]
  cases y with
  | inl j =>
    simp_rw [freq_test10_inl_inl, freq_test10_inr_inl]
    revert j
    decide +kernel
  | inr k =>
    simp_rw [freq_test10_inl_inr, freq_test10_inr_inr]
    revert k
    decide +kernel

/-- **In-Kernel Frankl `FC(4, 10)` Lower Bound (`20 <= fcFour 10`) and Recurrence Lifts
(`XFER.W18KSC.FC4_LOWER20`):**
Certifies Liu's 19-block `Fin 10` separator `blocks10_19` in pure kernel
arithmetic (zero external hypotheses, no untrusted compiler evaluation):
1. `blocks10_19.card = 19` and `FourUniform blocks10_19`.
2. All 10 test families `test10 i` satisfy `StableTest blocks10_19 (test10 i)`.
3. Exact coordinate margins `margin10 x = margin10Values x`
   (`-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066`, all `<= -884 < 0`).
4. `PoonenNonFC blocks10_19` and `HasDeficientExtension blocks10_19`.
5. Unconditional lower bounds **`20 <= fcFour 10`**, **`41 <= fcFour 14`**,
   **`70 <= fcFour 18`**, and **`107 <= fcFour 22`**. -/
theorem frankl_fc4_10_ge_20_and_recurrence_lifts :
    blocks10_19.card = 19 ∧
    FourUniform blocks10_19 ∧
    (∀ i : Fin 10, StableTest blocks10_19 (test10 i)) ∧
    (∀ x : Fin 10, margin10 x = margin10Values x) ∧
    (∀ x : Fin 10, margin10 x ≤ -884) ∧
    PoonenNonFC blocks10_19 ∧
    HasDeficientExtension blocks10_19 ∧
    20 ≤ fcFour 10 ∧
    41 ≤ fcFour 14 ∧
    70 ≤ fcFour 18 ∧
    107 ≤ fcFour 22 := by
  have hcard : blocks10_19.card = 19 := by decide +kernel
  have hunif : FourUniform blocks10_19 := by unfold FourUniform; decide +kernel
  have hcov : ∀ i : Fin 10, ∀ g ∈ blocks10_19, i ∈ g → ∃ c ∈ basis10 i, c ⊆ g := by
    decide +kernel
  have hstab : ∀ i : Fin 10, StableTest blocks10_19 (test10 i) :=
    fun i => basis_stable blocks10_19 i (basis10 i) (hcov i)
  have hboundVals : ∀ x : Fin 10, margin10Values x ≤ -884 := by decide +kernel
  have hle884 : ∀ x : Fin 10, margin10 x ≤ -884 :=
    fun x => (margin10_exact x).le.trans (hboundVals x)
  have hneg : ∀ x : Fin 10, ∑ i : Fin 10, (multiplier10 i : ℤ) * frequencyRow (test10 i) x < 0 :=
    fun x => (hle884 x).trans_lt (by decide)
  have hpoonen : PoonenNonFC blocks10_19 :=
    strict_multiplier_excludes_poonen_weight blocks10_19 test10 multiplier10 hstab hneg
  have hdef : HasDeficientExtension blocks10_19 :=
    strict_multiplier_gives_deficient_extension blocks10_19 test10 multiplier10 hstab hneg
  have hfc10 : 20 ≤ fcFour 10 := by
    by_contra hlt
    have hle19 : fcFour 10 ≤ 19 := by omega
    exact (fc_four_forcing_threshold 10 19).mp hle19 blocks10_19 hunif (by omega) hdef
  have h14 := frankl_fc_four_threshold_recurrence 10
  have h18 := frankl_fc_four_threshold_recurrence 14
  have h22 := frankl_fc_four_threshold_recurrence 18
  norm_num at h14 h18 h22
  exact ⟨hcard, hunif, hstab, margin10_exact, hle884, hpoonen, hdef, hfc10,
    by omega, by omega, by omega⟩

/-! ### Part III.2: Subfamily / Vertex-Deletion Preservation, Double-Counting, `24 -> 15 -> {9, 10, 11}` Reduction, and Conditional `fcFour 10 <= 24` -/

/-- Degree of vertex `v` in a family `H` on `Fin n`. -/
def vertexDegree {n : ℕ} (H : Family (Fin n)) (v : Fin n) : ℕ :=
  (H.filter (v ∈ ·)).card

/-- Pullback of a subset of `Fin (n + 1)` along `v.succAbove : Fin n → Fin (n + 1)`. -/
def pullbackSet {n : ℕ} (v : Fin (n + 1)) (g : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => v.succAbove j ∈ g

/-- Pushforward of a subset of `Fin n` along `v.succAbove : Fin n ↪ Fin (n + 1)`. -/
def pushforwardSet {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨v.succAbove, v.succAbove_right_injective⟩

/-- Deletion of vertex `v` from `H`: all blocks of `H` avoiding `v`, transported
to `Fin n` via `pullbackSet v`. -/
def deleteVertexFamily {n : ℕ} (v : Fin (n + 1)) (H : Family (Fin (n + 1))) : Family (Fin n) :=
  (H.filter (v ∉ ·)).image (pullbackSet v)

private theorem notMem_pushforwardSet {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) :
    v ∉ pushforwardSet v s := by
  simp only [pushforwardSet, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro j _
  exact Fin.succAbove_ne v j

private theorem pullback_pushforward {n : ℕ} (v : Fin (n + 1)) (s : Finset (Fin n)) :
    pullbackSet v (pushforwardSet v s) = s := by
  ext j
  simp [pullbackSet, pushforwardSet]

private theorem pushforward_pullback {n : ℕ} (v : Fin (n + 1)) {g : Finset (Fin (n + 1))}
    (hv : v ∉ g) : pushforwardSet v (pullbackSet v g) = g := by
  ext x
  simp only [pushforwardSet, pullbackSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hx
    have hne : x ≠ v := fun h => hv (h ▸ hx)
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨j, hx, rfl⟩

private theorem pushforward_union {n : ℕ} (v : Fin (n + 1)) (a b : Finset (Fin n)) :
    pushforwardSet v (a ∪ b) = pushforwardSet v a ∪ pushforwardSet v b := by
  ext x
  simp only [pushforwardSet, Finset.mem_map, Finset.mem_union, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj | hj, rfl⟩
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, Or.inl hj, rfl⟩
    · exact ⟨j, Or.inr hj, rfl⟩

private theorem pullback_insert_self {n : ℕ} (v : Fin (n + 1)) (g : Finset (Fin (n + 1))) :
    pullbackSet v (insert v g) = pullbackSet v g := by
  ext j
  simp [pullbackSet]

private theorem insert_pushforward_pullback {n : ℕ} (v : Fin (n + 1)) {g : Finset (Fin (n + 1))}
    (hv : v ∈ g) : insert v (pushforwardSet v (pullbackSet v g)) = g := by
  ext x
  simp only [Finset.mem_insert, pushforwardSet, pullbackSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact hv
    · exact hj
  · intro hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxv
      exact Or.inr ⟨j, hx, rfl⟩

/-- **Subfamily and Vertex-Deletion Preservation of `FourUniform` and `HasStrictSeparator`:**
1. Every subfamily `G' ⊆ G` of a non-FC family (`HasStrictSeparator G`) is non-FC.
2. Deleting any vertex `v : Fin (n + 1)` from `H : Family (Fin (n + 1))` produces
   `deleteVertexFamily v H : Family (Fin n)` with exact cardinality
   `H.card - vertexDegree H v`, preserving both `FourUniform` and `HasStrictSeparator`. -/
theorem subfamily_and_vertex_deletion_preserve_nonFC :
    (∀ {α : Type} [DecidableEq α] {G' G : Family α},
      G' ⊆ G → HasStrictSeparator G → HasStrictSeparator G') ∧
    (∀ {n : ℕ} (v : Fin (n + 1)) (H : Family (Fin (n + 1))),
      (deleteVertexFamily v H).card = H.card - vertexDegree H v ∧
      (FourUniform H → FourUniform (deleteVertexFamily v H)) ∧
      (HasStrictSeparator H → HasStrictSeparator (deleteVertexFamily v H))) := by
  have hsub : ∀ {α : Type} [DecidableEq α] {G' G : Family α},
      G' ⊆ G → HasStrictSeparator G → HasStrictSeparator G' := by
    intro α _ G' G hsub ⟨t, B, m, hst, hneg⟩
    exact ⟨t, B, m, fun i => ⟨(hst i).1, fun u hu g hg => (hst i).2 u hu g (hsub hg)⟩, hneg⟩
  refine ⟨hsub, ?_⟩
  intro n v H
  have hcard : (deleteVertexFamily v H).card = H.card - vertexDegree H v := by
    unfold deleteVertexFamily vertexDegree
    have hinj : Set.InjOn (pullbackSet v) (H.filter (v ∉ ·) : Set (Finset (Fin (n + 1)))) := by
      intro a ha b hb hab
      have ha' : v ∉ a := (Finset.mem_filter.mp ha).2
      have hb' : v ∉ b := (Finset.mem_filter.mp hb).2
      rw [← pushforward_pullback v ha', ← pushforward_pullback v hb', hab]
    rw [Finset.card_image_of_injOn hinj]
    have hsplit := H.card_filter_add_card_filter_not (fun g => v ∈ g)
    omega
  have hunif : FourUniform H → FourUniform (deleteVertexFamily v H) := by
    intro hU s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hgH, hvg⟩ := Finset.mem_filter.mp hg
    have hcardEq : (pullbackSet v g).card = g.card := by
      have h1 := congrArg Finset.card (pushforward_pullback v hvg)
      simpa [pushforwardSet] using h1
    rw [hcardEq]
    exact hU g hgH
  have hsep : HasStrictSeparator H → HasStrictSeparator (deleteVertexFamily v H) := by
    rintro ⟨t, B, m, hst, hneg⟩
    let B0 (i : Fin t) : Family (Fin n) := Finset.univ.filter fun s => pushforwardSet v s ∈ B i
    let B1 (i : Fin t) : Family (Fin n) := Finset.univ.filter fun s => insert v (pushforwardSet v s) ∈ B i
    have hmemGen : ∀ g' ∈ deleteVertexFamily v H, pushforwardSet v g' ∈ H := by
      intro g' hg'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
      obtain ⟨hgH, hvg⟩ := Finset.mem_filter.mp hg
      rwa [pushforward_pullback v hvg]
    have hst0 : ∀ i : Fin t, StableTest (deleteVertexFamily v H) (B0 i) := by
      intro i
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        rw [pushforward_union]
        exact (hst i).1 _ ha _ hb
      · intro a ha g' hg'
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [pushforward_union]
        exact (hst i).2 _ ha _ (hmemGen g' hg')
    have hst1 : ∀ i : Fin t, StableTest (deleteVertexFamily v H) (B1 i) := by
      intro i
      refine ⟨?_, ?_⟩
      · intro a ha b hb
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
        have hu : insert v (pushforwardSet v (a ∪ b)) =
            insert v (pushforwardSet v a) ∪ insert v (pushforwardSet v b) := by
          rw [pushforward_union]; ext x; simp
        rw [hu]
        exact (hst i).1 _ ha _ hb
      · intro a ha g' hg'
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        have hu : insert v (pushforwardSet v (a ∪ g')) =
            insert v (pushforwardSet v a) ∪ pushforwardSet v g' := by
          rw [pushforward_union]; ext x; simp
        rw [hu]
        exact (hst i).2 _ ha _ (hmemGen g' hg')
    have hrow : ∀ (i : Fin t) (j : Fin n),
        frequencyRow (B0 i) j + frequencyRow (B1 i) j = frequencyRow (B i) (v.succAbove j) := by
      intro i j
      have hB0eq : B0 i = ((B i).filter (v ∉ ·)).image (pullbackSet v) := by
        ext s
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          exact ⟨pushforwardSet v s, ⟨hs, notMem_pushforwardSet v s⟩, pullback_pushforward v s⟩
        · rintro ⟨u, ⟨huB, hvu⟩, rfl⟩
          rwa [pushforward_pullback v hvu]
      have hB1eq : B1 i = ((B i).filter (v ∈ ·)).image (pullbackSet v) := by
        ext s
        simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          exact ⟨insert v (pushforwardSet v s), ⟨hs, Finset.mem_insert_self v _⟩,
            by rw [pullback_insert_self, pullback_pushforward]⟩
        · rintro ⟨u, ⟨huB, hvu⟩, rfl⟩
          rwa [insert_pushforward_pullback v hvu]
      have hinj0 : Set.InjOn (pullbackSet v) ((B i).filter (v ∉ ·) : Set (Finset (Fin (n + 1)))) := by
        intro a ha b hb hab
        rw [← pushforward_pullback v (Finset.mem_filter.mp ha).2,
            ← pushforward_pullback v (Finset.mem_filter.mp hb).2, hab]
      have hinj1 : Set.InjOn (pullbackSet v) ((B i).filter (v ∈ ·) : Set (Finset (Fin (n + 1)))) := by
        intro a ha b hb hab
        rw [← insert_pushforward_pullback v (Finset.mem_filter.mp ha).2,
            ← insert_pushforward_pullback v (Finset.mem_filter.mp hb).2, hab]
      have h0 : frequencyRow (B0 i) j =
          ∑ u ∈ (B i).filter (v ∉ ·), if v.succAbove j ∈ u then (1 : ℤ) else -1 := by
        rw [hB0eq]
        change (∑ s ∈ ((B i).filter (v ∉ ·)).image (pullbackSet v), if j ∈ s then (1 : ℤ) else -1) = _
        rw [Finset.sum_image hinj0]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [pullbackSet]
      have h1 : frequencyRow (B1 i) j =
          ∑ u ∈ (B i).filter (v ∈ ·), if v.succAbove j ∈ u then (1 : ℤ) else -1 := by
        rw [hB1eq]
        change (∑ s ∈ ((B i).filter (v ∈ ·)).image (pullbackSet v), if j ∈ s then (1 : ℤ) else -1) = _
        rw [Finset.sum_image hinj1]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [pullbackSet]
      rw [h0, h1, add_comm]
      exact Finset.sum_filter_add_sum_filter_not (B i) (fun u => v ∈ u)
        (f := fun u => if v.succAbove j ∈ u then (1 : ℤ) else -1)
    let e : Fin (t + t) ≃ Fin t ⊕ Fin t := finSumFinEquiv.symm
    refine ⟨t + t, fun idx => (e idx).elim B0 B1, fun idx => (e idx).elim m m, ?_, ?_⟩
    · intro idx
      cases h : e idx with
      | inl i => simpa [h] using hst0 i
      | inr i => simpa [h] using hst1 i
    · intro j
      rw [← e.symm.sum_comp, Fintype.sum_sum_type]
      simp only [Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, ← mul_add,
        hrow]
      exact hneg (v.succAbove j)
  exact ⟨hcard, hunif, hsep⟩

/-- **Double-Counting Minimum-Degree Lemma for 4-Uniform Families:**
For any 4-uniform family `H` on `Fin n`:
1. `∑ v : Fin n, vertexDegree H v = 4 * H.card`.
2. Whenever `0 < n`, there exists `v : Fin n` achieving the minimum degree
   `∀ u : Fin n, vertexDegree H v ≤ vertexDegree H u` and satisfying
   `n * vertexDegree H v ≤ 4 * H.card`. -/
theorem fourUniform_degree_sum_and_min_degree {n : ℕ} (H : Family (Fin n)) (hU : FourUniform H) :
    (∑ v : Fin n, vertexDegree H v) = 4 * H.card ∧
    (0 < n → ∃ v : Fin n,
      (∀ u : Fin n, vertexDegree H v ≤ vertexDegree H u) ∧
      n * vertexDegree H v ≤ 4 * H.card) := by
  have hsum : (∑ v : Fin n, vertexDegree H v) = 4 * H.card := by
    calc ∑ v : Fin n, vertexDegree H v
        = ∑ v : Fin n, ∑ g ∈ H, if v ∈ g then 1 else 0 := by
            simp only [vertexDegree, Finset.card_filter]
      _ = ∑ g ∈ H, ∑ v : Fin n, if v ∈ g then 1 else 0 := Finset.sum_comm
      _ = ∑ g ∈ H, g.card := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simp
      _ = ∑ _g ∈ H, 4 := Finset.sum_congr rfl fun g hg => hU g hg
      _ = 4 * H.card := by simp [mul_comm]
  refine ⟨hsum, ?_⟩
  intro hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, _, hvMin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (vertexDegree H) Finset.univ_nonempty
  refine ⟨v, fun u => hvMin u (Finset.mem_univ u), ?_⟩
  have hle : ∑ _u : Fin n, vertexDegree H v ≤ ∑ u : Fin n, vertexDegree H u :=
    Finset.sum_le_sum fun u _ => hvMin u (Finset.mem_univ u)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hle
  exact hle

/-- **Exact `24 -> 15 -> {9, 10, 11}` Deletion-Degree Reduction:**
1. Assuming `fcFour 9 <= 16`, EVERY non-FC 4-uniform 24-block family `H` on
   `Fin 10` has minimum vertex degree **EXACTLY `9`** (`∀ u, 9 ≤ vertexDegree H u`
   and `∃ v, vertexDegree H v = 9`), and deleting a minimum-degree vertex `v`
   yields a non-FC 4-uniform family `H' = deleteVertexFamily v H` of **EXACTLY
   `15` blocks on `Fin 9`**.
2. Assuming `fcFour 8 <= 12`, EVERY non-FC 4-uniform 15-block family `H'` on
   `Fin 9` has minimum vertex degree in `{4, 5, 6}` (`∀ u, 4 ≤ vertexDegree H' u`
   and `∃ w, 4 ≤ vertexDegree H' w ∧ vertexDegree H' w ≤ 6`), and deleting a
   minimum-degree vertex `w` yields a non-FC 4-uniform family
   `H'' = deleteVertexFamily w H'` of **`9`, `10`, or `11` blocks on `Fin 8`**. -/
theorem frankl_24_block_min_degree_exact_nine_and_reduction :
    (fcFour 9 ≤ 16 →
      ∀ H : Family (Fin 10), FourUniform H → H.card = 24 → HasStrictSeparator H →
        (∀ u : Fin 10, 9 ≤ vertexDegree H u) ∧
        ∃ v : Fin 10, vertexDegree H v = 9 ∧
          (deleteVertexFamily v H).card = 15 ∧
          FourUniform (deleteVertexFamily v H) ∧
          HasStrictSeparator (deleteVertexFamily v H)) ∧
    (fcFour 8 ≤ 12 →
      ∀ H' : Family (Fin 9), FourUniform H' → H'.card = 15 → HasStrictSeparator H' →
        (∀ u : Fin 9, 4 ≤ vertexDegree H' u) ∧
        ∃ w : Fin 9, 4 ≤ vertexDegree H' w ∧ vertexDegree H' w ≤ 6 ∧
          ((deleteVertexFamily w H').card = 9 ∨
            (deleteVertexFamily w H').card = 10 ∨
            (deleteVertexFamily w H').card = 11) ∧
          FourUniform (deleteVertexFamily w H') ∧
          HasStrictSeparator (deleteVertexFamily w H')) := by
  constructor
  · intro hfc9 H hU hcard hsep
    have hall : ∀ u : Fin 10, 9 ≤ vertexDegree H u := by
      intro u
      obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 u H
      have hno16 := (fc_four_forcing_threshold 9 16).mp hfc9 (deleteVertexFamily u H) (huDel hU)
      have hdef := (deficient_extension_iff_strict_separator _).mpr (hsDel hsep)
      by_contra hlt
      have hge16 : 16 ≤ (deleteVertexFamily u H).card := by omega
      exact hno16 hge16 hdef
    obtain ⟨v, _, hvBound⟩ := (fourUniform_degree_sum_and_min_degree H hU).2 (by omega)
    have hvLe9 : vertexDegree H v ≤ 9 := by omega
    have hvEq9 : vertexDegree H v = 9 := le_antisymm hvLe9 (hall v)
    obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
    exact ⟨hall, v, hvEq9, by omega, huDel hU, hsDel hsep⟩
  · intro hfc8 H' hU hcard hsep
    have hall : ∀ u : Fin 9, 4 ≤ vertexDegree H' u := by
      intro u
      obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 u H'
      have hno12 := (fc_four_forcing_threshold 8 12).mp hfc8 (deleteVertexFamily u H') (huDel hU)
      have hdef := (deficient_extension_iff_strict_separator _).mpr (hsDel hsep)
      by_contra hlt
      have hge12 : 12 ≤ (deleteVertexFamily u H').card := by omega
      exact hno12 hge12 hdef
    obtain ⟨w, _, hwBound⟩ := (fourUniform_degree_sum_and_min_degree H' hU).2 (by omega)
    have hwLe6 : vertexDegree H' w ≤ 6 := by omega
    have hwGe4 : 4 ≤ vertexDegree H' w := hall w
    obtain ⟨hcDel, huDel, hsDel⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 w H'
    exact ⟨hall, w, hwGe4, hwLe6, by omega, huDel hU, hsDel hsep⟩

/-- Honest explicit scoping of Liu's 8-point non-FC catalogue completeness and
the 915,865-state external augmentation replay (zero overclaim): for every
non-FC 4-uniform 24-block family `H` on `Fin 10`, there is no pair of
degree-qualified vertices `v : Fin 10` with `vertexDegree H v = 9` (leaving a
15-block family `deleteVertexFamily v H` on `Fin 9`) and `w : Fin 9` with
`4 ≤ vertexDegree (deleteVertexFamily v H) w ≤ 6` (matching the exact
minimum-degree deletion reduction in
`frankl_24_block_min_degree_exact_nine_and_reduction`) whose deletion produces
a `{9, 10, 11}`-block non-FC 4-uniform family `H8` on `Fin 8`. -/
def No24BlockAugmentationFrom8 : Prop :=
  ∀ (H : Family (Fin 10)) (v : Fin 10) (w : Fin 9),
    FourUniform H → H.card = 24 → HasStrictSeparator H →
    vertexDegree H v = 9 →
    (deleteVertexFamily v H).card = 15 →
    4 ≤ vertexDegree (deleteVertexFamily v H) w →
    vertexDegree (deleteVertexFamily v H) w ≤ 6 →
    let H8 := deleteVertexFamily w (deleteVertexFamily v H)
    (H8.card = 9 ∨ H8.card = 10 ∨ H8.card = 11) →
    FourUniform H8 → HasStrictSeparator H8 → False

/-- **Conditional Upper Bound `fcFour 10 <= 24` (`frankl_fc4_10_le_24_conditional`):**
Explicitly conditioned on `fcFour 9 <= 16`, `fcFour 8 <= 12`, and
`No24BlockAugmentationFrom8`, every 4-uniform family on `Fin 10` of cardinality
at least 24 admits no deficient extension, proving `fcFour 10 <= 24`. -/
theorem frankl_fc4_10_le_24_conditional
    (h9 : fcFour 9 ≤ 16) (h8 : fcFour 8 ≤ 12) (hAug : No24BlockAugmentationFrom8) :
    fcFour 10 ≤ 24 := by
  rw [fc_four_forcing_threshold]
  intro G hU hG24 hdef
  obtain ⟨H, hHG, hH24⟩ := Finset.exists_subset_card_eq hG24
  have hHU : FourUniform H := fun g hg => hU g (hHG hg)
  have hHsep : HasStrictSeparator H :=
    subfamily_and_vertex_deletion_preserve_nonFC.1 hHG
      ((deficient_extension_iff_strict_separator G).mp hdef)
  obtain ⟨_, v, hv9, h15, hU15, hS15⟩ :=
    frankl_24_block_min_degree_exact_nine_and_reduction.1 h9 H hHU hH24 hHsep
  obtain ⟨_, w, hw4, hw6, hcard8, hU8, hS8⟩ :=
    frankl_24_block_min_degree_exact_nine_and_reduction.2 h8 (deleteVertexFamily v H) hU15 h15 hS15
  exact hAug H v w hHU hH24 hHsep hv9 h15 hw4 hw6 hcard8 hU8 hS8

/-! ## Part IV. Cross-Layer Transfers (`XFER.W18KSC.*`), Monomorphic Master, Witness, and Audit Gate -/

/-- **Transfer Target `XFER.W18KSC.OPEN_FRONTIER` (`.leavesOpen`):**
Packages the exact honest open frontier of this module:
1. Unconditional kernel lower bound `20 <= fcFour 10` (`41 <= fcFour 14`,
   `70 <= fcFour 18`, `107 <= fcFour 22`) paired with the conditional upper
   bound `fcFour 10 <= 24` under explicit external premises `fcFour 9 <= 16`,
   `fcFour 8 <= 12`, and `No24BlockAugmentationFrom8`, leaving the exact value
   of `fcFour 10 ∈ {20, 21, 22, 23, 24}` and an in-kernel replay of Liu's
   catalogue augmentation cleanly open.
2. Complete all-`d` six-run single-bit ascent on `0 1 0 1 0^d 1`, the
   unrestricted asymptotic positivity inequality AND the full quantified
   eventual first-gap improvement (`∀ p a t mid', ∃ D₀, ∀ d >= D₀, ...`), and
   the `10^9` improving flip at 0-based bit `19,103,203` (the first bit of the
   second one-run, an interior-run boundary bit), leaving the general Kemeny
   single-bit local-maximum question for arbitrary `>= 6`-run codes of order
   `>= 26` cleanly open. -/
theorem wave18_honest_open_frontier_bounds :
    (20 ≤ fcFour 10 ∧ 41 ≤ fcFour 14 ∧ 70 ≤ fcFour 18 ∧ 107 ≤ fcFour 22) ∧
    (fcFour 9 ≤ 16 → fcFour 8 ≤ 12 → No24BlockAugmentationFrom8 → fcFour 10 ≤ 24) ∧
    (∀ d : ℕ, 1 ≤ d →
      graphK (thresholdGraph (codeSix0101 d)) <
        graphK (thresholdGraph (flipBitAt (codeSix0101 d) 2)) ∨
      graphK (thresholdGraph (codeSix0101 d)) <
        graphK (thresholdGraph (flipBitAt (codeSix0101 d) 3))) ∧
    (∀ R u : ℕ, 2 ≤ R → 1 ≤ u → u < R →
      (0 : ℚ) < 1 / (u : ℚ) - ((u : ℚ) + 1) / (((R : ℚ) + 1) * ((R : ℚ) + 2))) ∧
    (∀ (p a t : ℕ) (mid' : List Bool), 1 ≤ p → 1 ≤ a → 1 ≤ t →
      ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d →
        graphK (thresholdGraph (asympGapCode p a mid' t d)) <
          graphK (thresholdGraph (flipBitAt (asympGapCode p a mid' t d) (p + a)))) ∧
    graphK (thresholdGraph code10e9) < graphK (thresholdGraph (flipBitAt code10e9 19103203)) := by
  obtain ⟨_, _, _, _, _, _, _, h10, h14, h18, h22⟩ := frankl_fc4_10_ge_20_and_recurrence_lifts
  refine ⟨⟨h10, h14, h18, h22⟩, ?_,
    fun d hd => (six_run_0101_0d_1_single_bit_ascent_all_d d hd).2.2.2.2,
    asymptotic_first_gap_insertion_positive.1,
    fun p a t mid' hp ha ht => (asymptotic_first_gap_insertion_positive.2 p a t mid' hp ha ht).2,
    ten_to_nine_bit_19103203_improves.2.2⟩
  intro h9 h8 hAug
  rw [fc_four_forcing_threshold]
  intro G hU hG24 hdef
  have hle := frankl_fc4_10_le_24_conditional h9 h8 hAug
  exact (fc_four_forcing_threshold 10 24).mp hle G hU hG24 hdef

/-- Direct-pruned cross-layer transfer catalog (`XFER.W18KSC.*`) for Kemeny
capture and single-bit convexity in systems theology, spanning all four
`TransferKind` modes. -/
def frontierTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.mkPrefixed "XFER.W18KSC." "CAPTURE_CEIL"
      .r1_disposition .r2_causalRole
      ``breen_conjecture_3_13_relabeled_threshold_graphs ``institutional_capture_ceiling_is_pineapple .shapes
      ["any non-pineapple connected threshold institutional hierarchy attaining maximum expected stationary-weighted random-target hitting time (Kemeny's constant) graphK at order n >= 4"]
      "Relabeled Conjecture 3.13 classifies every global maximizer of expected stationary-weighted random-target hitting time (Kemeny's constant K(G) = graphK G, distinct from mixing time since bipartite stars S_n are periodic and never mix in total-variation distance while having small K(S_n)) across all connected threshold hierarchies as a sublinear insider-clique pineapple PA(n, r' + 1) (Lean code pineappleCode n r', 2 <= r' <= n - 2) with r' in {Nat.sqrt (2 * (n - 1)) - 1, Nat.sqrt (2 * (n - 1))}, where K_{r' + 1} traps undirected audit/gossip walks internally and delays reaching peripheral witnesses under stationary degree weighting (even though every peripheral leaf reaches the universal hub in 1 hop)."
      "Capture ceilings on non-threshold institutional topologies."
      "All finite connected threshold hierarchies of order n >= 4 under arbitrary office relabeling."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "CAPTURE_BUDGET"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``threshold_hitting_time_budget_exclusion ``institutional_capture_budget_floor_and_sqrt_excess .prices
      ["funding every node's stationary-weighted cross-network hitting time on the worst-case captured pineapple hierarchy PA(n, optimalPineappleR n + 1) (Lean code pineappleCode n (optimalPineappleR n)) below K(S_n) + Nat.sqrt (2 * (n - 1)) / 2 - 9 / 4"]
      "The two-sided Theta(sqrt(n)) pineapple random-target hitting-time excess band (exceeding K(S_n) by strictly more than Nat.sqrt (2 * (n - 1)) / 2 - 9 / 4) raises the required stationary cross-network reachability budget unboundedly above both complete peer accountability K_n and flat hub S_n, forcing underfunding of at least one node below that floor."
      "Which target node absorbs the stationary hitting-time shortfall."
      "All orders n >= 4, all starting nodes u, and all nonnegative finite monitoring budgets."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "VOL_READOUT"
      .r2_causalRole .r1_disposition
      ``no_readout_of_fiber_split ``edge_volume_cannot_readout_capture_ceiling_at_n21 .forbids
      ["reading out institutional capture-ceiling attainment from (order, edge volume) alone, or link volume from (order, capture latency) alone"]
      "At n = 21, PA(21, 6) (r = 5, clique K_6) and code21_V60_alt share exact volume 60 (30 links) while splitting graphK = 21 vs < 21, and PA(21, 6) vs PA(21, 7) (r = 6, clique K_7) tie at graphK = 21 with 30 vs 35 links."
      "Coarse degree-sequence or spectral observables beyond scalar edge volume."
      "Connected threshold creation codes of order n = 21."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "DEL_CONVEX"
      .informationalQuantumSubstrate .r1_disposition
      ``rational_convex_chord_gap_identity ``one_deletion_run_interior_strict_convexity .shapes
      ["a strictly improving interior 1-deletion inside a 1-run when both admissible endpoints of that run fail to increase graphK"]
      "Clearing (S - j) yields A + B * m + (1/(p+k-1) - 1/(p+k)) * (m^2 + 2*D*U/m), whose exact positive chord gap forces strict improvement at an admissible run endpoint whenever any interior deletion improves or ties."
      "Global non-existence of non-pineapple local maxima across simultaneous 0-insertions and 1-deletions."
      "All connected threshold creation codes and all admissible 1-deletions (including terminal 1-runs with L >= 2)."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "BILLION_FLIP"
      .r1_disposition .r2_causalRole
      ``kemenyCode_expandRuns ``ten_to_nine_bit_19103203_improves .forbids
      ["treating Wave 16's order-10^9 M1..M4 counterexample code10e9 as a single-bit local maximum of graphK"]
      "Run-length kernel evaluation via kemenyCode_expandRuns proves flipping 0-based bit 19,103,203 of code10e9 (the first bit of the second one-run, an interior-run boundary bit) strictly increases graphK (pure kernel arithmetic)."
      "Whether any normalized non-pineapple code of order >= 26 is a single-bit local maximum."
      "Exact rational kernel arithmetic on code10e9."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "FC4_LOWER20"
      .r1_disposition .r2_causalRole
      ``strict_multiplier_excludes_poonen_weight ``frankl_fc4_10_ge_20_and_recurrence_lifts .forbids
      ["any nonnegative nonzero Poonen weight on Liu's 19-block Fin 10 family blocks10_19, or fcFour 10 <= 19"]
      "Pure-kernel certification of the 10 stable test families and exact margins (-910, -910, -986, -986, -910, -1066, -1014, -884, -1066, -1066) forbids Poonen weights, constructs a deficient extension, and proves the unconditional lower bound 20 <= fcFour 10 (plus recurrence lifts 41 <= fcFour 14, 70 <= fcFour 18, 107 <= fcFour 22); the conditional upper bound fcFour 10 <= 24 is separately conditioned in frankl_fc4_10_le_24_conditional and XFER.W18KSC.OPEN_FRONTIER."
      "Exact value of fcFour 10 above the unconditional lower bound 20 (the conditional upper bound fcFour 10 <= 24 is proved separately in frankl_fc4_10_le_24_conditional and OPEN_FRONTIER)."
      "Four-uniform families on Fin 10 and recurrence lifts to Fin 14, Fin 18, Fin 22."
  , ConstraintTransfer.mkPrefixed "XFER.W18KSC." "OPEN_FRONTIER"
      .r2_causalRole .r4_regulatoryTarget
      ``fc_four_forcing_threshold ``wave18_honest_open_frontier_bounds .leavesOpen
      ["claiming an unconditional in-kernel proof of fcFour 10 <= 24 without catalogue replay, or claiming full resolution of Kemeny single-bit local maxima"]
      "Exports unconditional 20 <= fcFour 10 (and lifts 41, 70, 107) alongside conditional fcFour 10 <= 24 (assuming fcFour 9 <= 16, fcFour 8 <= 12, and No24BlockAugmentationFrom8), all-d six-run ascent, quantified eventual first-gap improvement, and the 10^9 improving flip at 0-based bit 19,103,203 (first bit of the second one-run)."
      "Exact value of fcFour 10 in {20, 21, 22, 23, 24}, full in-kernel verification of the 8-point catalogue and 915,865-state augmentation replay, and general Kemeny single-bit local maxima for order >= 26."
      "Exact proved and conditionally scoped frontier of Wave 18-2."
  ]

/-- Part I core theorem bundle (institutional capture ceiling, ordering,
relabeling invariance, `Theta(sqrt(n))` excess band, and `n = 21`, `n = 28`
benchmarks). -/
def Wave18PartICaptureCore : Prop :=
  type_of% thresholdGraph_is_2K2_P4_C4_free_and_linearly_weighted ∧
  type_of% complete_quorum_star_and_pineapple_latency_ordering ∧
  type_of% @capture_ceiling_invariant_under_role_relabeling ∧
  type_of% @institutional_capture_ceiling_is_pineapple ∧
  type_of% pineapple_capture_excess_grows_unbounded_sqrt ∧
  type_of% institutional_capture_budget_floor_and_sqrt_excess ∧
  type_of% edge_volume_cannot_readout_capture_ceiling_at_n21 ∧
  type_of% governance_benchmark_n28_federation_scale

/-- Part II core theorem bundle (1-deletion strict convexity, 0-insertion
quadratic test, all-`d` six-run ascent, unrestricted asymptotic gain, and
kernel-verified `10^9` improving flip at 0-based bit `19,103,203`). -/
def Wave18PartIISingleBitCore : Prop :=
  type_of% one_deletion_run_interior_strict_convexity ∧
  type_of% discrete_quadratic_max_at_four_points ∧
  type_of% zero_insertion_quadratic_test ∧
  type_of% six_run_0101_0d_1_single_bit_ascent_all_d ∧
  type_of% asymptotic_first_gap_insertion_positive ∧
  type_of% ten_to_nine_bit_19103203_improves

/-- Part III & IV core theorem bundle (Frankl `20 <= fcFour 10` in-kernel
certificate, vertex-deletion preservation, double-counting min-degree,
`24 -> 15 -> {9, 10, 11}` reduction, conditional `fcFour 10 <= 24`, and open
frontier synthesis). -/
def Wave18PartIIIFranklAndFrontierCore : Prop :=
  type_of% frankl_fc4_10_ge_20_and_recurrence_lifts ∧
  type_of% subfamily_and_vertex_deletion_preserve_nonFC ∧
  type_of% @fourUniform_degree_sum_and_min_degree ∧
  type_of% frankl_24_block_min_degree_exact_nine_and_reduction ∧
  type_of% frankl_fc4_10_le_24_conditional ∧
  type_of% wave18_honest_open_frontier_bounds

/-- Auto-generated equational lemmas bundled separately so `masterCoverExempt := []`. -/
private def Wave18PartIIAutoGeneratedEqDefs : Prop :=
  type_of% @telePrefixSlope.eq_def ∧
  type_of% @telePrefixConst.eq_def

/-- Universe-monomorphic master theorem for Kemeny capture ceiling, single-bit
convexity, and Frankl `FC(4, 10)` bounds covering 100% of public theorems
(`masterCoverExempt := []`). -/
theorem wave18_kemeny_capture_and_single_bit_convexity_master :
    Wave18PartICaptureCore ∧
    Wave18PartIISingleBitCore ∧
    Wave18PartIIIFranklAndFrontierCore ∧
    ConstraintTransfer.CatalogOk "XFER.W18KSC." 7 frontierTransfers ∧
    Wave18PartIIAutoGeneratedEqDefs :=
  ⟨⟨thresholdGraph_is_2K2_P4_C4_free_and_linearly_weighted,
    complete_quorum_star_and_pineapple_latency_ordering,
    @capture_ceiling_invariant_under_role_relabeling,
    @institutional_capture_ceiling_is_pineapple,
    pineapple_capture_excess_grows_unbounded_sqrt,
    institutional_capture_budget_floor_and_sqrt_excess,
    edge_volume_cannot_readout_capture_ceiling_at_n21,
    governance_benchmark_n28_federation_scale⟩,
   ⟨one_deletion_run_interior_strict_convexity,
    discrete_quadratic_max_at_four_points,
    zero_insertion_quadratic_test,
    six_run_0101_0d_1_single_bit_ascent_all_d,
    asymptotic_first_gap_insertion_positive,
    ten_to_nine_bit_19103203_improves⟩,
   ⟨frankl_fc4_10_ge_20_and_recurrence_lifts,
    subfamily_and_vertex_deletion_preserve_nonFC,
    @fourUniform_degree_sum_and_min_degree,
    frankl_24_block_min_degree_exact_nine_and_reduction,
    frankl_fc4_10_le_24_conditional,
    wave18_honest_open_frontier_bounds⟩,
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel),
   ⟨@telePrefixSlope.eq_def, @telePrefixConst.eq_def⟩⟩

#ddf_witness wave18_kemeny_capture_and_single_bit_convexity_master :
    optimalPineappleR 28 = 7 ∧
    graphK (thresholdGraph (pineappleCode 28 7)) = 911 / 32 ∧
    graphK (thresholdGraph (twoRunCode 27 1)) = 53 / 2 ∧
    graphK (thresholdGraph (twoRunCode 1 27)) = 729 / 28 ∧
    graphK (thresholdGraph code10e9) < graphK (thresholdGraph (flipBitAt code10e9 19103203)) ∧
    blocks10_19.card = 19 ∧
    20 ≤ fcFour 10 ∧
    41 ≤ fcFour 14 ∧
    70 ≤ fcFour 18 ∧
    107 ≤ fcFour 22 := by
  obtain ⟨p1, p2, p3, _, _⟩ := wave18_kemeny_capture_and_single_bit_convexity_master
  have h28 := p1.2.2.2.2.2.2.2
  have h10e9 := p2.2.2.2.2.2
  have hfc := p3.1
  exact ⟨h28.1, h28.2.1, h28.2.2.2.1, h28.2.2.2.2.1, h10e9.2.2,
    hfc.1, hfc.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2.1,
    hfc.2.2.2.2.2.2.2.2.2.1, hfc.2.2.2.2.2.2.2.2.2.2⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity in
open DDF.Meta.KernelHygieneAndVacuityAudit in
set_option maxHeartbeats 4000000 in
#ddf_audit_frontier_module {
  label := "Kemeny Capture Ceiling and Single-Bit Convexity"
  master := some ``wave18_kemeny_capture_and_single_bit_convexity_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  masterCoverExempt := []
  nonVacuousExempt := []
  bridgeIdPrefix := "XFER.W18KSC."
  transfers := AuditTransfer.ofList frontierTransfers
  expectedTransferCount := some 7
  requireAllFourKinds := true
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
}
