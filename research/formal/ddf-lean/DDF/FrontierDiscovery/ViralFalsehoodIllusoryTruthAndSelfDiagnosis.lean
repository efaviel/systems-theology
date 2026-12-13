import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Logic.Function.Basic
import DDF.Foundations.DiscreteAffineDynamics
import DDF.Foundations.FrechetCouplingAndCommonShock
import DDF.Kernel.EpistemicFoundations

/-!
# Viral Falsehood Replication, Illusory Truth, Identity Lock-In, and Self-Diagnosis Impossibility

Standalone mathematical formalization of four interacting mechanisms governing
falsehood amplification, belief lock-in, self-referential corruption, and
polycentric error correction:

1. **Illusory Truth vs. Exact Bayesian Copying (`illusory_truth_diverges_from_bayesian_copy`)**:
   Under full copy-dependence (`c = 1`), repeating a single originating claim
   `n ≥ 1` times yields the exact single-exposure likelihood ratio `p / q`
   (matching `DDF.Kernel.EpistemicFoundations.copiedJointLR 1 p q = p / q` at
   `n = 2`) and contributes zero additional posterior odds beyond exposure `1`
   (`bayesCopyOdds_zero_additional_odds`).
   By contrast, a naive familiarity updater `famOdds o₀ b n = o₀ * b ^ n` with
   per-exposure bias `b > 1` reaches or exceeds ANY arbitrary false-certainty
   threshold `T > 0` (`T ≤ famOdds o₀ b n`) in finitely many repetitions even
   while exact Bayesian posterior odds remain strictly below `1`.
2. **Identity Lock-In Equilibrium (`identity_lockin_blocks_truth_revision`)**:
   Models an agent choosing between maintaining a tribal falsehood (`keepFalse`)
   and revising to truth (`reviseTruth`) given accuracy gain `G_acc > 0` and
   social-betrayal penalty `P_betray > 0`. Proves that revising to truth under
   perfect factual evidence (`e = 1`) is strictly rational iff `P_betray < G_acc`;
   whenever `G_acc ≤ P_betray`, keeping the falsehood is a Nash equilibrium of
   the `m`-agent (`m ≥ 2`) peer-enforced game (and strictly dominant under fixed
   sanction plus strict Nash when `G_acc < P_betray`) even though unanimous
   truth-revision strictly Pareto-dominates it for every agent.
3. **Self-Referential Corruption Impossibility and External Anchor Restoration
   (`detector_blind_when_standard_rewritten_by_state`,
   `self_rewriting_standard_cannot_detect_corruption`,
   `self_rewriting_trajectory_indistinguishable`,
   `external_anchor_restores_corruption_detection`,
   `external_anchor_sound_and_complete_iff`)**:
   In any diagnostic system `(State, standard, isCorrupt)` containing a healthy
   self-consistent state `s₀` and a self-rewriting corrupt state `s₁` satisfying
   `standard s₁ s₁ = true`, no detector reading only `standard s s` (nor even an
   arbitrary multi-round transcript of internal self-checks) can be sound on
   healthy states and flag `s₁`. Coupling a non-rewritable uncorrupted external
   anchor `ref` with a separating external check `standard_ext ref s₁ = false`
   restores strictly sound detection (and, under universal separation via
   `external_anchor_sound_and_complete_iff`, sound and complete corruption
   detection).
4. **Polycentric Correction Chain Threshold
   (`polycentric_check_beats_single_corruptible_channel`,
   `polycentric_quenches_viral_reproduction_iff`)**:
   Under correlated failure across `k ≥ 2` verification channels with individual
   miss probability `p ∈ (0, 1)` and shared-failure correlation `c ∈ [0, 1]`,
   undetected falsehood propagation `polycentricMissRate c p k = c * p + (1 - c) * p ^ k`
   strictly beats a single channel iff `c < 1`, collapses to `p` at `c = 1`, and
   quenches a viral falsehood with baseline reproduction number `R₀ > 0` below
   criticality (`effectiveViralR c p R₀ k < 1`) for finite `k ≥ 2` iff the
   correlated blind-spot floor satisfies `R₀ * (c * p) < 1`.

## Explicit Modeling Boundaries

- **Exact rational arithmetic**: All probabilities, odds, payoffs, and viral
  reproduction numbers are formalized over `ℚ`. Continuous-time diffusion,
  bounded-rationality stochastic noise, and asymmetric heterogeneous copying
  graphs are outside this discrete rational model.
- **Familiarity bias parameterization**: `famOdds o₀ b n = o₀ * b ^ n` models a
  uniform multiplicative familiarity boost `b > 1`. Empirical illusory-truth
  curves with diminishing per-repetition increments (e.g., saturating below a
  finite ceiling) require an explicit saturation term and are not claimed to
  diverge unboundedly unless cumulative log-odds gain diverges.
- **Payoff separability**: Identity lock-in treats accuracy gain `G_acc` and
  betrayal penalty `P_betray` as additively separable utilities under common
  knowledge of factual evidence. Preferences with lexicographic truth commitment
  or endogenous coalition defection (coordinated simultaneous exit) alter the
  equilibrium selection boundary.
- **Anchor integrity assumption**: External-anchor restoration assumes `ref` is
  both uncorrupted (`¬ isCorrupt ref`) and non-rewritable by the corrupted state
  `s₁`. If the external anchor itself can be captured or rewritten by `s₁`, the
  system reduces back to the self-referential impossibility regime.
- **Exchangeable channel correlation**: `polycentricMissRate c p k` models a
  common-cause failure mixture with homogeneous single-channel miss rate `p` and
  shared-failure weight `c`. Non-exchangeable channel networks or adversarial
  channel targeting require heterogeneous joint failure couplings.
-/

namespace DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis

open DDF.Foundations
open DDF.Kernel.EpistemicFoundations
  (copiedJointProb copiedJointLR copied_pure_duplicate_collapses_to_single
   updateOdds)

/-! ## 1. Illusory Truth vs. Exact Bayesian Copying -/

/-- Joint probability that `n ≥ 1` affirmative exposures of a claim all appear
under latent copy-dependence `c` in `[0, 1]`: with weight `c` all exposures
copy a single originating draw (`p`), and with weight `1 - c` each exposure is
drawn independently (`p ^ n`). (For `n = 0`, `bayesCopyOdds` handles the
zero-exposure case separately so prior odds remain unchanged.) -/
def repeatedCopyProb (c p : ℚ) (n : ℕ) : ℚ :=
  FrechetCouplingAndCommonShock.correlatedFailureRisk c p n

/-- Exact Bayesian likelihood ratio of `n` affirmative exposures under latent
copy-dependence `c`, comparing hypothesis likelihood `p` against alternative
likelihood `q`. -/
def repeatedCopyLR (c p q : ℚ) (n : ℕ) : ℚ :=
  repeatedCopyProb c p n / repeatedCopyProb c q n

/-- Exact Bayesian posterior odds after `n` exposures of a single originating
claim under full copy-dependence (`c = 1`): `0` exposures leave prior odds `o₀`
unchanged, and any `n ≥ 1` exposures update `o₀` by `repeatedCopyLR 1 p q n`. -/
def bayesCopyOdds (o₀ p q : ℚ) : ℕ → ℚ
  | 0 => o₀
  | n + 1 => o₀ * repeatedCopyLR 1 p q (n + 1)

/-- Naive familiarity-based odds updater (illusory truth effect): each
repeated exposure multiplies subjective odds by a fixed factor `b > 1`
regardless of whether exposures are exact copies of one source. -/
def famOdds (o₀ b : ℚ) (n : ℕ) : ℚ :=
  o₀ * b ^ n

private theorem prod_replicate_one (k : ℕ) :
    (List.replicate k (1 : ℚ)).prod = 1 := by
  induction k with
  | zero =>
    rw [List.replicate_zero, List.prod_nil]
  | succ _ ih =>
    rw [List.replicate_succ, List.prod_cons, one_mul, ih]

/-- At `n = 2`, `repeatedCopyProb` coincides with
`DDF.Kernel.EpistemicFoundations.copiedJointProb`. -/
theorem repeatedCopyProb_two (c p : ℚ) :
    repeatedCopyProb c p 2 = copiedJointProb c p := by
  unfold repeatedCopyProb FrechetCouplingAndCommonShock.correlatedFailureRisk copiedJointProb
  ring

/-- At `n = 2`, `repeatedCopyLR` coincides with
`DDF.Kernel.EpistemicFoundations.copiedJointLR`. -/
theorem repeatedCopyLR_two (c p q : ℚ) :
    repeatedCopyLR c p q 2 = copiedJointLR c p q := by
  unfold repeatedCopyLR copiedJointLR
  rw [repeatedCopyProb_two, repeatedCopyProb_two]

/-- Under exact full copy-dependence (`c = 1`), the mixture likelihood ratio
`repeatedCopyLR 1 p q n` equals the single-exposure likelihood ratio `p / q`
for every `n : ℕ` (representing `n ≥ 1` affirmative copies of one source). -/
theorem repeatedCopyLR_full_copy (p q : ℚ) (n : ℕ) :
    repeatedCopyLR 1 p q n = p / q := by
  unfold repeatedCopyLR repeatedCopyProb
  rw [FrechetCouplingAndCommonShock.correlatedFailureRisk_full_corr p n,
    FrechetCouplingAndCommonShock.correlatedFailureRisk_full_corr q n]

/-- For every `n ≥ 1`, exact Bayesian posterior odds under full copy-dependence
equal the single-exposure posterior odds `o₀ * (p / q)`. -/
theorem bayesCopyOdds_of_pos (o₀ p q : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    bayesCopyOdds o₀ p q n = o₀ * (p / q) := by
  cases n with
  | zero => omega
  | succ _ =>
    simp only [bayesCopyOdds, repeatedCopyLR_full_copy]

/-- Repeating an exact copy `k` additional times after `n ≥ 1` exposures leaves
exact Bayesian posterior odds unchanged and adds exactly `0` extra odds. -/
theorem bayesCopyOdds_zero_additional_odds (o₀ p q : ℚ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    bayesCopyOdds o₀ p q (n + k) = bayesCopyOdds o₀ p q n ∧
    bayesCopyOdds o₀ p q (n + k) - bayesCopyOdds o₀ p q n = 0 := by
  have h1 : bayesCopyOdds o₀ p q (n + k) = o₀ * (p / q) :=
    bayesCopyOdds_of_pos o₀ p q (by omega)
  have h2 : bayesCopyOdds o₀ p q n = o₀ * (p / q) :=
    bayesCopyOdds_of_pos o₀ p q hn
  constructor
  · rw [h1, h2]
  · rw [h1, h2, sub_self]

/-- Sequential `EpistemicFoundations.updateOdds` connection: one originating
observation with likelihood ratio `p / q` followed by `k` exact copies (each
carrying conditional likelihood ratio `1`, i.e., neutral multiplicative
evidence) yields exactly `o₀ * (p / q)`. -/
theorem updateOdds_exact_copies_invariant (o₀ p q : ℚ) (k : ℕ) :
    updateOdds o₀ ((p / q) :: List.replicate k 1) = o₀ * (p / q) := by
  unfold updateOdds
  rw [List.prod_cons, prod_replicate_one, mul_one]

/-- Exact boundary check: at zero familiarity bias (`b = 1`), repetition never
inflates subjective odds beyond the starting prior `o₀`. -/
theorem famOdds_unbiased_invariant (o₀ : ℚ) (n : ℕ) :
    famOdds o₀ 1 n = o₀ := by
  unfold famOdds
  rw [one_pow, mul_one]

/-- Whenever `o₀ > 0` and `b > 1`, each repeated exposure strictly increases
familiarity-driven subjective odds. -/
theorem famOdds_strict_mono {o₀ b : ℚ} (ho₀ : 0 < o₀) (hb : 1 < b) (n : ℕ) :
    famOdds o₀ b n < famOdds o₀ b (n + 1) := by
  unfold famOdds
  have hbPos : 0 < b := lt_trans (by norm_num : (0 : ℚ) < 1) hb
  have hPowPos : 0 < b ^ n := pow_pos hbPos n
  have hStep : b ^ n < b ^ (n + 1) := by
    rw [pow_succ]
    have hMul : b ^ n * 1 < b ^ n * b := mul_lt_mul_of_pos_left hb hPowPos
    simpa only [mul_one] using hMul
  exact mul_lt_mul_of_pos_left hStep ho₀

/-- Theorem 1 (Illusory Truth Diverges Unboundedly from Exact Bayesian Copying):
Given positive prior odds `o₀ > 0`, single-exposure likelihood parameters `p, q`
such that one exposure leaves exact Bayesian posterior odds strictly disfavored
(`o₀ * (p / q) < 1`), any per-exposure familiarity boost `b > 1`, and ANY
arbitrary target false-certainty odds threshold `T > 0`:
1. Two exact copies collapse to `copiedJointLR 1 p q = p / q`.
2. For every `n ≥ 1`, exact copy-dependent Bayesian inference yields identical
   likelihood ratio `p / q` and posterior odds `o₀ * (p / q) < 1` (zero extra
   odds from repetition).
3. There exists a finite exposure threshold `N ≥ 1` such that for ALL `n ≥ N`,
   familiarity odds reach or exceed `T` (`T ≤ famOdds o₀ b n`) even while exact
   Bayesian posterior odds remain strictly below `1` (`bayesCopyOdds o₀ p q n < 1`). -/
theorem illusory_truth_diverges_from_bayesian_copy
    (o₀ p q b T : ℚ)
    (ho₀ : 0 < o₀) (hb : 1 < b) (hT : 0 < T)
    (hTrueBelow : o₀ * (p / q) < 1) :
    copiedJointLR 1 p q = p / q ∧
    (∀ n : ℕ, 1 ≤ n →
      repeatedCopyLR 1 p q n = p / q ∧
      bayesCopyOdds o₀ p q n = o₀ * (p / q) ∧
      bayesCopyOdds o₀ p q n < 1) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      T ≤ famOdds o₀ b n ∧ bayesCopyOdds o₀ p q n < 1) := by
  refine ⟨copied_pure_duplicate_collapses_to_single p q, ?_, ?_⟩
  · intro n hn
    have hEq : bayesCopyOdds o₀ p q n = o₀ * (p / q) :=
      bayesCopyOdds_of_pos o₀ p q hn
    refine ⟨repeatedCopyLR_full_copy p q n, hEq, ?_⟩
    rw [hEq]
    exact hTrueBelow
  · obtain ⟨N, hN⟩ := DiscreteAffineDynamics.pow_eventually_gt hb (T / o₀)
    refine ⟨max 1 N, le_max_left 1 N, fun n hn => ?_⟩
    have hBayes : bayesCopyOdds o₀ p q n < 1 := by
      rw [bayesCopyOdds_of_pos o₀ p q (le_trans (le_max_left 1 N) hn)]
      exact hTrueBelow
    have hPow : T / o₀ < b ^ n := hN n (le_trans (le_max_right 1 N) hn)
    have hFam : T ≤ famOdds o₀ b n := by
      unfold famOdds
      have h1 : T < b ^ n * o₀ := (div_lt_iff₀ ho₀).mp hPow
      have h2 : T < o₀ * b ^ n := by rwa [mul_comm (b ^ n) o₀] at h1
      exact le_of_lt h2
    exact ⟨hFam, hBayes⟩

/-- Corollary for a prior-disfavored falsehood (`0 < o₀ < 1`) with non-supporting
single-exposure likelihood (`p ≤ q`, `0 < q`): familiarity repetition drives
subjective odds to or above any `T > 0` (`T ≤ famOdds o₀ b n`) while exact
Bayesian posterior odds stay strictly below `1`. -/
theorem illusory_truth_diverges_when_claim_disfavored
    (o₀ p q b T : ℚ)
    (ho₀Pos : 0 < o₀) (ho₀Lt : o₀ < 1)
    (hq : 0 < q) (hpq : p ≤ q)
    (hb : 1 < b) (hT : 0 < T) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      T ≤ famOdds o₀ b n ∧ bayesCopyOdds o₀ p q n < 1 := by
  have hDiv : p / q ≤ 1 := (div_le_one hq).mpr hpq
  have hProd : o₀ * (p / q) ≤ o₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hDiv (le_of_lt ho₀Pos)
  have hTrueBelow : o₀ * (p / q) < 1 := lt_of_le_of_lt hProd ho₀Lt
  exact (illusory_truth_diverges_from_bayesian_copy o₀ p q b T ho₀Pos hb hT hTrueBelow).2.2

/-! ## 2. Identity Lock-In Equilibrium -/

/-- Binary epistemic choice for an agent holding factual evidence against a
group-endorsed falsehood. -/
inductive EpistemicAction where
  | keepFalse
  | reviseTruth
  deriving DecidableEq, Repr

/-- Individual payoff of an epistemic action given baseline utility `u₀`,
factual evidence weight `e` (with `e = 1` representing full factual evidence
and theorems below quantifying over `e ≤ 1`), accuracy gain `G_acc`, and
social-betrayal penalty `P_betray`. -/
def epistemicUtility (u₀ e G_acc P_betray : ℚ) : EpistemicAction → ℚ
  | .keepFalse => u₀
  | .reviseTruth => u₀ + e * G_acc - P_betray

/-- Multi-agent Nash equilibrium: no agent `i` can strictly improve payoff via a
unilateral deviation to another action `alt`. -/
def IsNashEquilibrium {ι α : Type*} [DecidableEq ι]
    (payoff : (ι → α) → ι → ℚ) (profile : ι → α) : Prop :=
  ∀ (i : ι) (alt : α), payoff (Function.update profile i alt) i ≤ payoff profile i

/-- Strict Nash equilibrium: every unilateral deviation to a distinct action
strictly lowers the deviating agent's payoff. -/
def IsStrictNashEquilibrium {ι α : Type*} [DecidableEq ι]
    (payoff : (ι → α) → ι → ℚ) (profile : ι → α) : Prop :=
  ∀ (i : ι) (alt : α), alt ≠ profile i →
    payoff (Function.update profile i alt) i < payoff profile i

/-- Strictly dominant action for player `i`: strictly outperforms every distinct
action regardless of the remaining players' strategy profile. -/
def IsStrictlyDominantFor {ι α : Type*} [DecidableEq ι]
    (payoff : (ι → α) → ι → ℚ) (i : ι) (a : α) : Prop :=
  ∀ (profile : ι → α) (alt : α), alt ≠ a →
    payoff (Function.update profile i alt) i < payoff (Function.update profile i a) i

/-- Institutionalized fixed-sanction game: revising to truth incurs fixed
betrayal penalty `P_betray` under factual evidence level `e` regardless of peer
choices. -/
def fixedSanctionPayoff {m : ℕ} (u₀ e G_acc P_betray : ℚ)
    (profile : Fin m → EpistemicAction) (i : Fin m) : ℚ :=
  epistemicUtility u₀ e G_acc P_betray (profile i)

/-- Peer-enforced `m`-agent tribal belief game under perfect factual evidence
(`e = 1`):
- keeping the tribal falsehood yields baseline utility `0`,
- revising to truth yields accuracy gain `G_acc`, minus social-betrayal penalty
  `P_betray` whenever at least one other member `j ≠ i` still keeps the
  falsehood (so unanimous truth-revision incurs zero betrayal sanction). -/
noncomputable def tribalGamePayoff {m : ℕ} (G_acc P_betray : ℚ)
    (profile : Fin m → EpistemicAction) (i : Fin m) : ℚ :=
  open Classical in
  if profile i = .keepFalse then
    0
  else if ∃ j : Fin m, j ≠ i ∧ profile j = .keepFalse then
    G_acc - P_betray
  else
    G_acc

private theorem exists_other_fin {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    ∃ j : Fin m, j ≠ i := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro hEq
    have hVal : (1 : ℕ) = i.val := congrArg Fin.val hEq
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro hEq
    have hVal : (0 : ℕ) = i.val := congrArg Fin.val hEq
    omega

private theorem tribalGamePayoff_allKeep {m : ℕ} (G_acc P_betray : ℚ) (i : Fin m) :
    tribalGamePayoff G_acc P_betray (fun _ => .keepFalse) i = 0 := by
  unfold tribalGamePayoff
  dsimp only
  exact if_pos rfl

private theorem tribalGamePayoff_deviate_from_allKeep {m : ℕ} (hm : 2 ≤ m)
    (G_acc P_betray : ℚ) (i : Fin m) :
    tribalGamePayoff G_acc P_betray
      (Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.reviseTruth) i =
      G_acc - P_betray := by
  obtain ⟨j, hji⟩ := exists_other_fin hm i
  have hSelfNe :
      Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.reviseTruth i ≠
        EpistemicAction.keepFalse := by
    rw [Function.update_self]
    intro h
    cases h
  have hOther :
      ∃ j : Fin m, j ≠ i ∧
        Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.reviseTruth j =
          EpistemicAction.keepFalse := by
    refine ⟨j, hji, ?_⟩
    rw [Function.update_of_ne hji]
  unfold tribalGamePayoff
  rw [if_neg hSelfNe]
  exact if_pos hOther

private theorem tribalGamePayoff_allRevise {m : ℕ} (G_acc P_betray : ℚ) (i : Fin m) :
    tribalGamePayoff G_acc P_betray (fun _ => .reviseTruth) i = G_acc := by
  have hNe : EpistemicAction.reviseTruth ≠ EpistemicAction.keepFalse := by
    intro h
    cases h
  have hNoKeep :
      ¬ ∃ j : Fin m, j ≠ i ∧ EpistemicAction.reviseTruth = EpistemicAction.keepFalse := by
    rintro ⟨_, _, hj⟩
    cases hj
  unfold tribalGamePayoff
  dsimp only
  rw [if_neg hNe]
  exact if_neg hNoKeep

private theorem tribalGamePayoff_deviate_from_allRevise {m : ℕ}
    (G_acc P_betray : ℚ) (i : Fin m) :
    tribalGamePayoff G_acc P_betray
      (Function.update (fun _ : Fin m => EpistemicAction.reviseTruth) i EpistemicAction.keepFalse) i = 0 := by
  have hSelf :
      Function.update (fun _ : Fin m => EpistemicAction.reviseTruth) i EpistemicAction.keepFalse i =
        EpistemicAction.keepFalse := by
    rw [Function.update_self]
  unfold tribalGamePayoff
  exact if_pos hSelf

/-- Under perfect factual evidence (`e = 1`), revising to truth strictly
improves individual utility if and only if `P_betray < G_acc`. -/
theorem reviseTruth_rational_iff (u₀ G_acc P_betray : ℚ) :
    epistemicUtility u₀ 1 G_acc P_betray .keepFalse <
      epistemicUtility u₀ 1 G_acc P_betray .reviseTruth ↔
    P_betray < G_acc := by
  unfold epistemicUtility
  constructor <;> intro h <;> linarith

/-- In an `m`-agent peer-enforced tribal game (`m ≥ 2`), universal adherence to
the known falsehood (`fun _ => .keepFalse`) is a Nash equilibrium if and only
if `G_acc ≤ P_betray`. -/
theorem tribal_allKeep_nash_iff {m : ℕ} (hm : 2 ≤ m) (G_acc P_betray : ℚ) :
    IsNashEquilibrium (tribalGamePayoff (m := m) G_acc P_betray) (fun _ => .keepFalse) ↔
    G_acc ≤ P_betray := by
  constructor
  · intro hNash
    let i₀ : Fin m := ⟨0, by omega⟩
    have hDev := hNash i₀ .reviseTruth
    rw [tribalGamePayoff_deviate_from_allKeep hm, tribalGamePayoff_allKeep] at hDev
    linarith
  · intro hLe i alt
    cases alt with
    | keepFalse =>
      have hStay :
          tribalGamePayoff G_acc P_betray
            (Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.keepFalse) i = 0 := by
        have hSelf :
            Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.keepFalse i =
              EpistemicAction.keepFalse := by
          rw [Function.update_self]
        unfold tribalGamePayoff
        exact if_pos hSelf
      rw [hStay, tribalGamePayoff_allKeep]
    | reviseTruth =>
      rw [tribalGamePayoff_deviate_from_allKeep hm, tribalGamePayoff_allKeep]
      linarith

/-- Whenever accuracy gain is positive (`G_acc > 0`), unanimous truth-revision
is always a strict Nash equilibrium and strictly Pareto-dominates universal
falsehood for every member. -/
theorem tribal_allRevise_pareto_superior_strict_nash {m : ℕ}
    {G_acc P_betray : ℚ} (hG : 0 < G_acc) :
    IsStrictNashEquilibrium (tribalGamePayoff (m := m) G_acc P_betray) (fun _ => .reviseTruth) ∧
    (∀ i : Fin m,
      tribalGamePayoff G_acc P_betray (fun _ => .keepFalse) i <
        tribalGamePayoff G_acc P_betray (fun _ => .reviseTruth) i) := by
  constructor
  · intro i alt hne
    cases alt with
    | keepFalse =>
      rw [tribalGamePayoff_deviate_from_allRevise, tribalGamePayoff_allRevise]
      exact hG
    | reviseTruth =>
      exact (hne rfl).elim
  · intro i
    rw [tribalGamePayoff_allKeep, tribalGamePayoff_allRevise]
    exact hG

/-- Theorem 2 (Identity Lock-In Blocks Truth Revision Even Under Perfect Evidence):
For an `m`-agent community (`m ≥ 2`), baseline utility `u₀`, accuracy gain
`G_acc > 0`, and social-betrayal penalty `P_betray > 0`:
1. Revising to truth under perfect factual evidence (`e = 1`) is strictly
   rational iff `P_betray < G_acc`.
2. Whenever `G_acc ≤ P_betray`, for every evidence level `e ≤ 1` (including
   perfect factual evidence `e = 1`), keeping the falsehood weakly dominates
   revising; universal falsehood is a Nash equilibrium of the peer-enforced
   game even though unanimous truth-revision strictly Pareto-dominates it for
   every agent; and any lone truth-teller suffers a strict coordination penalty
   compared to unanimous truth-revision.
3. Whenever `G_acc < P_betray`, keeping the falsehood is simultaneously a
   strictly dominant strategy in the institutionalized fixed-sanction game (for
   every evidence level `e ≤ 1` and every agent `i`) and a strict Nash
   equilibrium of the peer-enforced tribal game. -/
theorem identity_lockin_blocks_truth_revision {m : ℕ} (hm : 2 ≤ m)
    (u₀ G_acc P_betray : ℚ) (hG : 0 < G_acc) (hP : 0 < P_betray) :
    (epistemicUtility u₀ 1 G_acc P_betray .keepFalse <
        epistemicUtility u₀ 1 G_acc P_betray .reviseTruth ↔ P_betray < G_acc) ∧
    (G_acc ≤ P_betray →
      (∀ e : ℚ, e ≤ 1 →
        epistemicUtility u₀ e G_acc P_betray .reviseTruth ≤
          epistemicUtility u₀ e G_acc P_betray .keepFalse) ∧
      IsNashEquilibrium (tribalGamePayoff (m := m) G_acc P_betray) (fun _ => .keepFalse) ∧
      (∀ i : Fin m,
        tribalGamePayoff G_acc P_betray (fun _ => .keepFalse) i <
          tribalGamePayoff G_acc P_betray (fun _ => .reviseTruth) i) ∧
      (∀ i : Fin m,
        tribalGamePayoff G_acc P_betray
          (Function.update (fun _ : Fin m => EpistemicAction.keepFalse) i EpistemicAction.reviseTruth) i <
          tribalGamePayoff G_acc P_betray (fun _ => .reviseTruth) i)) ∧
    (G_acc < P_betray →
      (∀ e : ℚ, e ≤ 1 → ∀ i : Fin m,
        IsStrictlyDominantFor (fixedSanctionPayoff (m := m) u₀ e G_acc P_betray) i .keepFalse) ∧
      IsStrictNashEquilibrium (tribalGamePayoff (m := m) G_acc P_betray) (fun _ => .keepFalse)) := by
  refine ⟨reviseTruth_rational_iff u₀ G_acc P_betray, ?_, ?_⟩
  · intro hLe
    refine ⟨?_, (tribal_allKeep_nash_iff hm G_acc P_betray).mpr hLe,
      (tribal_allRevise_pareto_superior_strict_nash (m := m) (P_betray := P_betray) hG).2, ?_⟩
    · intro e he1
      unfold epistemicUtility
      have hEG : e * G_acc ≤ 1 * G_acc := mul_le_mul_of_nonneg_right he1 (le_of_lt hG)
      linarith
    · intro i
      rw [tribalGamePayoff_deviate_from_allKeep hm, tribalGamePayoff_allRevise]
      exact sub_lt_self G_acc hP
  · intro hLt
    constructor
    · intro e he1 i profile alt hne
      cases alt with
      | keepFalse =>
        exact (hne rfl).elim
      | reviseTruth =>
        unfold fixedSanctionPayoff
        rw [Function.update_self, Function.update_self]
        unfold epistemicUtility
        have hEG : e * G_acc ≤ 1 * G_acc := mul_le_mul_of_nonneg_right he1 (le_of_lt hG)
        linarith
    · intro i alt hne
      cases alt with
      | keepFalse =>
        exact (hne rfl).elim
      | reviseTruth =>
        rw [tribalGamePayoff_deviate_from_allKeep hm, tribalGamePayoff_allKeep]
        linarith

/-! ## 3. Self-Referential Corruption Impossibility and External Anchor Restoration -/

/-- Abstract diagnostic system over a state space `State`:
- `standard norm cand` returns `true` iff candidate state `cand` conforms to
  the normative standard carried by state `norm`;
- `isCorrupt s` marks objective corruption of state `s`. -/
structure DiagnosticSystem (State : Type*) where
  standard : State → State → Bool
  isCorrupt : State → Prop

/-- Internal self-check reading: evaluates state `s` solely against its own
mutable standard `sys.standard s s`. -/
def selfCheck {State : Type*} (sys : DiagnosticSystem State) (s : State) : Bool :=
  sys.standard s s

/-- External-anchor corruption detector: flags `s` as corrupt (`true`) iff `s`
fails conformance against the fixed non-rewritable reference `ref`. -/
def anchoredDetector {State : Type*}
    (standard_ext : State → State → Bool) (ref : State) (s : State) : Bool :=
  !(standard_ext ref s)

/-- Theorem 3a (Internal Detector Blindness Under Self-Rewritten Standards):
Whenever a diagnostic system has a healthy self-consistent state `s₀`
(`sys.standard s₀ s₀ = true`) and a self-rewriting corrupt state `s₁`
(`sys.standard s₁ s₁ = true`), every internal detector `D : Bool → Bool`
reading only `sys.standard s s`:
1. Gives identical output on `s₁` and `s₀`;
2. If false-alarm-free on `s₀`, is strictly blind to `s₁`;
3. Necessarily either raises a false alarm on `s₀` or misses `s₁`. -/
theorem detector_blind_when_standard_rewritten_by_state
    {State : Type*} (sys : DiagnosticSystem State)
    (s₀ s₁ : State)
    (hHealthySelf : sys.standard s₀ s₀ = true)
    (hCorruptSelf : sys.standard s₁ s₁ = true)
    (D : Bool → Bool) :
    D (sys.standard s₁ s₁) = D (sys.standard s₀ s₀) ∧
    (D (sys.standard s₀ s₀) = false → D (sys.standard s₁ s₁) = false) ∧
    (D (sys.standard s₀ s₀) = true ∨ D (sys.standard s₁ s₁) = false) := by
  have hEq : D (sys.standard s₁ s₁) = D (sys.standard s₀ s₀) := by
    rw [hCorruptSelf, hHealthySelf]
  refine ⟨hEq, fun hClear => hEq.trans hClear, ?_⟩
  rcases Bool.eq_false_or_eq_true (D (sys.standard s₀ s₀)) with hTrue | hFalse
  · exact Or.inl hTrue
  · exact Or.inr (hEq.trans hFalse)

/-- Theorem 3b (Self-Referential Corruption Impossibility):
In any diagnostic system admitting a healthy self-consistent state `s₀`
(`¬ sys.isCorrupt s₀`, `sys.standard s₀ s₀ = true`) and a self-rewriting
corrupt state `s₁` (`sys.isCorrupt s₁`, `sys.standard s₁ s₁ = true`):
1. No detector `D : Bool → Bool` reading only `sys.standard s s` can be both
   sound on healthy states and complete on corrupt states.
2. Even targeting the single state `s₁`, no sound detector reading only
   `sys.standard s s` can flag `s₁` as corrupt. -/
theorem self_rewriting_standard_cannot_detect_corruption
    {State : Type*} (sys : DiagnosticSystem State)
    (s₀ s₁ : State)
    (hHealthy : ¬ sys.isCorrupt s₀)
    (hHealthySelf : sys.standard s₀ s₀ = true)
    (hCorrupt : sys.isCorrupt s₁)
    (hCorruptSelf : sys.standard s₁ s₁ = true) :
    (¬ ∃ D : Bool → Bool,
      (∀ s : State, ¬ sys.isCorrupt s → D (sys.standard s s) = false) ∧
      (∀ s : State, sys.isCorrupt s → D (sys.standard s s) = true)) ∧
    (¬ ∃ D : Bool → Bool,
      (∀ s : State, ¬ sys.isCorrupt s → D (sys.standard s s) = false) ∧
      D (sys.standard s₁ s₁) = true) := by
  have hSingle :
      ¬ ∃ D : Bool → Bool,
        (∀ s : State, ¬ sys.isCorrupt s → D (sys.standard s s) = false) ∧
        D (sys.standard s₁ s₁) = true := by
    rintro ⟨D, hSound, hFlag⟩
    have hClear₀ : D (sys.standard s₀ s₀) = false := hSound s₀ hHealthy
    have hBlind : D (sys.standard s₁ s₁) = false :=
      (detector_blind_when_standard_rewritten_by_state sys s₀ s₁
        hHealthySelf hCorruptSelf D).2.1 hClear₀
    rw [hBlind] at hFlag
    cases hFlag
  refine ⟨?_, hSingle⟩
  rintro ⟨D, hSound, hComplete⟩
  exact hSingle ⟨D, hSound, hComplete s₁ hCorrupt⟩

/-- Theorem 3c (Multi-Round Self-Audit Impossibility):
Even over an arbitrary `τ`-indexed transcript of repeated internal self-checks
`fun t => selfCheck sys (traj t)` (for instance, an infinite audit history
`τ = ℕ`), for any two trajectories `hTraj` and `cTraj` (in particular, a healthy
trajectory and a self-rewriting corrupt trajectory) that both satisfy
self-consistency at every index `t : τ`, their entire self-check transcripts
are identical and NO detector `D : (τ → Bool) → Bool` can clear `hTraj` while
flagging `cTraj`. -/
theorem self_rewriting_trajectory_indistinguishable
    {State τ : Type*} (sys : DiagnosticSystem State)
    (hTraj cTraj : τ → State)
    (hHealthyAll : ∀ t : τ, sys.standard (hTraj t) (hTraj t) = true)
    (hCorruptAll : ∀ t : τ, sys.standard (cTraj t) (cTraj t) = true) :
    (fun t => selfCheck sys (cTraj t)) = (fun t => selfCheck sys (hTraj t)) ∧
    ¬ ∃ D : (τ → Bool) → Bool,
      D (fun t => selfCheck sys (hTraj t)) = false ∧
      D (fun t => selfCheck sys (cTraj t)) = true := by
  have hFunEq :
      (fun t => selfCheck sys (cTraj t)) = (fun t => selfCheck sys (hTraj t)) := by
    funext t
    unfold selfCheck
    rw [hCorruptAll t, hHealthyAll t]
  refine ⟨hFunEq, ?_⟩
  rintro ⟨D, hClear, hFlag⟩
  rw [hFunEq, hClear] at hFlag
  cases hFlag

/-- Theorem 3d (External Non-Rewritable Anchor Restores Corruption Detection):
Coupling a non-rewritable uncorrupted external anchor `ref` (`¬ sys.isCorrupt ref`)
with an external check `standard_ext : State → State → Bool` that passes every
uncorrupted state (`∀ s, ¬ sys.isCorrupt s → standard_ext ref s = true`) and
separates a self-rewriting corrupt state `s₁` (`standard_ext ref s₁ = false`)
restores strictly sound corruption detection:
1. `anchoredDetector standard_ext ref` clears `ref` itself (`= false`),
2. produces zero false positives across all uncorrupted states,
3. flags `s₁` as corrupt (`= true`) even though `sys.standard s₁ s₁ = true`, and
4. strictly separates `s₁` from `ref`. -/
theorem external_anchor_restores_corruption_detection
    {State : Type*} (sys : DiagnosticSystem State)
    (standard_ext : State → State → Bool)
    (ref s₁ : State)
    (hRefHealthy : ¬ sys.isCorrupt ref)
    (hExtHealthy : ∀ s : State, ¬ sys.isCorrupt s → standard_ext ref s = true)
    (hCorrupt : sys.isCorrupt s₁)
    (hCorruptSelf : sys.standard s₁ s₁ = true)
    (hExtSep : standard_ext ref s₁ = false) :
    anchoredDetector standard_ext ref ref = false ∧
    (∀ s : State, ¬ sys.isCorrupt s → anchoredDetector standard_ext ref s = false) ∧
    (anchoredDetector standard_ext ref s₁ = true ∧ sys.isCorrupt s₁ ∧ sys.standard s₁ s₁ = true) ∧
    anchoredDetector standard_ext ref s₁ ≠ anchoredDetector standard_ext ref ref := by
  have hSound : ∀ s : State, ¬ sys.isCorrupt s → anchoredDetector standard_ext ref s = false := by
    intro s hs
    simp only [anchoredDetector, hExtHealthy s hs, Bool.not_true]
  have hRefClear : anchoredDetector standard_ext ref ref = false := hSound ref hRefHealthy
  have hFlag : anchoredDetector standard_ext ref s₁ = true := by
    simp only [anchoredDetector, hExtSep, Bool.not_false]
  refine ⟨hRefClear, hSound, ⟨hFlag, hCorrupt, hCorruptSelf⟩, ?_⟩
  rw [hFlag, hRefClear]
  intro hEq
  cases hEq

/-- Exact soundness and completeness characterization: if `standard_ext ref`
passes every uncorrupted state and rejects every corrupt state, then
`anchoredDetector standard_ext ref s = true ↔ sys.isCorrupt s`. -/
theorem external_anchor_sound_and_complete_iff
    {State : Type*} (sys : DiagnosticSystem State)
    (standard_ext : State → State → Bool)
    (ref : State)
    (hExtHealthy : ∀ s : State, ¬ sys.isCorrupt s → standard_ext ref s = true)
    (hExtCorrupt : ∀ s : State, sys.isCorrupt s → standard_ext ref s = false) :
    ∀ s : State, anchoredDetector standard_ext ref s = true ↔ sys.isCorrupt s := by
  intro s
  constructor
  · intro hFlag
    by_contra hHealthy
    simp only [anchoredDetector, hExtHealthy s hHealthy, Bool.not_true] at hFlag
    cases hFlag
  · intro hCorrupt
    simp only [anchoredDetector, hExtCorrupt s hCorrupt, Bool.not_false]

/-- Constructive two-state non-vacuity witness showing that the same equality
check `fun norm cand => norm == cand` fails all internal self-diagnosis when
`norm` is mutable (`s == s`) yet achieves sound corruption detection when
anchored to a fixed non-rewritable reference `ref = false`. -/
theorem self_rewriting_corruption_constructive_witness :
    ∃ (sys : DiagnosticSystem Bool) (standard_ext : Bool → Bool → Bool) (ref s₁ : Bool),
      ¬ sys.isCorrupt ref ∧
      sys.isCorrupt s₁ ∧
      sys.standard ref ref = true ∧
      sys.standard s₁ s₁ = true ∧
      (¬ ∃ D : Bool → Bool,
        (∀ s : Bool, ¬ sys.isCorrupt s → D (sys.standard s s) = false) ∧
        D (sys.standard s₁ s₁) = true) ∧
      anchoredDetector standard_ext ref ref = false ∧
      anchoredDetector standard_ext ref s₁ = true := by
  let sys : DiagnosticSystem Bool :=
    { standard := fun norm cand => norm == cand
      isCorrupt := fun s => s = true }
  let standard_ext : Bool → Bool → Bool := fun norm cand => norm == cand
  have hRefHealthy : ¬ sys.isCorrupt false := by
    intro h
    dsimp only [sys] at h
    cases h
  refine ⟨sys, standard_ext, false, true, hRefHealthy, rfl, rfl, rfl, ?_, rfl, rfl⟩
  exact (self_rewriting_standard_cannot_detect_corruption sys false true
    hRefHealthy rfl rfl rfl).2

/-! ## 4. Polycentric Correction Chain Threshold -/

/-- Joint undetected viral-falsehood propagation probability across `k`
verification channels with individual miss rate `p` and shared-failure
correlation `c` in `[0, 1]`:
- with probability `c`, all `k` channels share a common blind spot (`p`),
- with probability `1 - c`, channels fail independently (`p ^ k`). -/
def polycentricMissRate (c p : ℚ) (k : ℕ) : ℚ :=
  FrechetCouplingAndCommonShock.correlatedFailureRisk c p k

/-- Effective viral reproduction number of a falsehood with baseline branching
factor `R₀` after filtering through `k` verification channels with single-channel
miss rate `p` and shared-failure correlation `c`. -/
def effectiveViralR (c p R₀ : ℚ) (k : ℕ) : ℚ :=
  R₀ * polycentricMissRate c p k

/-- Theorem 4 (Polycentric Correction Chain Threshold):
For `k ≥ 2` verification channels with individual miss probability `0 < p < 1`
and shared-failure correlation `0 ≤ c ≤ 1`:
1. Combining `k ≥ 2` channels strictly lowers undetected viral-falsehood
   propagation below a single channel (`polycentricMissRate c p k < p`) if and
   only if shared-failure correlation is strictly incomplete (`c < 1`).
2. At full shared-failure correlation (`c = 1`), polycentric checking collapses
   identically to single-channel failure (`polycentricMissRate 1 p k = p`).
3. At zero shared-failure correlation (`c = 0`), undetected propagation drops
   to `p ^ k < p`.
4. Shared-failure correlation enforces an irreducible lower floor
   `0 ≤ c * p ≤ polycentricMissRate c p k` (strict whenever `c < 1`). -/
theorem polycentric_check_beats_single_corruptible_channel
    {c p : ℚ} {k : ℕ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) :
    (polycentricMissRate c p k < p ↔ c < 1) ∧
    polycentricMissRate 1 p k = p ∧
    (polycentricMissRate 0 p k = p ^ k ∧ polycentricMissRate 0 p k < p) ∧
    (0 ≤ c * p ∧ c * p ≤ polycentricMissRate c p k ∧
      (c < 1 → c * p < polycentricMissRate c p k)) := by
  have hZero : polycentricMissRate 0 p k = p ^ k :=
    FrechetCouplingAndCommonShock.correlatedFailureRisk_zero_corr p k
  have hFloor := FrechetCouplingAndCommonShock.correlatedFailureRisk_floor hc1 hp0 k
  refine ⟨FrechetCouplingAndCommonShock.correlatedFailureRisk_lt_single_iff hc1 hp0 hp1 hk,
    FrechetCouplingAndCommonShock.correlatedFailureRisk_full_corr p k,
    ⟨hZero, ?_⟩,
    ⟨mul_nonneg hc0 hp0.le, hFloor.1, hFloor.2⟩⟩
  rw [hZero]
  exact DiscreteAffineDynamics.pow_lt_self_of_ge_two hp0 hp1 hk

/-- Under incomplete shared-failure correlation (`c < 1`), each additional
verification channel strictly reduces undetected viral-falsehood propagation. -/
theorem polycentricMissRate_strict_antitone_in_k
    {c p : ℚ} (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    polycentricMissRate c p (k + 1) < polycentricMissRate c p k :=
  FrechetCouplingAndCommonShock.correlatedFailureRisk_strictAnti_in_k hc1 hp0 hp1
    (Nat.lt_succ_self k)

/-- For `k ≥ 2` verification channels with `0 < p < 1`, strictly lowering
shared-failure correlation (`c₁ < c₂`) strictly lowers undetected viral
falsehood propagation. -/
theorem polycentricMissRate_strict_mono_in_corr
    {c₁ c₂ p : ℚ} {k : ℕ} (hc : c₁ < c₂) (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) :
    polycentricMissRate c₁ p k < polycentricMissRate c₂ p k :=
  FrechetCouplingAndCommonShock.correlatedFailureRisk_strictMono_in_c hp0 hp1 hk hc

/-- Exact viral-quenching threshold for polycentric verification chains:
given baseline viral reproduction number `R₀ > 0`, individual channel miss
rate `0 < p < 1`, and shared-failure correlation `c ≤ 1`, there exists a finite
channel count `K ≥ 2` achieving subcritical propagation
(`effectiveViralR c p R₀ k < 1` for all `k ≥ K`) if and only if the correlated
blind-spot floor alone is subcritical (`R₀ * (c * p) < 1`). -/
theorem polycentric_quenches_viral_reproduction_iff
    {c p R₀ : ℚ} (hc1 : c ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hR₀ : 0 < R₀) :
    (∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → effectiveViralR c p R₀ k < 1) ↔
    R₀ * (c * p) < 1 := by
  constructor
  · rintro ⟨K, _, hK⟩
    have hAtK : effectiveViralR c p R₀ K < 1 := hK K le_rfl
    have hFloor : c * p ≤ polycentricMissRate c p K :=
      (FrechetCouplingAndCommonShock.correlatedFailureRisk_floor hc1 hp0 K).1
    have hMul : R₀ * (c * p) ≤ effectiveViralR c p R₀ K :=
      mul_le_mul_of_nonneg_left hFloor hR₀.le
    exact lt_of_le_of_lt hMul hAtK
  · intro hSub
    obtain ⟨M, hM⟩ := DiscreteAffineDynamics.geom_envelope_eventually_lt
      (u := fun k => R₀ * (1 - c) * p ^ k)
      hp0.le hp1 (mul_nonneg hR₀.le (sub_nonneg.mpr hc1))
      (fun _ => le_rfl) (sub_pos.mpr hSub)
    refine ⟨max 2 M, le_max_left 2 M, fun k hk => ?_⟩
    have hSmall : R₀ * (1 - c) * p ^ k < 1 - R₀ * (c * p) :=
      hM k (le_trans (le_max_right 2 M) hk)
    have hRhs : effectiveViralR c p R₀ k = R₀ * (c * p) + R₀ * (1 - c) * p ^ k := by
      unfold effectiveViralR polycentricMissRate FrechetCouplingAndCommonShock.correlatedFailureRisk
      ring
    linarith

/-- Corollary (Supercritical Single-Channel Falsehoods Require Decorrelation):
When a single verification channel cannot stop viral spread (`1 ≤ R₀ * p`):
1. Under full shared-failure correlation (`c = 1`), NO finite channel count `k`
   ever reduces `effectiveViralR 1 p R₀ k` below `1`.
2. Any finite polycentric quenching (`K ≥ 2`) requires strictly incomplete
   shared-failure correlation (`c < 1`) with `0 ≤ R₀ * (c * p) < 1`. -/
theorem supercritical_single_channel_requires_decorrelation
    {c p R₀ : ℚ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hR₀ : 0 < R₀)
    (hSuper : 1 ≤ R₀ * p) :
    (∀ k : ℕ, 1 ≤ effectiveViralR 1 p R₀ k) ∧
    ((∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k → effectiveViralR c p R₀ k < 1) →
      c < 1 ∧ 0 ≤ R₀ * (c * p) ∧ R₀ * (c * p) < 1) := by
  constructor
  · intro k
    unfold effectiveViralR polycentricMissRate
    rw [FrechetCouplingAndCommonShock.correlatedFailureRisk_full_corr]
    exact hSuper
  · intro hQuench
    have hSub : R₀ * (c * p) < 1 :=
      (polycentric_quenches_viral_reproduction_iff hc1 hp0 hp1 hR₀).mp hQuench
    have hcLt : c < 1 := by
      by_contra hNotLt
      have hEq : c = 1 := le_antisymm hc1 (not_lt.mp hNotLt)
      rw [hEq, one_mul] at hSub
      linarith
    have hNonneg : 0 ≤ R₀ * (c * p) :=
      mul_nonneg (le_of_lt hR₀) (mul_nonneg hc0 (le_of_lt hp0))
    exact ⟨hcLt, hNonneg, hSub⟩

end DDF.FrontierDiscovery.ViralFalsehoodIllusoryTruthAndSelfDiagnosis
