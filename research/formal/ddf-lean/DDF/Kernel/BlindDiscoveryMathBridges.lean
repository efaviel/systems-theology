import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Cross-Domain Mathematical Bridges & Exact-Hinge Theorems

Proves standalone, standard-axioms-only mathematical theorems across five
domains (Information Theory, Correlated-Failure Fault Tolerance, Cooperative
Allocation Theory, Discrete Dynamical Systems, and Kant's *Religion*
Moral-Repair Hinge), with explicit boundaries separating pure mathematical
results from interpretive bridges to corpus morphology:

1. `fear_coercion_destroys_voluntary_assent_information`:
   General Bayesian coercion-channel theorem proving that mixing voluntary
   behavior with coercive compliance at intensity `τ > 0` strictly compresses
   behavioral separation and collapses the likelihood ratio to `1` (`0` bits)
   at `τ = 1`. Note: biblical "do not fear" prohibitions (`BLIND.01`) are
   predominantly pastoral reassurance to frightened people rather than
   state-coercion statutes and coexist with "fear the LORD" reverence commands,
   so linking this theorem to ethics requires an explicit normative bridge.
2. `correlated_capture_strictly_below_single_iff` (with
   `correlatedCaptureRisk_eq_single_when_full_corr`,
   `correlatedCaptureRisk_zero_corr`, and `correlatedCaptureRisk_monotone_in_k`):
   Correlated-failure plural oversight model `c * p + (1 - c) * p ^ k`
   consistent with latent copy-dependence. Proves that `k >= 2` members beat
   single-agent capture risk `p` if and only if shared-failure correlation
   satisfies `c < 1`; under full groupthink (`c = 1`), adding members yields
   zero improvement (`correlatedCaptureRisk 1 p k = p`), while for `c < 1`
   each additional member strictly lowers capture risk.
3. `orphan_widow_zero_leverage_expropriated_without_floor`:
   Cooperative allocation theorem proving that a zero-leverage party receives
   strictly `0` under pure bargaining-weighted optimization unless protected by
   an explicit positive non-fungible floor `f > 0`.
4. `habitual_present_aspect_sustains_floor_while_one_off_decays`:
   General discrete dynamical-systems theorem on sustained per-step input vs
   one-off punctual decay under retention `α ∈ (0, 1)`. Note: mapping Greek
   Present vs Aorist imperatives uniformly to "continuous" vs "one-off" action
   is contested in Koine verbal-aspect scholarship (Porter / Fanning), so the
   dynamical theorem stands independently of that grammatical debate.
5. `repair_needs_outside_iff`, `repair_needs_outside_of_le_duty`, and
   `surplus_clears_debt_if_capacity_exceeds_duty`:
   Both sides of Kant's *Religion* moral-repair hinge. Explicitly isolates
   Kant's zero-surplus premise (`∀ t, u t ≤ d t`) as an external philosophical
   assumption rather than a self-evident tautology: under `∀ t, u t = d t`,
   prior debt `D` is cleared iff external contribution satisfies `D ≤ Δ` (and
   under `∀ t, u t ≤ d t`, `selfSurplus u d N ≤ 0`, so clearing `D` requires
   `D ≤ Δ`), whereas if an agent can generate uniform strict surplus `s > 0`
   per period (`∀ t, d t + s ≤ u t`), a finite horizon `N > 0` clears any
   prior debt `D > 0` with zero external contributor (`Δ = 0`).
-/

namespace DDF.Kernel.BlindDiscoveryMathBridges

/-! ## Theorem 1: General Bayesian Coercion-Channel Information Collapse -/

/-- Under coercion intensity `τ ∈ [0, 1]`, an agent who would act freely with
probability `p` is forced into outward compliance with probability
`coercedRate τ p = (1 - τ) * p + τ`. -/
def coercedRate (τ p : ℚ) : ℚ := (1 - τ) * p + τ

/-- Theorem 1 (General Bayesian Coercion-Channel Collapse):
1. At full coercion (`τ = 1`), two types with distinct voluntary assent rates
   `pC < pL` both emit outward compliance with probability `1`, collapsing
   their diagnostic likelihood ratio to `1` (`0` diagnostic bits).
2. For any strictly positive coercion `τ > 0` and distinct voluntary rates
   `pC < pL`, coercion strictly shrinks observable behavioral separation:
   `coercedRate τ pL - coercedRate τ pC < pL - pC`.

Interpretive boundary: this is a general Bayesian channel theorem. Biblical
"do not fear" prohibitions (`BLIND.01`) are predominantly pastoral reassurance
addressed to frightened people rather than state-coercion statutes and coexist
with positive "fear the LORD" reverence commands, so applying this theorem to
anti-coercion ethics requires an explicit normative bridge. -/
theorem fear_coercion_destroys_voluntary_assent_information (pL pC τ : ℚ)
    (hDiff : pC < pL) (hTauPos : 0 < τ) :
    coercedRate 1 pL = 1 ∧
    coercedRate 1 pC = 1 ∧
    coercedRate 1 pL / coercedRate 1 pC = 1 ∧
    coercedRate τ pL - coercedRate τ pC < pL - pC := by
  unfold coercedRate
  refine ⟨by ring, by ring, by norm_num, ?_⟩
  nlinarith

/-! ## Theorem 2: Correlated-Failure Plural Oversight vs Single-Agent Capture -/

/-- Correlated-failure capture probability for `k` oversight members with
shared-failure correlation `c` in `[0, 1]` and single-member failure rate `p`:
with probability `c` all members share one common failure mode (failing with
rate `p`), and with probability `1 - c` failures occur independently (`p ^ k`). -/
def correlatedCaptureRisk (c p : ℚ) (k : ℕ) : ℚ :=
  c * p + (1 - c) * p ^ k

private theorem pow_lt_self_of_ge_two {p : ℚ} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) :
    p ^ k < p := by
  have h1 : p ^ k ≤ p ^ 2 := by
    have hDiff : k = 2 + (k - 2) := by omega
    rw [hDiff, pow_add]
    have hLe1 : p ^ (k - 2) ≤ 1 := pow_le_one₀ (le_of_lt hp0) (le_of_lt hp1)
    have hP2 : 0 ≤ p ^ 2 := sq_nonneg p
    nlinarith
  have h2 : p ^ 2 < p := by
    rw [sq]
    nlinarith
  linarith

/-- Theorem 2a (Exact Correlated-Oversight Hinge):
For `k ≥ 2` oversight members with individual capture rate `0 < p < 1` and
shared-failure correlation `c ≤ 1`, plural oversight strictly reduces
capture risk below single-agent capture (`correlatedCaptureRisk c p k < p`)
if and only if correlation is strictly incomplete (`c < 1`). -/
theorem correlated_capture_strictly_below_single_iff
    {c p : ℚ} {k : ℕ} (hc1 : c ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hk : 2 ≤ k) :
    correlatedCaptureRisk c p k < p ↔ c < 1 := by
  have hPkLt : p ^ k < p := pow_lt_self_of_ge_two hp0 hp1 hk
  have hDiffEq : p - correlatedCaptureRisk c p k = (1 - c) * (p - p ^ k) := by
    unfold correlatedCaptureRisk
    ring
  have hPPos : 0 < p - p ^ k := by linarith
  constructor
  · intro hLt
    by_contra hNotLt
    have hEq : c = 1 := by linarith
    rw [hEq] at hLt
    have hFull : correlatedCaptureRisk 1 p k = p := by
      unfold correlatedCaptureRisk
      ring
    linarith
  · intro hcLt
    have h1mc : 0 < 1 - c := by linarith
    have hProdPos : 0 < (1 - c) * (p - p ^ k) := mul_pos h1mc hPPos
    linarith

/-- Theorem 2b (Full-Correlation Collapse):
At full shared-failure correlation (`c = 1`, pure groupthink or a shared single
point of failure), adding plural members gives zero capture-risk reduction. -/
theorem correlatedCaptureRisk_eq_single_when_full_corr (p : ℚ) (k : ℕ) :
    correlatedCaptureRisk 1 p k = p := by
  unfold correlatedCaptureRisk
  ring

/-- Zero shared-failure correlation (`c = 0`) recovers the independent capture
rate `p ^ k`. -/
theorem correlatedCaptureRisk_zero_corr (p : ℚ) (k : ℕ) :
    correlatedCaptureRisk 0 p k = p ^ k := by
  unfold correlatedCaptureRisk
  ring

/-- Theorem 2c (Strict Monotonicity Under Incomplete Correlation):
Whenever `c < 1` and `0 < p < 1`, each additional oversight member strictly
lowers joint capture risk:
`correlatedCaptureRisk c p (k + 1) < correlatedCaptureRisk c p k`. -/
theorem correlatedCaptureRisk_monotone_in_k
    {c p : ℚ} (hc1 : c < 1) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    correlatedCaptureRisk c p (k + 1) < correlatedCaptureRisk c p k := by
  unfold correlatedCaptureRisk
  have h1mc : 0 < 1 - c := by linarith
  have hPowPos : 0 < p ^ k := pow_pos hp0 k
  have hStep : p ^ (k + 1) < p ^ k := by
    rw [pow_succ]
    nlinarith
  have hMul : (1 - c) * p ^ (k + 1) < (1 - c) * p ^ k :=
    mul_lt_mul_of_pos_left hStep h1mc
  linarith

/-! ## Theorem 3: Zero-Leverage Expropriation Without Non-Fungible Floor -/

/-- Theorem 3 (Zero-Leverage Parties Are Expropriated Without a Positive Floor):
Given a fixed budget `B > 0` split between a leveraged coalition (`xC ≥ 0`,
bargaining weight `wC > 0`) and a zero-leverage vulnerable party (`xV ≥ 0`,
bargaining weight `wV = 0`, `xC + xV = B`):
1. Every allocation maximizing bargaining-weighted surplus `wC * xC + 0 * xV`
   uniquely sets `xV = 0` (total expropriation of the vulnerable party).
2. Enforcing a strictly positive non-fungible floor `0 < f ≤ B` guarantees
   `xV ≥ f > 0` while preserving feasible residual allocation `xC = B - f ≥ 0`. -/
theorem orphan_widow_zero_leverage_expropriated_without_floor (B wC f : ℚ)
    (hB : 0 < B) (hw : 0 < wC) (hf0 : 0 < f) (hfB : f ≤ B) :
    (∀ xC xV : ℚ, 0 ≤ xC → 0 ≤ xV → xC + xV = B →
      (∀ yC yV : ℚ, 0 ≤ yC → 0 ≤ yV → yC + yV = B →
        wC * yC + 0 * yV ≤ wC * xC + 0 * xV) →
      xV = 0) ∧
    (∃ xC xV : ℚ, 0 ≤ xC ∧ f ≤ xV ∧ xC + xV = B ∧ 0 < xV) := by
  refine ⟨?_, ⟨B - f, f, by linarith, le_rfl, by ring, hf0⟩⟩
  intro xC xV _ hxV hSum hMax
  have hCmp := hMax B 0 (le_of_lt hB) le_rfl (by ring)
  simp only [zero_mul, add_zero] at hCmp
  have hxC : B ≤ xC := by nlinarith
  linarith

/-! ## Theorem 4: General Discrete Dynamical Systems (Sustained vs Punctual Input) -/

/-- Discrete state under retention factor `α ∈ (0, 1)` and sustained per-step
input `c > 0`: `habitState α c 0 = c`,
`habitState α c (t + 1) = α * habitState α c t + c`. -/
def habitState (α c : ℚ) : ℕ → ℚ
  | 0 => c
  | t + 1 => α * habitState α c t + c

/-- Theorem 4 (General Dynamical Systems: Sustained Input Holds Floor While
One-Off Impulse Decays):
For retention `0 < α < 1` and positive per-step input `c > 0`:
1. A one-off punctual impulse (`α ^ t * c`) decays strictly below `c` for
   every `t ≥ 1`.
2. Sustained per-step input (`habitState α c t`) remains at or above `c` at
   every step `t`, and strictly exceeds one-off decay for every `t ≥ 1`.

Interpretive boundary: this is a general discrete dynamical-systems theorem.
Mapping Greek Present vs Aorist imperatives uniformly to "continuous" vs
"one-off" action (`BLIND.06`) is contested in Koine verbal-aspect scholarship
(Porter / Fanning), so the dynamical theorem does not resolve that linguistic
debate on its own. -/
theorem habitual_present_aspect_sustains_floor_while_one_off_decays (α c : ℚ)
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c) :
    (∀ t : ℕ, c ≤ habitState α c t) ∧
    (∀ t : ℕ, 1 ≤ t → α ^ t * c < c ∧ α ^ t * c < habitState α c t) := by
  have hFloor : ∀ t : ℕ, c ≤ habitState α c t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ n ih =>
      unfold habitState
      have hPos : 0 < α * habitState α c n := mul_pos hα0 (lt_of_lt_of_le hc ih)
      linarith
  refine ⟨hFloor, ?_⟩
  intro t ht
  have hPowLt1 : α ^ t < 1 := by
    have hSplit : t = 1 + (t - 1) := by omega
    rw [hSplit, pow_add, pow_one]
    have hLe : α ^ (t - 1) ≤ 1 := pow_le_one₀ (le_of_lt hα0) (le_of_lt hα1)
    nlinarith
  have hDecay : α ^ t * c < c := by nlinarith
  exact ⟨hDecay, lt_of_lt_of_le hDecay (hFloor t)⟩

/-! ## Theorem 5: Both Sides of Kant's *Religion* Moral-Repair Hinge -/

/-- Cumulative net moral surplus over `N` periods from per-period moral output
`u : ℕ → ℚ` against ongoing per-period moral duty `d : ℕ → ℚ`:
`selfSurplus u d N = ∑_{t=0}^{N-1} (u t - d t)`. -/
def selfSurplus (u d : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => selfSurplus u d n + (u n - d n)

/-- Under the external Kantian zero-surplus assumption (`∀ t, u t ≤ d t`),
cumulative net self-generated surplus is non-positive over every horizon `N`. -/
theorem selfSurplus_nonpos_of_le (u d : ℕ → ℚ) (hCap : ∀ t, u t ≤ d t) :
    ∀ N : ℕ, selfSurplus u d N ≤ 0 := by
  intro N
  induction N with
  | zero => exact le_rfl
  | succ n ih =>
    unfold selfSurplus
    have hStep : u n ≤ d n := hCap n
    linarith

/-- Under exact full-duty compliance (`∀ t, u t = d t`), cumulative net
self-generated surplus is identically `0` over every finite horizon `N`. -/
theorem selfSurplus_eq_zero_of_eq (u d : ℕ → ℚ) (hEq : ∀ t, u t = d t) :
    ∀ N : ℕ, selfSurplus u d N = 0 := by
  intro N
  induction N with
  | zero => rfl
  | succ n ih =>
    unfold selfSurplus
    have hStep : u n = d n := hEq n
    linarith

/-- Theorem 5a (Kantian Zero-Surplus Side, Exact `↔` at Full-Duty Saturation):
Under the explicit external philosophical assumption from Kant's *Religion*
that every future step performs ongoing duty in full with zero supererogatory
surplus (`∀ t, u t = d t`), prior moral debt `D` is cleared by self-surplus
plus external cost-bearing contribution `Δ` (`D - (selfSurplus u d N + Δ) ≤ 0`)
if and only if the external contribution alone covers `D` (`D ≤ Δ`). -/
theorem repair_needs_outside_iff
    (u d : ℕ → ℚ) (hFullDuty : ∀ t, u t = d t) (D Δ : ℚ) (N : ℕ) :
    D - (selfSurplus u d N + Δ) ≤ 0 ↔ D ≤ Δ := by
  have hZero : selfSurplus u d N = 0 := selfSurplus_eq_zero_of_eq u d hFullDuty N
  rw [hZero, zero_add]
  constructor <;> intro h <;> linarith

/-- Theorem 5b (Kantian Zero-Surplus Side Under Weak Bound `∀ t, u t ≤ d t`):
Under the explicit external philosophical premise `∀ t, u t ≤ d t` (no future
supererogatory surplus, allowing shortfalls) and prior debt `D > 0`:
1. `selfSurplus u d N ≤ 0` and `selfSurplus u d N < D` at every finite horizon `N`
   (self-repair alone never clears `D`).
2. Any clearance `D - (selfSurplus u d N + Δ) ≤ 0` requires external
   contribution `D ≤ Δ`. -/
theorem repair_needs_outside_of_le_duty
    (u d : ℕ → ℚ) (hNoSurplus : ∀ t, u t ≤ d t) {D : ℚ} (hD : 0 < D) (Δ : ℚ) (N : ℕ) :
    selfSurplus u d N ≤ 0 ∧
    selfSurplus u d N < D ∧
    (D - (selfSurplus u d N + Δ) ≤ 0 → D ≤ Δ) := by
  have hNonpos : selfSurplus u d N ≤ 0 := selfSurplus_nonpos_of_le u d hNoSurplus N
  refine ⟨hNonpos, by linarith, ?_⟩
  intro hClear
  linarith

/-- Theorem 5c (Converse Side of the Exact Hinge: Positive Surplus Clears Debt
With Zero External Contributor):
If the external Kantian zero-surplus premise is rejected and an agent can
produce a uniform strict positive net surplus `s > 0` above ongoing duty at
every step (`∀ t, d t + s ≤ u t`), then for ANY prior debt `D > 0` there exists
a finite horizon `N > 0` such that `D ≤ selfSurplus u d N` with zero external
contributor (`Δ = 0`).

Together with `repair_needs_outside_iff` and `repair_needs_outside_of_le_duty`,
this proves that the moral-repair antinomy turns strictly on the external
philosophical premise `∀ t, u t ≤ d t`, not on an arithmetic tautology. -/
theorem surplus_clears_debt_if_capacity_exceeds_duty
    (u d : ℕ → ℚ) {s D : ℚ} (hs : 0 < s) (hD : 0 < D)
    (hSurplus : ∀ t, d t + s ≤ u t) :
    ∃ N : ℕ, 0 < N ∧ D ≤ selfSurplus u d N := by
  have hLinear : ∀ N : ℕ, (N : ℚ) * s ≤ selfSurplus u d N := by
    intro N
    induction N with
    | zero =>
      simp [selfSurplus]
    | succ n ih =>
      unfold selfSurplus
      have hStep : d n + s ≤ u n := hSurplus n
      have hCast : (((n + 1 : ℕ) : ℚ)) * s = (n : ℚ) * s + s := by
        rw [Nat.cast_add_one]
        ring
      linarith
  obtain ⟨N, hN⟩ := Archimedean.arch D hs
  rw [nsmul_eq_mul] at hN
  have hNPos : 0 < N := by
    cases N with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hN
      linarith
    | succ m =>
      exact Nat.succ_pos m
  exact ⟨N, hNPos, le_trans hN (hLinear N)⟩

end DDF.Kernel.BlindDiscoveryMathBridges
