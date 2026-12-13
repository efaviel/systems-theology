import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.CoalitionRigidity
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Repeated cooperation, public mistakes and conditional repair

Payoffs are discounted sums. In the symmetric execution-error model, each intended
cooperation independently slips into defection. Both players observe the executed
actions and each policy fixes its willingness to reopen after a full boundary round.
The public-alarm game separately allows player-specific payoffs, detection rates
and discounts, with certain restoration after one round of stage Nash punishment.
-/

namespace DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence

open Filter
open scoped Topology

noncomputable section

abbrev Move := DDF.Foundations.CoalitionRigidity.StageAction

inductive Phase | trust | boundary
  deriving DecidableEq

structure Dilemma where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  temptation : R < T
  cooperation : P < R
  exploitation : S < P

def Dilemma.toShared (g : Dilemma) : DDF.Foundations.CoalitionRigidity.Dilemma ℝ :=
  ⟨g.T, g.R, g.P, g.S, g.temptation, g.cooperation, g.exploitation⟩

def payoff (g : Dilemma) : Move → Move → ℝ :=
  g.toShared.payoff

theorem stage_defection_dominates (g : Dilemma) :
    DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance (payoff g) .defect :=
  g.toShared.defect_strict_dominance

structure Discount where
  rate : ℝ
  pos : 0 < rate
  lt_one : rate < 1

def BoundedStream (u : ℕ → ℝ) : Prop := ∃ M, ∀ n, |u n| ≤ M

def value (d : Discount) (u : ℕ → ℝ) : ℝ := ∑' n, d.rate ^ n * u n

private theorem weighted_summable (d : Discount) {u : ℕ → ℝ} (hu : BoundedStream u) :
    Summable (fun n => d.rate ^ n * u n) := by
  obtain ⟨M, hM⟩ := hu
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one d.pos.le d.lt_one).mul_right M)
  intro n
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos d.pos] using
    mul_le_mul_of_nonneg_left (hM n) (pow_nonneg d.pos.le n)

private theorem bounded_shift {u : ℕ → ℝ} (hu : BoundedStream u) :
    BoundedStream (fun n => u (n + 1)) := by
  obtain ⟨M, h⟩ := hu
  exact ⟨M, fun n => h (n + 1)⟩

theorem value_succ (d : Discount) {u : ℕ → ℝ} (hu : BoundedStream u) :
    value d u = u 0 + d.rate * value d (fun n => u (n + 1)) := by
  unfold value
  rw [(weighted_summable d hu).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, one_mul, pow_succ]
  congr 1
  apply tsum_congr
  intro n
  ring

theorem value_constant (d : Discount) (c : ℝ) : value d (fun _ => c) = c / (1 - d.rate) := by
  rw [value, tsum_mul_right, tsum_geometric_of_lt_one d.pos.le d.lt_one, div_eq_mul_inv, mul_comm]

/-- Summing a one-period incentive inequality bounds every infinite deviation path. -/
private theorem value_le_potential (d : Discount) {u v : ℕ → ℝ}
    (hu : BoundedStream u) (hv : BoundedStream v)
    (h : ∀ n, u n + d.rate * v (n + 1) ≤ v n) : value d u ≤ v 0 := by
  have tail := (weighted_summable d (bounded_shift hv)).mul_left d.rate
  have hle := ((weighted_summable d hu).add tail).tsum_le_tsum
    (g := fun n => d.rate ^ n * v n) (fun n => by
      calc
        _ = d.rate ^ n * (u n + d.rate * v (n + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h n) (pow_nonneg d.pos.le n))
    (weighted_summable d hv)
  rw [((weighted_summable d hu).tsum_add tail), tsum_mul_left] at hle
  change value d u + d.rate * value d (fun n => v (n + 1)) ≤ value d v at hle
  linarith [value_succ d hv]

def grimMove : Phase → Move
  | .trust => .cooperate
  | .boundary => .defect

/-- Against a noiseless grim opponent only the deviator's current move is needed. -/
def grimNext : Phase → Move → Phase
  | .trust, .cooperate => .trust
  | _, _ => .boundary

def grimPath (s : Phase) (a : ℕ → Move) : ℕ → Phase
  | 0 => s
  | n + 1 => grimNext (grimPath s a n) (a n)

def deviationFlow (g : Dilemma) (s : Phase) (a : ℕ → Move) (n : ℕ) : ℝ :=
  payoff g (a n) (grimMove (grimPath s a n))

private theorem bounded_payoff (g : Dilemma) (a b : ℕ → Move) :
    BoundedStream (fun n => payoff g (a n) (b n)) := by
  refine ⟨|g.R| + |g.S| + |g.T| + |g.P|, fun n => ?_⟩
  change |payoff g (a n) (b n)| ≤ _
  cases a n <;> cases b n <;>
    dsimp [payoff, Dilemma.toShared, DDF.Foundations.CoalitionRigidity.Dilemma.payoff] <;>
    linarith [abs_nonneg g.R, abs_nonneg g.S, abs_nonneg g.T, abs_nonneg g.P]

def grimFlow (g : Dilemma) : Phase → ℝ
  | .trust => g.R
  | .boundary => g.P

def grimContinuation (g : Dilemma) (d : Discount) (s : Phase) : ℝ :=
  grimFlow g s / (1 - d.rate)

/-- Both public subgames are tested against every unilateral action stream. In the
deterministic game each history-dependent deviation induces such a stream. -/
def GrimEquilibrium (g : Dilemma) (d : Discount) : Prop :=
  ∀ s a, value d (deviationFlow g s a) ≤ grimContinuation g d s

theorem grim_prescribed_play (g : Dilemma) (d : Discount) (s : Phase) :
    value d (deviationFlow g s (fun _ => grimMove s)) = grimContinuation g d s := by
  have hp (n : ℕ) : grimPath s (fun _ => grimMove s) n = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [grimPath, ih]; cases s <;> rfl
  unfold deviationFlow
  simp only [hp]
  cases s <;> apply value_constant

theorem first_defection_value (g : Dilemma) (d : Discount) :
    value d (deviationFlow g .trust (fun _ => .defect)) =
      g.T + d.rate * (g.P / (1 - d.rate)) := by
  have hp (n : ℕ) : grimPath .trust (fun _ => .defect) (n + 1) = .boundary := by
    rw [grimPath]; cases grimPath .trust (fun _ => .defect) n <;> rfl
  rw [value_succ d (u := deviationFlow g .trust (fun _ => .defect)) (bounded_payoff g _ _)]
  have tail (n : ℕ) : deviationFlow g .trust (fun _ => .defect) (n + 1) = g.P := by
    unfold deviationFlow
    rw [hp]; rfl
  simp only [tail, value_constant]
  rfl

theorem grim_equilibrium_iff (g : Dilemma) (d : Discount) :
    GrimEquilibrium g d ↔ (g.T - g.R) / (g.T - g.P) ≤ d.rate := by
  have hden := sub_pos.mpr d.lt_one
  have hTP : 0 < g.T - g.P := sub_pos.mpr g.toShared.hPT
  have cont (c : ℝ) : c / (1 - d.rate) * (1 - d.rate) = c :=
    div_mul_cancel₀ _ hden.ne'
  have clearDen (x y : ℝ) :
      (x + d.rate * (y / (1 - d.rate))) * (1 - d.rate) = x * (1 - d.rate) + d.rate * y := by
    rw [add_mul, mul_assoc, cont]
  rw [div_le_iff₀ hTP]
  constructor
  · intro h
    have hh := h .trust (fun _ => .defect)
    rw [first_defection_value] at hh
    change _ ≤ g.R / (1 - d.rate) at hh
    have hh' := mul_le_mul_of_nonneg_right hh hden.le
    rw [clearDen, cont] at hh'
    linarith
  · intro h s a
    let v := grimContinuation g d
    have step (x : Phase) (m : Move) :
        payoff g m (grimMove x) + d.rate * v (grimNext x m) ≤ v x := by
      apply (mul_le_mul_iff_left₀ hden).mp
      cases x <;> cases m <;>
        dsimp [v, grimContinuation, grimFlow, grimMove, grimNext, payoff, Dilemma.toShared,
          DDF.Foundations.CoalitionRigidity.Dilemma.payoff] <;>
        rw [clearDen, cont] <;> linarith [mul_le_mul_of_nonneg_right g.exploitation.le hden.le]
    apply value_le_potential d (u := deviationFlow g s a) (v := fun n => v (grimPath s a n))
      (bounded_payoff g _ _)
    · refine ⟨|v .trust| + |v .boundary|, fun n => ?_⟩
      change |v (grimPath s a n)| ≤ _
      cases grimPath s a n <;> linarith [abs_nonneg (v .trust), abs_nonneg (v .boundary)]
    · exact fun n => step (grimPath s a n) (a n)

/-- One certain sanction followed by verified repair. This incentive test credits
the deviator with full restoration after serving the sanction. -/
theorem one_round_sanction_deters_iff (g : Dilemma) (d : Discount) :
    g.T + d.rate * g.P + d.rate ^ 2 * grimContinuation g d .trust ≤
      grimContinuation g d .trust ↔ (g.T - g.R) / (g.R - g.P) ≤ d.rate := by
  have hd := sub_pos.mpr d.lt_one
  have hV : grimContinuation g d .trust * (1 - d.rate) = g.R := div_mul_cancel₀ _ hd.ne'
  have ht : grimContinuation g d .trust - d.rate ^ 2 * grimContinuation g d .trust =
      g.R + d.rate * g.R := by nlinarith [congrArg (d.rate * ·) hV]
  rw [div_le_iff₀ (sub_pos.mpr g.cooperation)]
  constructor <;> intro h <;> linarith

structure Noise where
  slip : ℝ
  nonneg : 0 ≤ slip
  lt_half : slip < 1 / 2

def mix (p x y : ℝ) : ℝ := p * x + (1 - p) * y

private theorem mix_mem {p x y l h : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc l h) (hy : y ∈ Set.Icc l h) : mix p x y ∈ Set.Icc l h := by
  have blend (c : ℝ) : p * c + (1 - p) * c = c := by ring
  constructor
  · simpa only [blend, mix] using add_le_add (mul_le_mul_of_nonneg_left hx.1 hp.1)
      (mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr hp.2))
  · simpa only [blend, mix] using add_le_add (mul_le_mul_of_nonneg_left hx.2 hp.1)
      (mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hp.2))

def executeC (e : Noise) : Move → ℝ
  | .cooperate => 1 - e.slip
  | .defect => 0

/-- Independent executions in a round. A deliberate defection executes reliably. -/
def expected (g : Dilemma) (e : Noise) (a b : Move) : ℝ :=
  mix (executeC e a) (mix (executeC e b) g.R g.S) (mix (executeC e b) g.T g.P)

def clean (e : Noise) : ℝ := (1 - e.slip) ^ 2

/-- A payoff-only sufficient condition for the value of reopening to exceed P
at every admissible noise rate. Single slips contribute one S and one T across roles. -/
theorem cooperation_viable_of_unilateral_payoffs (g : Dilemma) (e : Noise)
    (h : 2 * g.P ≤ g.S + g.T) : g.P < expected g e .cooperate .cooperate := by
  have hc : 0 < 1 - e.slip := by linarith [e.lt_half]
  have gap : expected g e .cooperate .cooperate - g.P =
      clean e * (g.R - g.P) + ((1 - e.slip) * e.slip) * (g.S + g.T - 2 * g.P) := by
    unfold expected clean
    simp only [executeC, mix]
    ring
  have hclean : 0 < clean e := pow_pos hc 2
  linarith [mul_pos hclean (sub_pos.mpr g.cooperation),
    mul_nonneg (mul_nonneg hc.le e.nonneg) (sub_nonneg.mpr h)]

private theorem clean_mem (e : Noise) : clean e ∈ Set.Icc 0 1 := by
  have h := e.lt_half
  change 0 ≤ (1 - e.slip) ^ 2 ∧ (1 - e.slip) ^ 2 ≤ 1
  exact ⟨sq_nonneg _, by nlinarith [e.nonneg, mul_nonneg e.nonneg (show 0 ≤ 2 - e.slip by linarith)]⟩

theorem clean_lt_one (e : Noise) (he : 0 < e.slip) : clean e < 1 := by
  dsimp [clean]
  nlinarith [mul_pos he (show 0 < 2 - e.slip by linarith [e.lt_half])]

inductive Policy | contrite | grim | unconditional | defector
  deriving DecidableEq

def Policy.move : Policy → Phase → Move
  | .defector, _ => .defect
  | .unconditional, _ => .cooperate
  | _, .trust => .cooperate
  | _, .boundary => .defect

/-- A policy's fixed repair bit records willingness to reopen. The two policies
that supply this bit both intend cooperation when trust resumes. -/
def Policy.repairs : Policy → Bool
  | .contrite | .unconditional => true
  | .grim | .defector => false

theorem certificate_matches_intention (x : Policy) (hx : x.repairs = true) :
    x.move .trust = .cooperate := by
  cases x <;> simp_all [Policy.repairs, Policy.move]

def nextPhase (x y : Policy) : Phase → Bool → Phase
  | .trust, bothExecutedC => if bothExecutedC then .trust else .boundary
  | .boundary, _ => if x.repairs && y.repairs then .trust else .boundary

theorem immediate_boundary_and_repair (signal : Bool) :
    nextPhase .contrite .contrite .trust false = .boundary ∧
    Policy.contrite.move .boundary = .defect ∧
    nextPhase .contrite .contrite .boundary signal = .trust ∧
    nextPhase .contrite .defector .boundary signal = .boundary := by decide +revert

/-- Probability of being in trust at the next date, conditional on today's state. -/
def trustChance (e : Noise) (x y : Policy) : Phase → ℝ
  | .trust => executeC e (x.move .trust) * executeC e (y.move .trust)
  | .boundary => if nextPhase x y .boundary false = .trust then 1 else 0

def trustMass (e : Noise) (x y : Policy) : ℕ → ℝ
  | 0 => 1
  | n + 1 => mix (trustMass e x y n) (trustChance e x y .trust) (trustChance e x y .boundary)

theorem trustMass_mem (e : Noise) (x y : Policy) (n : ℕ) :
    trustMass e x y n ∈ Set.Icc 0 1 := by
  have hc (s : Phase) : trustChance e x y s ∈ Set.Icc 0 1 := by
    cases s with
    | trust =>
      unfold trustChance
      cases x.move .trust <;> cases y.move .trust
      · simpa only [clean, pow_two, executeC] using clean_mem e
      all_goals simp [executeC]
    | boundary =>
      change (if nextPhase x y .boundary false = .trust then (1 : ℝ) else 0) ∈ Set.Icc 0 1
      split <;> norm_num
  induction n with
  | zero => exact ⟨by norm_num [trustMass], by norm_num [trustMass]⟩
  | succ n ih => exact mix_mem ih (hc _) (hc _)

def phasePath (x y : Policy) (signals : ℕ → Bool) (s : Phase) : ℕ → Phase
  | 0 => s
  | n + 1 => nextPhase x y (phasePath x y signals s n) (signals n)

/-- A noiseless intentional defection, a mutual sanction, then cooperation after apology. -/
def repairedDeviation (g : Dilemma) (n : ℕ) : ℝ :=
  payoff g (if n < 2 then .defect else .cooperate)
    (Policy.contrite.move (phasePath .contrite .contrite (fun t => decide (2 ≤ t)) .trust n))

theorem repaired_deviation_value (g : Dilemma) (d : Discount) :
    value d (repairedDeviation g) =
      g.T + d.rate * g.P + d.rate ^ 2 * grimContinuation g d .trust := by
  have reopened (n : ℕ) :
      phasePath .contrite .contrite (fun t => decide (2 ≤ t)) .trust (n + 2) = .trust := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, phasePath, ih]
      simp [nextPhase]
  have tail (n : ℕ) : repairedDeviation g (n + 1 + 1) = g.R := by
    unfold repairedDeviation
    rw [reopened]
    simp [Policy.move, payoff, Dilemma.toShared]
  have hb : BoundedStream (repairedDeviation g) := bounded_payoff g _ _
  rw [value_succ d hb, value_succ d (bounded_shift hb)]
  simp only [tail, value_constant]
  change g.T + d.rate * (g.P + d.rate * (g.R / (1 - d.rate))) =
    g.T + d.rate * g.P + d.rate ^ 2 * (g.R / (1 - d.rate))
  ring

theorem grim_permanent (e : Noise) (signals : ℕ → Bool) (n : ℕ) :
    phasePath .grim .grim signals .boundary n = .boundary ∧
    executeC e (Policy.grim.move (phasePath .grim .grim signals .boundary n)) = 0 := by
  have hp (k : ℕ) : phasePath .grim .grim signals .boundary k = .boundary := by
    induction k with
    | zero => rfl
    | succ k ih => rw [phasePath, ih]; rfl
  exact ⟨hp n, by rw [hp n]; rfl⟩

theorem grim_survival (e : Noise) (n : ℕ) :
    trustMass e .grim .grim n = clean e ^ n := by
  induction n with
  | zero => simp [trustMass]
  | succ n ih =>
    simp [trustMass, ih, mix, trustChance, Policy.move, Policy.repairs, nextPhase,
      executeC, clean, pow_succ]

/-- By date n the irreversible class has mass 1 minus the no-error probability. -/
theorem grim_catastrophe (e : Noise) (he : 0 < e.slip) :
    Tendsto (fun n => 1 - trustMass e .grim .grim n) atTop (𝓝 1) := by
  simpa only [grim_survival, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (clean_mem e).1 (clean_lt_one e he))

def flow (g : Dilemma) (e : Noise) (x y : Policy) (n : ℕ) : ℝ :=
  mix (trustMass e x y n)
    (expected g e (x.move .trust) (y.move .trust))
    (expected g e (x.move .boundary) (y.move .boundary))

def score (g : Dilemma) (d : Discount) (e : Noise) (x y : Policy) : ℝ :=
  value d (flow g e x y)

private theorem bounded_flow (g : Dilemma) (e : Noise) (x y : Policy) :
    BoundedStream (flow g e x y) := by
  let u := expected g e (x.move .trust) (y.move .trust)
  let v := expected g e (x.move .boundary) (y.move .boundary)
  let M := |u| + |v|
  have hu : u ∈ Set.Icc (-M) M := abs_le.mp (by dsimp [M]; linarith [abs_nonneg v])
  have hv : v ∈ Set.Icc (-M) M := abs_le.mp (by dsimp [M]; linarith [abs_nonneg u])
  exact ⟨M, fun n => abs_le.mpr (mix_mem (trustMass_mem e x y n) hu hv)⟩

private theorem score_lt_of_flow (g : Dilemma) (d : Discount) (e : Noise) (x y z : Policy)
    (h : ∀ n, flow g e x z n ≤ flow g e y z n) {k : ℕ}
    (hk : flow g e x z k < flow g e y z k) : score g d e x z < score g d e y z := by
  exact (weighted_summable d (bounded_flow g e x z)).tsum_lt_tsum
    (fun n => mul_le_mul_of_nonneg_left (h n) (pow_nonneg d.pos.le n))
    (mul_lt_mul_of_pos_left hk (pow_pos d.pos k)) (weighted_summable d (bounded_flow g e y z))

def noiseless : Noise := ⟨0, le_rfl, by norm_num⟩

theorem noiseless_grim_score (g : Dilemma) (d : Discount) :
    score g d noiseless .grim .grim = grimContinuation g d .trust := by
  unfold score flow
  simp only [grim_survival]
  simpa [clean, noiseless, expected, executeC, Policy.move, mix, grimContinuation, grimFlow]
    using value_constant d g.R

private theorem exposed_payoff_lt (g : Dilemma) (e : Noise) :
    expected g e .cooperate .defect < g.P := by
  have h := mul_pos (show 0 < 1 - e.slip by linarith [e.lt_half]) (sub_pos.mpr g.exploitation)
  simp [expected, executeC, mix]
  linarith

private theorem mutual_defection_payoff (g : Dilemma) (e : Noise) :
    expected g e .defect .defect = g.P := by simp [expected, executeC, mix]

theorem defector_closes_trust (e : Noise) (x : Policy) (n : ℕ) :
    trustMass e x .defector (n + 1) = 0 := by
  simp [trustMass, trustChance, nextPhase, Policy.move, Policy.repairs, executeC, mix]

private theorem defector_flow_gap (g : Dilemma) (e : Noise) (n : ℕ) :
    flow g e .contrite .defector n - flow g e .unconditional .defector n =
      if n = 0 then 0 else g.P - expected g e .cooperate .defect := by
  cases n with
  | zero => simp [flow, trustMass, Policy.move, mix]
  | succ n => simp [flow, defector_closes_trust, Policy.move, mix, mutual_defection_payoff]

/-- The policies pay the same initial exposure. Only the firm boundary stops further losses. -/
theorem boundary_beats_unconditional_against_defector (g : Dilemma) (d : Discount) (e : Noise) :
    score g d e .unconditional .defector < score g d e .contrite .defector := by
  apply score_lt_of_flow g d e _ _ _ (k := 1)
  · intro n
    have h := defector_flow_gap g e n
    split at h <;> linarith [exposed_payoff_lt g e]
  · have h := defector_flow_gap g e 1
    norm_num at h
    linarith [exposed_payoff_lt g e]

theorem grim_ties_contrite_against_defector (g : Dilemma) (d : Discount) (e : Noise) :
    score g d e .grim .defector = score g d e .contrite .defector := by
  apply congrArg (value d)
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [flow, defector_closes_trust, Policy.move]

/-- With bilateral repair the current boundary mass reenters trust next period. -/
theorem repair_mass_succ (e : Noise) (n : ℕ) :
    trustMass e .contrite .contrite (n + 1) =
      trustMass e .contrite .contrite n * clean e + (1 - trustMass e .contrite .contrite n) := by
  simp [trustMass, trustChance, nextPhase, Policy.move, Policy.repairs, executeC, mix, clean, sq]

private theorem repair_mass_one (e : Noise) : trustMass e .contrite .contrite 1 = clean e := by
  rw [repair_mass_succ, trustMass]; ring

/-- The probability of trust at date `n` converges to a positive limit. Centering
at the stationary probability leaves a signed geometric sequence. -/
theorem repair_mass_limit (e : Noise) :
    Tendsto (trustMass e .contrite .contrite) atTop (𝓝 (1 / (2 - clean e))) := by
  have hq : 0 < clean e := pow_pos (show 0 < 1 - e.slip by linarith [e.lt_half]) 2
  have hq' := (clean_mem e).2
  let w := 1 / (2 - clean e)
  have hw : w * (2 - clean e) = 1 := div_mul_cancel₀ _ (by linarith)
  have closed (n : ℕ) :
      trustMass e .contrite .contrite n = w + (clean e - 1) ^ n * (1 - w) := by
    induction n with
    | zero => simp [trustMass]
    | succ n ih => rw [repair_mass_succ, ih, pow_succ]; nlinarith [hw]
  have hr : |clean e - 1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlim := (tendsto_pow_atTop_nhds_zero_iff.mpr hr).mul_const (1 - w)
  change Tendsto (fun n => trustMass e .contrite .contrite n) atTop (𝓝 w)
  simp_rw [closed]
  simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := w)).add hlim

private theorem grim_against_contrite_mass (e : Noise) (n : ℕ) :
    trustMass e .grim .contrite n = clean e ^ n := by
  induction n with
  | zero => simp [trustMass]
  | succ n ih =>
    simp [trustMass, ih, trustChance, nextPhase, Policy.move, Policy.repairs, executeC,
      mix, clean, pow_succ]

theorem grim_against_contrite_eq_grim_self_play (g : Dilemma) (d : Discount) (e : Noise) :
    score g d e .grim .contrite = score g d e .grim .grim := by
  apply congrArg (value d)
  funext n
  simp only [flow, grim_against_contrite_mass, grim_survival, Policy.move]

private theorem unconditional_against_contrite_mass (e : Noise) (n : ℕ) :
    trustMass e .unconditional .contrite n = trustMass e .contrite .contrite n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [trustMass, trustMass, ih]; rfl

theorem grim_mass_le_repair_mass (e : Noise) (n : ℕ) :
    clean e ^ n ≤ trustMass e .contrite .contrite n := by
  induction n with
  | zero => simp [trustMass]
  | succ n ih =>
    rw [repair_mass_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih (clean_mem e).1,
      (trustMass_mem e .contrite .contrite n).2]

theorem repair_recovers_mass_at_two (e : Noise) (he : 0 < e.slip) :
    clean e ^ 2 < trustMass e .contrite .contrite 2 := by
  rw [repair_mass_succ, repair_mass_one, sq]
  linarith [clean_lt_one e he]

/-- Holding the opponent fixed, recovery changes the time spent in the two payoff states. -/
theorem repair_grim_flow_gap (g : Dilemma) (e : Noise) (n : ℕ) :
    flow g e .contrite .contrite n - flow g e .grim .contrite n =
      (trustMass e .contrite .contrite n - clean e ^ n) *
        (expected g e .cooperate .cooperate - g.P) := by
  simp only [flow, grim_against_contrite_mass, Policy.move, mutual_defection_payoff, mix]
  ring

theorem repair_beats_grim_iff (g : Dilemma) (d : Discount) (e : Noise) (he : 0 < e.slip) :
    score g d e .grim .contrite < score g d e .contrite .contrite ↔
      g.P < expected g e .cooperate .cooperate := by
  constructor
  · contrapose!
    intro h
    apply (weighted_summable d (bounded_flow g e .contrite .contrite)).tsum_le_tsum
      _ (weighted_summable d (bounded_flow g e .grim .contrite))
    intro n
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg d.pos.le n)
    linarith [repair_grim_flow_gap g e n, mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (grim_mass_le_repair_mass e n)) (sub_nonpos.mpr h)]
  · intro h
    apply score_lt_of_flow g d e _ _ _ (k := 2)
    · intro n
      linarith [repair_grim_flow_gap g e n, mul_nonneg
        (sub_nonneg.mpr (grim_mass_le_repair_mass e n)) (sub_nonneg.mpr h.le)]
    · linarith [repair_grim_flow_gap g e 2, mul_pos
        (sub_pos.mpr (repair_recovers_mass_at_two e he)) (sub_pos.mpr h)]

private theorem repair_unconditional_flow_gap (g : Dilemma) (e : Noise) (n : ℕ) :
    flow g e .contrite .contrite n - flow g e .unconditional .contrite n =
      (1 - trustMass e .contrite .contrite n) * (g.P - expected g e .cooperate .defect) := by
  simp only [flow, unconditional_against_contrite_mass, Policy.move, mutual_defection_payoff, mix]
  ring

theorem repair_beats_unconditional_against_contrite (g : Dilemma) (d : Discount)
    (e : Noise) (he : 0 < e.slip) :
    score g d e .unconditional .contrite < score g d e .contrite .contrite := by
  apply score_lt_of_flow g d e _ _ _ (k := 1)
  · intro n
    linarith [repair_unconditional_flow_gap g e n, mul_nonneg
      (sub_nonneg.mpr (trustMass_mem e .contrite .contrite n).2)
      (sub_nonneg.mpr (exposed_payoff_lt g e).le)]
  · have h := repair_unconditional_flow_gap g e 1
    rw [repair_mass_one] at h
    linarith [mul_pos (sub_pos.mpr (clean_lt_one e he)) (sub_pos.mpr (exposed_payoff_lt g e))]

/-- Each focal policy faces the same lottery over a repair partner and a chronic defector. -/
def populationScore (g : Dilemma) (d : Discount) (e : Noise) (p : ℝ) (x : Policy) : ℝ :=
  mix p (score g d e x .contrite) (score g d e x .defector)

theorem bounded_accountability_superiority (g : Dilemma) (d : Discount) (e : Noise)
    (he : 0 < e.slip) (viable : g.P < expected g e .cooperate .cooperate)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    populationScore g d e p .grim < populationScore g d e p .contrite ∧
    populationScore g d e p .unconditional < populationScore g d e p .contrite := by
  unfold populationScore mix
  rw [grim_ties_contrite_against_defector]
  constructor
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left ((repair_beats_grim_iff g d e he).2 viable) hp) le_rfl
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (repair_beats_unconditional_against_contrite g d e he) hp)
      (mul_le_mul_of_nonneg_left (boundary_beats_unconditional_against_defector g d e).le
        (sub_nonneg.mpr hp'))

def exampleGame : Dilemma := ⟨4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
def patient : Discount := ⟨3 / 4, by norm_num, by norm_num⟩
def impatient : Discount := ⟨1 / 4, by norm_num, by norm_num⟩
def occasionalSlip : Noise := ⟨1 / 10, by norm_num, by norm_num⟩

theorem deterrence_witness :
    GrimEquilibrium exampleGame patient ∧ ¬ GrimEquilibrium exampleGame impatient ∧
    exampleGame.T + patient.rate * exampleGame.P + patient.rate ^ 2 *
      grimContinuation exampleGame patient .trust ≤ grimContinuation exampleGame patient .trust := by
  rw [grim_equilibrium_iff, grim_equilibrium_iff, one_round_sanction_deters_iff]
  norm_num [exampleGame, patient, impatient]

theorem superiority_witness :
    populationScore exampleGame patient occasionalSlip (1 / 2) .grim <
      populationScore exampleGame patient occasionalSlip (1 / 2) .contrite ∧
    populationScore exampleGame patient occasionalSlip (1 / 2) .unconditional <
      populationScore exampleGame patient occasionalSlip (1 / 2) .contrite := by
  apply bounded_accountability_superiority <;>
    norm_num [expected, mix, executeC, exampleGame, occasionalSlip]

/-- With a contrite partner for certain, the two named rivals lose to contrition,
yet a persistent defector earns more than even the all-trust upper bound. -/
theorem profitable_defector_witness :
    let u := populationScore exampleGame impatient occasionalSlip 1
    u .grim < u .contrite ∧ u .unconditional < u .contrite ∧
      u .contrite ≤ 56 / 15 ∧ (56 / 15 : ℝ) < 121 / 30 ∧ u .defector = 121 / 30 := by
  dsimp only
  obtain ⟨hgrim, huncond⟩ := bounded_accountability_superiority exampleGame impatient
    occasionalSlip (by norm_num [occasionalSlip])
    (by norm_num [expected, mix, executeC, exampleGame, occasionalSlip])
    (p := 1) (by norm_num) le_rfl
  refine ⟨hgrim, huncond, ?_, by norm_num, ?_⟩
  · simp only [populationScore, mix, one_mul, sub_self, zero_mul, add_zero, score]
    apply value_le_potential impatient (v := fun _ => 56 / 15)
      (bounded_flow _ _ _ _) ⟨_, fun _ => le_rfl⟩
    intro n
    have hm := (trustMass_mem occasionalSlip .contrite .contrite n).2
    norm_num [flow, expected, Policy.move, executeC, mix, exampleGame, occasionalSlip,
      impatient] at hm ⊢
    linarith
  · have tail (n : ℕ) : flow exampleGame occasionalSlip .defector .contrite (n + 1) = 1 := by
      simp [flow, trustMass, trustChance, Policy.move, Policy.repairs, nextPhase, expected,
        executeC, mix, exampleGame]
    simp only [populationScore, mix, one_mul, sub_self, zero_mul, add_zero, score]
    rw [value_succ impatient (bounded_flow _ _ _ _)]
    simp only [tail, value_constant]
    norm_num [flow, trustMass, expected, Policy.move, executeC, mix, exampleGame,
      impatient, occasionalSlip]

theorem defector_beats_contrite_at_one :
    populationScore exampleGame impatient occasionalSlip 1 .contrite <
      populationScore exampleGame impatient occasionalSlip 1 .defector := by
  obtain ⟨_, _, bound, gap, earned⟩ := profitable_defector_witness
  rw [earned]
  exact bound.trans_lt gap

/-- A costly unilateral slip reverses the ranking even with truthful bilateral repair. -/
def costlyExposure : Dilemma := { exampleGame with S := -100, exploitation := by norm_num [exampleGame] }

theorem grim_wins_countermodel :
    score costlyExposure patient occasionalSlip .contrite .contrite <
      score costlyExposure patient occasionalSlip .grim .contrite := by
  have h : expected costlyExposure occasionalSlip .cooperate .cooperate < costlyExposure.P := by
    norm_num [expected, executeC, mix, costlyExposure, exampleGame, occasionalSlip]
  apply score_lt_of_flow _ _ _ _ _ _ (k := 2)
  · intro n
    linarith [repair_grim_flow_gap costlyExposure occasionalSlip n, mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (grim_mass_le_repair_mass occasionalSlip n)) (sub_nonpos.mpr h.le)]
  · linarith [repair_grim_flow_gap costlyExposure occasionalSlip 2, mul_neg_of_pos_of_neg
      (sub_pos.mpr (repair_recovers_mass_at_two occasionalSlip (by norm_num [occasionalSlip])))
      (sub_neg.mpr h)]

section PublicRepair

/-- One player's stage payoffs against the other player's prescribed move suffice
for unilateral comparisons. In the boundary, switching from defection to
cooperation pays `alternative`. The stage Nash assumption applies to both players. -/
structure PublicRepairGame where
  R : Fin 2 → ℝ
  P : Fin 2 → ℝ
  gain : Fin 2 → ℝ
  alternative : Fin 2 → ℝ
  punishment_nash : ∀ i, alternative i ≤ P i
  discount : Fin 2 → Discount
  α : Set.Icc (0 : ℝ) 1
  β : Fin 2 → Set.Icc (0 : ℝ) 1

/-- Newest round first. The next public phase reveals the alarm outcome in trust. -/
abbrev RepairHistory := List (Phase × Move)

/-- Probability of defection given past public phases, past own moves, and the
current public phase. This includes deterministic and randomized deviations. -/
abbrev RepairStrategy := RepairHistory → Phase → Set.Icc (0 : ℝ) 1

def prescribedRepair : RepairStrategy
  | _, .trust => 0
  | _, .boundary => 1

private abbrev Position := RepairHistory × Phase

private inductive Lottery (X : Type)
  | sure (x : X)
  | draw (p : Set.Icc (0 : ℝ) 1) (yes no : Lottery X)

private def Lottery.mean {X : Type} (l : Lottery X) (f : X → ℝ) : ℝ :=
  match l with
  | .sure x => f x
  | .draw p a b => mix p (a.mean f) (b.mean f)

private def Lottery.bind {X Y : Type} (l : Lottery X) (k : X → Lottery Y) : Lottery Y :=
  match l with
  | .sure x => k x
  | .draw p a b => .draw p (a.bind k) (b.bind k)

private theorem Lottery.mean_bind {X Y : Type} (l : Lottery X) (k : X → Lottery Y)
    (f : Y → ℝ) : (l.bind k).mean f = l.mean (fun x => (k x).mean f) := by
  induction l with
  | sure => rfl
  | draw p a b ha hb => simp only [Lottery.bind, Lottery.mean, ha, hb]

private theorem Lottery.mean_mono {X : Type} (l : Lottery X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : l.mean f ≤ l.mean g := by
  induction l with
  | sure x => exact h x
  | draw p a b ha hb =>
    exact add_le_add (mul_le_mul_of_nonneg_left ha p.property.1)
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr p.property.2))

private theorem Lottery.mean_linear {X : Type} (l : Lottery X) (f g : X → ℝ) (c : ℝ) :
    l.mean (fun x => f x + c * g x) = l.mean f + c * l.mean g := by
  induction l with
  | sure => rfl
  | draw p a b ha hb => simp only [Lottery.mean, ha, hb, mix]; ring

private theorem Lottery.mean_bound {X : Type} {M : ℝ} {f : X → ℝ} (l : Lottery X)
    (hf : ∀ x, |f x| ≤ M) : |l.mean f| ≤ M := by
  induction l with
  | sure x => exact hf x
  | draw p a b ha hb => exact abs_le.mpr (mix_mem p.property (abs_le.mp ha) (abs_le.mp hb))

private def stageReward (G : PublicRepairGame) (i : Fin 2) : Phase → Move → ℝ
  | .trust, .cooperate => G.R i
  | .trust, .defect => G.R i + G.gain i
  | .boundary, .defect => G.P i
  | .boundary, .cooperate => G.alternative i

private def phaseLaw (G : PublicRepairGame) (i : Fin 2) : Phase → Move → Lottery Phase
  | .trust, .cooperate => .draw G.α (.sure .boundary) (.sure .trust)
  | .trust, .defect => .draw (G.β i) (.sure .boundary) (.sure .trust)
  | .boundary, _ => .sure .trust

private def afterMove (G : PublicRepairGame) (i : Fin 2) (x : Position) (a : Move) :
    Lottery Position :=
  (phaseLaw G i x.2 a).bind (fun s => .sure ((x.2, a) :: x.1, s))

private def nextPosition (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy) (x : Position) :
    Lottery Position :=
  .draw (σ x.1 x.2) (afterMove G i x .defect) (afterMove G i x .cooperate)

private def currentReward (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (x : Position) : ℝ :=
  mix (σ x.1 x.2) (stageReward G i x.2 .defect) (stageReward G i x.2 .cooperate)

private def dateLaw (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy) (x : Position) :
    ℕ → Lottery Position
  | 0 => .sure x
  | n + 1 => (dateLaw G i σ x n).bind (nextPosition G i σ)

/-- Expected discounted stage payoffs starting at an arbitrary public continuation.
The date law branches on the deviator's realized move and then the public signal. -/
def publicRepairPayoff (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (h : RepairHistory) (s : Phase) : ℝ :=
  value (G.discount i) (fun n => (dateLaw G i σ (h, s) n).mean (currentReward G i σ))

/-- Both players' prescribed public continuations dominate every unilateral
behavioral strategy, including after histories of zero on-path probability. -/
def OnePeriodRepairPPE (G : PublicRepairGame) : Prop :=
  ∀ i h s σ, publicRepairPayoff G i σ h s ≤ publicRepairPayoff G i prescribedRepair h s

private theorem bounded_date_reward (G : PublicRepairGame) (i : Fin 2)
    (σ : RepairStrategy) (x : Position) :
    BoundedStream (fun n => (dateLaw G i σ x n).mean (currentReward G i σ)) := by
  let M := |G.R i| + |G.R i + G.gain i| + |G.P i| + |G.alternative i|
  have bound (s : Phase) (a : Move) : |stageReward G i s a| ≤ M := by
    cases s <;> cases a <;> dsimp [stageReward, M] <;>
      linarith [abs_nonneg (G.R i), abs_nonneg (G.R i + G.gain i),
        abs_nonneg (G.P i), abs_nonneg (G.alternative i)]
  exact ⟨M, fun n => Lottery.mean_bound _ (fun y => abs_le.mpr
    (mix_mem (σ y.1 y.2).property (abs_le.mp (bound _ _)) (abs_le.mp (bound _ _))))⟩

private def bellman (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (v : Position → ℝ) (x : Position) : ℝ :=
  currentReward G i σ x + (G.discount i).rate * (nextPosition G i σ x).mean v

private theorem date_bellman (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (x : Position) (v : Position → ℝ) (n : ℕ) :
    (dateLaw G i σ x n).mean (currentReward G i σ) +
      (G.discount i).rate * (dateLaw G i σ x (n + 1)).mean v =
      (dateLaw G i σ x n).mean (bellman G i σ v) := by
  rw [dateLaw, Lottery.mean_bind]
  exact (Lottery.mean_linear _ _ _ _).symm

private theorem value_eq_potential (d : Discount) {u v : ℕ → ℝ}
    (hu : BoundedStream u) (hv : BoundedStream v)
    (h : ∀ n, u n + d.rate * v (n + 1) = v n) : value d u = v 0 := by
  refine le_antisymm (value_le_potential d hu hv (fun n => (h n).le)) ?_
  have negBound {f : ℕ → ℝ} (hf : BoundedStream f) : BoundedStream (fun n => -f n) := by
    obtain ⟨M, hm⟩ := hf
    exact ⟨M, fun n => (abs_neg _).trans_le (hm n)⟩
  have hn := value_le_potential d (negBound hu) (negBound hv) (fun n => by linarith [h n])
  simpa [value, tsum_neg] using hn

private theorem repair_payoff_eq (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (v : Position → ℝ) {M : ℝ} (hv : ∀ x, |v x| ≤ M)
    (hs : ∀ x, bellman G i σ v x = v x) (x : Position) :
    publicRepairPayoff G i σ x.1 x.2 = v x := by
  apply value_eq_potential (G.discount i) (v := fun n => (dateLaw G i σ x n).mean v)
    (bounded_date_reward G i σ x) ⟨M, fun _ => Lottery.mean_bound _ hv⟩
  intro n
  rw [date_bellman, funext hs]

private theorem repair_payoff_le (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (v : Position → ℝ) {M : ℝ} (hv : ∀ x, |v x| ≤ M)
    (hs : ∀ x, bellman G i σ v x ≤ v x) (x : Position) :
    publicRepairPayoff G i σ x.1 x.2 ≤ v x := by
  apply value_le_potential (G.discount i) (v := fun n => (dateLaw G i σ x n).mean v)
    (bounded_date_reward G i σ x) ⟨M, fun _ => Lottery.mean_bound _ hv⟩
  intro n
  rw [date_bellman]
  exact Lottery.mean_mono _ hs

private def repairGap (G : PublicRepairGame) (i : Fin 2) : ℝ :=
  (G.R i - G.P i) / (1 + (G.discount i).rate * G.α)

private def trustValue (G : PublicRepairGame) (i : Fin 2) : ℝ :=
  (G.P i + repairGap G i) / (1 - (G.discount i).rate)

/-- Discounted continuation under prescribed play. The two values differ by the
reward loss from punishment divided by one plus the discounted false alarm rate. -/
def repairContinuation (G : PublicRepairGame) (i : Fin 2) : Phase → ℝ
  | .trust => trustValue G i
  | .boundary => trustValue G i - repairGap G i

private def moveReturn (G : PublicRepairGame) (i : Fin 2) (s : Phase) (a : Move) : ℝ :=
  stageReward G i s a + (G.discount i).rate * (phaseLaw G i s a).mean (repairContinuation G i)

private theorem alarm_den_pos (G : PublicRepairGame) (i : Fin 2) :
    0 < 1 + (G.discount i).rate * G.α :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (G.discount i).pos.le G.α.property.1)

private theorem prescribed_move_return (G : PublicRepairGame) (i : Fin 2) (s : Phase) :
    moveReturn G i s (Policy.contrite.move s) = repairContinuation G i s := by
  have gap : repairGap G i * (1 + (G.discount i).rate * G.α) = G.R i - G.P i :=
    div_mul_cancel₀ _ (alarm_den_pos G i).ne'
  have trust : trustValue G i * (1 - (G.discount i).rate) = G.P i + repairGap G i :=
    div_mul_cancel₀ _ (sub_pos.mpr (G.discount i).lt_one).ne'
  cases s <;>
    simp only [Policy.move, moveReturn, stageReward, phaseLaw, Lottery.mean, mix, repairContinuation] <;>
    nlinarith only [gap, trust]

private theorem breach_return_le_iff (G : PublicRepairGame) (i : Fin 2) :
    moveReturn G i .trust .defect ≤ repairContinuation G i .trust ↔
      G.gain i * (1 + (G.discount i).rate * G.α) ≤
        (G.discount i).rate * ((G.β i : ℝ) - G.α) * (G.R i - G.P i) := by
  calc
    _ ↔ G.gain i ≤ (G.discount i).rate * ((G.β i : ℝ) - G.α) * repairGap G i := by
      have hc := prescribed_move_return G i .trust
      simp only [Policy.move, moveReturn, stageReward, phaseLaw, Lottery.mean, mix,
        repairContinuation] at hc ⊢
      constructor <;> intro h <;> nlinarith only [hc, h]
    _ ↔ _ := by rw [repairGap, ← mul_div_assoc, le_div_iff₀ (alarm_den_pos G i)]

/-- Every successor has a nonempty history. This also permits a different
potential at the root when evaluating a one-time breach and subsequent obedience. -/
private theorem bellman_moves (G : PublicRepairGame) (i : Fin 2) (σ : RepairStrategy)
    (w : Position → ℝ) (x : Position)
    (hw : ∀ a s, w ((x.2, a) :: x.1, s) = repairContinuation G i s) :
    bellman G i σ w x = mix (σ x.1 x.2)
      (moveReturn G i x.2 .defect) (moveReturn G i x.2 .cooperate) := by
  simp only [bellman, currentReward, nextPosition, Lottery.mean, afterMove, Lottery.mean_bind,
    hw, moveReturn, mix]
  ring

private theorem continuation_bound (G : PublicRepairGame) (i : Fin 2) (s : Phase) :
    |repairContinuation G i s| ≤
      |repairContinuation G i .trust| + |repairContinuation G i .boundary| := by
  cases s <;> linarith [abs_nonneg (repairContinuation G i .trust),
    abs_nonneg (repairContinuation G i .boundary)]

theorem prescribed_repair_payoff (G : PublicRepairGame) (i : Fin 2) (h : RepairHistory)
    (s : Phase) : publicRepairPayoff G i prescribedRepair h s = repairContinuation G i s := by
  apply repair_payoff_eq G i prescribedRepair (fun x => repairContinuation G i x.2)
    (fun x => continuation_bound G i x.2) _ (h, s)
  intro x
  rw [bellman_moves G i _ _ x (fun _ _ => rfl)]
  cases x.2 <;> simpa [prescribedRepair, mix, Policy.move] using
    prescribed_move_return G i _

private def breachOnce : RepairStrategy
  | [], .trust => 1
  | h, s => prescribedRepair h s

private theorem breach_once_payoff (G : PublicRepairGame) (i : Fin 2) :
    publicRepairPayoff G i breachOnce [] .trust = moveReturn G i .trust .defect := by
  let w : Position → ℝ
    | ([], .trust) => moveReturn G i .trust .defect
    | (_, s) => repairContinuation G i s
  apply repair_payoff_eq G i breachOnce w (M := |moveReturn G i .trust .defect| +
    (|repairContinuation G i .trust| + |repairContinuation G i .boundary|)) _ _ ([], .trust)
  · rintro ⟨h, s⟩
    cases h <;> cases s <;> dsimp [w] <;>
      linarith [continuation_bound G i .trust, continuation_bound G i .boundary,
        abs_nonneg (moveReturn G i .trust .defect), abs_nonneg (repairContinuation G i .trust),
        abs_nonneg (repairContinuation G i .boundary)]
  · rintro ⟨h, s⟩
    rw [bellman_moves G i _ _ _ (fun _ _ => rfl)]
    cases h <;> cases s <;>
      simp [breachOnce, prescribedRepair, mix, w, ← prescribed_move_return G i, Policy.move]

/-- One round of stage Nash punishment followed by certain restoration is a
perfect public equilibrium exactly at these player-specific incentive bounds.
Necessity tests a breach followed by obedience. Sufficiency sums the continuation
inequalities over every date of an arbitrary unilateral behavioral strategy. -/
theorem one_period_repair_ppe_iff (G : PublicRepairGame) :
    OnePeriodRepairPPE G ↔ ∀ i,
      G.gain i * (1 + (G.discount i).rate * G.α) ≤
        (G.discount i).rate * ((G.β i : ℝ) - G.α) * (G.R i - G.P i) := by
  constructor
  · intro ppe i
    apply (breach_return_le_iff G i).1
    simpa only [breach_once_payoff, prescribed_repair_payoff] using ppe i [] .trust breachOnce
  · intro incentive i h s σ
    have step (t : Phase) (a : Move) : moveReturn G i t a ≤ repairContinuation G i t := by
      cases t <;> cases a
      · exact (prescribed_move_return G i .trust).le
      · exact (breach_return_le_iff G i).2 (incentive i)
      · exact (add_le_add_left (G.punishment_nash i) _).trans
          (prescribed_move_return G i .boundary).le
      · exact (prescribed_move_return G i .boundary).le
    rw [prescribed_repair_payoff]
    apply repair_payoff_le G i σ (fun x => repairContinuation G i x.2)
      (fun x => continuation_bound G i x.2) _ (h, s)
    intro x
    rw [bellman_moves G i σ _ x (fun _ _ => rfl)]
    exact (mix_mem (σ x.1 x.2).property
      ⟨min_le_left _ _, step x.2 .defect⟩ ⟨min_le_right _ _, step x.2 .cooperate⟩).2

end PublicRepair

#ddf_audit_axioms

end

end DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence
