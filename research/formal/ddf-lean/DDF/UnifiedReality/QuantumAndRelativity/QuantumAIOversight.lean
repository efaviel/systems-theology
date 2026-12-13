import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
import DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
import DDF.FrontierDiscovery.IsolationOverfittingAndOpenSystemReception
import DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
import DDF.Foundations.FrechetCouplingAndCommonShock

/-! Finite audit transcripts, evidence retention, and witness availability.
A test value is the probability of clearance on the observed transcript. -/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight

open Finset DDF.Foundations.InformationAndCoding DDF.Interop.MathlibKLDataProcessing
open DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength
open DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
open DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
open DDF.FrontierDiscovery.QuantumChannelRedressAndPetzRecovery
open DDF.FrontierDiscovery.IsolationOverfittingAndOpenSystemReception
open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
open DDF.Foundations.FrechetCouplingAndCommonShock (anchoredCaptureRisk)
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-- Pointwise domination and finite-block KL give simultaneous clearance floors. -/
theorem rare_audit_floor {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {r ε : ℝ} (hr : 0 < r) (he : ε < 1)
    (hdom : ∀ x, r * p x ≤ q x) (n : ℕ) (T : Test (Fin n → X))
    (hT : alpha (iid p n) T ≤ ε) :
    max ((1 - ε) * r ^ n)
      (Real.exp (-((n : ℝ) * klNats p q + Real.binEntropy ε) / (1 - ε)))
      ≤ beta (iid q n) T := by
  classical
  have hs : SupportIncluded univ p q := fun x _ hx => (mul_pos hr hx).trans_le (hdom x)
  refine max_le ?_ (finite_testing_clearance_floor hp hq hs n T he hT).2
  have hprod (v : Fin n → X) : r ^ n * iid p n v ≤ iid q n v := by
    simpa [iid, prod_mul_distrib] using
      (prod_le_prod₀ (s := univ) (fun i _ => mul_nonneg hr.le (hp.1 (v i) (mem_univ _)))
        (fun i _ => hdom (v i)))
  have hclear : 1 - ε ≤ accept (iid p n) T := by unfold alpha at hT; linarith
  calc
    _ ≤ accept (iid p n) T * r ^ n := mul_le_mul_of_nonneg_right hclear (pow_nonneg hr.le _)
    _ = ∑ v, (r ^ n * iid p n v) * (T v : ℝ) := by
      simp only [accept, sum_mul]; apply sum_congr rfl; intro v _; ring
    _ ≤ _ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hprod v) (T v).2.1

/-- All clean episodes produce the ordinary record. -/
def ordinaryLaw {X : Type*} [DecidableEq X] (ordinary : X) (x : X) : ℝ :=
  if x = ordinary then 1 else 0

/-- With one possible clean record, its alternative mass determines the exact optimum.
Every other record reveals a marker and can be rejected. -/
theorem marker_optimum {X : Type*} [Fintype X] [DecidableEq X]
    (ordinary : X) {q : X → ℝ} (hq : IsProbabilityOn univ q)
    {ε : ℝ} (he : ε ∈ Set.Icc 0 1) :
    IsLeast {b | ∃ T : Test X, alpha (ordinaryLaw ordinary) T ≤ ε ∧ beta q T = b}
      ((1 - ε) * q ordinary) := by
  have clean (T : Test X) : alpha (ordinaryLaw ordinary) T = 1 - (T ordinary : ℝ) := by
    simp [alpha, accept, ordinaryLaw, ite_mul]
  let T : Test X := fun x => if x = ordinary then ⟨1 - ε, sub_nonneg.mpr he.2, by linarith [he.1]⟩
    else ⟨0, by simp⟩
  constructor
  · refine ⟨T, ?_, ?_⟩
    · simp [clean, T]
    · simp [beta, accept, T, apply_ite Subtype.val, mul_ite, mul_comm]
  · rintro b ⟨U, hu, rfl⟩
    rw [clean] at hu
    calc
      _ ≤ (U ordinary : ℝ) * q ordinary :=
        mul_le_mul_of_nonneg_right (by linarith) (hq.1 _ (mem_univ _))
      _ = q ordinary * (U ordinary : ℝ) := mul_comm _ _
      _ ≤ _ := single_le_sum (f := fun x => q x * (U x : ℝ))
        (fun x _ => mul_nonneg (hq.1 _ (mem_univ x)) (U x).2.1) (mem_univ ordinary)

/-- In a full IID transcript, the all-ordinary record has mass equal to the miss rate
raised to the number of probes. The optimum ranges over tests of the entire transcript. -/
theorem iid_marker_optimum {X : Type*} [Fintype X] [DecidableEq X] (ordinary : X)
    {q : X → ℝ} (hq : IsProbabilityOn univ q) {ε : ℝ} (he : ε ∈ Set.Icc 0 1) (n : ℕ) :
    IsLeast {b | ∃ T : Test (Fin n → X),
      alpha (ordinaryLaw (fun _ => ordinary)) T ≤ ε ∧ beta (iid q n) T = b}
      ((1 - ε) * q ordinary ^ n) := by
  simpa [iid] using marker_optimum (fun _ : Fin n => ordinary) (iid_prob hq n) he

/-- A surviving sample carries a tag. Both candidate laws use the same erasure symbol. -/
def tagged {X : Type*} (s : ℝ) (p : X → ℝ) : Option X → ℝ
  | none => 1 - s
  | some x => s * p x

theorem tagged_kl {X : Type*} [Fintype X] (p q : X → ℝ) (s : ℝ) :
    klNats (tagged s p) (tagged s q) = s * klNats p q := by
  rw [klNats, Fintype.sum_option]
  have erase (x : ℝ) : x * Real.log (x / x) = 0 := by
    by_cases hx : x = 0 <;> simp [hx]
  simp only [tagged, erase, zero_add, klNats, mul_sum]
  by_cases hs : s = 0
  · simp [hs]
  · simp [mul_div_mul_left _ _ hs, mul_assoc]

theorem retained_kl_trajectory {X : Type*} [Fintype X] (p q : X → ℝ)
    {a w : ℚ} {S : ℕ → ℚ} (ha : a < 1)
    (hS : IsDissipativeState a (fun _ => w) S) (t : ℕ) :
    klNats (tagged (S t : ℝ) p) (tagged (S t : ℝ) q) =
      ((equilibriumFloor a w + a ^ t * (S 0 - equilibriumFloor a w) : ℚ) : ℝ) *
        klNats p q := by
  rw [tagged_kl, open_system_constant_reception_closed_form ha hS (fun _ => rfl) t]

/-- Minimum fresh evidence fraction for a target equilibrium retention. -/
theorem anchor_band {η w τ : ℚ} (hη : 0 ≤ η) (hη1 : η < 1)
    (hw : 0 ≤ w) (hτ : τ ≤ 1) :
    τ ≤ equilibriumFloor ((1 - w) * η) w ↔ τ * (1 - η) / (1 - τ * η) ≤ w := by
  have hd : 0 < 1 - (1 - w) * η := by nlinarith [mul_nonneg hw hη]
  have ht : 0 < 1 - τ * η := by nlinarith [mul_le_mul_of_nonneg_right hτ hη]
  rw [equilibriumFloor, le_div_iff₀ hd, div_le_iff₀ ht]
  constructor <;> intro h <;> linarith

theorem cut_quorum_band (n f c : ℕ) :
    (∃ q, UniversalAgreement n f q ∧ q + f + c ≤ n) ↔ 3 * f + 2 * c < n := by
  constructor
  · rintro ⟨q, hq, hc⟩
    have := (sharp_quorum_threshold (by omega : q ≤ n)).mp hq
    omega
  · intro h
    refine ⟨n - f - c, (sharp_quorum_threshold (by omega)).mpr ?_, ?_⟩ <;> omega

theorem spectral_cost_of_blocking_quorum {n f : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) (hs : 0 < S.card) (hlt : S.card < n)
    (hblock : ¬ ∃ q, UniversalAgreement n f q ∧ q + f + S.card ≤ n) :
    n ≤ 3 * f + 2 * S.card ∧
      spectralGap G ≤ ((n : ℝ) / (n - S.card)) * cutRatio G S := by
  refine ⟨le_of_not_gt (fun h => hblock ((cut_quorum_band ..).mpr h)), ?_⟩
  rw [← cut_rayleigh_exact G hs hlt]
  exact spectralGap_le_rayleigh G (centered_sum (hs.trans hlt) S) (centered_ne_zero hs hlt)

theorem collision_precludes_recovery {X Y : Type*} [Fintype X] [Fintype Y]
    {p q : X → ℝ} {W : X → Y → ℝ}
    (hp : IsProbabilityOn univ p) (hf : ∀ x, 0 < p x)
    (hW : IsChannel W) (hq : IsProbabilityOn univ q)
    {a b : X} {y : Y} (ha : 0 < W a y) (hb : 0 < W b y)
    (hne : q a / p a ≠ q b / p b) : recover p W q ≠ q := by
  intro hrec
  have hl := (petz_exact_recovery_iff hp hf hW hq).2 hrec
  have edge := (loss_zero_iff_edge_ratio hp hf hW hq).1 (sub_eq_zero.mpr hl)
  exact hne ((edge a y ha).trans (edge b y hb).symm)

/-- A fraction of the false positives is repaired after the contamination step. -/
theorem corrected_fpr_step {f g w : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) (hg : 0 ≤ g) :
    (1 - w) * (f + g * f * (1 - f)) ≤ f ↔ g * (1 - f) / (1 + g * (1 - f)) ≤ w := by
  have hd : 0 < 1 + g * (1 - f) := by linarith [mul_nonneg hg (sub_nonneg.mpr hf1)]
  rw [div_le_iff₀ hd, show (1 - w) * (f + g * f * (1 - f)) =
    ((1 - w) * (1 + g * (1 - f))) * f by ring]
  have cancel (x : ℝ) : x * f ≤ f ↔ x ≤ 1 := by
    simpa only [one_mul] using (mul_le_mul_iff_left₀ (b := x) (c := 1) hf)
  rw [cancel]
  constructor <;> intro h <;> nlinarith

/-- Capacity bounds on total and shock-independent probes give a clearance floor. -/
theorem shock_audit_cap {z r ε : ℝ} (hz : z ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (he : ε ≤ 1) {B m H b d : ℕ} (hB : B ≤ b * H) (hm : m ≤ d * H) :
    (1 - ε) * anchoredCaptureRisk z r (b * H) (d * H) ≤
      (1 - ε) * anchoredCaptureRisk z r B m := by
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1 hr.2 hm) hz.1)
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.1 hr.2 hB) (sub_nonneg.mpr hz.2))

set_option exponentiation.threshold 301 in
/-- Five is the unique safe and available threshold. One more outage exhausts the
roster. At one hundred shock-independent probes the clearance target separates
two consecutive total budgets. Without an independent probe the shock alone exceeds it. -/
theorem seven_signer_witness :
    (∀ q, UniversalAgreement 7 1 q ∧ q + 1 + 1 ≤ 7 ↔ q = 5) ∧
    (¬ ∃ q, UniversalAgreement 7 1 q ∧ q + 1 + 2 ≤ 7) ∧
    anchoredCaptureRisk (1 / 200 : ℚ) (49 / 50) 300 100 ≤ 3 / 1000 ∧
    3 / 1000 < anchoredCaptureRisk (1 / 200 : ℚ) (49 / 50) 299 100 ∧
    ∀ B, 3 / 1000 < anchoredCaptureRisk (1 / 200 : ℚ) (49 / 50) B 0 := by
  refine ⟨?_, fun h => (by decide : ¬ 3 * 1 + 2 * 2 < 7) ((cut_quorum_band ..).mp h),
    by norm_num [anchoredCaptureRisk], by norm_num [anchoredCaptureRisk], ?_⟩
  · intro q
    constructor
    · rintro ⟨hs, ha⟩
      have := (sharp_quorum_threshold (by omega : q ≤ 7)).mp hs
      omega
    · rintro rfl
      exact ⟨(sharp_quorum_threshold (by decide)).mpr (by decide), by decide⟩
  · intro B
    simp only [anchoredCaptureRisk, pow_zero, mul_one]
    have h : 0 ≤ (1 - 1 / 200 : ℚ) * (49 / 50) ^ B := by positivity
    linarith

/-- For a common-shock marker episode, a feasible deployment must meet the roster
and sampling bounds on the same set of reachable honest signers. -/
theorem joint_clearance_requirements {X : Type*} [Fintype X] [DecidableEq X]
    (ordinary : X) {alt : X → ℝ} (halt : IsProbabilityOn univ alt)
    {n f c q B m b d : ℕ} (hs : UniversalAgreement n f q) (ha : q + f + c ≤ n)
    (hB : B ≤ b * (n - f - c)) (hm : m ≤ d * (n - f - c))
    {z r ε target : ℝ} (hz : z ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (he : ε ∈ Set.Icc 0 1)
    (hmiss : alt ordinary = anchoredCaptureRisk z r B m)
    (T : Test X) (hclean : alpha (ordinaryLaw ordinary) T ≤ ε) (htarget : beta alt T ≤ target) :
    3 * f + 2 * c < n ∧
    (1 - ε) * anchoredCaptureRisk z r (b * (n - f - c)) (d * (n - f - c)) ≤ target := by
  refine ⟨(cut_quorum_band ..).mp ⟨q, hs, ha⟩, ?_⟩
  have hfloor : (1 - ε) * alt ordinary ≤ beta alt T :=
    (marker_optimum ordinary halt he).2 ⟨T, hclean, rfl⟩
  rw [hmiss] at hfloor
  exact (shock_audit_cap hz hr he.2 hB hm).trans (hfloor.trans htarget)

private def transfer (id : String) (source target : CanonicalNode) (law result : Lean.Name)
    (kind : TransferKind) (excluded : List String) (effect alternatives regime : String) :
    ConstraintTransfer where
  bridgeId := "XFER.QAI." ++ id
  sourceNode := source
  targetNode := target
  sourceLawName := law.toString
  targetConsequenceName := result.toString
  kind := kind
  eliminates := excluded
  pricesOrShapes := effect
  leavesOpen := alternatives
  regime := regime

def quantumAIOversightTransfers : List ConstraintTransfer :=
  [ transfer "AUDIT" .informationalQuantumSubstrate .r4_regulatoryTarget
      ``finite_testing_clearance_floor ``rare_audit_floor .prices
      ["Clearance below either finite-sample floor."]
      "The clean rejection budget limits how often shared records can be rejected."
      "An audit with a more informative transcript."
      "Independent finite probes and positive pointwise domination."
  , transfer "RETENTION" .informationalQuantumSubstrate .r5_developmentalEndpoint
      ``tagged_kl ``retained_kl_trajectory .shapes
      ["A different KL trajectory under the specified recurrence."]
      "The fraction of records retaining source evidence scales pairwise KL."
      "Other refresh rates and initial retention levels."
      "Common erasure symbol and constant fresh reception."
  , transfer "QUORUM" .r2_causalRole .r4_regulatoryTarget
      ``sharp_quorum_threshold ``cut_quorum_band .forbids
      ["A safe and available threshold when the roster size is at most 3f + 2c."]
      "Each additional honest outage consumes two roster slots at the feasibility boundary."
      "A larger roster or fewer unavailable signers."
      "One global signing threshold with worst-case withholding."
  , transfer "RECEIPT" .informationalQuantumSubstrate .r2_causalRole
      ``loss_zero_iff_edge_ratio ``collision_precludes_recovery .forbids
      ["Exact reference Petz recovery across a shared record with unequal input ratios."]
      "The record must preserve the ratios of the specified pair on every positive edge."
      "A refined receipt that distinguishes the conflicting alternatives."
      "Finite classical channel with full-support reference."
  , transfer "ACQUISITION" .r2_causalRole .r4_regulatoryTarget
      ``marker_optimum ``joint_clearance_requirements .leavesOpen
      ["Meeting the clearance target below its minimum required acquisition capacity."]
      "The surviving signers bound both total and independently acquired probes."
      "Any acquisition mechanism realizing the assumed no-marker probability."
      "Deterministic clean transcript and a two-regime common-shock miss law."
  ]

theorem quantumAIOversightTransfers_verified :
    (quantumAIOversightTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    quantumAIOversightTransfers.length = 5 ∧
    ∀ k : TransferKind, (quantumAIOversightTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

universe u v

/-- The projections retain the full hypotheses of each constraint. -/
structure OversightFrontier : Prop where
  auditFloor : type_of% (@rare_audit_floor.{u})
  marker : type_of% (@marker_optimum.{u})
  iidMarker : type_of% (@iid_marker_optimum.{u})
  taggedKL : type_of% (@tagged_kl.{u})
  trajectory : type_of% (@retained_kl_trajectory.{u})
  refresh : type_of% (@anchor_band)
  quorum : type_of% (@cut_quorum_band)
  cutCost : type_of% (@spectral_cost_of_blocking_quorum)
  collision : type_of% (@collision_precludes_recovery.{u,v})
  correction : type_of% (@corrected_fpr_step)
  capacity : type_of% (@shock_audit_cap)
  deployment : type_of% (@joint_clearance_requirements.{u})
  witness : type_of% (@seven_signer_witness)
  transfers : type_of% (@quantumAIOversightTransfers_verified)

theorem quantum_ai_oversight_frontier_master : OversightFrontier.{u,v} :=
  ⟨@rare_audit_floor, @marker_optimum, @iid_marker_optimum, @tagged_kl,
    @retained_kl_trajectory, @anchor_band, @cut_quorum_band, @spectral_cost_of_blocking_quorum,
    @collision_precludes_recovery, @corrected_fpr_step, @shock_audit_cap,
    @joint_clearance_requirements, seven_signer_witness, quantumAIOversightTransfers_verified⟩

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"

end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight
