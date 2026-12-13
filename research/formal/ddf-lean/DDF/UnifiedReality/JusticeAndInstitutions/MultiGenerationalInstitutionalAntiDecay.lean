/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
import DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
import DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls
import DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
import DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Multi-Generational Institutional Anti-Decay

Within **systems theology**, this module formalizes
multi-generational institutional drift, Jubilee reset cadences, Ramanujan expander audit
routing, and externally underwritten contingent disclosure escrow on a shared 28-office
institutional carrier (`Office := Fin 28`).

## For Mathematical & Formal-Methods Researchers

- **Compounding Debt Ledger & Exact Breach Clock (`MultiGenInstitution`, `tMax`):** Couples
  compounding principal above interest-serviced capacity (`serviced < principal`) directly
  into proxy-pressure drift `delta = proxyStep + max 0 (rate * principal - capacity)`.
  Computes the exact first unchecked breach generation `tMax` (matching `rationalBreach` on
  rational inputs) and proves that without periodic reset every institution enters Conley
  `SealedAt` capture and Goodhart true-value decline in finite generations
  (`finite_generation_decay_inevitability`, `proxy_rises_while_true_value_falls`).
- **Timely Jubilee Boundedness vs. Supercritical Collapse:** Proves that periodic write-down
  cadence `0 < T ≤ tMax` keeps collateral uniformly bounded across all generations
  (`uniform_jubilee_collateral`), whereas supercritical cadence `T > tMax` breaches `xCrit`
  at `tMax` and collapses stability (`supercritical_period_collapse`).
- **Expander Cross-Cut Audit Routing & Contingent External Escrow:** Pairs rotating balanced
  14-vs-14 factions with cross-cut verification over `ramanujan28` and externally funded
  contingent k-implementation escrow, proving that honest disclosure is the unique pure Nash
  equilibrium drawing zero realized reserve while off-equilibrium solvency stays fully funded.
  Certified by 6 pruned `ConstraintTransfer` entries (`XFER.W8MGAD.*`), a monomorphic master
  theorem, and `#ddf_audit_frontier_module`.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Operationalizes Rules 1, 7, and 10 of systems theology:
  good intentions cannot prevent multi-generational institutional drift when compounding
  imbalances and proxy gaming go unchecked; lasting fidelity requires structural anti-decay
  architecture combining bounded periodic reset, cross-faction peer auditing, and external
  accountability escrow.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, the necessity of bounded
  periodic resets paired with mutual cross-faction checks resonates with Leviticus 25
  (periodic Jubilee debt-and-equity reset arresting multi-generational accumulation),
  1 Samuel 8:10-18 and Deuteronomy 17:14-20 (structural limits against extractive drift),
  Proverbs 27:17 (peer-to-peer mutual sharpening), and Luke 16:10-12 (faithful stewardship of
  concrete accounts).
- **Epistemic Boundary:** The kernel proves conditional dynamical invariants, breach clocks,
  and equilibrium theorems for the formalized institutional model; translating these bounds
  into concrete church or civic governance requires empirical calibration and prudent
  institutional judgment.

## Structural Mechanics

Opening balances are measured after any Jubilee due that generation. The part of
principal above the interest-serviced balance compounds. Its logarithmic growth is
the proxy pressure clock. The same ledger prices the temptation to conceal an audit.
A balanced faction may change at every generation. Each officer can file with
the underwriter. Cross-cut verification additionally needs filings from both
endpoints of an audit link.

For period T the opening ages are 0 through T minus one. The first unchecked
breach is the ceiling of the pressure gap divided by the per-generation increment.
It is also the largest safe period. Each write-down returns the closing principal
to its original level. External funding posts the worst contractual claim plus one
claim's worth of solvency buffer. Honest disclosure draws nothing from this reserve.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay

open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
open DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
open DDF.UnifiedReality.MetaphysicsAndTheology.FarkasSilhouetteEngineConleyAndPeierls
open DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
open DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
open DDF.Reality.TypedBridgeConstitution
open Set
open scoped BigOperators Classical Topology

abbrev Office := Fin 28

structure MultiGenInstitution where
  rate : ℝ
  capacity : ℝ
  principal : ℝ
  serviced : ℝ
  proxyStep : ℝ
  xReset : ℝ
  xCrit : ℝ
  formation : FormationParams
  faction : ℕ → {S : Finset Office // S.card = 14}
  rate_pos : 0 < rate
  serviced_nonneg : 0 ≤ serviced
  principal_gap : serviced < principal
  affordable : rate * serviced ≤ capacity
  proxyStep_nonneg : 0 ≤ proxyStep
  initially_healthy : xReset < xCrit

/-- Exact generation index on rational inputs. -/
def rationalBreach (x₀ xCrit step : ℚ) : ℕ := ⌈(xCrit - x₀) / step⌉₊

noncomputable section

namespace MultiGenInstitution

variable (I : MultiGenInstitution)

/-- Unfunded interest at the reset floor adds to the exogenous proxy increment. -/
def delta : ℝ := I.proxyStep + max 0 (I.rate * I.principal - I.capacity)

theorem delta_pos_iff :
    0 < I.delta ↔ 0 < I.proxyStep ∨ I.capacity / I.rate < I.principal := by
  rw [div_lt_iff₀ I.rate_pos, mul_comm I.principal]
  unfold delta
  rcases le_total (I.rate * I.principal - I.capacity) 0 with h | h
  · rw [max_eq_left h, add_zero]
    exact ⟨Or.inl, fun hp => hp.elim id (fun hc => False.elim (by linarith))⟩
  · rw [max_eq_right h]
    constructor
    · intro hp
      by_cases hs : 0 < I.proxyStep
      · exact Or.inl hs
      · exact Or.inr (by linarith)
    · rintro (hs | hc) <;> linarith [I.proxyStep_nonneg]

def pay (_ : ℕ) : ℝ := I.rate * I.serviced

theorem pay_feasible : Feasible I.capacity I.pay :=
  fun _ => ⟨mul_nonneg I.rate_pos.le I.serviced_nonneg, I.affordable⟩

def uncheckedDebt (g : ℕ) : ℝ := debt I.rate I.principal I.pay g

theorem unchecked_debt_formula (g : ℕ) :
    I.uncheckedDebt g = I.serviced + (1 + I.rate) ^ g * (I.principal - I.serviced) :=
  debt_fixed_payment I.rate I.principal I.serviced g

theorem unchecked_debt_strict : StrictMono I.uncheckedDebt := by
  intro i j hij
  rw [I.unchecked_debt_formula, I.unchecked_debt_formula]
  exact add_lt_add_right (mul_lt_mul_of_pos_right
    (pow_lt_pow_right₀ (by linarith [I.rate_pos]) hij) (sub_pos.mpr I.principal_gap)) _

/-- Pressure is read from the debt ledger, including on a relief date. -/
def pressureOfDebt (balance : ℝ) : ℝ :=
  I.xReset + I.delta *
    (Real.log ((balance - I.serviced) / (I.principal - I.serviced)) / Real.log (1 + I.rate))

def uncheckedDrift (g : ℕ) : ℝ := I.pressureOfDebt (I.uncheckedDebt g)

theorem unchecked_drift_formula (g : ℕ) :
    I.uncheckedDrift g = I.xReset + g * I.delta := by
  have hg := (sub_pos.mpr I.principal_gap).ne'
  have hl := (Real.log_pos (show 1 < 1 + I.rate by linarith [I.rate_pos])).ne'
  simp only [uncheckedDrift, pressureOfDebt, I.unchecked_debt_formula, add_sub_cancel_left,
    mul_div_cancel_right₀ _ hg, Real.log_pow, mul_div_cancel_right₀ _ hl, mul_comm I.delta]

def tMax : ℕ := ⌈(I.xCrit - I.xReset) / I.delta⌉₊

theorem tMax_pos (hδ : 0 < I.delta) : 0 < I.tMax :=
  Nat.ceil_pos.mpr (div_pos (sub_pos.mpr I.initially_healthy) hδ)

theorem before_first_breach_iff (hδ : 0 < I.delta) (g : ℕ) :
    I.uncheckedDrift g < I.xCrit ↔ g < I.tMax := by
  rw [I.unchecked_drift_formula, tMax, Nat.lt_ceil, lt_div_iff₀ hδ]
  constructor <;> intro h <;> linarith

theorem reaches_separatrix_iff (hδ : 0 < I.delta) (g : ℕ) :
    I.xCrit ≤ I.uncheckedDrift g ↔ I.tMax ≤ g :=
  le_iff_le_iff_lt_iff_lt.mpr (I.before_first_breach_iff hδ g)

/-- The debt denomination of the same separatrix, including fractional crossing times. -/
def criticalPrincipal : ℝ := I.serviced +
  (1 + I.rate) ^ ((I.xCrit - I.xReset) / I.delta) * (I.principal - I.serviced)

theorem debt_below_iff_drift_below (hδ : 0 < I.delta) (g : ℕ) :
    I.uncheckedDebt g < I.criticalPrincipal ↔ I.uncheckedDrift g < I.xCrit := by
  rw [I.unchecked_debt_formula, criticalPrincipal, add_lt_add_iff_left,
    mul_lt_mul_iff_of_pos_right (sub_pos.mpr I.principal_gap), ← Real.rpow_natCast,
    Real.rpow_lt_rpow_left_iff (by linarith [I.rate_pos]), lt_div_iff₀ hδ,
    I.unchecked_drift_formula]
  constructor <;> intro h <;> linarith

/-- The external pressure is the inverse temperature of the imported three-policy tilt. -/
def proxyScore (x : ℝ) : ℝ :=
  mean (ThreePolicy.mass (Real.exp I.xCrit) 1) ThreePolicy.score ThreePolicy.score x

def trueValue (x : ℝ) : ℝ := ThreePolicy.value (Real.exp I.xCrit) 1 x

theorem healthy_proxy_response_iff (x : ℝ) :
    0 < ThreePolicy.response (Real.exp I.xCrit) 1 x ↔ x < I.xCrit := by
  simpa using ThreePolicy.response_pos_iff (Real.exp_pos I.xCrit) zero_lt_one x

theorem proxy_rises_while_true_value_falls (hδ : 0 < I.delta) {g : ℕ} (hg : I.tMax ≤ g) :
    I.proxyScore (I.uncheckedDrift g) < I.proxyScore (I.uncheckedDrift (g + 1)) ∧
    I.trueValue (I.uncheckedDrift (g + 1)) < I.trueValue (I.uncheckedDrift g) := by
  have hs : I.uncheckedDrift g < I.uncheckedDrift (g + 1) := by
    rw [I.unchecked_drift_formula, I.unchecked_drift_formula, Nat.cast_add_one, add_mul]
    linarith
  have hc := (I.reaches_separatrix_iff hδ g).2 hg
  refine ⟨ThreePolicy.proxy_strictMono (Real.exp_pos _) zero_lt_one hs, ?_⟩
  apply (ThreePolicy.loss_between_iff (Real.exp_pos _) zero_lt_one hs).2
  rw [Real.log_exp]
  linarith

/-- The institutional separatrix maps to the formation gate's own threshold. -/
def opening (x : ℝ) : Conley.Rate :=
  ⟨clamp01 (I.formation.tauCrit + (I.xCrit - x)), clamp01_mem _⟩

theorem opening_in_block_iff (x : ℝ) : (I.opening x).val ≤ I.formation.tauCrit ↔ I.xCrit ≤ x := by
  change min 1 (max 0 (I.formation.tauCrit + (I.xCrit - x))) ≤ I.formation.tauCrit ↔ _
  rw [min_le_iff, max_le_iff]
  constructor
  · rintro (h | ⟨_, h⟩) <;> linarith [I.formation.htauCrit.2]
  · intro h
    exact Or.inr ⟨I.formation.htauCrit.1.le, by linarith⟩

theorem healthy_iff_opening_above (x : ℝ) : x < I.xCrit ↔ I.formation.tauCrit < (I.opening x).val :=
  by simpa only [not_le] using not_congr (I.opening_in_block_iff x).symm

def formationAt (x : ℝ) : FormationTuple Unit :=
  let q := (I.opening x).val
  ⟨(), q, q, q, q, 1 - q, q, q⟩

def Basin (s : FormationTuple Unit) : Prop :=
  CorruptBasin I.formation.tauCrit (1 - I.formation.tauCrit) I.formation.tauCrit s

theorem healthy_outside_corrupt_basins {x : ℝ} (hx : x < I.xCrit)
    {R H m : ℝ} (hm : m ≤ I.formation.tauCrit) : ¬ CorruptBasin R H m (I.formationAt x) :=
  fun hs => ((I.healthy_iff_opening_above x).1 hx).not_ge (hs.trust_le.trans hm)

theorem formation_in_basin_iff (x : ℝ) : I.Basin (I.formationAt x) ↔ I.xCrit ≤ x := by
  rw [← I.opening_in_block_iff]
  have hq := (I.opening x).property
  constructor
  · exact fun h => h.openness_le
  · intro h
    have hh : 1 - (I.opening x).val ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hq.2], by linarith [hq.1]⟩
    exact ⟨⟨hq, hq, hq, hq, hh, hq, hq⟩, h, sub_le_sub_left h 1, h, h, h, h, h⟩

/-- Inside `I.Basin`, this map bounds the next opening under a benign signal in [0, 1]. -/
def gateMap (q : Conley.Rate) : Conley.Rate :=
  ⟨I.formation.gammaShame * q.val,
    mul_nonneg I.formation.hgammaShame.1.le q.property.1,
    (mul_le_mul_of_nonneg_right I.formation.hgammaShame.2.le q.property.1).trans
      ((one_mul q.val).le.trans q.property.2)⟩

theorem gateMap_upper_envelope_in_basin {s : FormationTuple Unit} (hs : I.Basin s)
    {c : ℝ} (hc : c ∈ Icc 0 1) :
    (pipelineStep I.formation (StepInput.benign c) s).openness ≤
      (I.gateMap ⟨s.openness, hs.admissible.openness_mem⟩).val :=
  (corruptBasin_step_invariant I.formation le_rfl (sub_sub_cancel 1 _)
    (mul_one _).le hc.1 hc.2 hs).2.1

theorem separatrix_first_step {c : ℝ} (hc : c ∈ Icc 0 1) :
    (I.opening I.xCrit).val = I.formation.tauCrit ∧
    (pipelineStep I.formation (StepInput.benign c) (I.formationAt I.xCrit)).openness ≤
      I.formation.gammaShame * I.formation.tauCrit ∧
    I.formation.gammaShame * I.formation.tauCrit < I.formation.tauCrit := by
  have boundary : (I.opening I.xCrit).val = I.formation.tauCrit := by
    change clamp01 (I.formation.tauCrit + (I.xCrit - I.xCrit)) = I.formation.tauCrit
    rw [sub_self, add_zero]
    exact clamp01_eq_self ⟨I.formation.htauCrit.1.le, I.formation.htauCrit.2.le⟩
  have upper := I.gateMap_upper_envelope_in_basin ((I.formation_in_basin_iff I.xCrit).2 le_rfl) hc
  change _ ≤ I.formation.gammaShame * (I.opening I.xCrit).val at upper
  rw [boundary] at upper
  exact ⟨boundary, upper, mul_lt_of_lt_one_left I.formation.htauCrit.1 I.formation.hgammaShame.2⟩

def gateBlock : Set Conley.Rate := {q | q.val ≤ I.formation.tauCrit}

theorem gateBlock_closed : IsClosed I.gateBlock := isClosed_le continuous_subtype_val continuous_const

theorem gateBlock_trapping : Conley.IsTrappingRegion I.gateMap I.gateBlock := by
  rintro _ ⟨q, hq, rfl⟩
  rw [I.gateBlock_closed.closure_eq] at hq
  have hstrict : I.formation.gammaShame * q.val < I.formation.tauCrit :=
    (mul_le_mul_of_nonneg_left hq I.formation.hgammaShame.1.le).trans_lt
      (mul_lt_of_lt_one_left I.formation.htauCrit.1 I.formation.hgammaShame.2)
  have sub : {x : Conley.Rate | x.val < I.formation.tauCrit} ⊆ I.gateBlock := by
    intro x hx
    exact le_of_lt (show x.val < I.formation.tauCrit from hx)
  exact interior_maximal sub (isOpen_lt continuous_subtype_val continuous_const) hstrict

/-- The same positive margin works for upward errors in every actual transition inside `I.Basin`. -/
theorem basin_perturbations_trapped :
    ∃ ε > 0, ∀ (s : FormationTuple Unit), I.Basin s → ∀ c ∈ Icc (0 : ℝ) 1, ∀ q : Conley.Rate,
      q.val < (pipelineStep I.formation (StepInput.benign c) s).openness + ε → q ∈ I.gateBlock := by
  refine ⟨I.formation.tauCrit - I.formation.gammaShame * I.formation.tauCrit,
    sub_pos.mpr (mul_lt_of_lt_one_left I.formation.htauCrit.1 I.formation.hgammaShame.2), ?_⟩
  intro s hs c hc q hq
  have upper : (pipelineStep I.formation (StepInput.benign c) s).openness ≤
      I.formation.gammaShame * I.formation.tauCrit :=
    (I.gateMap_upper_envelope_in_basin hs hc).trans
      (mul_le_mul_of_nonneg_left hs.openness_le I.formation.hgammaShame.1.le)
  change q.val ≤ I.formation.tauCrit
  linarith

def signalPath (x : ℝ) (signal : ℕ → ℝ) : ℕ → FormationTuple Unit :=
  trajectory I.formation (fun t => StepInput.benign (signal t)) (I.formationAt x)

/-- After the first contraction, the trust update gives a uniform positive shame deficit.
Once the geometric opening falls below the corresponding penalty, the next gate closes. -/
private theorem gate_closes_of_small_opening {s : FormationTuple Unit} (hs : I.Basin s)
    {c : ℝ} (hc : c ∈ Icc 0 1)
    (hnarrow : s.openness ≤ I.formation.gammaShame * I.formation.tauCrit)
    (hsmall : s.openness ≤ I.formation.kappaShame *
      (I.formation.alphaFast * (I.formation.tauCrit - I.formation.gammaShame * I.formation.tauCrit) / 2)) :
    (pipelineStep I.formation (StepInput.benign c) s).openness = 0 := by
  let p := I.formation
  let u := StepInput.benign c
  have next := (corruptBasin_step_invariant p le_rfl (sub_sub_cancel 1 _)
    (mul_one _).le hc.1 hc.2 hs).1
  have mix : (1 - p.wTheta) * stage2_shockedContext s u +
      p.wTheta * stage3_defensiveFrameShift p s u ≤ 1 :=
    DDF.Foundations.DiscreteAffineDynamics.convexComb_le p.hwTheta.1.le p.hwTheta.2.le
      (clamp01_le_one _) next.admissible.theta_mem.2
  have eff : stage1_effectiveOpenness s u = s.openness := by
    simpa only [stage1_effectiveOpenness, u, StepInput.benign, add_zero] using
      clamp01_eq_self hs.admissible.openness_mem
  have trust : stage4_trustDrop p s u ≤
      (1 - p.alphaFast) * p.tauCrit + p.alphaFast * (p.gammaShame * p.tauCrit) := by
    unfold stage4_trustDrop
    rw [eff]
    exact add_le_add (mul_le_mul_of_nonneg_left hs.trust_le (sub_nonneg.mpr p.hFast_lt_one.le))
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hs.admissible.openness_mem.1 mix).trans
        hnarrow) p.alphaFast_pos.le)
  have valuation : stage5_valuationDrift p s u ≤ p.tauCrit := next.valuation_le
  let align := (stage4_trustDrop p s u + stage5_valuationDrift p s u) / 2
  have deficit : p.alphaFast * (p.tauCrit - p.gammaShame * p.tauCrit) / 2 ≤ p.tauCrit - align := by
    dsimp only [align]
    linarith only [trust, valuation]
  have aligned : align ≤ p.tauCrit := by
    dsimp only [align]
    linarith only [show stage4_trustDrop p s u ≤ p.tauCrit from next.trust_le, valuation]
  have penalty := mul_le_mul_of_nonneg_left deficit p.hkappaShame_pos.le
  have shut : p.gammaShame * s.openness - p.kappaShame * (p.tauCrit - align) ≤ 0 :=
    sub_nonpos.mpr ((mul_le_of_le_one_left hs.admissible.openness_mem.1 p.hgammaShame.2.le).trans
      (hsmall.trans penalty))
  change stage7_opennessUpdate p s u = 0
  rw [stage7_opennessUpdate_of_le p s u aligned, clamp01_eq_zero shut]
  exact clamp01_eq_zero (by simp [u, StepInput.benign])

/-- Bounded signals preserve the basin. Positive margins protect both actual next openings
inside the basin and Conley chains starting at any opening of the captured history. -/
structure SealedAt (x : ℝ) : Prop where
  entry : I.Basin (I.formationAt x)
  boundedSignals : ∀ signal : ℕ → ℝ, (∀ t, signal t ∈ Icc 0 1) →
    (∀ t, I.Basin (I.signalPath x signal t)) ∧
    Filter.Tendsto (fun t => (I.signalPath x signal t).openness) Filter.atTop (𝓝 0) ∧
    (∃ K, ∀ t ≥ K, (I.signalPath x signal t).openness = 0)
  perturbedSteps : ∃ ε > 0, ∀ (signal : ℕ → ℝ) (_ : ∀ t, signal t ∈ Icc 0 1) (t : ℕ)
    (q : Conley.Rate), q.val < (I.signalPath x signal (t + 1)).openness + ε → q ∈ I.gateBlock
  jumpFloor : ∃ ε > 0, ∀ (signal : ℕ → ℝ) (_ : ∀ t, signal t ∈ Icc 0 1) (t : ℕ)
    (q : Conley.Rate), q.val = (I.signalPath x signal t).openness →
    ∀ y < I.xCrit, ¬ Conley.IsEpsChain I.gateMap ε q (I.opening y)

theorem sealed_at_separatrix {x : ℝ} (hx : I.xCrit ≤ x) : I.SealedAt x := by
  have entry := (I.formation_in_basin_iff x).2 hx
  have path (signal : ℕ → ℝ) (hs : ∀ t, signal t ∈ Icc 0 1) :=
    self_sealing_corrupt_basin_invariant_under_bounded_signals I.formation le_rfl
      (sub_sub_cancel 1 _) (mul_one _).le entry signal hs
  have hc : Continuous I.gateMap := by unfold gateMap; fun_prop
  obtain ⟨ε, hε, floorAt⟩ := Conley.conley_jump_floor hc.continuousOn I.gateBlock_trapping
  obtain ⟨margin, hm, robust⟩ := I.basin_perturbations_trapped
  refine ⟨entry, ?_, ⟨margin, hm, fun signal hs t => robust _ ((path signal hs).1 t) _ (hs t)⟩,
    ε, hε, ?_⟩
  · intro signal hs
    have ⟨inside, _, _, limit, _⟩ := path signal hs
    refine ⟨inside, limit, ?_⟩
    let p := I.formation
    have gap := sub_pos.mpr (mul_lt_of_lt_one_left p.htauCrit.1 p.hgammaShame.2)
    have penalty := mul_pos p.hkappaShame_pos (half_pos (mul_pos p.alphaFast_pos gap))
    obtain ⟨K, small⟩ := Filter.eventually_atTop.1 (limit.eventually_lt_const penalty)
    refine ⟨K + 2, ?_⟩
    intro t ht
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
    have narrow : (I.signalPath x signal (n + 1)).openness ≤ p.gammaShame * p.tauCrit :=
      (I.gateMap_upper_envelope_in_basin (inside n) (hs n)).trans
        (mul_le_mul_of_nonneg_left (inside n).openness_le p.hgammaShame.1.le)
    exact I.gate_closes_of_small_opening (inside (n + 1)) (hs (n + 1)) narrow
      (small (n + 1) (by omega)).le
  · intro signal hs t q hq y hy
    apply floorAt
    · rw [I.gateBlock_closed.closure_eq]
      change q.val ≤ I.formation.tauCrit
      rw [hq]
      exact ((path signal hs).1 t).openness_le
    · rw [I.gateBlock_closed.closure_eq]
      exact fun h => hy.not_ge ((I.opening_in_block_iff y).1 h)

theorem finite_generation_decay_inevitability (hδ : 0 < I.delta) :
    IsLeast {g | I.xCrit ≤ I.uncheckedDrift g} I.tMax ∧
    ∀ g ≥ I.tMax, I.SealedAt (I.uncheckedDrift g) := by
  exact ⟨⟨(I.reaches_separatrix_iff hδ _).2 le_rfl,
    fun g hg => (I.reaches_separatrix_iff hδ g).1 hg⟩,
    fun g hg => I.sealed_at_separatrix ((I.reaches_separatrix_iff hδ g).2 hg)⟩

/-- Continue the same formation state under internal signals after its first breach. -/
def uncheckedFormation (signal : ℕ → ℝ) (g : ℕ) : FormationTuple Unit :=
  if g < I.tMax then I.formationAt (I.uncheckedDrift g)
  else I.signalPath (I.uncheckedDrift I.tMax) signal (g - I.tMax)

theorem unchecked_formation_capture_iff (hδ : 0 < I.delta) (signal : ℕ → ℝ)
    (hs : ∀ t, signal t ∈ Icc 0 1) (g : ℕ) :
    I.Basin (I.uncheckedFormation signal g) ↔ I.tMax ≤ g := by
  by_cases early : g < I.tMax
  · rw [uncheckedFormation, ite_eq_left early, I.formation_in_basin_iff, I.reaches_separatrix_iff hδ]
  · have trapped := (I.finite_generation_decay_inevitability hδ).2 I.tMax le_rfl
    rw [uncheckedFormation, ite_eq_right early]
    exact ⟨fun _ => le_of_not_gt early, fun _ => (trapped.boundedSignals signal hs).1 _⟩

theorem bounded_signals_seal_the_same_history (hδ : 0 < I.delta) (signal : ℕ → ℝ)
    (hs : ∀ t, signal t ∈ Icc 0 1) :
    ∃ G ≥ I.tMax, ∀ g ≥ G, (I.uncheckedFormation signal g).openness = 0 := by
  have trapped := (I.finite_generation_decay_inevitability hδ).2 I.tMax le_rfl
  obtain ⟨K, hK⟩ := (trapped.boundedSignals signal hs).2.2
  refine ⟨I.tMax + K, by omega, ?_⟩
  intro g hg
  rw [uncheckedFormation, ite_eq_right (by omega : ¬ g < I.tMax)]
  exact hK _ (by omega)

/-- Paying any feasible schedule on a loan above break-even eventually puts the
pressure read from that very loan inside the self-sealing block. -/
theorem compound_debt_forces_capture (h : I.capacity / I.rate < I.principal)
    (p : ℕ → ℝ) (hp : Feasible I.capacity p) :
    ∃ G : ℕ, ∀ g ≥ G, I.SealedAt (I.pressureOfDebt (debt I.rate I.principal p g)) := by
  have hδ := I.delta_pos_iff.2 (Or.inr h)
  have growth := (debt_trap_escape_impossibility (initial := I.principal) I.rate_pos hp
    (by simpa [mul_comm] using (div_lt_iff₀ I.rate_pos).mp h)).2.2
  have surplus := Filter.tendsto_atTop_add_const_right Filter.atTop (-I.serviced) growth
  have ratio := surplus.atTop_div_const (sub_pos.mpr I.principal_gap)
  have clock := (Real.tendsto_log_atTop.comp ratio).atTop_div_const
    (Real.log_pos (show 1 < 1 + I.rate by linarith [I.rate_pos]))
  have pressure := Filter.tendsto_atTop_add_const_left Filter.atTop I.xReset (clock.const_mul_atTop hδ)
  have tends : Filter.Tendsto (fun g => I.pressureOfDebt (debt I.rate I.principal p g))
      Filter.atTop Filter.atTop := by
    simpa only [pressureOfDebt, sub_eq_add_neg, Function.comp_apply] using pressure
  obtain ⟨G, hG⟩ := Filter.eventually_atTop.1 (tends.eventually_ge_atTop I.xCrit)
  exact ⟨G, fun g hg => I.sealed_at_separatrix (hG g hg)⟩

/-! ## Jubilee cadence and the principal haircut -/

def debtWithJubilee (T g : ℕ) : ℝ := jubileeDebt I.rate I.principal I.principal T I.pay g

def driftWithJubilee (T g : ℕ) : ℝ := I.pressureOfDebt (I.debtWithJubilee T g)

private theorem constant_service_schedule (T : ℕ) : resetSchedule T I.pay I.pay = I.pay := by
  funext g
  simp [resetSchedule, pay]

/-- With the same interest service before and after relief, each block restarts at
the first Jubilee opening. Subsequent steps repeat the identical payment and relief dates. -/
theorem jubilee_ledger_periodic {T : ℕ} (hT : 0 < T) : Function.Periodic (I.debtWithJubilee T) T := by
  intro g
  induction g with
  | zero =>
    have first := jubilee_at_first (r := I.rate) (initial := I.principal) (cap := I.principal)
      hT I.pay I.pay
    rw [I.constant_service_schedule] at first
    change I.debtWithJubilee T T = min (I.uncheckedDebt T) I.principal at first
    rw [Nat.zero_add]
    exact first.trans (min_eq_right (I.unchecked_debt_strict.monotone (Nat.zero_le T)))
  | succ g ih =>
    rw [Nat.succ_add]
    unfold debtWithJubilee at ih ⊢
    simp only [jubileeDebt, ih, pay, Nat.add_right_comm g T 1, Nat.dvd_add_self_right]

theorem jubilee_ledger_by_age {T : ℕ} (hT : 0 < T) (g : ℕ) :
    I.debtWithJubilee T g = I.uncheckedDebt (g % T) := by
  rw [← (I.jubilee_ledger_periodic hT).map_mod_nat g]
  simpa only [I.constant_service_schedule, debtWithJubilee, uncheckedDebt] using
    jubilee_before_first (r := I.rate) (initial := I.principal)
    (cap := I.principal) I.pay I.pay (Nat.mod_lt g hT)

/-- A zero period schedules no relief at any positive date. -/
theorem zero_period_unchecked (g : ℕ) : I.debtWithJubilee 0 g = I.uncheckedDebt g := by
  induction g with
  | zero => rfl
  | succ g ih =>
    change (if 0 ∣ g + 1 then min _ I.principal else (1 + I.rate) * I.debtWithJubilee 0 g -
      I.pay g) = (1 + I.rate) * I.uncheckedDebt g - I.pay g
    simp [ih]

theorem principal_le_opening_debt (T g : ℕ) : I.principal ≤ I.debtWithJubilee T g := by
  cases T with
  | zero => rw [I.zero_period_unchecked]; exact I.unchecked_debt_strict.monotone (Nat.zero_le _)
  | succ T =>
    rw [I.jubilee_ledger_by_age (Nat.succ_pos T)]
    exact I.unchecked_debt_strict.monotone (Nat.zero_le _)

theorem jubilee_pressure_by_age {T : ℕ} (hT : 0 < T) (g : ℕ) :
    I.driftWithJubilee T g = I.uncheckedDrift (g % T) :=
  congrArg I.pressureOfDebt (I.jubilee_ledger_by_age hT g)

/-- The fraction of the pre-relief closing balance written down on each relief date. -/
def haircut (T : ℕ) : ℝ := 1 - I.principal / I.uncheckedDebt T

/-- Closing balance before applying the next generation's possible write-down. -/
def closingDebt (T g : ℕ) : ℝ := (1 + I.rate) * I.debtWithJubilee T g - I.pay g

theorem closing_before_jubilee {T : ℕ} (hT : 0 < T) (k : ℕ) :
    I.closingDebt T (k * T + (T - 1)) = I.uncheckedDebt T := by
  have hlast : T - 1 < T := by omega
  rw [closingDebt, I.jubilee_ledger_by_age hT]
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlast]
  change I.uncheckedDebt (T - 1 + 1) = I.uncheckedDebt T
  congr 1
  omega

theorem haircut_calibration {T : ℕ} (hT : 0 < T) :
    I.haircut T ∈ Ioc (0 : ℝ) 1 ∧
    ∀ θ : ℝ, (1 - θ) * I.uncheckedDebt T ≤ I.principal ↔ I.haircut T ≤ θ := by
  have hP := I.serviced_nonneg.trans_lt I.principal_gap
  have hB : I.principal < I.uncheckedDebt T := I.unchecked_debt_strict hT
  have hpos := hP.trans hB
  have hfrac : I.principal / I.uncheckedDebt T < 1 := (div_lt_one hpos).2 hB
  have hn := div_nonneg hP.le hpos.le
  refine ⟨⟨by unfold haircut; linarith, by unfold haircut; linarith⟩, ?_⟩
  intro θ
  rw [← le_div_iff₀ hpos, haircut]
  constructor <;> intro h <;> linarith

theorem jubilee_resets_both_coordinates {T : ℕ} (hT : 0 < T) (k : ℕ) :
    I.debtWithJubilee T ((k + 1) * T) =
      (1 - I.haircut T) * I.closingDebt T (k * T + (T - 1)) ∧
    I.debtWithJubilee T ((k + 1) * T) = I.principal ∧
    I.driftWithJubilee T ((k + 1) * T) = I.xReset := by
  have hP := I.serviced_nonneg.trans_lt I.principal_gap
  have hpos := hP.trans (show I.principal < I.uncheckedDebt T from I.unchecked_debt_strict hT)
  have reset : I.debtWithJubilee T ((k + 1) * T) = I.principal := by
    rw [I.jubilee_ledger_by_age hT, Nat.mul_mod_left]
    rfl
  refine ⟨?_, reset, ?_⟩
  · rw [reset, I.closing_before_jubilee hT, haircut, sub_sub_cancel,
      div_mul_cancel₀ _ hpos.ne']
  · simp [I.jubilee_pressure_by_age hT, I.unchecked_drift_formula]

/-- Safety uses post-relief opening balances. At the maximal cadence the pre-relief
closing balance first reaches or crosses the critical principal. Relief executes before
generation `(k + 1) * T` opens, as quantified by `maximal_cadence_closing_crosses`. -/
theorem sharp_jubilee_cadence_iff (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) :
    (∀ g, I.driftWithJubilee T g < I.xCrit) ↔ T ≤ I.tMax := by
  constructor
  · intro h
    by_contra! late
    have hb := h I.tMax
    rw [I.jubilee_pressure_by_age hT, Nat.mod_eq_of_lt late, I.before_first_breach_iff hδ] at hb
    exact (lt_irrefl _) hb
  · intro ht g
    rw [I.jubilee_pressure_by_age hT, I.before_first_breach_iff hδ]
    exact (Nat.mod_lt g hT).trans_le ht

theorem maximal_cadence_closing_crosses (hδ : 0 < I.delta) (k : ℕ) :
    let T := I.tMax
    I.debtWithJubilee T (k * T + (T - 1)) < I.criticalPrincipal ∧
    I.criticalPrincipal ≤ I.closingDebt T (k * T + (T - 1)) ∧
    I.debtWithJubilee T ((k + 1) * T) = I.principal := by
  have hT := I.tMax_pos hδ
  refine ⟨?_, ?_, (I.jubilee_resets_both_coordinates hT k).2.1⟩
  · rw [I.jubilee_ledger_by_age hT, I.debt_below_iff_drift_below hδ, I.before_first_breach_iff hδ]
    exact Nat.mod_lt _ hT
  · rw [I.closing_before_jubilee hT, ← not_lt, I.debt_below_iff_drift_below hδ,
      I.before_first_breach_iff hδ]
    exact lt_irrefl _

theorem supercritical_period_collapse (hδ : 0 < I.delta) {T : ℕ} (late : I.tMax < T) :
    IsLeast {g | I.xCrit ≤ I.driftWithJubilee T g} I.tMax ∧
    I.SealedAt (I.driftWithJubilee T I.tMax) := by
  have hT := (I.tMax_pos hδ).trans late
  have atHit := I.jubilee_pressure_by_age hT I.tMax
  rw [Nat.mod_eq_of_lt late] at atHit
  obtain ⟨hfirst, htrap⟩ := I.finite_generation_decay_inevitability hδ
  refine ⟨⟨show I.xCrit ≤ I.driftWithJubilee T I.tMax from atHit.symm ▸
    (show I.xCrit ≤ I.uncheckedDrift I.tMax from hfirst.1), ?_⟩, atHit.symm ▸ htrap _ le_rfl⟩
  intro g hg
  by_contra! hearly
  have hb := I.jubilee_pressure_by_age hT g
  rw [Nat.mod_eq_of_lt (hearly.trans late)] at hb
  change I.xCrit ≤ I.driftWithJubilee T g at hg
  exact hearly.not_ge ((I.reaches_separatrix_iff hδ g).1 (hb ▸ hg))

theorem one_generation_late (hδ : 0 < I.delta) :
    I.xCrit ≤ I.driftWithJubilee (I.tMax + 1) I.tMax :=
  (I.supercritical_period_collapse hδ (Nat.lt_succ_self _)).1.1

end MultiGenInstitution
/-! ## Audit routing, disclosure and collateral on the same opening balance -/

inductive Routing where
  | expander
  | partitioned
  deriving DecidableEq

inductive Funding where
  | external
  | internal
  deriving DecidableEq

/-- Each side is a clique. The faction itself determines which links disappear. -/
def twoCliques (S : Finset Office) : SimpleGraph Office where
  Adj i j := i ≠ j ∧ (i ∈ S ↔ j ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem two_cliques_zero_cut (S : Finset Office) : edgeCount (twoCliques S) S Sᶜ = 0 := by
  unfold edgeCount
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hij, hout⟩ := Finset.mem_inter.mp hj
  have adj := ((twoCliques S).mem_neighborFinset i j).1 hij
  exact (Finset.mem_compl.mp hout) (adj.2.mp hi)

def Routing.graph (r : Routing) (S : Finset Office) : SimpleGraph Office :=
  match r with
  | .expander => ramanujan28
  | .partitioned => twoCliques S

abbrev Profile := Office → Bool

def honest : Profile := fun _ => true
def silent : Profile := fun _ => false
def oneDefector : Profile := Function.update honest 0 false

theorem oneDefector_ne_honest : oneDefector ≠ honest := by
  intro he
  have h := congrFun he 0
  simp [oneDefector, honest] at h

private theorem exists_silent_of_ne_honest {a : Profile} (ha : a ≠ honest) : ∃ j, a j = false := by
  by_contra! h
  exact ha (funext fun j => Bool.eq_true_of_not_eq_false (h j))

/-- The graph, balanced faction and funding authority are the ones in force at this date. -/
structure GenerationState where
  debt : ℝ
  drift : ℝ
  quorum : SimpleGraph Office
  faction : {S : Finset Office // S.card = 14}
  budget : ℝ
  funding : Funding
  debt_pos : 0 < debt

def MultiGenInstitution.state (I : MultiGenInstitution) (T : ℕ) (r : Routing)
    (f : Funding) (g : ℕ) : GenerationState where
  debt := I.debtWithJubilee T g
  drift := I.driftWithJubilee T g
  quorum := r.graph (I.faction g).val
  faction := I.faction g
  budget := I.capacity
  funding := f
  debt_pos := (I.serviced_nonneg.trans_lt I.principal_gap).trans_le (I.principal_le_opening_debt T g)

namespace GenerationState

variable (s : GenerationState)

def links : ℕ := edgeCount s.quorum s.faction.val s.faction.valᶜ

/-- A witness link carries a report when both endpoints disclose. -/
def observedFlow (a : Profile) : ℕ := edgeCount s.quorum
  (s.faction.val.filter (fun i => a i = true)) (s.faction.valᶜ.filter (fun i => a i = true))

theorem honest_flow : s.observedFlow honest = s.links := by simp [observedFlow, honest, links]

theorem silent_flow : s.observedFlow silent = 0 := by simp [observedFlow, silent, edgeCount]

structure RoutedQuorum : Prop where
  spectral : 51 / 8 < spectralGap s.quorum
  witnessFlow : 45 ≤ s.observedFlow honest
  surviving : ∀ (F : SimpleGraph Office) [DecidableRel F.Adj], F.edgeFinset.card ≤ 2 →
    (s.quorum \ F).Connected
  honestComponent : ∀ (F : SimpleGraph Office) [DecidableRel F.Adj], F.edgeFinset.card ≤ 2 →
    ∀ bad : Finset Office, bad.card ≤ 9 → ∃ Q : Finset Office, Disjoint Q bad ∧ 19 ≤ Q.card ∧
      ∀ u ∈ Q, ∀ v ∈ Q, (s.quorum \ F).Reachable u v
  giant : ∀ (F : SimpleGraph Office) [DecidableRel F.Adj],
    ∃ c : (s.quorum \ F).ConnectedComponent,
      (28 : ℝ) - 2 * F.edgeFinset.card / (51 / 16) ≤ c.supp.ncard

theorem expander_routes_audits (hq : s.quorum = ramanujan28) : s.RoutedQuorum := by
  let d₀ : DecidableRel ramanujan28.Adj := fun u v =>
    inferInstanceAs (Decidable (v.val ∈ EH.nb u.val))
  have gap (d : DecidableRel ramanujan28.Adj) : 51 / 8 < @spectralGap 28 ramanujan28 d := by
    rw [Subsingleton.elim d d₀]
    exact spectral_gap_lower
  have cut (d : DecidableRel ramanujan28.Adj) :
      45 ≤ @edgeCount 28 ramanujan28 d s.faction.val s.faction.valᶜ := by
    rw [Subsingleton.elim d d₀]
    exact balanced_cut_lower _ s.faction.property
  constructor
  · rw [hq]
    exact gap _
  · rw [s.honest_flow, links, hq]
    exact cut _
  · intro F _ hf
    rw [hq]
    exact two_link_quorum F hf
  · intro F _ hf bad hb
    rw [hq]
    exact (quorum_nineteen F hf bad hb).1
  · intro F _
    rw [hq]
    let : DecidableRel ramanujan28.Adj := d₀
    have expansion (S : Finset Office) (hs : 0 < S.card) (hh : 2 * S.card ≤ Fintype.card Office) :
        (51 / 16 : ℝ) * S.card ≤ cutBoundary ramanujan28 S :=
      (ramanujan_expansion S hs (by simpa using hh)).le
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      surviving_component ramanujan28 F (by norm_num : (0 : ℝ) < 51 / 16) expansion

/-- Private rents exceed what the institution can enforce from its own budget.
Leverage and proxy pressure enter the very same officers' payoff. -/
def gain : ℝ := max 0 s.budget + |s.debt| + |s.drift|

theorem budget_lt_gain : max 0 s.budget < s.gain := by
  rw [gain, abs_of_pos s.debt_pos]
  linarith [s.debt_pos, abs_nonneg s.drift]

theorem gain_pos : 0 < s.gain := (le_max_left 0 s.budget).trans_lt s.budget_lt_gain

/-- A silent officer forfeits this bond. External enforcement covers the diversion
gain and a surcharge indexed by observable links. Honest officers retain their bonds. -/
def bond : ℝ :=
  match s.funding with
  | .external => s.gain + s.links
  | .internal => max 0 s.budget

def bondedPayoff (i : Office) (a : Profile) : ℝ :=
  if a i = true then
    if ∃ j, a j = false then -(s.gain + s.links + 1) else 0
  else s.gain - s.bond

def escrow : TransferSchedule 28 Bool :=
  match s.funding with
  | .external => optimalSingletonTransfer s.bondedPayoff honest
  | .internal => fun _ _ => 0

def disclosureGame := transferPayoff s.bondedPayoff s.escrow

theorem bonded_honest_nash (hf : s.funding = .external) : IsNormalFormNash s.bondedPayoff honest := by
  intro i a
  cases a with
  | false =>
    simp [bondedPayoff, honest, bond, hf]
  | true =>
    have he : Function.update honest i true = honest := Function.update_eq_self i honest
    rw [he]

theorem internal_game_eq (hf : s.funding = .internal) : s.disclosureGame = s.bondedPayoff := by
  funext i a
  simp [disclosureGame, transferPayoff, escrow, hf]

theorem internal_defection_gain (hf : s.funding = .internal) (i : Office) :
    s.disclosureGame i honest < s.disclosureGame i (Function.update honest i false) := by
  rw [s.internal_game_eq hf]
  simpa [bondedPayoff, honest, bond, hf] using s.budget_lt_gain

theorem internal_honesty_fails (hf : s.funding = .internal) :
    ¬ IsNormalFormNash s.disclosureGame honest :=
  fun h => (s.internal_defection_gain hf 0).not_ge (h 0 false)

theorem internal_collusion_nash (hf : s.funding = .internal) : IsNormalFormNash s.disclosureGame silent := by
  rw [s.internal_game_eq hf]
  intro i a
  cases a with
  | false =>
    have he : Function.update silent i false = silent := Function.update_eq_self i silent
    rw [he]
  | true =>
    simp only [bondedPayoff, Function.update_self, ite_true, silent, Bool.false_eq_true,
      ite_false, bond, hf]
    split <;> linarith [s.budget_lt_gain, s.gain_pos, Nat.cast_nonneg (α := ℝ) s.links]

/-- No zero-cost transfer can repair the internally enforced game while leaving
its underlying unilateral defection gain in place. -/
theorem internal_zero_minimum_impossible (hf : s.funding = .internal) :
    ¬ IsLeast {p : ℝ | ∃ t : TransferSchedule 28 Bool,
      IsSingletonKImplementation s.bondedPayoff honest t ∧ realizedPayment t honest = p} 0 := by
  intro h
  apply s.internal_honesty_fails hf
  rw [s.internal_game_eq hf]
  exact (isLeast_realizedPayment_zero_iff_nash (by decide : 2 ≤ 28) _ _).1 h

/-- On a mixed report every disclosing peer has the same unilateral regret, irrespective
of the number of cross-cut links. The external award adds one to that regret. -/
theorem mixed_escrow_price (hf : s.funding = .external) {a : Profile} (ha : a ≠ honest) (i : Office) :
    (s.escrow a i : ℝ) = if a i = true then s.gain + 2 else 0 := by
  rw [escrow, hf]
  split
  · rename_i hi
    rw [optimalSingletonTransfer_apply_eq_of_ne _ honest hi ha]
    have reporting : s.bondedPayoff i a = -(s.gain + s.links + 1) := by
      simp [bondedPayoff, hi, exists_silent_of_ne_honest ha]
    have concealing : s.bondedPayoff i (Function.update a i false) = -(s.links : ℝ) := by
      simp [bondedPayoff, bond, hf]
    have same : Function.update a i true = a := by rw [← hi, Function.update_eq_self]
    have regret : playerRegret s.bondedPayoff i a = s.gain + 1 := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro b _
        cases b with
        | false => rw [concealing, reporting]; linarith
        | true => rw [same, sub_self]; linarith [s.gain_pos]
      · have h := deviation_gain_le_playerRegret s.bondedPayoff i a false
        rw [concealing, reporting] at h
        linarith
    rw [regret]
    ring
  · rename_i hi
    exact optimalSingletonTransfer_apply_ne _ honest hi

theorem mixed_profile_calls_collateral (hf : s.funding = .external) :
    (s.escrow oneDefector 1 : ℝ) = s.gain + 2 := by
  rw [s.mixed_escrow_price hf oneDefector_ne_honest, ite_eq_left]
  exact Function.update_of_ne (by decide : (1 : Office) ≠ 0) _ _

theorem mixed_realized_payment (hf : s.funding = .external) {a : Profile} (ha : a ≠ honest) :
    realizedPayment s.escrow a = ((Finset.univ.filter fun i => a i = true).card : ℝ) *
      (s.gain + 2) := by
  simp [realizedPayment, s.mixed_escrow_price hf ha, Finset.sum_ite, mul_add]

theorem one_defector_payment (hf : s.funding = .external) :
    realizedPayment s.escrow oneDefector = 27 * (s.gain + 2) := by
  rw [s.mixed_realized_payment hf oneDefector_ne_honest]
  have count : (Finset.univ.filter fun i => oneDefector i = true).card = 27 := by decide
  rw [count]
  norm_num

theorem payment_le_one_defector (hf : s.funding = .external) (a : Profile) :
    realizedPayment s.escrow a ≤ realizedPayment s.escrow oneDefector := by
  rw [s.one_defector_payment hf]
  by_cases ha : a = honest
  · subst a
    have hz := (zero_realized_cost_kImplementation_of_nash (by decide : 2 ≤ 28)
      (s.bonded_honest_nash hf)).2.1
    rw [escrow, hf, hz]
    linarith [s.gain_pos]
  · obtain ⟨j, hj⟩ := exists_silent_of_ne_honest ha
    have subset : (Finset.univ.filter fun i => a i = true) ⊆ Finset.univ.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun he => by simpa [he, hj] using (Finset.mem_filter.mp hi).2,
        Finset.mem_univ _⟩
    have count : (Finset.univ.filter fun i => a i = true).card ≤ 27 := by
      simpa using Finset.card_le_card subset
    rw [s.mixed_realized_payment hf ha]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by linarith [s.gain_pos])

/-- The external underwriter funds the largest joint claim and retains one additional
officer's indemnity as a solvency buffer in every generation. -/
def committedReserve : ℝ :=
  match s.funding with
  | .external => Finset.univ.sup' Finset.univ_nonempty (realizedPayment s.escrow) + (s.gain + 2)
  | .internal => max 0 s.budget

theorem least_credible_reserve (hf : s.funding = .external) :
    IsLeast {b : ℝ | ∀ a, realizedPayment s.escrow a + (s.gain + 2) ≤ b} s.committedReserve := by
  rw [committedReserve, hf]
  refine ⟨fun a => add_le_add_left (Finset.le_sup' (realizedPayment s.escrow)
    (Finset.mem_univ a)) _, fun b hb => ?_⟩
  apply (le_sub_iff_add_le).mp
  exact Finset.sup'_le _ _ fun a _ => (le_sub_iff_add_le).mpr (hb a)

theorem committedReserve_eq (hf : s.funding = .external) : s.committedReserve = 28 * (s.gain + 2) := by
  have worst : Finset.univ.sup' Finset.univ_nonempty (realizedPayment s.escrow) =
      realizedPayment s.escrow oneDefector :=
    le_antisymm (Finset.sup'_le _ _ fun a _ => s.payment_le_one_defector hf a)
      (Finset.le_sup' _ (Finset.mem_univ _))
  rw [committedReserve, hf, worst, s.one_defector_payment hf]
  ring

theorem positive_collateral_required (hf : s.funding = .external) : 0 < s.committedReserve := by
  rw [s.committedReserve_eq hf]
  linarith [s.gain_pos]

/-- Cash left after paying all claimants on the one-defector profile. -/
def remainingReserve : ℝ := s.committedReserve - realizedPayment s.escrow oneDefector

theorem remainingReserve_eq (hf : s.funding = .external) : s.remainingReserve = s.gain + 2 := by
  rw [remainingReserve, s.committedReserve_eq hf, s.one_defector_payment hf]
  ring

theorem remainingReserve_pos (hf : s.funding = .external) : 0 < s.remainingReserve := by
  rw [s.remainingReserve_eq hf]
  linarith [s.gain_pos]

theorem triggered_reserve_ruin (hf : s.funding = .external) {ρ β : ℝ}
    (hρ : 0 < ρ) (hload : ρ < 1) (hβ : 0 < β) :
    pkStrictRuin ρ β s.remainingReserve = ρ * Real.exp (-(1 - ρ) * β * s.remainingReserve) ∧
    0 < pkStrictRuin ρ β s.remainingReserve ∧ pkStrictRuin ρ β s.remainingReserve < ρ := by
  have funded := s.remainingReserve_pos hf
  have he := pkStrictRuin_eq_closed_form hρ hload hβ funded.le
  refine ⟨he, he.symm ▸ mul_pos hρ (Real.exp_pos _), ?_⟩
  rw [he]
  exact mul_lt_of_lt_one_right hρ (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hload)) hβ) funded))

/-- At fixed load, comparing two funded openings prices exactly how the claim rate
and each ledger's residual indemnity change the probability of strict ruin. -/
theorem triggered_ruin_lt_iff (hf : s.funding = .external) (t : GenerationState)
    (ht : t.funding = .external) {ρ β β' : ℝ} (hρ : 0 < ρ) (hload : ρ < 1)
    (hβ : 0 < β) (hβ' : 0 < β') :
    pkStrictRuin ρ β' t.remainingReserve < pkStrictRuin ρ β s.remainingReserve ↔
      β * (s.gain + 2) < β' * (t.gain + 2) := by
  rw [(t.triggered_reserve_ruin ht hρ hload hβ').1, (s.triggered_reserve_ruin hf hρ hload hβ).1,
    mul_lt_mul_iff_right₀ hρ, Real.exp_lt_exp, t.remainingReserve_eq ht, s.remainingReserve_eq hf]
  simp only [mul_assoc, neg_mul, neg_lt_neg_iff, mul_lt_mul_iff_right₀ (sub_pos.mpr hload)]

structure DisclosureGuarantee : Prop where
  dominant : IsSingletonKImplementation s.bondedPayoff honest s.escrow
  nash : IsNormalFormNash s.disclosureGame honest
  zeroSpend : realizedPayment s.escrow honest = 0
  zeroPerOfficer : ∀ i, (s.escrow honest i : ℝ) = 0
  collateralCall : (s.escrow oneDefector 1 : ℝ) = s.gain + 2
  fullyFunded : ∀ a, realizedPayment s.escrow a + (s.gain + 2) ≤ s.committedReserve
  residualBuffer : s.remainingReserve = s.gain + 2
  residualRuin : ∀ {ρ β : ℝ}, 0 < ρ → ρ < 1 → 0 < β →
    pkStrictRuin ρ β s.remainingReserve = ρ * Real.exp (-(1 - ρ) * β * s.remainingReserve) ∧
    0 < pkStrictRuin ρ β s.remainingReserve ∧ pkStrictRuin ρ β s.remainingReserve < ρ

theorem external_disclosure (hf : s.funding = .external) : s.DisclosureGuarantee := by
  obtain ⟨hd, hz, hi⟩ := zero_realized_cost_kImplementation_of_nash
    (by decide : 2 ≤ 28) (s.bonded_honest_nash hf)
  have he : s.escrow = optimalSingletonTransfer s.bondedPayoff honest := by simp [escrow, hf]
  exact ⟨he.symm ▸ hd, show IsNormalFormNash (transferPayoff s.bondedPayoff s.escrow) honest
    by rw [he]; exact hd.isNormalFormNash, he.symm ▸ hz, he.symm ▸ hi,
    s.mixed_profile_calls_collateral hf, (s.least_credible_reserve hf).1, s.remainingReserve_eq hf,
    s.triggered_reserve_ruin hf⟩

/-- With no cross-cut links the lone silent officer earns zero either way, while the
disclosing peers receive their contractual awards. -/
theorem one_defector_nash_of_zero_links (hf : s.funding = .external) (hlinks : s.links = 0) :
    IsNormalFormNash s.disclosureGame oneDefector := by
  intro i b
  by_cases hi : i = 0
  · subst i
    cases b with
    | false =>
      rw [show Function.update oneDefector 0 false = oneDefector from Function.update_eq_self 0 oneDefector]
    | true =>
      have back : Function.update oneDefector 0 true = honest := by
        rw [oneDefector, Function.update_idem]
        exact Function.update_eq_self 0 honest
      have silentAt : oneDefector 0 = false := by simp [oneDefector]
      have zeroPay : (s.escrow oneDefector 0 : ℝ) = 0 := by
        simp [s.mixed_escrow_price hf oneDefector_ne_honest, silentAt]
      rw [back]
      simp [disclosureGame, transferPayoff, (s.external_disclosure hf).zeroPerOfficer, zeroPay,
        bondedPayoff, silentAt, honest, bond, hf, hlinks]
  · have reports : oneDefector i = honest i := Function.update_of_ne hi _ _
    have fixed : Function.update oneDefector i (honest i) = oneDefector := by
      rw [← reports, Function.update_eq_self]
    by_cases hb : b = honest i
    · rw [hb, fixed]
    · simpa only [disclosureGame, fixed] using (((s.external_disclosure hf).dominant i b hb).1 oneDefector)

/-- With a positive witness cut, the bond makes even a lone deviation from honesty
strictly unprofitable. With other defectors present, the contingent award covers the
disclosing officer's regret with a strict margin. -/
theorem every_routed_equilibrium_discloses (hf : s.funding = .external) (hlinks : 0 < s.links)
    (a : Profile) (hn : IsNormalFormNash s.disclosureGame a) : a = honest := by
  funext i
  change a i = true
  cases hi : a i with
  | true => rfl
  | false =>
    exfalso
    let b := Function.update a i true
    have he : s.escrow = optimalSingletonTransfer s.bondedPayoff honest := by simp [escrow, hf]
    have hzero : (s.escrow a i : ℝ) = 0 := by
      rw [he]
      exact optimalSingletonTransfer_apply_ne _ honest (by simp [hi, honest])
    have best := hn i true
    change s.bondedPayoff i b + (s.escrow b i : ℝ) ≤ s.bondedPayoff i a + (s.escrow a i : ℝ) at best
    rw [hzero, add_zero] at best
    by_cases hb : b = honest
    · have silentPay : s.bondedPayoff i a = -(s.links : ℝ) := by
        simp [bondedPayoff, hi, bond, hf]
      have honestPay : s.bondedPayoff i honest = 0 := by simp [bondedPayoff, honest]
      rw [hb, honestPay, (s.external_disclosure hf).zeroPerOfficer, silentPay] at best
      have hp : (0 : ℝ) < s.links := by exact_mod_cast hlinks
      linarith
    · have undo : Function.update b i false = a := by
        dsimp only [b]
        rw [Function.update_idem, ← hi, Function.update_eq_self]
      have gainAt := deviation_gain_le_playerRegret s.bondedPayoff i b false
      rw [undo] at gainAt
      have reported : b i = honest i := Function.update_self i true a
      rw [he, optimalSingletonTransfer_apply_eq_of_ne _ _ reported hb] at best
      linarith

end GenerationState

namespace MultiGenInstitution

variable (I : MultiGenInstitution)

structure HealthyOpening (s : GenerationState) : Prop where
  below : s.drift < I.xCrit
  principalBelow : s.debt < I.criticalPrincipal
  proxyResponsive : 0 < ThreePolicy.response (Real.exp I.xCrit) 1 s.drift
  outsideCapture : ∀ {R H m : ℝ}, m ≤ I.formation.tauCrit → ¬ CorruptBasin R H m (I.formationAt s.drift)

theorem timely_jubilee_protects (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax)
    (r : Routing) (f : Funding) (g : ℕ) : I.HealthyOpening (I.state T r f g) := by
  have hx := (I.sharp_jubilee_cadence_iff hδ hT).2 ht g
  have age := I.jubilee_pressure_by_age hT g
  refine ⟨hx, ?_, (I.healthy_proxy_response_iff _).2 hx, ?_⟩
  · change I.debtWithJubilee T g < I.criticalPrincipal
    rw [I.jubilee_ledger_by_age hT, I.debt_below_iff_drift_below hδ, ← age]
    exact hx
  · exact fun hm => I.healthy_outside_corrupt_basins hx hm

/-- One collateral pool covers every generation of every timely positive cadence. -/
theorem uniform_jubilee_collateral (hδ : 0 < I.delta) :
    ∃ M : ℝ, ∀ {T : ℕ}, 0 < T → T ≤ I.tMax → ∀ g,
      (I.state T .expander .external g).committedReserve ≤ M := by
  refine ⟨28 * (max 0 I.capacity + I.criticalPrincipal + max |I.xReset| |I.xCrit| + 2), ?_⟩
  intro T hT ht g
  let s := I.state T .expander .external g
  have healthy : I.HealthyOpening s := I.timely_jubilee_protects hδ hT ht _ _ g
  have floorAt : I.xReset ≤ s.drift := by
    change I.xReset ≤ I.driftWithJubilee T g
    rw [I.jubilee_pressure_by_age hT, I.unchecked_drift_formula]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have driftBound : |s.drift| ≤ max |I.xReset| |I.xCrit| := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans floorAt),
      healthy.below.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  change s.committedReserve ≤ _
  rw [s.committedReserve_eq rfl, GenerationState.gain, abs_of_pos s.debt_pos]
  change 28 * (max 0 I.capacity + s.debt + |s.drift| + 2) ≤ _
  linarith only [healthy.principalBelow, driftBound]

/-- With no relief, the externally posted reserve tends to infinity along the actual
compounding ledger, even when the institution can afford its scheduled payments. -/
theorem unchecked_collateral_diverges :
    Filter.Tendsto (fun g => (I.state 0 .expander .external g).committedReserve)
      Filter.atTop Filter.atTop := by
  have service : Feasible (I.rate * I.serviced) I.pay :=
    fun _ => ⟨mul_nonneg I.rate_pos.le I.serviced_nonneg, le_rfl⟩
  have growth := (debt_trap_escape_impossibility I.rate_pos service
    (mul_lt_mul_of_pos_left I.principal_gap I.rate_pos)).2.2
  apply Filter.tendsto_atTop_mono _ growth
  intro g
  let s := I.state 0 .expander .external g
  have balance : s.debt = debt I.rate I.principal I.pay g := I.zero_period_unchecked g
  change debt I.rate I.principal I.pay g ≤ s.committedReserve
  rw [← balance, s.committedReserve_eq rfl, GenerationState.gain, abs_of_pos s.debt_pos]
  linarith [le_max_left 0 s.budget, s.debt_pos, abs_nonneg s.drift]

theorem ledger_to_escrow_coupling (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax) :
    (∃ M : ℝ, ∀ g, (I.state T .expander .external g).committedReserve ≤ M) ∧
    (∀ B : ℝ, ∃ g, B < (I.state 0 .expander .external g).committedReserve) := by
  obtain ⟨M, bound⟩ := I.uniform_jubilee_collateral hδ
  exact ⟨⟨M, bound hT ht⟩, fun B => (I.unchecked_collateral_diverges.eventually_gt_atTop B).exists⟩

structure StableAt (s : GenerationState) : Prop where
  opening : I.HealthyOpening s
  routing : s.RoutedQuorum
  disclosure : s.DisclosureGuarantee
  equilibriumReports : ∀ a, IsNormalFormNash s.disclosureGame a → a = honest

theorem all_generation_stability (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax)
    (g : ℕ) : I.StableAt (I.state T .expander .external g) := by
  let s := I.state T .expander .external g
  have routed := s.expander_routes_audits rfl
  have flow := routed.witnessFlow
  rw [s.honest_flow] at flow
  exact ⟨I.timely_jubilee_protects hδ hT ht _ _ g, routed, s.external_disclosure rfl,
    s.every_routed_equilibrium_discloses rfl (lt_of_lt_of_le (by decide : 0 < 45) flow)⟩

/-- A late first relief loses stability at the first breach. Omitting relief throughout
also exhausts the capacity of every fixed external collateral pool. -/
theorem ablate_jubilee (hδ : 0 < I.delta) {T : ℕ} (late : I.tMax < T) :
    let s := I.state T .expander .external I.tMax
    I.SealedAt s.drift ∧ ¬ I.HealthyOpening s ∧ ¬ I.StableAt s ∧
      s.RoutedQuorum ∧ s.DisclosureGuarantee ∧
      ∀ B : ℝ, ∃ g, B < (I.state 0 .expander .external g).committedReserve := by
  let s := I.state T .expander .external I.tMax
  obtain ⟨first, trapped⟩ := I.supercritical_period_collapse hδ late
  have hcross : I.xCrit ≤ s.drift := first.1
  have unhealthy : ¬ I.HealthyOpening s := fun h => h.below.not_ge hcross
  exact ⟨trapped, unhealthy, fun h => unhealthy h.opening, s.expander_routes_audits rfl,
    s.external_disclosure rfl, fun B => (I.unchecked_collateral_diverges.eventually_gt_atTop B).exists⟩

/-- The partition erases every cross-cut report. A lone defector can stay silent in
equilibrium while all 27 disclosing peers draw their full indemnities. -/
theorem ablate_expander (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax) (g : ℕ) :
    let s := I.state T .partitioned .external g
    I.HealthyOpening s ∧ s.DisclosureGuarantee ∧ s.observedFlow honest = 0 ∧
      ¬ s.RoutedQuorum ∧ ¬ I.StableAt s ∧ IsNormalFormNash s.disclosureGame oneDefector ∧
      oneDefector ≠ honest ∧ realizedPayment s.escrow oneDefector = 27 * (s.gain + 2) := by
  let s := I.state T .partitioned .external g
  have noLinks : s.links = 0 := two_cliques_zero_cut (I.faction g).val
  have noFlow := s.honest_flow.trans noLinks
  have noQuorum : ¬ s.RoutedQuorum := fun h => by simpa [noFlow] using h.witnessFlow
  exact ⟨I.timely_jubilee_protects hδ hT ht _ _ g, s.external_disclosure rfl, noFlow,
    noQuorum, fun h => noQuorum h.routing, s.one_defector_nash_of_zero_links rfl noLinks,
    oneDefector_ne_honest, s.one_defector_payment rfl⟩

/-- With only the internal budget, silence is a Nash equilibrium with no reported links.
A single officer also profits by breaking away from universal honest disclosure. -/
theorem ablate_external_escrow (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T)
    (ht : T ≤ I.tMax) (g : ℕ) :
    let s := I.state T .expander .internal g
    I.HealthyOpening s ∧ s.RoutedQuorum ∧
      (∀ i, s.disclosureGame i honest < s.disclosureGame i (Function.update honest i false)) ∧
      ¬ IsNormalFormNash s.disclosureGame honest ∧
      IsNormalFormNash s.disclosureGame silent ∧ s.observedFlow silent = 0 ∧
      ¬ s.DisclosureGuarantee ∧ ¬ I.StableAt s := by
  let s := I.state T .expander .internal g
  have noDisclosure : ¬ s.DisclosureGuarantee := fun h => s.internal_honesty_fails rfl h.nash
  exact ⟨I.timely_jubilee_protects hδ hT ht _ _ g, s.expander_routes_audits rfl,
    s.internal_defection_gain rfl, s.internal_honesty_fails rfl, s.internal_collusion_nash rfl,
    s.silent_flow, noDisclosure, fun h => noDisclosure h.disclosure⟩

/-- Every opening in the horizon stays healthy. One pool covers all generations, while
equilibrium reports across rotating factions carry at least 45 audits per opening at zero spend. -/
theorem protected_history (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax)
    (reports : ℕ → Profile)
    (equilibrium : ∀ g, IsNormalFormNash (I.state T .expander .external g).disclosureGame (reports g))
    (N : ℕ) :
    let s := I.state T .expander .external
    45 * N ≤ ∑ g ∈ Finset.range N, (s g).observedFlow (reports g) ∧
      (∑ g ∈ Finset.range N, realizedPayment (s g).escrow (reports g)) = 0 ∧
      (∀ g < N, I.HealthyOpening (s g)) ∧ (∃ M : ℝ, ∀ g, (s g).committedReserve ≤ M) := by
  let s := I.state T .expander .external
  have cert := I.all_generation_stability hδ hT ht
  have hr : reports = fun _ => honest := funext fun g => (cert g).equilibriumReports _ (equilibrium g)
  rw [hr]
  refine ⟨?_, Finset.sum_eq_zero (fun g _ => (cert g).disclosure.zeroSpend),
    fun g _ => (cert g).opening, (I.ledger_to_escrow_coupling hδ hT ht).1⟩
  calc
    45 * N = ∑ _g ∈ Finset.range N, 45 := by simp [Nat.mul_comm]
    _ ≤ ∑ g ∈ Finset.range N, (s g).observedFlow honest :=
      Finset.sum_le_sum fun g _ => (cert g).routing.witnessFlow

end MultiGenInstitution

/-- Exact necessity and sufficiency within the specified routing and funding regimes. -/
theorem wave8_multigen_institutional_antidecay_master (I : MultiGenInstitution)
    (hδ : 0 < I.delta) {T : ℕ} (hT : 0 < T) (r : Routing) (f : Funding) :
    (∀ g, I.StableAt (I.state T r f g)) ↔
      T ≤ I.tMax ∧ r = .expander ∧ f = .external := by
  constructor
  · intro h
    have ht : T ≤ I.tMax := by
      by_contra! late
      exact (h I.tMax).opening.outsideCapture le_rfl (I.supercritical_period_collapse hδ late).2.entry
    have hf : f = .external := by
      cases f with
      | external => rfl
      | internal =>
        exact False.elim ((I.state T r .internal 0).internal_honesty_fails rfl (h 0).disclosure.nash)
    subst f
    refine ⟨ht, ?_, rfl⟩
    cases r with
    | expander => rfl
    | partitioned =>
      exact False.elim ((I.ablate_expander hδ hT ht 0).2.2.2.1 (h 0).routing)
  · rintro ⟨ht, rfl, rfl⟩
    exact I.all_generation_stability hδ hT ht

/-- The real threshold specializes to an executable rational ceiling. -/
theorem rational_breach_agrees (x₀ xCrit step : ℚ) :
    ⌈((xCrit : ℝ) - x₀) / step⌉₊ = rationalBreach x₀ xCrit step := by
  rw [← Rat.cast_sub, ← Rat.cast_div, ← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat]
  rfl

theorem MultiGenInstitution.tMax_of_rational (I : MultiGenInstitution) (x₀ xCrit step : ℚ)
    (h₀ : I.xReset = x₀) (hc : I.xCrit = xCrit) (hs : I.delta = step) :
    I.tMax = rationalBreach x₀ xCrit step := by
  rw [tMax, h₀, hc, hs, rational_breach_agrees]

/-- Translate the first fourteen offices by the generation number in the cyclic group of 28. -/
def rotatingFaction (g : ℕ) : {S : Finset Office // S.card = 14} :=
  ⟨(Finset.univ.filter fun i : Office => i.val < 14).map (Equiv.addRight (Fin.ofNat 28 g)).toEmbedding,
    by rw [Finset.card_map]; decide⟩

def exampleInstitution : MultiGenInstitution where
  rate := 1 / 2
  capacity := 1
  principal := 4
  serviced := 1
  proxyStep := 1
  xReset := 0
  xCrit := 23 / 4
  formation := canonicalParams
  faction := rotatingFaction
  rate_pos := by norm_num
  serviced_nonneg := by norm_num
  principal_gap := by norm_num
  affordable := by norm_num
  proxyStep_nonneg := by norm_num
  initially_healthy := by norm_num

/-- At every transition the office at the start of the old half leaves the faction. -/
theorem example_faction_rotates (g : ℕ) :
    Fin.ofNat 28 g ∈ (exampleInstitution.faction g).val ∧
    Fin.ofNat 28 g ∉ (exampleInstitution.faction (g + 1)).val := by
  constructor
  · exact Finset.mem_map.mpr ⟨0, by decide, zero_add (Fin.ofNat 28 g)⟩
  · intro h
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp h
    have small : i.val < 14 := (Finset.mem_filter.mp hi).2
    let offset := Fin.ofNat 28 g
    have step : Fin.ofNat 28 (g + 1) = offset + 1 := (Fin.ofNat_add g (1 : Office)).symm
    change i + Fin.ofNat 28 (g + 1) = offset at he
    rw [step] at he
    have zero : i + 1 = (0 : Office) := add_right_cancel (b := offset) (by
      rwa [zero_add, add_right_comm i, add_assoc])
    have impossible := congrArg Fin.val zero
    change (i.val + 1) % 28 = 0 at impossible
    rw [Nat.mod_eq_of_lt (by omega)] at impossible
    omega

/-- The continuous crossing time is 23/8. Period three is safe, and period four
first reaches capture at generation three with a strictly positive opening. -/
theorem concrete_three_generation_frontier :
    (∀ g, exampleInstitution.StableAt (exampleInstitution.state 3 .expander .external g)) ∧
    (exampleInstitution.state 4 .expander .external 3).drift = 6 ∧
    exampleInstitution.SealedAt (exampleInstitution.state 4 .expander .external 3).drift := by
  have hδ : exampleInstitution.delta = 2 := by norm_num [MultiGenInstitution.delta, exampleInstitution]
  have hmax : exampleInstitution.tMax = 3 :=
    (exampleInstitution.tMax_of_rational 0 (23 / 4) 2 (by norm_num [exampleInstitution])
      (by norm_num [exampleInstitution]) (by simpa only [Rat.cast_ofNat] using hδ)).trans
      (by norm_num [rationalBreach])
  have hp : 0 < exampleInstitution.delta := hδ.symm ▸ (by norm_num : (0 : ℝ) < 2)
  refine ⟨exampleInstitution.all_generation_stability hp (by decide) hmax.ge, ?_, ?_⟩
  · change exampleInstitution.driftWithJubilee 4 3 = 6
    rw [exampleInstitution.jubilee_pressure_by_age (by decide), exampleInstitution.unchecked_drift_formula, hδ]
    norm_num [exampleInstitution]
  · have late : exampleInstitution.tMax < 4 := by omega
    simpa only [hmax] using (exampleInstitution.ablate_jubilee hp late).1

/-- The first missed relief opens at one quarter. Every bounded signal history then
hits zero for the first time after exactly one pipeline step. -/
theorem concrete_interior_decay (signal : ℕ → ℝ) (hs : ∀ t, signal t ∈ Icc 0 1) :
    let I := exampleInstitution
    let x := (I.state 4 .expander .external 3).drift
    (I.opening x).val ∈ Ioo 0 I.formation.tauCrit ∧
      IsLeast {K : ℕ | ∀ t ≥ K, (I.signalPath x signal t).openness = 0} 1 := by
  obtain ⟨_, drift, sealed⟩ := concrete_three_generation_frontier
  let x := (exampleInstitution.state 4 .expander .external 3).drift
  have initial : (exampleInstitution.opening x).val = 1 / 4 := by
    dsimp only [x]
    rw [drift]
    change clamp01 (1 / 2 + (23 / 4 - 6)) = 1 / 4
    norm_num [clamp01, DDF.Foundations.DiscreteAffineDynamics.clamp01]
  have inside := (sealed.boundedSignals signal hs).1
  have shut (n : ℕ) : (exampleInstitution.signalPath x signal (n + 1)).openness = 0 := by
    induction n with
    | zero =>
      simp only [MultiGenInstitution.signalPath, trajectory, MultiGenInstitution.formationAt, initial,
        pipelineStep, stage7_opennessUpdate, stage4_trustDrop, stage5_valuationDrift,
        stage3_defensiveFrameShift, stage1_effectiveOpenness, stage2_shockedContext, StepInput.benign]
      norm_num [exampleInstitution, canonicalParams, clamp01, DDF.Foundations.DiscreteAffineDynamics.clamp01]
    | succ n ih =>
      have upper := exampleInstitution.gateMap_upper_envelope_in_basin (inside (n + 1)) (hs (n + 1))
      change (exampleInstitution.signalPath x signal (n + 2)).openness ≤
        exampleInstitution.formation.gammaShame * (exampleInstitution.signalPath x signal (n + 1)).openness at upper
      rw [ih, mul_zero] at upper
      exact le_antisymm upper (inside (n + 2)).admissible.openness_mem.1
  refine ⟨?_, ?_, ?_⟩
  · change (exampleInstitution.opening x).val ∈ Ioo 0 (1 / 2 : ℝ)
    rw [initial]
    constructor <;> norm_num
  · intro t ht
    cases t with
    | zero => omega
    | succ n => exact shut n
  · intro K hK
    by_contra! early
    have hzero : K = 0 := by omega
    have h := hK 0 hzero.le
    change (exampleInstitution.opening x).val = 0 at h
    rw [initial] at h
    norm_num at h


/-! ## Verified constraint transfers -/

def wave8MultiGenAntiDecayTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W8MGAD.PROXY"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``ThreePolicy.loss_between_iff).toString
      targetConsequenceName := (``MultiGenInstitution.proxy_rises_while_true_value_falls).toString
      kind := .shapes
      eliminates := ["Increasing true value beyond the turning pressure"]
      pricesOrShapes := "Each additional unchecked generation raises proxy score and lowers true value."
      leavesOpen := "The size of the marginal loss."
      regime := "The three-policy tilt driven by the compounding ledger." },
    { bridgeId := "XFER.W8MGAD.TRAP"
      sourceNode := .r1_disposition
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``Conley.conley_jump_floor).toString
      targetConsequenceName := (``MultiGenInstitution.finite_generation_decay_inevitability).toString
      kind := .forbids
      eliminates := ["Conley-chain escape to healthy pressure at small radius",
        "Escape from the opening block by a small upward error in a basin transition"]
      pricesOrShapes := "Each actual next opening inside the basin has a positive margin. Conley chains from captured openings cannot reach a healthy pressure at sufficiently small radius."
      leavesOpen := "Structural interventions that reopen the gate."
      regime := "Positive drift, a state inside the corrupt basin and a benign signal from zero to one." },
    { bridgeId := "XFER.W8MGAD.JUBILEE"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``jubilee_at_first).toString
      targetConsequenceName := (``MultiGenInstitution.jubilee_resets_both_coordinates).toString
      kind := .shapes
      eliminates := ["Leaving insider principal above its reset floor on a relief date"]
      pricesOrShapes := "The calibrated haircut restores the opening balance and its proxy pressure."
      leavesOpen := "The choice of relief period."
      regime := "Interest service below closing interest and periodic principal relief." },
    { bridgeId := "XFER.W8MGAD.QUORUM"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``balanced_cut_lower).toString
      targetConsequenceName := (``MultiGenInstitution.protected_history).toString
      kind := .forbids
      eliminates := ["A silent balanced cut on the protected disclosure history"]
      pricesOrShapes := "Every intact generational audit transmits at least 45 cross-cut reports."
      leavesOpen := "The identities of the endpoints in each generation."
      regime := "Fourteen officers on each side of the census graph." },
    { bridgeId := "XFER.W8MGAD.ESCROW"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``zero_realized_cost_kImplementation_of_nash).toString
      targetConsequenceName := (``MultiGenInstitution.protected_history).toString
      kind := .prices
      eliminates := ["Strictly positive intervention spend on the honest history"]
      pricesOrShapes := "Every finite horizon has exactly zero realized indemnity spend."
      leavesOpen := "Payments to disclosing peers after a defection."
      regime := "Timely relief bounds external collateral uniformly. Without relief the required pool diverges." },
    { bridgeId := "XFER.W8MGAD.RUIN"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``pkStrictRuin_eq_closed_form).toString
      targetConsequenceName := (``GenerationState.triggered_reserve_ruin).toString
      kind := .leavesOpen
      eliminates := ["Inferring an inexhaustible reserve from zero realized honest spend"]
      pricesOrShapes := "The 27 awards leave one ledger-priced indemnity in reserve. Strict ruin is positive and strictly below the zero-buffer load."
      leavesOpen := "Strict reserve ruin at positive load."
      regime := "One defector, positive exponential rate and claim load strictly below one." } ]

theorem wave8MultiGenAntiDecayTransfers_verified :
    wave8MultiGenAntiDecayTransfers.length = 6 ∧
    (wave8MultiGenAntiDecayTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave8MultiGenAntiDecayTransfers.map ConstraintTransfer.bridgeId =
      ["PROXY", "TRAP", "JUBILEE", "QUORUM", "ESCROW", "RUIN"].map ("XFER.W8MGAD." ++ ·) ∧
    (∀ k : TransferKind, k ∈ wave8MultiGenAntiDecayTransfers.map ConstraintTransfer.kind) := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Multi-Generational Institutional Anti-Decay"
  master := some ``wave8_multigen_institutional_antidecay_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave8MultiGenAntiDecayTransfers
  reachabilityMode := .transitiveLocalThmPruned
  bridgeIdPrefix := "XFER.W8MGAD."
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

run_cmd do
  unless rationalBreach 0 4 2 == 2 && rationalBreach 0 5 2 == 3 do
    throwError "The rational crossing clock failed at an exact or fractional generation."

end DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
