import DDF.FrontierDiscovery.CategoryTheoreticUniversalPropertiesOfUnifiedReality
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.FrontierDiscovery.BayesianPersuasionKamenicaGentzkow
import DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
import DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
import DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency
import DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery

namespace DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings

open DDF.FrontierDiscovery DDF.Foundations.NonFungibleMatchingAndPhase
open CategoryTheoreticUniversalPropertiesOfUnifiedReality BayesianPersuasionKamenicaGentzkow
open DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity
open DDF.UnifiedReality.JusticeAndInstitutions.DynamicalPhasesDisclosureAndSolvency DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
open DDF.Reality.TypedBridgeConstitution
open scoped NNReal

noncomputable section

section Repair

universe u
variable {I J K : Type u}

/-- A selected instrument names one eligible hidden site. Faithfulness requires
every hidden site to be named. Unselected instruments incur no obligation. -/
def EligibleRepair (p : I → J) (E : Hidden p → Finset K) : Prop :=
  ∃ (A : Set K) (label : A → Hidden p), Function.Injective label ∧
    (∀ a, a.val ∈ E (label a)) ∧ (restrict (Sum.elim p (Subtype.val ∘ label))).Faithful

private theorem repair_iff_matching (p : I → J) (E : Hidden p → Finset K) :
    EligibleRepair p E ↔ HallFeasible E := by
  classical
  constructor
  · rintro ⟨A, label, _, eligible, faithful⟩
    obtain ⟨e, he⟩ := supplementEmbedding p (Subtype.val ∘ label) faithful
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, fun j => ?_⟩
    have hj : label (e j) = j := Subtype.ext (he j)
    have member := eligible (e j)
    rw [hj] at member
    exact member
  · rintro ⟨f, injective, eligible⟩
    let e := Equiv.ofInjective f injective
    refine ⟨Set.range f, e.symm, e.symm.injective, fun a => ?_, ?_⟩
    · have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
      exact ha ▸ eligible (e.symm a)
    · exact (supplement_iff p _).2 fun j => ⟨e j, congrArg Subtype.val (e.symm_apply_apply j)⟩

theorem eligible_repair_iff_hall (p : I → J) [DecidableEq K] (E : Hidden p → Finset K) :
    EligibleRepair p E ↔ HallCondition E :=
  (repair_iff_matching p E).trans (hallFeasible_iff_hall E)

theorem external_repair_iff_deficiency (p : I → J) [Fintype (Hidden p)] [DecidableEq K]
    (E : Hidden p → Finset K) (k : ℕ) :
    (∃ extra : Hidden p → Finset (Fin k), EligibleRepair p (disjointUnionEligible E extra)) ↔
      hallDeficiency E ≤ k := by
  simpa only [repair_iff_matching] using exists_external_pool_iff_hallDeficiency_le E k

/-- Two hidden sites can each use their own instrument. Sharing one instrument
between them fails even though each individual eligibility set is inhabited. -/
theorem two_site_repair_witness :
    let p : Empty → Bool := Empty.elim
    EligibleRepair p (fun j => {j.val}) ∧
      ¬ EligibleRepair p (fun _ => {false}) := by
  intro p
  constructor
  · exact (repair_iff_matching p _).2 ⟨Subtype.val, Subtype.val_injective, fun _ => by simp⟩
  · intro repair
    obtain ⟨f, inj, eligible⟩ := (repair_iff_matching p _).1 repair
    let site (b : Bool) : Hidden p := ⟨b, fun ⟨i⟩ => i.val.elim⟩
    have onlyFalse (b : Bool) : f (site b) = false := Finset.mem_singleton.mp (eligible _)
    have equal := congrArg Subtype.val (inj ((onlyFalse false).trans (onlyFalse true).symm))
    exact Bool.false_ne_true equal

/-- With a single shared instrument, the two hidden sites require exactly one
additional instrument. The external instrument is used at the true site. -/
theorem two_site_external_threshold :
    let p : Empty → Bool := Empty.elim
    let E : Hidden p → Finset Bool := fun _ => {false}
    letI := Fintype.ofFinite (Hidden p)
    hallDeficiency E = 1 ∧ ∀ k : ℕ,
      (∃ extra : Hidden p → Finset (Fin k), EligibleRepair p (disjointUnionEligible E extra)) ↔
        1 ≤ k := by
  intro p E
  let _ := Fintype.ofFinite (Hidden p)
  have nonzero : hallDeficiency E ≠ 0 := by
    intro h
    exact two_site_repair_witness.2 ((eligible_repair_iff_hall p E).2
      ((hallDeficiency_eq_zero_iff_hall E).1 h))
  let assign (b : Bool) : Bool ⊕ Fin 1 := if b then Sum.inr 0 else Sum.inl false
  have inj : Function.Injective assign := by decide
  have one : hallDeficiency E ≤ 1 := by
    apply (external_repair_iff_deficiency p E 1).1
    refine ⟨fun _ => Finset.univ, (repair_iff_matching p _).2
      ⟨assign ∘ Subtype.val, inj.comp Subtype.val_injective, ?_⟩⟩
    intro j
    cases h : j.val <;> simp [assign, Function.comp_apply, h, disjointUnionEligible, E]
  have exactCost : hallDeficiency E = 1 := by omega
  exact ⟨exactCost, fun k => (external_repair_iff_deficiency p E k).trans (by rw [exactCost])⟩

end Repair

section Updating

variable {S : Type*} [Fintype S] {μ : Belief} {π : Experiment S} {τ : PosteriorLaw S}

def posteriorMovement (μ : Belief) (τ : PosteriorLaw S) : ℝ :=
  τ.expect (fun q => |q.val - μ.val|)

/-- The joint-mass equation prices each signal before summation, including
signals of zero mass and experiments at an endpoint prior. -/
theorem posteriorMovement_eq_channelTV (hi : Induces μ π τ) :
    posteriorMovement μ τ = 2 * μ.val * (1 - μ.val) * channelTV (π true) (π false) := by
  have factor : 0 ≤ μ.val * (1 - μ.val) := mul_nonneg μ.property.1 (sub_nonneg.mpr μ.property.2)
  calc
    posteriorMovement μ τ =
        ∑ s, (μ.val * (1 - μ.val)) * |(π true).mass s - (π false).mass s| := by
      apply Finset.sum_congr rfl
      intro s _
      have joint : τ.weights.mass s * ((τ.belief s).val - μ.val) =
          (μ.val * (1 - μ.val)) * ((π true).mass s - (π false).mass s) := by
        rw [mul_sub, (hi s).2, (hi s).1, signalMass]
        ring
      simpa only [abs_mul, abs_of_nonneg (τ.weights.nonneg s), abs_of_nonneg factor]
        using congrArg abs joint
    _ = _ := by rw [← Finset.mul_sum, channelTV]; ring

private theorem expect_zero_iff_support {v : Belief → ℝ} (τ : PosteriorLaw S)
    (hv : ∀ q, 0 ≤ v q) :
    τ.expect v = 0 ↔ ∀ s, 0 < τ.weights.mass s → v (τ.belief s) = 0 := by
  unfold PosteriorLaw.expect
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (τ.weights.nonneg s) (hv _))]
  constructor
  · intro h s hs
    exact (mul_eq_zero.mp (h s (Finset.mem_univ s))).resolve_left hs.ne'
  · intro h s _
    rcases (τ.weights.nonneg s).eq_or_lt with hz | hs
    · rw [← hz, zero_mul]
    · rw [h s hs, mul_zero]

private theorem variance_zero_iff_support :
    posteriorVariance μ τ = 0 ↔ ∀ s, 0 < τ.weights.mass s → τ.belief s = μ := by
  rw [posteriorVariance, expect_zero_iff_support τ (fun _ => sq_nonneg _)]
  simp [Subtype.ext_iff, sub_eq_zero]

theorem variance_zero_iff_channelTV (hi : Induces μ π τ) (hμ : 0 < μ.val ∧ μ.val < 1) :
    posteriorVariance μ τ = 0 ↔ channelTV (π true) (π false) = 0 := by
  have move : posteriorMovement μ τ = 0 ↔ ∀ s, 0 < τ.weights.mass s → τ.belief s = μ := by
    rw [posteriorMovement, expect_zero_iff_support τ (fun _ => abs_nonneg _)]
    simp [Subtype.ext_iff, sub_eq_zero]
  rw [variance_zero_iff_support, ← move, posteriorMovement_eq_channelTV hi]
  exact mul_eq_zero.trans (or_iff_right (ne_of_gt (mul_pos (mul_pos (by norm_num) hμ.1)
    (sub_pos.mpr hμ.2))))

private theorem movement_sq_le_variance (μ : Belief) (τ : PosteriorLaw S) :
    posteriorMovement μ τ ^ 2 ≤ posteriorVariance μ τ := by
  unfold posteriorMovement posteriorVariance PosteriorLaw.expect
  calc
    _ ≤ (∑ s, τ.weights.mass s) * ∑ s, τ.weights.mass s * ((τ.belief s).val - μ.val)^2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun s _ => τ.weights.nonneg s
      · exact fun s _ => mul_nonneg (τ.weights.nonneg s) (sq_nonneg _)
      · intro s _
        simp only [mul_pow, sq_abs]
        exact le_of_eq (by ring)
    _ = _ := by rw [τ.weights.total, one_mul]

open DDF.Economics.MechanismDesignAndIncentiveCompatibility (HighestBidRule)

theorem movement_prices_pigou_and_payment (hi : Induces μ π τ) (R : HighestBidRule Bool) (i : Bool) :
    posteriorMovement μ τ ^ 2 ≤ τ.expect cost - cost μ ∧
    posteriorMovement μ τ ^ 2 ≤ 2 * (τ.expect (pay R i) - pay R i μ) := by
  have h := persuasion_auction_pigou_variance_identity R i μ π τ hi
  have bound := movement_sq_le_variance μ τ
  unfold cost pay
  constructor <;> linarith only [bound, h.2.2.2.1, h.2.2.2.2.2.1]


open InteriorBosonicEPNIAndDirichletToNeumannInversion
open DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs

/-- Every prior and every induced law for this pair of signal rows have zero movement. -/
def NoPosteriorMovement (a b : Row S) : Prop :=
  ∀ (μ : Belief) (τ : PosteriorLaw S), Induces μ (fun state => if state then a else b) τ →
    posteriorMovement μ τ = 0

private theorem noMovement_of_tv_zero {a b : Row S} (h : channelTV a b = 0) :
    NoPosteriorMovement a b := by
  intro μ τ hi
  simpa [h] using posteriorMovement_eq_channelTV hi

theorem four_domain_zero_movement {Y : Type*} [Fintype Y] :
    (∀ K : Matrix (Fin 2) (Fin 2) ℝ → Row Y,
      NoPosteriorMovement (K (dtnMap (seriesNetwork 2 6 (by norm_num) (by norm_num))))
        (K (dtnMap (seriesNetwork 3 3 (by norm_num) (by norm_num))))) ∧
    (∀ {T O : Type} (obs : T → O) (latent : T → Prop) (x y : T),
      obs x = obs y → latent x → ¬ latent y → ∀ K : O → Row Y,
      NoPosteriorMovement (K (obs x)) (K (obs y)) ∧ ¬ ∃ f : O → Prop, ∀ s, f (obs s) ↔ latent s) ∧
    (∀ K : (List Bool → Bool) → Row Y,
      NoPosteriorMovement (K (alarmTrace (false, true))) (K (alarmTrace (true, true)))) ∧
    (∀ {X W M C R T : Type} [Fintype C] [Nonempty C] [Fintype T] [Nonempty T]
      (P : Protocol X W M C R T) (sim : X → C → T → Transcript M C R),
      PerfectZeroKnowledge P sim → ∀ (x : X) (w v : W), P.relation x w → P.relation x v →
      ∀ K : Transcript M C R → Row Y,
      NoPosteriorMovement (witnessChannel P x K w) (witnessChannel P x K v)) := by
  obtain ⟨net, split, alarm, zk, _⟩ := four_domain_channel_opacity (Y := Y)
  refine ⟨fun K => noMovement_of_tv_zero (net K), ?_, fun K => noMovement_of_tv_zero (alarm K), ?_⟩
  · intro T O obs latent x y h hx hy K
    obtain ⟨tv, undecodable⟩ := split obs latent x y h hx hy K
    exact ⟨noMovement_of_tv_zero tv, undecodable⟩
  · intro X W M C R T _ _ _ _ P sim h x w v hw hv K
    exact noMovement_of_tv_zero (zk P sim h x w v hw hv K)

/-- Bayes' rule tests the recalibration only on positive-mass signals. -/
private theorem recalibrated_iff_fixed_on_support (hi : Induces μ π τ) (f : Belief → Belief) :
    Induces μ π {τ with belief := f ∘ τ.belief} ↔
      ∀ s, 0 < τ.weights.mass s → Function.IsFixedPt f (τ.belief s) := by
  constructor
  · intro hj s hs
    apply Subtype.ext
    exact mul_left_cancel₀ hs.ne' ((hj s).2.trans (hi s).2.symm)
  · intro fixed s
    refine ⟨(hi s).1, ?_⟩
    change τ.weights.mass s * (f (τ.belief s)).val = _
    rw [← (hi s).2]
    rcases (τ.weights.nonneg s).eq_or_lt with hz | hs
    · rw [← hz, zero_mul, zero_mul]
    · rw [show f (τ.belief s) = τ.belief s from fixed s hs]

theorem contractive_recalibration_iff (hi : Induces μ π τ) {K : ℝ≥0} {f : Belief → Belief}
    (hf : ContractingWith K f) :
    Induces μ π {τ with belief := f ∘ τ.belief} ↔
      Function.IsFixedPt f μ ∧ posteriorVariance μ τ = 0 := by
  rw [recalibrated_iff_fixed_on_support hi, variance_zero_iff_support]
  constructor
  · intro fixed
    let z := hf.fixedPoint f
    have hz : Function.IsFixedPt f z := hf.fixedPoint_isFixedPt
    have same s (hs : 0 < τ.weights.mass s) : τ.belief s = z :=
      hf.fixedPoint_unique' (fixed s hs) hz
    have mean : τ.mean = z.val := calc
      τ.mean = ∑ s, τ.weights.mass s * z.val := by
        apply Finset.sum_congr rfl
        intro s _
        rcases (τ.weights.nonneg s).eq_or_lt with h | h
        · simp [← h]
        · rw [same s h]
      _ = z.val := by rw [← Finset.sum_mul, τ.weights.total, one_mul]
    have prior : μ = z := Subtype.ext
      (((bayes_plausible_iff_signal_exists μ τ).2 ⟨π, hi⟩).symm.trans mean)
    exact ⟨prior ▸ hz, fun s hs => (same s hs).trans prior.symm⟩
  · rintro ⟨fixed, same⟩ s hs
    exact same s hs ▸ fixed

theorem contractive_recalibration_iff_channelTV (hi : Induces μ π τ) {K : ℝ≥0}
    {f : Belief → Belief} (hf : ContractingWith K f) (hμ : 0 < μ.val ∧ μ.val < 1) :
    Induces μ π {τ with belief := f ∘ τ.belief} ↔
      Function.IsFixedPt f μ ∧ channelTV (π true) (π false) = 0 := by
  rw [contractive_recalibration_iff hi hf, variance_zero_iff_channelTV hi hμ]

theorem monotone_full_disclosure_counterexample :
    Monotone unitPressure ∧ Function.IsFixedPt unitPressure 0 ∧ Function.IsFixedPt unitPressure 1 ∧
    (∀ x n, 2 ≤ n → Function.minimalPeriod unitPressure x ≠ n) ∧
    ∀ μ : Belief, 0 < μ.val → μ.val < 1 →
      Induces μ fullDisclosure
        {fullDisclosureLaw μ with belief := unitPressure ∘ (fullDisclosureLaw μ).belief} ∧
      posteriorVariance μ (fullDisclosureLaw μ) = μ.val * (1 - μ.val) ∧
      0 < posteriorVariance μ (fullDisclosureLaw μ) := by
  obtain ⟨_, hz, ho, _, periods⟩ := ordered_trap_regimes.2
  refine ⟨?_, hz, ho, periods, ?_⟩
  · intro x y h
    change x.val + 1/4*x.val*(1-x.val) ≤ y.val + 1/4*y.val*(1-y.val)
    have coeff : 0 ≤ 1 + (1-y.val-x.val)/4 := by linarith [x.property.2, y.property.2]
    nlinarith [mul_nonneg coeff (sub_nonneg.mpr (show x.val ≤ y.val from h))]
  · intro μ h₀ h₁
    have var : posteriorVariance μ (fullDisclosureLaw μ) = μ.val * (1 - μ.val) := by
      unfold posteriorVariance PosteriorLaw.expect fullDisclosureLaw binaryLaw binaryRow
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    refine ⟨(recalibrated_iff_fixed_on_support (fullDisclosure_induces μ) _).2 ?_, var, ?_⟩
    · intro s _
      cases s
      · exact hz
      · exact ho
    · rw [var]
      exact mul_pos h₀ (sub_pos.mpr h₁)

end Updating

section Solvency

open GridPhaseSynchronizationAndFaultCurrent DDF.Economics.DebtUsuryAndJubileeResetDynamics

private theorem redeem_le_cash_ceiling (cash : ℝ) (β : ℝ≥0) (hb : β < 1)
    {g : ℝ} (hg : 0 ≤ g) (V θ : ℝ) :
    redeem cash β hb g V θ ≤ cash / (1 - (β : ℝ)) := by
  rw [redeem_eq]
  exact div_le_div_of_nonneg_right (sub_le_self _ (faultPower_nonneg hg V θ V 0))
    (sub_nonneg.mpr (show (β : ℝ) ≤ 1 from hb.le))

theorem positive_interest_defeats_redemption (cash V : ℝ) {g r : ℝ} (hg : 0 ≤ g)
    (β : ℝ≥0) (hb : β < 1) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℕ → ℝ, (∀ j, p j ≤ stock j) →
      ∀ θ : ℝ, redeem cash β hb g V θ < debt r 170 p n := by
  have slope : 0 < r * (70/11) := mul_pos hr (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt ((cash / (1 - (β : ℝ)) - 70/11) / (r * (70/11)))
  refine ⟨N, fun n hn p cap θ => ?_⟩
  have cross := (div_lt_iff₀ slope).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact (redeem_le_cash_ceiling cash β hb hg V θ).trans_lt
    (lt_of_lt_of_le (by linarith only [cross]) (pulse_funded_debt_floor hr.le p cap n))

/-- At half discount and ten percent interest, the common debt floor exceeds
the redemption ceiling of twenty from period twenty-two onward. -/
theorem numeric_redemption_witness (n : ℕ) (hn : 22 ≤ n) (p : ℕ → ℝ)
    (cap : ∀ j, p j ≤ stock j) (θ : ℝ) :
    redeem 10 (1/2) (by norm_num) 1 3 θ < debt (1/10) 170 p n := by
  have ceiling := redeem_le_cash_ceiling 10 (1/2) (by norm_num) (g := 1) (by norm_num) 3 θ
  have floor := pulse_funded_debt_floor (r := 1/10) (by norm_num) p cap n
  norm_num at ceiling
  have hn' : (22 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Solvency

/-- Four labels cannot distinguish twelve tags. This cardinality statement
makes no assumption about the semantics of the tags. -/
theorem twelve_tags_collide (f : Fin 12 → Fin 4) :
    ∃ a b, a ≠ b ∧ f a = f b := by
  by_contra! h
  have inj : Function.Injective f := fun {a b} eq => by
    by_contra ne
    exact h a b ne eq
  simpa using Fintype.card_le_of_injective f inj


abbrev CrossLayerTransfer := ConstraintTransfer

def wave6CrossGeneratorTransfers : List CrossLayerTransfer :=
  [ { bridgeId := "XFER.W6META.REPAIR"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.Foundations.NonFungibleMatchingAndPhase.exists_external_pool_iff_hallDeficiency_le).toString
      targetConsequenceName := (``external_repair_iff_deficiency).toString
      kind := .prices
      eliminates := ["Faithful repair with fewer extra instruments than the Hall deficiency"]
      pricesOrShapes := "The deficiency is the least sufficient external pool size."
      leavesOpen := "Which eligible instrument observes each hidden site."
      regime := "Finite hidden sites with freely assigned external eligibility." },
    { bridgeId := "XFER.W6META.MOVEMENT"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance.persuasion_auction_pigou_variance_identity).toString
      targetConsequenceName := (``movement_prices_pigou_and_payment).toString
      kind := .prices
      eliminates := ["A Pigou cost increase below squared posterior movement"]
      pricesOrShapes := "Squared movement also lower bounds twice the increase in second payment."
      leavesOpen := "How the signal rows distribute mass among labels."
      regime := "A finite induced posterior law over two states." },
    { bridgeId := "XFER.W6META.RECALIBRATION"
      sourceNode := .r4_regulatoryTarget
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``contractive_recalibration_iff).toString
      targetConsequenceName := (``contractive_recalibration_iff_channelTV).toString
      kind := .shapes
      eliminates := ["Preserving an informative interior-prior experiment under strict contraction"]
      pricesOrShapes := "Preservation requires a fixed prior and identical state-conditional rows."
      leavesOpen := "Beliefs on unused signal labels."
      regime := "Strictly contractive belief updates at an interior prior." },
    { bridgeId := "XFER.W6META.ORDER"
      sourceNode := .r4_regulatoryTarget
      targetNode := .informationalQuantumSubstrate
      sourceLawName := (``ordered_trap_regimes).toString
      targetConsequenceName := (``monotone_full_disclosure_counterexample).toString
      kind := .leavesOpen
      eliminates := ["Deducing zero variance from absence of nontrivial cycles"]
      pricesOrShapes := "The pressure map fixes both full-disclosure posteriors."
      leavesOpen := "Positive posterior variance under monotone recalibration."
      regime := "Full disclosure at an interior prior." },
    { bridgeId := "XFER.W6META.INTEREST"
      sourceNode := .r5_developmentalEndpoint
      targetNode := .r6_organismicGoal
      sourceLawName := (``pulse_funded_debt_floor).toString
      targetConsequenceName := (``positive_interest_defeats_redemption).toString
      kind := .forbids
      eliminates := ["Eventual debt coverage by choosing a favorable phase or payment stream"]
      pricesOrShapes := "Positive interest grows the debt floor beyond the discounted cash ceiling."
      leavesOpen := "Whether an earlier horizon permits redemption."
      regime := "Stock-limited payments, nonnegative fault conductance and positive interest." } ]

theorem wave6CrossGeneratorTransfers_verified :
    (wave6CrossGeneratorTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave6CrossGeneratorTransfers.length = 5 ∧
    (∀ t ∈ wave6CrossGeneratorTransfers, t.bridgeId.toList.take 12 = "XFER.W6META.".toList) ∧
    ∀ k : TransferKind, (wave6CrossGeneratorTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

theorem wave6_cross_generator_couplings_master :
    (type_of% @eligible_repair_iff_hall) ∧
    (type_of% @external_repair_iff_deficiency) ∧
    (type_of% @two_site_repair_witness) ∧
    (type_of% @two_site_external_threshold) ∧
    (type_of% @posteriorMovement_eq_channelTV) ∧
    (type_of% @variance_zero_iff_channelTV) ∧
    (type_of% @movement_prices_pigou_and_payment) ∧
    (type_of% @four_domain_zero_movement) ∧
    (type_of% @contractive_recalibration_iff) ∧
    (type_of% @contractive_recalibration_iff_channelTV) ∧
    (type_of% @monotone_full_disclosure_counterexample) ∧
    (type_of% @positive_interest_defeats_redemption) ∧
    (type_of% @numeric_redemption_witness) ∧
    (type_of% @twelve_tags_collide) ∧
    (type_of% @wave6CrossGeneratorTransfers_verified) :=
  ⟨@eligible_repair_iff_hall,
    @external_repair_iff_deficiency,
    @two_site_repair_witness,
    @two_site_external_threshold,
    @posteriorMovement_eq_channelTV,
    @variance_zero_iff_channelTV,
    @movement_prices_pigou_and_payment,
    @four_domain_zero_movement,
    @contractive_recalibration_iff,
    @contractive_recalibration_iff_channelTV,
    @monotone_full_disclosure_counterexample,
    @positive_interest_defeats_redemption,
    @numeric_redemption_witness,
    @twelve_tags_collide,
    @wave6CrossGeneratorTransfers_verified⟩

end
end DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings

open Lean DDF.UnifiedReality.CrossLayerSpine.CrossGeneratorCouplings in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for dep in ← collectAxioms ``wave6_cross_generator_couplings_master do
    unless allowed.contains dep do
      throwError "Unexpected dependency {dep} in the cross-generator master theorem"

