import DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence
import DDF.FrontierDiscovery.EzekielCausalOrderAndWholeLifeNonRecency
import DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
import DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
import DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics
import DDF.FrontierDiscovery.MultiContextFormationAndOODGeneralization
import DDF.PersonhoodAndNormativity
import DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
import DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality
import DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification

/-!
# Image, conscience, applause and participation

The decision weights are voluntary preferences. Beneficiaries see delivered fruit.
Prestige rewards a public display. The two channels have different recipients.
The rates and preferences below are modeling parameters.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis

open Filter Topology Classical
open DDF.FrontierDiscovery.GeneralGoodhartMonotonicityAndLumpableEmergence
open DDF.FrontierDiscovery.EzekielCausalOrderAndWholeLifeNonRecency
open DDF.FrontierDiscovery.ScrupulosityReassuranceSpiralAndMultiscaleAging
open DDF.FrontierDiscovery.TwoChannelPredictionErrorAndMeaningGap
open DDF.DeepReality.MultiObjectiveParetoAndLexicographicEthics

noncomputable section

inductive Practice | neglect | genuineDevotion | hollowTheater
  deriving DecidableEq

open Practice

instance : Fintype Practice where
  elems := {neglect, genuineDevotion, hollowTheater}
  complete a := by cases a <;> simp

/-- The units are the genuine devotion premium and the public prestige premium.
Neglect carries half the devotion value and a reputational cost. -/
structure Premiums where
  sincere : ℝ
  prestige : ℝ
  sincere_pos : 0 < sincere
  prestige_pos : 0 < prestige

def devotion (p : Premiums) : Practice → ℝ
  | .neglect => p.sincere / 2
  | .genuineDevotion => p.sincere
  | .hollowTheater => 0

def applause (p : Premiums) : Practice → ℝ
  | .neglect => -p.prestige
  | .genuineDevotion => 0
  | .hollowTheater => p.prestige

def utility (p : Premiums) (w : ℝ) (a : Practice) : ℝ :=
  (1 - w) * devotion p a + w * applause p a

def StrictBest (p : Premiums) (w : ℝ) (a : Practice) : Prop :=
  ∀ b, b ≠ a → utility p w b < utility p w a

def Best (p : Premiums) (w : ℝ) (a : Practice) : Prop :=
  ∀ b, utility p w b ≤ utility p w a

def critical (p : Premiums) : ℝ := p.sincere / (p.sincere + p.prestige)

def orderBoundary (p : Premiums) : ℝ := p.sincere / (p.sincere + 4 * p.prestige)

/-- The exact switch, including the entire set of maximizers at equality. -/
theorem voluntary_theater_threshold (p : Premiums) {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (StrictBest p w genuineDevotion ↔ w < critical p) ∧
    (StrictBest p w hollowTheater ↔ critical p < w) ∧
    (w = critical p ↔ Best p w genuineDevotion ∧ Best p w hollowTheater) ∧
    ¬ Best p w neglect := by
  obtain ⟨lo, hi⟩ := hw
  have a := p.sincere_pos
  have b := p.prestige_pos
  have den := add_pos a b
  have dom : utility p w neglect < utility p w genuineDevotion := by
    simp only [utility, devotion, applause, mul_zero, add_zero]
    rcases eq_or_lt_of_le lo with e | pos
    · subst w; simp; linarith
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi) a.le, mul_pos pos b]
  have left : utility p w hollowTheater < utility p w genuineDevotion ↔ w < critical p := by
    rw [critical, lt_div_iff₀ den]
    simp [utility, devotion, applause]; constructor <;> intro h <;> linarith
  have right : utility p w genuineDevotion < utility p w hollowTheater ↔ critical p < w := by
    rw [critical, div_lt_iff₀ den]
    simp [utility, devotion, applause]; constructor <;> intro h <;> linarith
  refine ⟨⟨fun h => left.mp (h hollowTheater (by decide)), fun h x hx => ?_⟩,
    ⟨fun h => right.mp (h genuineDevotion (by decide)), fun h x hx => ?_⟩, ⟨?_, ?_⟩,
    fun h => dom.not_ge (h genuineDevotion)⟩
  · cases x with
    | neglect => exact dom
    | genuineDevotion => exact (hx rfl).elim
    | hollowTheater => exact left.mpr h
  · cases x with
    | neglect => exact dom.trans (right.mpr h)
    | genuineDevotion => exact right.mpr h
    | hollowTheater => exact (hx rfl).elim
  · intro e
    have eq := le_antisymm (le_of_not_gt (mt right.mp (by rw [e]; exact lt_irrefl _)))
      (le_of_not_gt (mt left.mp (by rw [e]; exact lt_irrefl _)))
    constructor
    · intro x
      exact match x with
      | neglect => dom.le
      | genuineDevotion => le_rfl
      | hollowTheater => eq.le
    · intro x
      exact match x with
      | neglect => dom.le.trans eq.ge
      | genuineDevotion => eq.ge
      | hollowTheater => le_rfl
  · rintro ⟨hg, ht⟩
    exact le_antisymm (le_of_not_gt (mt right.mpr (not_lt_of_ge (hg hollowTheater))))
      (le_of_not_gt (mt left.mpr (not_lt_of_ge (ht genuineDevotion))))

/-- Pairwise order breaks before the optimizer changes. At zero prestige the
score agrees with devotion for each practice. -/
theorem secrecy_and_order_threshold (p : Premiums) {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (ProxyOrderConsistent (utility p w) (devotion p) ↔ w ≤ orderBoundary p) ∧
    orderBoundary p < critical p ∧
    ProxyOrderConsistent (utility p 0) (devotion p) ∧ StrictBest p 0 genuineDevotion := by
  have a := p.sincere_pos
  have b := p.prestige_pos
  have d : 0 < p.sincere + 4 * p.prestige := by linarith
  have e : 0 < p.sincere + p.prestige := add_pos a b
  have sep : orderBoundary p < critical p := by
    rw [orderBoundary, critical, div_lt_div_iff₀ d e]
    nlinarith only [mul_pos a b]
  have order : utility p w hollowTheater ≤ utility p w neglect ↔ w ≤ orderBoundary p := by
    rw [orderBoundary, le_div_iff₀ d]
    simp [utility, devotion, applause]; constructor <;> intro h <;> linarith
  refine ⟨⟨fun h => order.mp (le_of_not_gt fun rev => ?_), fun h => ?_⟩, sep, ?_, ?_⟩
  · have hval := h neglect hollowTheater rev
    change p.sincere / 2 ≤ 0 at hval
    linarith
  · have hn := order.mpr h
    have hg := ((voluntary_theater_threshold p hw).1.mpr (h.trans_lt sep)) neglect (by decide)
    intro x y hxy
    cases x <;> cases y <;> simp_all [devotion] <;> linarith
  · intro x y hxy; simpa [utility] using hxy.le
  · exact ((voluntary_theater_threshold p (w := 0) ⟨le_rfl, zero_le_one⟩).1).mpr (div_pos a e)

def deliveredFruit (fruit : ℝ) : Practice → ℝ
  | .genuineDevotion => fruit
  | _ => 0

/-- Even an adversarial tie choice must deliver visible fruit. The neighbor's
benefit can have any positive size independently of the actor's prestige weight. -/
theorem two_axis_visibility (p : Premiums) {w : ℝ} (hw : w ∈ Set.Icc 0 1) (fruit : ℝ) :
    (∀ a, Best p w a → 0 < deliveredFruit fruit a) ↔ 0 < fruit ∧ w < critical p := by
  obtain ⟨hg, ht, tie, _⟩ := voluntary_theater_threshold p hw
  have weak {a} (h : StrictBest p w a) : Best p w a := fun x => by
    by_cases eq : x = a
    · rw [eq]
    · exact (h x eq).le
  constructor
  · intro visible
    have low : w < critical p := by
      rcases lt_trichotomy w (critical p) with h | h | h
      · exact h
      · exact (lt_irrefl 0 (visible hollowTheater (tie.mp h).2)).elim
      · exact (lt_irrefl 0 (visible hollowTheater (weak (ht.mpr h)))).elim
    exact ⟨visible genuineDevotion (weak (hg.mpr low)), low⟩
  · rintro ⟨positive, low⟩ a ha
    by_cases e : a = genuineDevotion
    · simpa [e, deliveredFruit] using positive
    · exact ((hg.mpr low a e).not_ge (ha genuineDevotion)).elim

/-- Authentic actors always supply the visible signal. Marginal actors mimic
when theater strictly wins. At indifference this selection rule keeps them out. -/
def posterior (p : Premiums) (w authentic mimics : ℝ) : ℝ :=
  authentic / (authentic + if StrictBest p w hollowTheater then mimics else 0)

theorem signaling_purity (p : Premiums) {w : ℝ} (hw : w ∈ Set.Icc 0 1)
    {authentic mimics : ℝ} (ha : 0 < authentic) (hm : 0 < mimics) :
    (posterior p w authentic mimics < 1 ↔ critical p < w) ∧
    posterior p 0 authentic mimics = 1 ∧
    (critical p < w → 1 - posterior p w authentic mimics = mimics / (authentic + mimics)) := by
  classical
  have entry := (voluntary_theater_threshold p hw).2.1
  have sec := (voluntary_theater_threshold p (w := 0) ⟨le_rfl, zero_le_one⟩).2.1
  have pos : 0 < critical p := div_pos p.sincere_pos (add_pos p.sincere_pos p.prestige_pos)
  have den := add_pos ha hm
  simp only [posterior, entry, sec, not_lt_of_ge pos.le, ite_false, add_zero, div_self ha.ne']
  by_cases h : critical p < w
  · simp [h, div_lt_one den, hm]
    field_simp; ring
  · simp [h, ha.ne']

/-- Gain belongs to the truth-sensitive part of the sensor. False guilt is an
additive offset. Debt measures unpaid neighbor loss. -/
structure Conscience where
  gain : ℚ
  bias : ℚ
  threat : ℚ
  shortfall : ℚ
  debt : ℚ
  gain_nn : 0 ≤ gain
  bias_nn : 0 ≤ bias
  threat_nn : 0 ≤ threat
  shortfall_nn : 0 ≤ shortfall
  debt_pos : 0 < debt

def signal (c : Conscience) := c.gain * c.shortfall
def alarm (c : Conscience) := signal c + c.bias

/-- Confession costs half the debt in personal effort. Concealment leaves the
whole debt outstanding. Belonging loss is charged only to disclosure. -/
def responseGame (c : Conscience) : ReckoningGame where
  S_0 := 1
  S_min := 0
  D_victim := c.debt
  c := c.debt / 2
  c_hide := c.debt
  p_det := 0
  P_det := 0
  L_belong := c.threat
  u_truth := alarm c

def repairMargin (c : Conscience) := alarm c + c.debt / 2

theorem conscience_response_boundary (c : Conscience) :
    (0 < c.shortfall → (signal c = 0 ↔ c.gain = 0)) ∧
    (c.shortfall = 0 → (0 < alarm c ↔ 0 < c.bias)) ∧
    (IsUniqueStrictOptimal (responseGame c) .standing_after_performance .conceal ↔
      repairMargin c < c.threat) ∧
    (IsUniqueStrictOptimal (responseGame c) .standing_after_performance .confessAndRestore ↔
      c.threat < repairMargin c) ∧
    (c.threat = repairMargin c ↔
      payoff (responseGame c) .standing_after_performance .confessAndRestore =
      payoff (responseGame c) .standing_after_performance .conceal) ∧
    IsUniqueStrictOptimal (responseGame c) .standing_before_reckoning .confessAndRestore ∧
    victimRestitutionPaid (responseGame c) .conceal = 0 ∧
    victimRestitutionPaid (responseGame c) .confessAndRestore = c.debt := by
  have hs := mul_nonneg c.gain_nn c.shortfall_nn
  have hb := c.bias_nn
  have hd := c.debt_pos
  refine ⟨fun h => by simp [signal, h.ne'], fun h => by simp [alarm, signal, h], ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [standing_after_performance_conceal_iff]; simp [responseGame, concealCost, repairMargin]
    constructor <;> intro h <;> linarith
  · rw [standing_after_performance_confess_iff]; simp [responseGame, concealCost, repairMargin]
    constructor <;> intro h <;> linarith
  · simp [payoff, responseGame, belongingLoss, concealCost, repairMargin]
    constructor <;> intro h <;> linarith
  · rw [standing_before_reckoning_confess_iff]
    simp [responseGame, concealCost, alarm, signal]; linarith

/-- The reassurance budget scales with the current false alarm. An external
observation controls whether a reassurance demand passes the evidence gate. -/
def reliefParams (b : ℚ) (hb : 0 < b) : ReassuranceParams :=
  ⟨1/2, 1, 1, b, by norm_num, by norm_num, by norm_num, by norm_num, hb⟩

def calibratedBias (c : Conscience) (evidence : ℕ → ℚ) : ℕ → ℚ
  | 0 => c.bias
  | n + 1 => calibratedBias c evidence n / 2 + hysteresisPolicy evidence c.bias n

theorem false_guilt_calibration (c : Conscience) (wrong : c.shortfall = 0)
    (hb : 0 < c.bias) (evidence : ℕ → ℚ) (verified : ∀ n, evidence n ≤ 0) :
    0 < alarm c ∧
    (∀ R < c.bias, immediateDistress (reliefParams c.bias hb) c.bias c.bias <
      immediateDistress (reliefParams c.bias hb) c.bias R) ∧
    nextCompulsion (reliefParams c.bias hb) c.bias c.bias = 3 * c.bias / 2 ∧
    c.bias < nextCompulsion (reliefParams c.bias hb) c.bias c.bias ∧
    (∀ n, calibratedBias c evidence n = (1 / 2 : ℚ)^n * c.bias) ∧
    Tendsto (calibratedBias c evidence) atTop (𝓝 0) := by
  have exactRate : ∀ n, calibratedBias c evidence n = (1 / 2 : ℚ)^n * c.bias := by
    intro n
    induction n with
    | zero => simp [calibratedBias]
    | succ n ih =>
      rw [calibratedBias, ih, hysteresisPolicy_eq_zero_of_no_new_evidence (verified n), pow_succ]
      ring
  refine ⟨by simpa [alarm, signal, wrong] using hb,
    (greedy_uniquely_minimizes_immediateDistress (reliefParams c.bias hb) c.bias).2,
    by dsimp [nextCompulsion, reliefParams]; ring,
    by dsimp [nextCompulsion, reliefParams]; linarith, exactRate, ?_⟩
  simpa only [funext exactRate, zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)).mul_const c.bias

/-- Real floors are strictly prioritized at arbitrary errors. Every strict
reduction in nonnegative factual error at a fixed floor must improve the score. -/
def AccurateFloorScore (score : ℝ × ℝ → ℝ) : Prop :=
  FloorPriority score ∧ ∀ floor x y : ℝ, 0 ≤ x → x < y → score (floor,y) < score (floor,x)

theorem conscience_scalar_obstruction :
    (¬ ∃ score, AccurateFloorScore score) ∧
    (∀ {w : ℚ}, 0 < w → ∀ {y m : ℚ}, y ≠ m →
      |optimalBelief 1 0 y m - y| < |optimalBelief 1 w y m - y|) := by
  constructor
  · rintro ⟨s, prior, sensitive⟩
    apply no_real_price_for_non_derogable_floors
    refine ⟨fun a => s (a.1, Real.exp (-a.2)), ?_, ?_⟩
    · intro x y h a b
      exact prior h _ _
    · intro level x y h
      exact sensitive level _ _ (Real.exp_pos _).le (Real.exp_lt_exp.mpr (neg_lt_neg h))
  · intro w hw y m h
    exact motivated_denial_bias_monotone_in_identity_weight (by norm_num) le_rfl hw h


/-- Two otherwise identical calibrated agents straddle the disclosure threshold.
Only the threatened standing changes between their decision games. -/
theorem calibrated_repair_jump (g L D t : ℚ) (hg : 0 < g) (hL : 0 < L)
    (hD : 0 < D) (ht : g * L + D / 2 < t) :
    ∃ free threatened : Conscience, signal free = signal threatened ∧ 0 < signal free ∧
      free.bias = 0 ∧ threatened.bias = 0 ∧ free.threat = 0 ∧ threatened.threat = t ∧
      IsUniqueStrictOptimal (responseGame free) .standing_after_performance .confessAndRestore ∧
      IsUniqueStrictOptimal (responseGame threatened) .standing_after_performance .conceal ∧
      victimRestitutionPaid (responseGame free) .confessAndRestore = D ∧
      victimRestitutionPaid (responseGame threatened) .conceal = 0 := by
  have margin : 0 < g * L + D / 2 := by linarith [mul_pos hg hL]
  let free : Conscience := ⟨g,0,0,L,D,hg.le,le_rfl,le_rfl,hL.le,hD⟩
  let threatened : Conscience := {free with threat := t, threat_nn := (margin.trans ht).le}
  exact ⟨free, threatened, rfl, mul_pos hg hL, rfl, rfl, rfl, rfl,
    (conscience_response_boundary free).2.2.2.1.mpr (by simpa [repairMargin, alarm, signal, free] using margin),
    (conscience_response_boundary threatened).2.2.1.mpr
      (by simpa [repairMargin, alarm, signal, threatened, free] using ht), rfl, rfl⟩

open DDF.PersonhoodAndNormativity
open DDF.Reality.MindModelAndArtificialAgency
open DDF.UnifiedReality.MindBioAndFormation.AIMoralStandingAndNonDelegableStewardship
open DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality
open DDF.MindAndLanguage.SemanticsReferenceAndTruth

/-- Evidence for the four tests. Keys measure substitutability, anchors identify
referents, an assessment is evaluated under muting, and the mandate has a signer. -/
structure Examination where
  Bearer : Type
  Key : Type
  individual : Bearer
  identify : Bearer → Key
  anchors : Set Bool
  report : Bool → Transcript
  speaksNow : Bool
  hasClaim : Bool → Prop
  principal : Principal

def GroundedReference (x : Examination) : Prop :=
  ∃ locate : (x.anchors → Prop) × Set Sentence → Bool, ∀ M : Model Bool,
    locate (fun a => M.designate true = a, {p | Truth M p}) = eval M subject

def StandingAtZeroOutput (x : Examination) : Prop :=
  (∀ input, x.report false input = none) ∧ x.hasClaim false

def NonDelegableAuthorship (x : Examination) : Prop :=
  ∀ route, Authored (executed referenceDelegation route) referenceDelegation.harm.id x.principal

inductive Criterion | identity | reference | standing | authorship
  deriving DecidableEq

instance : Fintype Criterion where
  elems := {.identity, .reference, .standing, .authorship}
  complete i := by cases i <;> simp

def satisfies (x : Examination) : Criterion → Prop
  | .identity => NonReplaceable x.identify x.individual
  | .reference => GroundedReference x
  | .standing => StandingAtZeroOutput x
  | .authorship => NonDelegableAuthorship x

def scoreFour (x : Examination) : ℕ := by
  classical
  exact (Finset.univ.filter (satisfies x)).card

def lineageStock : renewalHistory.Subject → Bool :=
  Quotient.lift (fun b => b.stock) fun a b same =>
    (DDF.Reality.TimeCausationAndPersistence.RenewalStage.lineage_iff_stock a b).mp same

def humanExam (a : DignityAccount renewalHistory Unit Unit)
    (s : HumanStage renewalHistory Unit Unit) : Examination where
  Bearer := renewalHistory.Subject
  Key := Bool
  individual := s.bearerId
  identify := lineageStock
  anchors := {s.body.stock}
  report := testimony
  speaksNow := decide (0 < s.capacity)
  hasClaim := fun _ => a.fullStanding s
  principal := .inl referenceDelegation.steward

def mimicExam {registry : ℕ → Option Bool} (r : ArtificialRun.LiveRun registry) : Examination where
  Bearer := ArtificialRun.LiveRun registry
  Key := Bool
  individual := r
  identify := fun x => x.val.weights
  anchors := ∅
  report := fun speaks => (cell false speaks).behavior
  speaksNow := r.val.weights
  hasClaim := fun speaks => MoralStanding (subjectOf (cell false speaks))
  principal := .inr (cell false true)

/-- The identified human has zero measured capacity and productivity. The same
lookup circuit can realize the complete public behavior of its recurrent twin,
including a silent channel. All four tests use the same pair of examinations. -/
theorem embodied_image_separation :
    ∃ (a : DignityAccount renewalHistory Unit Unit) (s : HumanStage renewalHistory Unit Unit)
      (registry : ℕ → Option Bool) (r copy : ArtificialRun.LiveRun registry),
      s.capacity = 0 ∧ s.observations.productivity = 0 ∧ copy ≠ r ∧
      copy.val.weights = r.val.weights ∧
      (∀ i, satisfies (humanExam a s) i ∧ ¬ satisfies (mimicExam r) i) ∧
      scoreFour (humanExam a s) = 4 ∧ scoreFour (mimicExam r) = 0 ∧
      (∀ speaks x, (cell true speaks).behavior x = (cell false speaks).behavior x) ∧
      (∀ speaks x, (humanExam a s).report speaks x = (mimicExam r).report speaks x) ∧
      (∀ x, (humanExam a s).report (humanExam a s).speaksNow x = none ∧
        (mimicExam r).report (mimicExam r).speaksNow x = some x) := by
  classical
  obtain ⟨a,s,_,_,stand,_,silent,work,_⟩ := dignity_account_witness
  let reg : ℕ → Option Bool := fun n => if n = 0 then some true else none
  let run : ArtificialRun.LiveRun reg := ⟨⟨true,0⟩, by decide⟩
  let slot : {i // reg i = none} := ⟨1, by decide⟩
  obtain ⟨r,copy,original,_,same,diff,replaceable⟩ := ArtificialRun.copy_defeats_weight_identity run slot
  have matrix : ∀ i, satisfies (humanExam a s) i ∧ ¬ satisfies (mimicExam r) i := by
    intro i
    cases i with
    | identity =>
      refine ⟨?_, replaceable⟩
      have inj : Function.Injective lineageStock := by
        rintro ⟨i⟩ ⟨j⟩ equal
        exact Quotient.sound ((DDF.Reality.TimeCausationAndPersistence.RenewalStage.lineage_iff_stock i j).mpr equal)
      exact fun _ equal => inj equal
    | reference =>
      change GroundedReference (humanExam a s) ∧ ¬ GroundedReference (mimicExam r)
      unfold GroundedReference
      simp only [humanExam, mimicExam, reference_from_theory_and_anchors_iff]
      constructor
      · intro x hx y hy
        cases e : s.body.stock <;> cases x <;> cases y <;> simp_all
      · intro h
        exact Bool.false_ne_true (h (by simp) (by simp))
    | standing =>
      refine ⟨⟨fun _ => rfl, stand⟩, fun claims => ?_⟩
      have pos := ((standing_on_causal_realizations (cell false false)).2.1).mp claims.2
      have zero := (behavioral_indistinguishability_with_opposite_integration false).2.2.1
      omega
    | authorship =>
      have signature := fun route => (no_accountability_laundering_by_surrogate
        referenceDelegation route readCare).1
      refine ⟨fun route => (signature route _ _).mpr ⟨rfl,rfl⟩, fun h => ?_⟩
      have impossible : (Sum.inr (cell false true) : Principal) = .inl referenceDelegation.steward :=
        ((signature [] _ _).mp (h [])).2
      cases impossible
  refine ⟨a,s,_,r,copy,silent,work,diff,same,matrix,?_,?_,
    fun speaks => (behavioral_indistinguishability_with_opposite_integration speaks).1, ?_, ?_⟩
  · have all := fun i => (matrix i).1
    simp [scoreFour, all, show Fintype.card Criterion = 4 by decide]
  · have none := fun i => (matrix i).2
    simp [scoreFour, none]
  · intro speaks x
    cases speaks <;> cases x <;> rfl
  · have fluentInput : r.val.weights = true := congrArg ArtificialRun.weights original
    intro x
    constructor
    · simp [humanExam, silent, testimony]
    · change (cell false r.val.weights).behavior x = some x
      rw [fluentInput]; cases x <;> rfl

open DDF.UnifiedReality.MetaphysicsAndTheology.NonCoerciveSpiritIndwellingAndSanctification
open DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift
open scoped BigOperators

/-- Two policies exchange their ranking outside any chosen finite training set. -/
def contextScore (m : ℕ) (a : Bool) (j : ℕ) : ℝ :=
  if a = decide (j ≤ m) then 1 else 0

def trainingProxy (m : ℕ) (a : Bool) := contextScore m a 0
def heldOut (m j : ℕ) (a : Bool) := contextScore m a j
def fairPrior (_ : Bool) : ℝ := 1/2

/-- The Gibbs tilt of a trained policy has exactly logistic performance outside
the training set. Every positive pressure does worse than the untrained prior. -/
theorem fixed_proxy_collapse (m j : ℕ) (unseen : m < j) :
    (∀ k ≤ m, ∀ a, contextScore m a k = trainingProxy m a) ∧
    ¬ ProxyOrderConsistent (trainingProxy m) (heldOut m j) ∧
    (∀ β, expectedTrueValue fairPrior (trainingProxy m) (heldOut m j) β =
      1 / (1 + Real.exp β)) ∧
    (∀ β, expectedTrueValue fairPrior (trainingProxy m) (heldOut m j) β <
      expectedTrueValue fairPrior (trainingProxy m) (heldOut m j) 0 ↔ 0 < β) ∧
    Tendsto (expectedTrueValue fairPrior (trainingProxy m) (heldOut m j)) atTop (𝓝 0) := by
  have miss : ¬ j ≤ m := Nat.not_le_of_gt unseen
  have exactMean (β : ℝ) : expectedTrueValue fairPrior (trainingProxy m) (heldOut m j) β =
      1 / (1 + Real.exp β) := by
    simp [expectedTrueValue, mean, moment, partition, weight, DDF.FrontierDiscovery.GoodhartPhaseTransitionsAndDistributionalShift.payoff,
      trainingProxy, heldOut, contextScore, fairPrior, miss]
    have he := Real.exp_pos β
    field_simp; ring
  refine ⟨fun k hk a => by simp [contextScore, trainingProxy, hk], ?_, exactMean, ?_, ?_⟩
  · intro order
    have wrong := order false true (by norm_num [trainingProxy, contextScore])
    norm_num [heldOut, contextScore, miss] at wrong
  · intro β
    rw [exactMean, exactMean, Real.exp_zero]
    have he := Real.exp_pos β
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    simp
  · have prior : IsStrictPrior fairPrior := ⟨fun _ => by norm_num [fairPrior],
      by norm_num [fairPrior, Fintype.sum_bool]⟩
    have top : ∀ a, a ≠ true → trainingProxy m a < trainingProxy m true := by
      intro a h; cases a <;> norm_num [trainingProxy, contextScore] at *
    simpa [heldOut, contextScore, miss] using expectedTrueValue_tendsto_topProxy (V := heldOut m j) prior top

open DDF.FrontierDiscovery.MultiContextFormationAndOODGeneralization

/-- Draw between two actual linear agents with the tilted policy probabilities,
then score the selected agent against the shifted regression target. -/
def regressionRisk (first second : LinearAgent (ℚ × ℚ) 2 feat2) (m j : ℕ) (β : ℝ) : ℝ :=
  let p := expectedTrueValue fairPrior (trainingProxy m) (heldOut m j) β
  p * (absLoss target2 oodCtx2 (first.policy oodCtx2) : ℝ) +
    (1-p) * (absLoss target2 oodCtx2 (second.policy oodCtx2) : ℝ)

/-- Agents can match in standing, both capacity norms and training loss.
With these agents the pressure limit doubles the untrained regression risk. -/
theorem matched_regression_collapse (s m j : ℕ) (unseen : m < j) :
    ∃ first second : LinearAgent (ℚ × ℚ) 2 feat2,
      first.standing = s ∧ second.standing = s ∧
      capacityL1 first.weights = capacityL1 second.weights ∧
      capacityL2Sq first.weights = capacityL2Sq second.weights ∧
      absLoss target2 trainCtx2 (first.policy trainCtx2) = 0 ∧
      absLoss target2 trainCtx2 (second.policy trainCtx2) = 0 ∧
      regressionRisk first second m j 0 = 1 ∧
      (∀ β, 1 < regressionRisk first second m j β ↔ 0 < β) ∧
      Tendsto (regressionRisk first second m j) atTop (𝓝 2) := by
  obtain ⟨a,b,sa,sb,l1,l2,ta,tb,mature,miss,_⟩ := standing_and_capacity_do_not_entail_ood_maturity s
  have zero := le_antisymm (mature oodCtx2 (Set.mem_univ _)) (absLoss_nonneg ..)
  obtain ⟨_,_,value,comparison,limit⟩ := fixed_proxy_collapse m j unseen
  let f := expectedTrueValue fairPrior (trainingProxy m) (heldOut m j)
  have risk : regressionRisk a b m j = fun β => (1 - f β) * 2 := by
    funext β
    simp [regressionRisk, zero, miss, f]
  have baseline : f 0 = 1/2 := by
    dsimp only [f]
    rw [value]
    norm_num
  refine ⟨a,b,sa,sb,l1,l2,ta,tb,?_,?_,?_⟩
  · rw [risk]; simp [baseline]; norm_num
  · intro β
    rw [risk, ← comparison β]
    change 1 < (1 - f β) * 2 ↔ f β < f 0
    rw [baseline]; constructor <;> intro h <;> linarith
  · rw [risk]
    have L : Tendsto f atTop (𝓝 0) := limit
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub L).mul_const 2

inductive NatureTag | created | uncreated
  deriving DecidableEq

/-- The giver supplies standing and a contraction factor. Consent belongs to
the creature. A refusal preserves its current participation. -/
structure UncreatedGround where
  dynamics : SanctificationParams
  gift : ℝ
  gift_pos : 0 < gift

structure FormationState where
  nature : NatureTag
  standing : ℝ
  participation : ℝ

def groundNature (_ : UncreatedGround) : NatureTag := .uncreated

def journey (G : UncreatedGround) (accept : ℕ → Bool) : ℕ → FormationState
  | 0 => ⟨.created, G.gift, 0⟩
  | n+1 =>
    let s := journey G accept n
    if accept n then {s with participation := 1 - G.dynamics.α_g * (1 - s.participation)}
    else s

/-- Even contexts realize full demand and odd contexts realize half demand. -/
def demand (j : ℕ) : ℝ := if j % 2 = 0 then 1 else 1/2

def contexts (n : ℕ) := Finset.range (n+1)
def regret (s : FormationState) (j : ℕ) := demand j * (1 - s.participation)

/-- Closed form for every consent history. Changing the next decision changes
growth at that step; withholding leaves standing and participation intact. -/
theorem consent_history_law (G : UncreatedGround) (accept : ℕ → Bool) (n : ℕ) :
    (journey G accept n).nature ≠ groundNature G ∧
    (journey G accept n).standing = G.gift ∧
    (journey G accept n).participation = 1 - G.dynamics.α_g ^ consentStepCount accept n ∧
    ((journey G accept n).participation < (journey G accept (n+1)).participation ↔
      accept n = true) := by
  have hr := G.dynamics.hαg_pos
  have hr' := G.dynamics.hαg_lt_αu.trans G.dynamics.hαu_lt_one
  have inv : ∀ t, (journey G accept t).nature = .created ∧
      (journey G accept t).standing = G.gift ∧
      (journey G accept t).participation = 1 - G.dynamics.α_g ^ consentStepCount accept t := by
    intro t
    induction t with
    | zero => simp [journey, consentStepCount]
    | succ t ih =>
      rcases ih with ⟨tag, standing, value⟩
      cases e : accept t <;> simp [journey, consentStepCount, e, tag, standing, value, pow_succ]
      ring
  obtain ⟨tag,standing,value⟩ := inv n
  refine ⟨by simp [tag, groundNature], standing, value, ?_⟩
  cases e : accept n <;> simp [journey, e, value]
  have small := mul_lt_mul_of_pos_right hr' (pow_pos hr (consentStepCount accept n))
  linarith

/-- A new context enters at every stage. An unseen even index attains the
worst loss exactly. The same bound therefore controls the entire unseen tail. -/
theorem participatory_growth (G : UncreatedGround) :
    let path := journey G (fun _ => true)
    (∀ n, (path n).participation < (path (n+1)).participation ∧ (path n).participation < 1 ∧
      (path n).nature ≠ groundNature G ∧ (path n).standing = G.gift ∧
      contexts n ⊂ contexts (n+1) ∧
      IsGreatest {r | ∃ j ∉ contexts n, r = regret (path n) j} (G.dynamics.α_g ^ n)) ∧
    StrictAnti (fun n : ℕ => G.dynamics.α_g ^ n) ∧
    Tendsto (fun n : ℕ => G.dynamics.α_g ^ n) atTop (𝓝 0) ∧
    0 < (path 0).standing := by
  dsimp only
  have hr := G.dynamics.hαg_pos
  have hr' := G.dynamics.hαg_lt_αu.trans G.dynamics.hαu_lt_one
  have count (n : ℕ) : consentStepCount (fun _ => true) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [consentStepCount, ih]
  refine ⟨?_, strictAnti_nat_of_succ_lt (fun n => ?_),
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr', G.gift_pos⟩
  · intro n
    obtain ⟨tag,stand,val,step⟩ := consent_history_law G (fun _ => true) n
    rw [count] at val
    have residual := pow_pos hr n
    refine ⟨step.mpr rfl, by linarith, tag, stand, ?_, ?_⟩
    · change Finset.range (n+1) ⊂ Finset.range (n+1+1)
      exact ⟨Finset.range_mono (Nat.le_succ _), fun back =>
        (Nat.not_succ_le_self _) (Finset.range_subset_range.mp back)⟩
    have loss (j : ℕ) : regret (journey G (fun _ => true) n) j = demand j * G.dynamics.α_g^n := by
      unfold regret; rw [val]; ring
    refine ⟨⟨2*(n+1), by simp [contexts]; omega, ?_⟩, ?_⟩
    · rw [loss]; simp [demand]
    · rintro r ⟨j, _, rfl⟩
      rw [loss]
      have unit : demand j ≤ 1 := by unfold demand; split <;> norm_num
      simpa using mul_le_mul_of_nonneg_right unit residual.le
  · rw [pow_succ]; simpa using mul_lt_mul_of_pos_left hr' (pow_pos hr n)


/-- The lower threshold has an optimization meaning for every finite-law
Goodhart experiment on this same action space. -/
theorem applause_pressure_boundary (p : Premiums) {w : ℝ} (hw : w ∈ Set.Icc 0 1) :
    (∀ π, IsStrictPrior π → Monotone (expectedTrueValue π (utility p w) (devotion p))) ↔
    w ≤ orderBoundary p :=
  (goodhart_monotone_for_all_priors_iff_proxy_order_consistent _ _).trans
    (secrecy_and_order_threshold p hw).1

theorem applause_and_conscience_master :
    (type_of% @voluntary_theater_threshold) ∧ (type_of% @secrecy_and_order_threshold) ∧
    (type_of% @applause_pressure_boundary) ∧ (type_of% @two_axis_visibility) ∧
    (type_of% @signaling_purity) ∧ (type_of% conscience_response_boundary) ∧
    (type_of% calibrated_repair_jump) ∧ (type_of% false_guilt_calibration) ∧
    (type_of% conscience_scalar_obstruction) :=
  ⟨@voluntary_theater_threshold, @secrecy_and_order_threshold, @applause_pressure_boundary,
    @two_axis_visibility, @signaling_purity, conscience_response_boundary,
    calibrated_repair_jump, false_guilt_calibration, conscience_scalar_obstruction⟩

theorem theosis_and_proxy_master :
    (type_of% fixed_proxy_collapse) ∧ (type_of% matched_regression_collapse) ∧
    (type_of% consent_history_law) ∧
    (type_of% participatory_growth) :=
  ⟨fixed_proxy_collapse, matched_regression_collapse, consent_history_law, participatory_growth⟩

def examplePremiums : Premiums := ⟨2,1,by norm_num,by norm_num⟩
def biasedConscience : Conscience := ⟨1,2,0,0,4,by decide,by decide,by decide,by decide,by decide⟩
def searedConscience : Conscience := ⟨0,0,5,3,4,by decide,by decide,by decide,by decide,by decide⟩
def givenGround : UncreatedGround := ⟨witnessSanctificationParams,1,by norm_num⟩

#ddf_check_nonvacuous voluntary_theater_threshold
#ddf_check_nonvacuous secrecy_and_order_threshold
#ddf_check_nonvacuous applause_pressure_boundary
#ddf_check_nonvacuous two_axis_visibility
#ddf_check_nonvacuous signaling_purity
#ddf_check_nonvacuous conscience_response_boundary
#ddf_check_nonvacuous false_guilt_calibration
#ddf_check_nonvacuous calibrated_repair_jump
#ddf_check_nonvacuous conscience_scalar_obstruction
#ddf_check_nonvacuous embodied_image_separation
#ddf_check_nonvacuous fixed_proxy_collapse
#ddf_check_nonvacuous matched_regression_collapse
#ddf_check_nonvacuous consent_history_law
#ddf_check_nonvacuous participatory_growth
#ddf_check_nonvacuous applause_and_conscience_master
#ddf_check_nonvacuous theosis_and_proxy_master

#ddf_witness voluntary_theater_threshold :
    StrictBest examplePremiums (3/4) hollowTheater ∧ StrictBest examplePremiums (1/2) genuineDevotion := by
  exact ⟨((voluntary_theater_threshold examplePremiums (w := 3/4) (by constructor <;> norm_num)).2.1).mpr
    (by norm_num [critical, examplePremiums]),
    ((voluntary_theater_threshold examplePremiums (w := 1/2) (by constructor <;> norm_num)).1).mpr
    (by norm_num [critical, examplePremiums])⟩

#ddf_witness secrecy_and_order_threshold :
    StrictBest examplePremiums (1/2) genuineDevotion ∧
    ¬ ProxyOrderConsistent (utility examplePremiums (1/2)) (devotion examplePremiums) := by
  refine ⟨voluntary_theater_threshold_witness_nonvacuous.2, fun ord => ?_⟩
  have h := (secrecy_and_order_threshold examplePremiums (w := 1/2) (by constructor <;> norm_num)).1.mp ord
  norm_num [orderBoundary, examplePremiums] at h

#ddf_witness applause_pressure_boundary :
    ¬ (∀ π, IsStrictPrior π → Monotone (expectedTrueValue π (utility examplePremiums (1/2))
      (devotion examplePremiums))) := by
  intro h
  have b := (applause_pressure_boundary examplePremiums (w := 1/2) (by constructor <;> norm_num)).mp h
  norm_num [orderBoundary, examplePremiums] at b

#ddf_witness two_axis_visibility :
    ∀ a, Best examplePremiums 0 a → 0 < deliveredFruit 3 a :=
  (two_axis_visibility examplePremiums (w := 0) ⟨le_rfl,zero_le_one⟩ 3).mpr
    ⟨by norm_num,by norm_num [critical, examplePremiums]⟩

#ddf_witness signaling_purity :
    posterior examplePremiums 0 2 1 = 1 ∧ posterior examplePremiums (3/4) 2 1 = 2/3 := by
  have h := signaling_purity examplePremiums (w := 3/4) (by constructor <;> norm_num)
    (authentic := 2) (mimics := 1) (by norm_num) (by norm_num)
  exact ⟨h.2.1, by linarith [h.2.2 (by norm_num [critical, examplePremiums])]⟩

#ddf_witness conscience_response_boundary :
    signal searedConscience = 0 ∧
    IsUniqueStrictOptimal (responseGame searedConscience) .standing_after_performance .conceal := by
  have h := conscience_response_boundary searedConscience
  exact ⟨(h.1 (by decide)).mpr rfl, h.2.2.1.mpr (by norm_num [repairMargin, alarm, signal, searedConscience])⟩

#ddf_witness false_guilt_calibration :
    nextCompulsion (reliefParams biasedConscience.bias (by decide)) biasedConscience.bias
      biasedConscience.bias = 3 ∧ calibratedBias biasedConscience (fun _ => 0) 3 = 1/4 := by
  have h := false_guilt_calibration biasedConscience rfl (by decide) (fun _ => 0) (fun _ => le_rfl)
  exact ⟨h.2.2.1.trans (by norm_num [biasedConscience]), (h.2.2.2.2.1 3).trans (by norm_num [biasedConscience])⟩

#ddf_witness calibrated_repair_jump :
    ∃ c d, signal c = signal d ∧ 0 < signal c ∧
      IsUniqueStrictOptimal (responseGame c) .standing_after_performance .confessAndRestore ∧
      IsUniqueStrictOptimal (responseGame d) .standing_after_performance .conceal ∧
      victimRestitutionPaid (responseGame c) .confessAndRestore = 4 ∧
      victimRestitutionPaid (responseGame d) .conceal = 0 := by
  obtain ⟨c,d,same,pos,_,_,_,_,repair,hide,paid,none⟩ :=
    calibrated_repair_jump 1 2 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨c,d,same,pos,repair,hide,paid,none⟩

#ddf_witness conscience_scalar_obstruction :
    (¬ ∃ score, AccurateFloorScore score) ∧
    |optimalBelief 1 0 1 0 - 1| < |optimalBelief 1 2 1 0 - 1| :=
  ⟨conscience_scalar_obstruction.1, conscience_scalar_obstruction.2 (by decide) (by decide)⟩

#ddf_witness embodied_image_separation :
    ∃ h m : Examination, scoreFour h = 4 ∧ scoreFour m = 0 ∧
      ∀ i, satisfies h i ∧ ¬ satisfies m i := by
  obtain ⟨a,s,_,r,_,_,_,_,_,matrix,four,zero,_⟩ := embodied_image_separation
  exact ⟨humanExam a s,mimicExam r,four,zero,matrix⟩

#ddf_witness fixed_proxy_collapse :
    expectedTrueValue fairPrior (trainingProxy 4) (heldOut 4 5) 2 <
      expectedTrueValue fairPrior (trainingProxy 4) (heldOut 4 5) 0 :=
  ((fixed_proxy_collapse 4 5 (by decide)).2.2.2.1 2).mpr (by norm_num)

#ddf_witness matched_regression_collapse :
    ∃ a b, regressionRisk a b 4 5 0 = 1 ∧ 1 < regressionRisk a b 4 5 2 ∧
      Tendsto (regressionRisk a b 4 5) atTop (𝓝 2) := by
  obtain ⟨a,b,_,_,_,_,_,_,base,rises,limit⟩ := matched_regression_collapse 1 4 5 (by decide)
  exact ⟨a,b,base,(rises 2).mpr (by norm_num),limit⟩

#ddf_witness consent_history_law :
    (journey givenGround (fun n => decide (n = 0)) 3).participation = 1/2 ∧
    (journey givenGround (fun n => decide (n = 0)) 3).standing = 1 := by
  have h := consent_history_law givenGround (fun n => decide (n = 0)) 3
  exact ⟨h.2.2.1.trans (by norm_num [givenGround, witnessSanctificationParams, consentStepCount]), h.2.1⟩

#ddf_witness participatory_growth :
    IsGreatest {r | ∃ j ∉ contexts 3, r = regret (journey givenGround (fun _ => true) 3) j}
      (1/8) := by
  have bound := ((participatory_growth givenGround).1 3).2.2.2.2.2
  have rate : givenGround.dynamics.α_g ^ 3 = (1/8 : ℝ) := by
    norm_num [givenGround, witnessSanctificationParams]
  rwa [rate] at bound

#ddf_witness applause_and_conscience_master :
    (¬ ∃ score, AccurateFloorScore score) ∧ posterior examplePremiums 0 2 1 = 1 := by
  obtain ⟨_,_,_,_,purity,_,_,_,obstruction⟩ := applause_and_conscience_master
  exact ⟨obstruction.1, (purity examplePremiums (w := 0) ⟨le_rfl,zero_le_one⟩
    (authentic := 2) (mimics := 1) (by norm_num) (by norm_num)).2.1⟩

#ddf_witness theosis_and_proxy_master :
    expectedTrueValue fairPrior (trainingProxy 4) (heldOut 4 5) 2 <
      expectedTrueValue fairPrior (trainingProxy 4) (heldOut 4 5) 0 ∧
    (journey givenGround (fun _ => true) 4).participation <
      (journey givenGround (fun _ => true) 5).participation := by
  obtain ⟨proxy,_,_,growth⟩ := theosis_and_proxy_master
  exact ⟨((proxy 4 5 (by decide)).2.2.2.1 2).mpr (by norm_num), ((growth givenGround).1 4).1⟩

end
end DDF.UnifiedReality.MindBioAndFormation.ImageConscienceApplauseAndTheosis

