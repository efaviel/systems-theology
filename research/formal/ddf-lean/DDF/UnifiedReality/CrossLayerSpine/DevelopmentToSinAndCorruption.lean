import DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
import DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture
import DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
import DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
import DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception

/-!
# From development to corruption and recovery

Each missing service contributes one unit of direct damage at a rupture's origin.
The four-axis response measures the resulting shortfalls. Its interpersonal
coordinate supplies the initial exposure of a lineage. At a developmental visit
we measure inherited pressure and enacted habit on a common craving scale, and
use the available regulatory bandwidth as reserve. These are explicit choices
of units and coupling. Personal standing and the conduct ledger retain their
own definitions throughout.
-/

namespace DDF.UnifiedReality.CrossLayerSpine.DevelopmentToSinAndCorruption

open DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
open DDF.CorruptionAndFormation.SinAsRelationalAndEpistemicRupture
open DDF.CorruptionAndFormation.GenerationalTraumaAndTransmission
open DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
open DDF.MindAndLanguage.DeceptionPropagandaAndSelfDeception
open DDF.Reality.GoodPrivationAndSuffering (Privation PrimaryGood)
open DDF.Reality.HumanBecomingAndDevelopment (DevelopmentalState)
open scoped NNReal

noncomputable section

structure Circuit where
  rupture : Rupture
  gain : Ecology
  linked : ∀ i, 0 < gain i
  stable : loopGain gain < 1

variable {n : ℕ}

def missingSites (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i = false

theorem missingSites_nonempty_iff (w : Word n) :
    (missingSites w).Nonempty ↔ w ∈ brokenWords n := by
  classical
  simp only [brokenWords, coherentWords_eq, Finset.mem_sdiff, Finset.mem_univ,
    Finset.mem_singleton, true_and]
  constructor
  · rintro ⟨i, hi⟩ rfl
    simp [missingSites, fullWord] at hi
  · intro h
    by_contra! empty
    apply h
    funext i
    have hi : i ∉ missingSites w := by simp [empty]
    cases hbit : w i <;> simp_all [missingSites, fullWord]

/-- A damaged configuration has a last effective fault. Its immediate predecessor
can already have other losses. The coherent reference uses the actual capacities. -/
def HasFaultPredecessor (w : Word n) : Prop :=
  ∃ (i : Fin n) (prior : System (Fin n)),
    Corrupt (bitFault i) prior = realizedWord w ∧
    0 < prior.service i ∧ Privation (realizedWord w).profile () i ∧
    PrimaryGood (realizedWord w).profile () i ∧
    ∃! ref, GoodDesign ref ∧ ref.capacity = (realizedWord w).capacity

theorem fault_predecessor_of_broken (w : Word n) (broken : w ∈ brokenWords n) :
    HasFaultPredecessor w := by
  classical
  obtain ⟨i, hi⟩ := (missingSites_nonempty_iff w).2 broken
  have off : w i = false := (Finset.mem_filter.mp hi).2
  let prior := realizedWord (Function.update w i true)
  have endpoint : Corrupt (bitFault i) prior = realizedWord w := by
    rw [show prior = _ from rfl, bit_fault_is_diversion]
    congr 1
    apply Function.update_eq_iff.mpr
    exact ⟨off.symm, fun j hj => Function.update_of_ne hj ..⟩
  have effective : Corrupt (bitFault i) prior ≠ prior := by
    intro same
    have equalService := congrArg (fun s : System (Fin n) => s.service i) (endpoint.symm.trans same)
    simp [prior, realizedWord, off] at equalService
  obtain ⟨reference, live, privation, enablers, _⟩ :=
    corruption_presupposes_good_order (bitFault i) prior effective
  rw [endpoint] at reference privation enablers
  exact ⟨i, prior, endpoint, live, privation, (enablers i (by simp [bitFault])).2, reference⟩

def Circuit.seed (c : Circuit) (w : Word n) : Ecology :=
  pulse c.rupture.origin (missingSites w).card

def Circuit.load (c : Circuit) (w : Word n) : Ecology := response c.gain (c.seed w)

theorem load_positive_iff (c : Circuit) (w : Word n) (i : Axis) :
    0 < c.load w i ↔ w ∈ brokenWords n := by
  rw [← missingSites_nonempty_iff]
  constructor
  · intro positive
    by_contra! empty
    simp [Circuit.load, Circuit.seed, empty, response, firstPass, relay, pulse] at positive
  · intro existsSite
    have magnitude : 0 < ((missingSites w).card : ℝ) := by exact_mod_cast existsSite.card_pos
    exact div_pos (firstPass_pulse_pos c.linked c.rupture.origin magnitude i)
      (sub_pos.mpr c.stable)

def allAxesExposed (c : Circuit) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w => ∀ i, 0 < c.load w i

/-- The same event can be counted at the design and at the four-axis readout. -/
theorem exposed_redraw_law (c : Circuit) (hn : 2 ≤ n) :
    (allAxesExposed c n).card = 2 ^ n - 1 ∧
    redrawMass (allAxesExposed c n) = 1 - ((2 : ℝ) ^ n)⁻¹ ∧
    3 * redrawMass (coherentWords n) ≤ redrawMass (allAxesExposed c n) := by
  classical
  have same : allAxesExposed c n = brokenWords n := by
    ext w
    simp only [allAxesExposed, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (load_positive_iff c w .sourceTrust).1 (h _),
      fun h i => (load_positive_iff c w i).2 h⟩
  rw [same]
  exact ⟨(configuration_counts n).2.2, (uniform_repair_and_disruption n).2,
    (disruption_dominates_repair hn).1⟩

structure Spread (c : Circuit) (w : Word n) : Prop where
  positive : ∀ i, 0 < c.load w i
  balanced : Balanced c.gain (c.seed w) (c.load w)
  marginal : ∀ {seed before after}, Balanced c.gain seed before →
    Balanced c.gain (seed + c.seed w) after →
    ∀ i, after i - before i = c.load w i ∧ before i < after i
  repair : ∀ s : Finset Axis,
    (∃ effort, (∀ i ∉ s, effort i = 0) ∧ Whole (residual (c.load w) effort)) ↔ s = Finset.univ

theorem spread_of_broken (c : Circuit) (w : Word n) (broken : w ∈ brokenWords n) :
    Spread c w := by
  have magnitude : 0 < ((missingSites w).card : ℝ) := by
    exact_mod_cast ((missingSites_nonempty_iff w).2 broken).card_pos
  exact ⟨fun i => (load_positive_iff c w i).2 broken, (balanced_iff_response c.stable.ne).2 rfl,
    fun prior next i => localized_rupture_strictly_increases_every_axis c.linked c.stable
      c.rupture.origin magnitude prior next i,
    rupture_requires_all_four c.linked c.stable c.rupture magnitude⟩

/-- Compare a truthful measurement of the incoming burden with an external
report of zero. The precision assigned to that report fixes the exact unbuffered
fraction even when all of the estimated need is funded. -/
theorem denial_leaves_residual (p : Environment) {parent self other : ℝ}
    (burden : 0 < parent) (hs : 0 ≤ self) (hm : 0 < other) :
    let need := p.retention * parent
    let estimate := center self other need 0
    0 ≤ estimate ∧ p.buffered parent estimate - p.baseline = other / (self + other) * need ∧
      p.baseline < p.buffered parent estimate := by
  dsimp only
  let need := p.retention * parent
  have pos : 0 < need := mul_pos p.retention_pos burden
  have denom : 0 < self + other := add_pos_of_nonneg_of_pos hs hm
  have honest : center self other need need = need := by
    simp [center_relative_to_report denom]
  have displacement := lie_displacement denom need need 0
  rw [honest, zero_sub, mul_neg] at displacement
  have residual : need - center self other need 0 = other / (self + other) * need := by
    linarith only [displacement]
  have short : center self other need 0 < need :=
    sub_pos.mp (residual ▸ mul_pos (div_pos hm denom) pos)
  have consequences := p.insufficient_buffer short
  refine ⟨?_, consequences.1.trans residual, consequences.2⟩
  rw [center_relative_to_report denom]
  simp only [sub_zero, zero_add]
  exact mul_nonneg (div_nonneg hs denom.le) pos.le

def developedAgent (visit : DevelopmentalState N C) (pressure : ℝ) : State C where
  craving := visit.enactedHabit + max 0 pressure
  reserve := visit.usableBandwidth
  craving_nonneg := add_nonneg visit.habit_bounds.1 (le_max_left ..)
  reserve_nonneg := Nat.cast_nonneg _
  standing := visit.moralStanding

/-- Lower pressure preserves every executable plan. A strict gain occurs exactly
when the lower-pressure state has some reserve beyond its immediate craving. -/
theorem alternatives_after_relief (k : Dynamics) (visit : DevelopmentalState N C)
    {lo hi : ℝ} (nonneg : 0 ≤ lo) (relief : lo < hi) :
    let high := developedAgent visit hi
    let low := developedAgent visit lo
    alternatives k high ⊆ alternatives k low ∧
      (alternatives k high ⊂ alternatives k low ↔ low.craving < low.reserve) := by
  let high := developedAgent visit hi
  let low := developedAgent visit lo
  have gap : low.craving < high.craving := by
    simpa [low, high, developedAgent, max_eq_right nonneg, max_eq_right (nonneg.trans relief.le)]
      using relief
  have includePlans : alternatives k high ⊆ alternatives k low := by
    intro plan eligible
    apply (plan_iff ..).2
    have bound := (plan_iff k high plan).1 eligible
    change low.craving + (plan.1 : ℝ) * k.gain + plan.2 < high.reserve
    linarith only [gap, bound]
  refine ⟨includePlans, ?_⟩
  change alternatives k high ⊂ alternatives k low ↔ low.craving < low.reserve
  constructor
  · intro strict
    by_contra! exhausted
    have empty := (alternatives_empty_iff k low).2 exhausted
    exact strict.2 (empty ▸ Set.empty_subset _)
  · intro spare
    refine ⟨includePlans, ?_⟩
    let delay : ℝ≥0 := ⟨max 0 (low.reserve - high.craving), le_max_left ..⟩
    have within : (delay : ℝ) < low.reserve - low.craving :=
      max_lt (sub_pos.mpr spare) (sub_lt_sub_left gap _)
    have beyond : low.reserve - high.craving ≤ (delay : ℝ) := le_max_right ..
    have eligible : ((0, delay) : ExitPlan) ∈ alternatives k low := by
      apply (plan_iff ..).2
      simpa only [Nat.cast_zero, zero_mul, add_zero] using (lt_sub_iff_add_lt'.mp within)
    intro reverse
    have denied := (plan_iff k high (0, delay)).1 (reverse eligible)
    simp only [Nat.cast_zero, zero_mul, add_zero] at denied
    change high.craving + ↑delay < low.reserve at denied
    linarith only [denied, beyond]

/-! ## Entering and leaving the basin -/

structure BasinExit (k : Dynamics) (s : State C) : Prop where
  trapped : Trapped s
  noPlans : alternatives k s = ∅
  unaided : ∀ actions, Feasible k s (unassisted actions) →
    Trapped (outcome k s (unassisted actions)) ∧ ∀ d, Choice.resist d ∉ actions
  assisted : ∃ (u : Care) (xs : List Visit),
    u.barrier s.craving < Care.unaided.barrier s.craving ∧
    xs = (u, Choice.respite) :: recovery u (horizon k s) ∧
    Feasible k s xs ∧ (outcome k s xs).craving = 0 ∧
    Enabled (outcome k s xs) Care.unaided (.resist 0) ∧ (outcome k s xs).standing = s.standing

/-- One accepted respite supplies reserve even at exhaustion. Full separation
lowers the barrier strictly inside the trap. The ensuing choices reach zero
craving within the horizon calculated from the starting state. -/
theorem exit_from_basin (k : Dynamics) (s : State C) (trapped : Trapped s) : BasinExit k s := by
  let u : Care := ⟨1, ⟨1, by norm_num⟩⟩
  let rested := advance k s u .respite
  have barrier (x : ℝ) : u.barrier x = 0 := by simp [u, Care.barrier]
  have ready : u.barrier rested.craving < rested.reserve := by
    rw [barrier]
    change 0 < s.reserve + (1 : ℝ≥0)
    simpa using (lt_add_of_le_of_pos s.reserve_nonneg (by norm_num : (0 : ℝ) < 1))
  obtain ⟨can, clear, free, standing⟩ := recovery_by_horizon k rested u ready
  refine ⟨trapped, (alternatives_empty_iff k s).2 trapped.le,
    fun actions => trap_invariant k s actions trapped, u, _, ?_, rfl,
    ⟨by trivial, can⟩, clear, free, standing⟩
  rw [barrier, Care.unaided_barrier]
  exact s.reserve_nonneg.trans_lt trapped

structure AgencyCourse (k : Dynamics) (s : State C) : Prop where
  erosion : ∀ n : ℕ, 0 < n → s.craving < s.reserve →
    delayBudget (afterBouts k s n) < delayBudget s ∧ alternatives k (afterBouts k s n) ⊂ alternatives k s
  fromTrap : Trapped s → BasinExit k s
  fromVisit : ∃ (u : Care) (n : ℕ),
    let xs := (u, Choice.respite) :: recovery u n
    Feasible k s xs ∧ (outcome k s xs).craving = 0 ∧
      Enabled (outcome k s xs) Care.unaided (.resist 0) ∧ (outcome k s xs).standing = s.standing
  eventual : ∃ threshold : ℕ, ∀ n ≥ threshold,
    let bouts := List.replicate n (Care.unaided, Choice.indulge)
    Feasible k s bouts ∧ BasinExit k (outcome k s bouts)
  standing : ∀ xs, (outcome k s xs).standing = s.standing

theorem agency_course (k : Dynamics) (s : State C) : AgencyCourse k s := by
  obtain ⟨threshold, eventually⟩ := eventually_trapped k s
  refine ⟨erosion_while_spare k s, exit_from_basin k s, recovery_from_any_state k s,
    ⟨threshold, ?_⟩, outcome_standing k s⟩
  intro n hn
  obtain ⟨can, endpoint⟩ := indulgence_run k s Care.unaided n
  exact ⟨can, endpoint ▸ exit_from_basin k _ (eventually n hn)⟩

/-! ## The single intervention and its counterfactual -/

structure ProtectedCourse (p : Environment) (x : ℝ) (g : ℕ) (s : Support) : Prop where
  truthful : (s.reported : ℝ) = p.retention * p.risk x g
  reset : p.intervene x g s.buffer (g + 1) = p.baseline
  future : ∀ t,
    let child := g + 1 + t
    let protectedLoad := p.intervene x g s.buffer child
    protectedLoad = p.risk p.baseline t ∧
      p.risk x child - protectedLoad = p.retention ^ (t + 1) * p.risk x g ∧
      protectedLoad < p.risk x child
  denialGap : ∀ (t : ℕ) (self other : ℝ), 0 ≤ self → 0 < other →
    let need := p.retention * p.risk x g
    let estimate := center self other need 0
    let child := g + 1 + t
    p.intervene x g estimate child - p.intervene x g s.buffer child =
      p.retention ^ t * (other / (self + other) * need) ∧
    p.intervene x g s.buffer child < p.intervene x g estimate child
  permanent : (∀ t, p.intervene x g s.buffer (g + 1 + t) = p.baseline) ↔ p.baseline = 0

def fundedReport (provider : SupportSource) (need : ℝ≥0) : Support :=
  ⟨provider, need, need, need⟩

theorem exact_protection (p : Environment) (x : ℝ) (g : ℕ) (provider : SupportSource)
    (burden : 0 < p.risk x g) :
    let need : ℝ≥0 := ⟨p.retention * p.risk x g, (mul_pos p.retention_pos burden).le⟩
    ProtectedCourse p x g (fundedReport provider need) := by
  let need : ℝ≥0 := ⟨p.retention * p.risk x g, (mul_pos p.retention_pos burden).le⟩
  let s := fundedReport provider need
  have covers : p.retention * p.risk x g ≤ s.buffer := by
    change (need : ℝ) ≤ min (need : ℝ) (min (need : ℝ) (need : ℝ))
    simp
  obtain ⟨reset, tail⟩ := p.cycle_breaker x s.buffer g burden covers
  refine ⟨rfl, reset, tail, ?_, p.permanent_reset_iff x s.buffer g covers⟩
  intro t self other hs hm
  obtain ⟨_, shortfall, exceeds⟩ := denial_leaves_residual p burden hs hm
  dsimp only
  rw [(tail t).1, p.intervene_tail]
  exact ⟨(p.risk_difference _ _ t).trans (congrArg (p.retention ^ t * ·) shortfall),
    p.risk_strictMono t exceeds⟩

/-- The same provider, generation, and descendant index appear in both the
family counterfactual and the agency comparison. Both branches are assessed at
the same developmental visit. -/
structure JointRecovery (p : Environment) (x : ℝ) (g : ℕ) (provider : SupportSource)
    (k : Dynamics) (visit : DevelopmentalState N C) : Prop where
  intervention : ∃ s : Support, s.source = provider ∧ ProtectedCourse p x g s ∧ ∀ t,
    let child := g + 1 + t
    let high := developedAgent visit (p.risk x child)
    let low := developedAgent visit (p.intervene x g s.buffer child)
    high.craving - low.craving = p.retention ^ (t + 1) * p.risk x g ∧
      alternatives k high ⊆ alternatives k low ∧
      (alternatives k high ⊂ alternatives k low ↔ low.craving < low.reserve) ∧
      AgencyCourse k low ∧ ∀ xs, (outcome k low xs).standing = visit.moralStanding

theorem protect_and_recover (p : Environment) (x : ℝ) (g : ℕ) (provider : SupportSource)
    (k : Dynamics) (visit : DevelopmentalState N C) (burden : 0 < p.risk x g) :
    JointRecovery p x g provider k visit := by
  let need : ℝ≥0 := ⟨p.retention * p.risk x g, (mul_pos p.retention_pos burden).le⟩
  let s := fundedReport provider need
  have course : ProtectedCourse p x g s := exact_protection p x g provider burden
  refine ⟨s, rfl, course, fun t => ?_⟩
  obtain ⟨restart, gap, relief⟩ := course.future t
  have nonneg := restart.ge.trans' (p.risk_nonneg p.baseline_nonneg t)
  obtain ⟨inclusion, strict⟩ := alternatives_after_relief k visit nonneg relief
  refine ⟨?_, inclusion, strict, agency_course k _, outcome_standing k _⟩
  simpa only [developedAgent, max_eq_right nonneg, max_eq_right (nonneg.trans relief.le),
    add_sub_add_left_eq_sub] using gap

structure CorruptionConsequences (c : Circuit) (w : Word n) (p : Environment)
    (k : Dynamics) (visit : DevelopmentalState N C) : Prop where
  design : HasFaultPredecessor w
  spread : Spread c w
  redraw : (allAxesExposed c n).card = 2 ^ n - 1 ∧
    redrawMass (allAxesExposed c n) = 1 - ((2 : ℝ) ^ n)⁻¹ ∧
    3 * redrawMass (coherentWords n) ≤ redrawMass (allAxesExposed c n)
  drift : ∀ L v : ℝ, v < 1 →
    let d := c.load w .sourceTrust
    expectedNext L d 1 1 = Real.sigmoid L ∧ expectedNext L d 1 1 < expectedNext L d 1 v
  lineage : ∀ {E : Type*} (ledger : Conduct E) (events : Finset E) {a d : ℕ} {e : E},
    lineage.Pos a d → ledger.history.CulpableFor a e →
    p.baseline < p.risk (c.load w .interpersonalFidelity) d ∧
      (ledger.assessment d e).liability = 0 ∧
      (ledger.guilt events d = 0 ↔ ∀ f ∈ events, ledger.actor f = d → ¬ ledger.VoluntaryWrong f)
  denial : ∀ (g : ℕ) (self other : ℝ), 0 ≤ self → 0 < other →
    let parent := p.risk (c.load w .interpersonalFidelity) g
    let need := p.retention * parent
    let estimate := center self other need 0
    0 ≤ estimate ∧ p.buffered parent estimate - p.baseline = other / (self + other) * need ∧
      p.baseline < p.buffered parent estimate
  agency : ∀ g, AgencyCourse k (developedAgent visit (p.risk (c.load w .interpersonalFidelity) g))
  recovery : ∀ g provider, JointRecovery p (c.load w .interpersonalFidelity) g provider k visit

/-- For every damaged word, the same loss drives the four-axis response, the
epistemic evidence scale, and the founder's exposure. The result quantifies over
conduct ledgers, developmental visits, providers, and finite descendant horizons. -/
theorem UnifiedCorruptionMechanicsTheorem (c : Circuit) (w : Word n)
    (hn : 2 ≤ n) (broken : w ∈ brokenWords n) (p : Environment)
    (k : Dynamics) (visit : DevelopmentalState N C) : CorruptionConsequences c w p k visit := by
  have spread := spread_of_broken c w broken
  have burden (g : ℕ) : 0 < p.risk (c.load w .interpersonalFidelity) g :=
    (p.risk_nonneg (le_refl 0) g).trans_lt (p.risk_strictMono g (spread.positive _))
  refine ⟨fault_predecessor_of_broken w broken, spread, exposed_redraw_law c hn, ?_, ?_,
    fun g _ _ hs hm => denial_leaves_residual p (burden g) hs hm, fun _ => agency_course k _,
    fun g provider => protect_and_recover p _ g provider k visit (burden g)⟩
  · intro L v hv
    have honest := calibrated_neutrality L (c.load w .sourceTrust)
    exact ⟨honest, honest.trans_lt (discount_corrections_biases_every_prior L (spread.positive _) hv)⟩
  · intro E ledger events a d e path fault
    exact vulnerability_without_inherited_guilt p ledger events path (burden a) fault

#print axioms UnifiedCorruptionMechanicsTheorem

end

end DDF.UnifiedReality.CrossLayerSpine.DevelopmentToSinAndCorruption
