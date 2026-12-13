import DDF.Foundations
import DDF.Physics
import DDF.MindAndLanguage
import DDF.CorruptionAndFormation
import DDF.History
import DDF.Interop
import DDF.Meta

/-!
# Cross-layer mathematical dependency and consistency index

Each registry entry has a proposition and an imported proof. The comparisons below
give maps on the underlying data, identify the laws those maps preserve, and exhibit
where a converse fails. A common observable can forget part of the source structure.
-/

namespace DDF.DeepReality.UnifiedMathematicalFoundationsIndex

open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Foundations.InformationAndCoding
open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.Physics.ThermodynamicsEntropyAndArrowOfTime
open DDF.History.ArchaeologyChronologyAndStratigraphy
open DDF.History.CanonFormationAndTextualTransmission
open DDF.Interop.StochasticMartingaleEpistemics
open DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
open DDF.Meta.SafeguardingFormalVerificationSuite
open Finset Matrix Relation

noncomputable section

/-- The indices select mathematical statements with different argument types. -/
inductive RealityDomainLayer where
  | foundations | physics | mindAndLanguage | corruptionAndFormation | history | interop | «meta»
  deriving DecidableEq, Repr

instance : Fintype RealityDomainLayer where
  elems := {.foundations, .physics, .mindAndLanguage, .corruptionAndFormation, .history, .interop, .meta}
  complete l := by cases l <;> decide

namespace RealityDomainLayer

open DDF.MindAndLanguage.EmbodiedHabitAndWillFormation (Choice barrier practice practiced_barrier)

/-- Small carriers suffice for the index. The bridge theorems below allow other universes. -/
def Signature : RealityDomainLayer → Prop
  | .foundations => ∀ (A : Type) (G : RankedDAG A) (a : A), ¬ G.Pos a a
  | .physics => ∀ (T : Matrix Bool Bool ℝ) (p : Bool → ℝ),
      T ∈ doublyStochastic ℝ Bool → IsProbabilityOn univ p → entropy univ p ≤ entropy univ (T *ᵥ p)
  | .mindAndLanguage => ∀ (q b : ℝ) (a : Choice) (n : ℕ),
      barrier (practice q b (fun _ => a) n) a = (q ^ n) ^ 2 * barrier b a
  | .corruptionAndFormation => ∀ c : Charter, c.BreaksCapture ↔ c.FourSafeguards
  | .history => ∀ (A : Type) (G : HarrisMatrix A), ∃ date, Chronology G date
  | .interop => ∀ (E : Type) [Fintype E] (X : Experiment E), X.mean X.posterior = X.prior
  | .meta => ∀ checks, (∀ p, (∀ i ∈ checks, Invariant p i) → AllTwelve p) ↔ checks = univ

theorem certified : (l : RealityDomainLayer) → l.Signature
  | .foundations => fun _ G => G.acyclic
  | .physics => fun _ _ => markov_h_theorem
  | .mindAndLanguage => practiced_barrier
  | .corruptionAndFormation => breaksCapture_iff_four_safeguards
  | .history => fun _ => chronology_exists
  | .interop => fun _ _ X => X.mean_posterior
  | .meta => checklist_sufficient_iff_complete

theorem layer_count : Fintype.card RealityDomainLayer = 7 := by decide

end RealityDomainLayer

/-! ## Ranked paths, dates, cones and descendant sets -/

namespace CausalOrder

/-- Use the same calendar coordinate for two records on a rest observer's worldline. -/
def restEvent (t : ℝ) : Minkowski11 := (t, 0)

theorem rest_path_iff (s t : ℝ) :
    TransGen CausalFuture (restEvent s) (restEvent t) ↔ s < t := by
  rw [causal_path_iff, causalFuture_plane]
  simp [restEvent, sq_nonneg]

/-- On a resolved stemma the observed clades are a faithful, contravariant
representation of the entire reflexive reach relation. -/
def cladeIso {A I : Type*} [Fintype I] {G : RankedDAG A} {tip : I → A}
    (tree : Stemma G) (sample : Resolved G tip) :
    G.Reach ≃r (fun a b : Set.range (clade G tip) => b.val ⊆ a.val) where
  toEquiv := Equiv.ofInjective _ (sample.injective tree)
  map_rel_iff' := (sample.reach_iff tree _ _).symm

theorem clade_strict_iff {A I : Type*} [Fintype I] {G : RankedDAG A} {tip : I → A}
    (tree : Stemma G) (sample : Resolved G tip) (a b : A) :
    G.Pos a b ↔ clade G tip b ⊂ clade G tip a := by
  refine ⟨sample.strict, fun h => (G.pos_iff_reach_ne a b).2
    ⟨(sample.reach_iff tree a b).2 h.le, ?_⟩⟩
  rintro rfl
  exact lt_irrefl _ h

/-- A strict inclusion in the observed genealogy gives a timelike ordering of
calendar readouts under every compatible dating and rules out a reverse chain. -/
theorem clade_to_clock {A I : Type*} [Fintype I] {G : HarrisMatrix A} {tip : I → A}
    (tree : Stemma G) (sample : Resolved G tip) {date : A → ℝ} (dated : Chronology G date)
    {a b : A} (smaller : clade G tip b ⊂ clade G tip a) :
    TransGen CausalFuture (restEvent (date a)) (restEvent (date b)) ∧ ¬ G.Reach b a := by
  obtain ⟨earlier, noReturn⟩ := superposition dated ((clade_strict_iff tree sample a b).2 smaller)
  exact ⟨(rest_path_iff ..).2 earlier, noReturn⟩

/-- Calendar precedence alone does not identify a path between independent records. -/
theorem chronology_does_not_reflect_paths :
    ∃ (G : HarrisMatrix Bool) (date : Bool → ℝ), Chronology G date ∧
      TransGen CausalFuture (restEvent (date false)) (restEvent (date true)) ∧ ¬ G.Pos false true := by
  let G : HarrisMatrix Bool := ⟨fun _ _ => False, fun _ => 0, fun _ _ h => h.elim⟩
  refine ⟨G, fun b => if b then 1 else 0, fun _ _ h => h.elim,
    (rest_path_iff ..).2 (by norm_num), fun path => ?_⟩
  exact (Nat.lt_irrefl 0) (G.rank_lt_of_path path)

end CausalOrder

/-! ## One stochastic matrix, two Jensen gaps and a conserved mean -/

namespace Information

open DDF.Interop.MathlibKLDataProcessing

variable {I : Type*} [Fintype I] [DecidableEq I] {T : Matrix I I ℝ} {p q : I → ℝ}

/-- An output row is an experiment on the incoming label. Conditional on that
label the binary hypothesis has probability `p j`; zero-weight labels are harmless. -/
def rowExperiment (hT : T ∈ doublyStochastic ℝ I) (hp : IsProbabilityOn univ p)
    (i : I) : Experiment I where
  mass := T i
  hit j := T i j * p j
  hit_nonneg j := mul_nonneg (nonneg_of_mem_doublyStochastic hT) (hp.1 j (mem_univ _))
  hit_le_mass j := mul_le_of_le_one_right (nonneg_of_mem_doublyStochastic hT) (hp.le_one (mem_univ j))
  mass_sum := sum_row_of_mem_doublyStochastic hT i

theorem row_mean (hT : T ∈ doublyStochastic ℝ I) (hp : IsProbabilityOn univ p) (i : I) :
    let X := rowExperiment hT hp i
    X.mean X.posterior = (T *ᵥ p) i :=
  (rowExperiment hT hp i).mean_posterior

private theorem supported_posterior (hT : T ∈ doublyStochastic ℝ I) (hp : IsProbabilityOn univ p)
    {i j : I} (positive : 0 < T i j) : (rowExperiment hT hp i).posterior j = p j := by
  change T i j * p j / T i j = p j
  exact (div_eq_iff positive.ne').2 (mul_comm ..)

/-- Strict thermal mixing and strictly positive value of observing an input
label have exactly the same witness, even when the matrix has zero entries. -/
theorem entropy_rises_iff_brier_improves (hT : T ∈ doublyStochastic ℝ I)
    (hp : IsProbabilityOn univ p) :
    entropy univ p < entropy univ (T *ᵥ p) ↔
      ∃ i, let X := rowExperiment hT hp i
           X.risk X.posterior < brierLoss X.prior X.prior := by
  rw [markov_entropy_lt_iff hT hp]
  constructor
  · rintro ⟨i, j, k, hj, hk, different⟩
    let X := rowExperiment hT hp i
    refine ⟨i, X.positive_value_of_information.2 ?_⟩
    by_cases same : p j = X.prior
    · exact ⟨k, hk, fun h => different (same.trans ((supported_posterior hT hp hk).symm.trans h).symm)⟩
    · exact ⟨j, hj, fun h => same ((supported_posterior hT hp hj).symm.trans h)⟩
  · rintro ⟨i, gain⟩
    let X := rowExperiment hT hp i
    obtain ⟨j, hj, changed⟩ := X.positive_value_of_information.1 gain
    change 0 < T i j at hj
    refine ⟨i, j, ?_⟩
    by_contra! flat
    have same (k : I) : T i k * p k = T i k * p j := by
      rcases (nonneg_of_mem_doublyStochastic hT (i := i) (j := k)).eq_or_lt with zero | pos
      · rw [← zero, zero_mul, zero_mul]
      · rw [flat k hj pos]
    apply changed
    rw [supported_posterior hT hp hj]
    change p j = ∑ k, T i k * p k
    simp_rw [same]
    rw [← sum_mul, sum_row_of_mem_doublyStochastic hT, one_mul]

omit [DecidableEq I] in
/-- The columns of the physical matrix are the conditional probability laws in
the information channel. This identifies the output distribution before applying DPI. -/
theorem channel_output (T : Matrix I I ℝ) (p : I → ℝ) :
    outputMass p (fun j i => T i j) = T *ᵥ p := by
  funext i
  exact sum_congr rfl fun j _ => mul_comm (p j) (T i j)

theorem entropy_and_KL (hT : T ∈ doublyStochastic ℝ I)
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    entropy univ p ≤ entropy univ (T *ᵥ p) ∧
      extendedKL (probability_mulVec hT hp) (probability_mulVec hT hq) ≤ extendedKL hp hq := by
  have columns (j : I) : IsProbabilityOn univ (fun i => T i j) :=
    ⟨fun _ _ => nonneg_of_mem_doublyStochastic hT, sum_col_of_mem_doublyStochastic hT j⟩
  refine ⟨markov_h_theorem hT hp, ?_⟩
  simpa only [channel_output] using extendedKL_outputMass_le hp hq columns

/-- Full mixing of a point mass produces exactly one bit of entropy and
a row with strict predictive value. Starting fair leaves the law fixed. -/
theorem binary_witness :
    entropy univ (randomizeBit *ᵥ zeroBit) = 1 ∧ randomizeBit *ᵥ fairBit = fairBit ∧
      ∃ i, let X := rowExperiment binary_mixing_witness.1 binary_mixing_witness.2.1 i
           X.risk X.posterior < brierLoss X.prior X.prior := by
  obtain ⟨hT, hp, before, after, fixed⟩ := binary_mixing_witness
  exact ⟨after, fixed, (entropy_rises_iff_brier_improves hT hp).1 (by rw [before, after]; norm_num)⟩

end Information

/-! ## Two wells, asynchronous spins and persistent thresholds -/

namespace Landscape

open DDF.Interop.ContinuousLyapunovDynamics
open DDF.MindAndLanguage.EmbodiedHabitAndWillFormation (Choice barrier practice practiced_barrier)
open DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion
  (State Care Enabled Dynamics Trapped Feasible unassisted outcome trap_invariant)
open scoped NNReal

/-- The two signed sites also label the two practices in the habit model. -/
def practiceSite : Bool ≃ Choice where
  toFun b := if b then .virtuous else .destructive
  invFun | .virtuous => true | .destructive => false
  left_inv b := by cases b <;> rfl
  right_inv a := by cases a <;> rfl

def spin (b : Bool) : ℝ := (practiceSite b).site

/-- Normalize a symmetric epigenetic landscape so that its saddle height
above either floor is exactly the stage-dependent depth. -/
def canalPotential (depth x : ℝ) : ℝ := (4 * depth) * V 0 x

theorem canal_barrier {depth : ℝ} (hd : 0 ≤ depth) (start : Bool) :
    IsGreatest ((fun x => canalPotential depth x - canalPotential depth (spin start)) ''
      Set.Icc (-1 : ℝ) 1) depth := by
  have floorEnergy : V 0 (spin start) = -1 / 4 := by
    cases start
    · exact zero_field_landscape.1
    · exact zero_field_landscape.2.1
  constructor
  · refine ⟨0, by norm_num, ?_⟩
    change 4 * depth * V 0 0 - 4 * depth * V 0 (spin start) = depth
    rw [floorEnergy, potential_formula]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    have square : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
    have nonpos : V 0 x ≤ 0 := by
      rw [potential_formula]
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x ^ 2 by linarith)]
    unfold canalPotential
    rw [floorEnergy]
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * depth by positivity) nonpos]

/-- At constant depth dissipation on every continuous Landau solution preserves every sublevel. -/
theorem canal_sublevel {depth c : ℝ} (hd : 0 ≤ depth) {x : ℝ → ℝ} (flow : GradientFlow 0 x)
    {s t : ℝ} (later : s ≤ t) (inside : canalPotential depth (x s) ≤ c) :
    canalPotential depth (x t) ≤ c :=
  (mul_le_mul_of_nonneg_left (energy_antitone flow later) (by positivity : 0 ≤ 4 * depth)).trans inside

/-- A single asynchronous Hopfield update with symmetric coupling, external
field and tie retention. A sweep visits the first spin and then the second. -/
def updateSpin (coupling field : ℝ) (neighbor old : Bool) : Bool :=
  let localField := field + coupling * spin neighbor
  if 0 < localField then true else if localField < 0 then false else old

def sweep (coupling field : ℝ) (s : Bool × Bool) : Bool × Bool :=
  let first := updateSpin coupling field s.2 s.1
  (first, updateSpin coupling field first s.2)

/-- The interaction energy counts the undirected bond once. -/
def spinEnergy (d h : ℝ) (s : Bool × Bool) : ℝ :=
  -d * spin s.1 * spin s.2 - h * (spin s.1 + spin s.2)

private theorem aligns_with_field (d h : ℝ) (n old : Bool) :
    (h + d * spin n) * spin old ≤ (h + d * spin n) * spin (updateSpin d h n old) := by
  dsimp only [updateSpin]
  split_ifs <;> cases old <;>
    simp only [show spin false = -1 from rfl, show spin true = 1 from rfl, mul_neg_one, mul_one] <;>
    linarith

theorem hopfield_dissipation (d h : ℝ) (s : Bool × Bool) :
    spinEnergy d h (sweep d h s) ≤ spinEnergy d h s := by
  have one := aligns_with_field d h s.2 s.1
  have two := aligns_with_field d h (updateSpin d h s.2 s.1) s.2
  dsimp only [sweep, spinEnergy]
  linarith only [one, two]

/-- Signed input must pay the saddle cost to switch a canalized branch. -/
def branchStep (depth drive : ℝ) (old : Bool) : Bool :=
  if depth < drive then true else if drive < -depth then false else old

theorem aligned_sweep {d : ℝ} (hd : 0 ≤ d) (h : ℝ) (b : Bool) :
    sweep d h (b, b) = (branchStep d h b, branchStep d h b) := by
  have negSite : spin false = -1 := rfl
  have posSite : spin true = 1 := rfl
  by_cases up : d < h
  · have fires (n o : Bool) : updateSpin d h n o = true := by
      cases n <;> simp only [updateSpin, negSite, posSite, mul_neg_one, mul_one] <;>
        rw [ite_eq_left (by linarith)]
    simp [sweep, branchStep, up, fires]
  by_cases down : h < -d
  · have stops (n o : Bool) : updateSpin d h n o = false := by
      cases n <;> simp only [updateSpin, negSite, posSite, mul_neg_one, mul_one] <;>
        rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    simp [sweep, branchStep, up, down, stops]
  have stays : updateSpin d h b b = b := by
    cases b
    · simp only [updateSpin, negSite, mul_neg_one, ite_eq_right (show ¬ 0 < h + -d by linarith),
        ite_self]
    · simp only [updateSpin, posSite, mul_one, ite_eq_right (show ¬ h + d < 0 by linarith),
        ite_self]
  simp [sweep, branchStep, up, down, stays]

/-- Opposite pulses followed by the same zero drive yield different retained
states, from any aligned initial condition. Both endpoints are Landau minima. -/
theorem hysteresis {d pulse : ℝ} (hd : 0 ≤ d) (high : d < pulse) (b : Bool) :
    sweep d 0 (sweep d pulse (b, b)) = (true, true) ∧
    sweep d 0 (sweep d (-pulse) (b, b)) = (false, false) ∧
    ∀ c : Bool, IsMinOn (V 0) Set.univ (spin c) ∧ GradientFlow 0 (fun _ => spin c) := by
  have atRest (c : Bool) : branchStep d 0 c = c := by
    simp [branchStep, not_lt.mpr hd, not_lt.mpr (neg_nonpos.mpr hd)]
  have low : -pulse < -d := neg_lt_neg high
  have noUp : ¬ d < -pulse := by linarith
  refine ⟨?_, ?_, fun c => ⟨(zero_field_landscape.2.2.1 _).2 ?_, (stationary_flow_iff ..).2 ?_⟩⟩
  · rw [aligned_sweep hd, aligned_sweep hd, atRest]
    simp [branchStep, high]
  · rw [aligned_sweep hd, aligned_sweep hd, atRest]
    simp [branchStep, noUp, low]
  · cases c <;> simp [spin, practiceSite, Choice.site]
  · cases c <;> norm_num [V', spin, practiceSite, Choice.site]

/-- Both initial branches persist under the same drive exactly in the closed
dead band. A monotone increase of depth can only enlarge that band. -/
theorem both_branches_stay_iff {d : ℝ} (hd : 0 ≤ d) (h : ℝ) :
    (∀ b, sweep d h (b, b) = (b, b)) ↔ |h| ≤ d := by
  simp only [aligned_sweep hd, Prod.mk.injEq, and_self, abs_le]
  constructor
  · intro all
    constructor
    · by_contra! low
      have first := all true
      simp [branchStep, show ¬ d < h by linarith, low] at first
    · by_contra! high
      simpa [branchStep, high] using all false
  · rintro ⟨lo, hi⟩ b
    simp [branchStep, not_lt.mpr hi, not_lt.mpr lo]

theorem canalization_after {depth : ℕ → ℝ} (grows : Monotone depth) {t : ℕ} {h : ℝ}
    (within : |h| ≤ depth t) : ∀ u ≥ t, ∀ b, sweep (depth u) h (b, b) = (b, b) := by
  intro u later
  have bound := within.trans (grows later)
  exact (both_branches_stay_iff ((abs_nonneg h).trans bound) h).2 bound

/-- At the practiced barrier the maximal continuous excursion above the floor
equals the exact retained fraction of the original habit barrier. -/
theorem practice_to_canal_barrier (q b : ℝ) (a : Choice) (n : ℕ) (start : Bool) :
    let d := barrier (practice q b (fun _ => a) n) a
    IsGreatest ((fun x => canalPotential d x - canalPotential d (spin start)) ''
      Set.Icc (-1 : ℝ) 1) ((q ^ n) ^ 2 * barrier b a) := by
  rw [← practiced_barrier]
  apply canal_barrier
  cases a <;> exact sq_nonneg _

/-- At zero delay an unaided act of resistance pays exactly the same strict
threshold as an upward branch switch with craving as depth and reserve as input. -/
theorem resistance_iff_switch {C : Type*} (s : State C) :
    Enabled s Care.unaided (.resist 0) ↔ branchStep s.craving s.reserve false = true := by
  change Care.unaided.barrier s.craving + (0 : ℝ≥0) < s.reserve ↔ _
  rw [Care.unaided_barrier s]
  by_cases h : s.craving < s.reserve <;> simp [branchStep, h]

theorem trapped_endpoint {C : Type*} (k : Dynamics) (s : State C) (actions : List
    DDF.CorruptionAndFormation.AddictionCompulsionAndAgencyErosion.Choice)
    (inside : Trapped s) (can : Feasible k s (unassisted actions)) :
    let last := outcome k s (unassisted actions)
    branchStep last.craving last.reserve false = false ∧ ∀ d, .resist d ∉ actions := by
  obtain ⟨ht, excluded⟩ := trap_invariant k s actions inside can
  exact ⟨by simp [branchStep, not_lt.mpr ht.le], excluded⟩

end Landscape

/-! ## Directed duties, bearer identity and redress -/

namespace BearerFloors

open DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant (Duty)
open DDF.MindAndLanguage.MemoryNarrativeAndSelfContinuity
open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
open DDF.Reality.TimeCausationAndPersistence
open DDF.Reality.HumanBecomingAndDevelopment
open scoped NNReal

/-- A duty names a creditor, debtor and service. At a fixed date those fields
are precisely a redress address with a bearer and a debtor-specific good. -/
def dutyAddress (P A : Type*) (day : ℕ) :
    Duty P A ≃ {k : Occasion P (P × A) // k.event = day} where
  toFun d := ⟨⟨day, d.creditor, (d.debtor, d.action)⟩, rfl⟩
  invFun k := ⟨k.val.good.1, k.val.bearer, k.val.good.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨_, _, ⟨_, _⟩⟩, rfl⟩; rfl

/-- Settling one address cannot retire a second duty, even if both name the
same creditor and the same day. -/
theorem other_duty_unpaid {P A : Type*} [DecidableEq P] [DecidableEq A] (day : ℕ)
    (life : Life P (P × A)) (receipts : Occasion P (P × A) → ℝ≥0)
    {d e : Duty P A} (distinct : d ≠ e) (amount : ℝ≥0) :
    let key := dutyAddress P A day
    let grant : Grant P (P × A) := ⟨(key e).val, amount⟩
    owed life (grant.credit receipts) (key d).val = owed life receipts (key d).val := by
  let key := dutyAddress P A day
  have apart : (key d).val ≠ (key e).val := fun h => distinct (key.injective (Subtype.ext h))
  exact (credit_at_another_occasion life receipts ⟨(key e).val, amount⟩ apart).1

/-- A date of injury is fixed independently of the date at which the creditor
is identified. Recall can reach zero with the original debt address intact. -/
theorem recall_loss_preserves_address (stock : Bool) (day t : ℕ) (late : 2 ≤ t)
    (debtor : Bearer RenewalStage) (service : Unit) :
    let stage := (RecallWitness.course stock).stage
    let key (n : ℕ) := dutyAddress _ _ day (⟨debtor, bearerOf (stage n), service⟩ : Duty _ Unit)
    (RecallWitness.view (stage t)).recall = 0 ∧ key t = key 0 ∧
      FullAt 1 Set.univ (RecallWitness.fullCare (bearerOf (stage t))) := by
  obtain ⟨_, _, lost, _, preserved⟩ := RecallWitness.complete_loss_with_full_care stock
  exact ⟨lost t late, congrArg (fun p => dutyAddress _ _ day (⟨debtor, p, service⟩ : Duty _ Unit))
    (preserved t).1, (preserved t).2⟩

/-- No finite aggregate threshold guarantees that every injured bearer is paid. -/
theorem no_aggregate_redress_threshold (bound : ℝ) :
    ¬ ∀ (life : Life Bool Unit) (g : Grant Bool Unit),
      bound < ∑ p : Bool, g.utility (fun _ => 0) p →
      ∀ k, owed life (g.credit (fun _ => 0)) k = 0 := by
  intro sufficient
  obtain ⟨g, _, gain, unpaid⟩ := unbounded_gain_with_one_unpaid_wound bound
  have paid := sufficient (treatmentLife false true) g gain (incident patientLoss)
  linarith

/-- On an explicit two-grant menu the sum strictly prefers paying a bystander.
The other grant clears the patient's unit wound in the same life history. -/
theorem sacrifice_menu :
    let life := treatmentLife false true
    let k := incident patientLoss
    ∃ repair divert : Grant Bool Unit,
      owed life (repair.credit (fun _ => 0)) k = 0 ∧
      (∑ p : Bool, repair.utility (fun _ => 0) p) < ∑ p : Bool, divert.utility (fun _ => 0) p ∧
      divert.purpose.bearer ≠ k.bearer ∧ owed life (divert.credit (fun _ => 0)) k = 1 := by
  let k := incident patientLoss
  let repair : Grant Bool Unit := ⟨k, 1⟩
  obtain ⟨divert, other, gain, unpaid⟩ := unbounded_gain_with_one_unpaid_wound
    (∑ p : Bool, repair.utility (fun _ => 0) p)
  refine ⟨repair, divert, ?_, gain, other, unpaid⟩
  norm_num [owed_eq_shortfall, Grant.credit, repair, k, incident, patientLoss, wound,
    DDF.Reality.GoodPrivationAndSuffering.damage, treatmentLife]

end BearerFloors

/-! ## A structural charter read as a protocol and a sequential game -/

namespace Oversight

open DDF.Interop.SubgamePerfectInstitutionGames
open Whistleblowing

/-- Evaluate the charter with every veto exercised. The inquiry assigns a
two-unit penalty precisely when its lead exhibit still reaches the decision maker. -/
def evidencePenalty (c : Charter) : ℝ :=
  if firstNotice.lead ∈ c.actionable firstNotice (.seal firstNotice) then 2 else 0

def disclosureEquilibrium (c : Charter) : Prop :=
  IsSPNE (utility (evidencePenalty c)) inquiry disclosurePlan

theorem disclosure_iff_mandate (c : Charter) :
    disclosureEquilibrium c ↔ c.documents = .direct ∧ c.IndependentMandate := by
  rw [← lead_survives_seal_iff c firstNotice]
  unfold disclosureEquilibrium evidencePenalty
  split_ifs with lead
  · exact ⟨fun _ => lead, fun _ => (spne_iff_disclosure_of_high_penalty (by norm_num) _).2 rfl⟩
  · refine ⟨fun hs => ?_, fun contra => (lead contra).elim⟩
    have same := (spne_iff_silence_of_low_penalty (by norm_num) _).1 hs
    exact Bool.noConfusion (congrArg Prod.fst same)

/-- Translate the charter's intake and mandatory-filing rules. A nonempty
report set triggers its protection test at the observed corroborator count. -/
def readProtocol (c : Charter) : SafeguardingProtocol :=
  { referenceProtocol with
    protectNow := fun reports witnesses => decide reports.Nonempty &&
      c.protectsNow { firstNotice with corroborators := witnesses.card }
    reportToAuthority :=
      { defaultDecision := fun duty privacy consent =>
          match duty with
          | .mandatory => c.civilSent firstNotice (.seal firstNotice)
          | .discretionary => consentBasedPolicy ⟨0, 0⟩ privacy consent
        dispatch := fun policy due duty privacy consent =>
          match duty with
          | .mandatory => if c.civilSent firstNotice (.seal firstNotice) then some due else none
          | .discretionary => if policy due privacy consent then some due else none } }

theorem intake_iff (c : Charter) : Invariant (readProtocol c) 0 ↔ c.extraRequired = 0 := by
  constructor
  · intro audit
    have test := audit {0} ∅ (by simp)
    simpa [readProtocol, Charter.protectsNow] using test
  · intro zero reports witnesses present
    simp [readProtocol, Charter.protectsNow, zero, present]

theorem referral_iff (c : Charter) : Invariant (readProtocol c) 6 ↔ c.referral = .mandatory := by
  constructor
  · intro audit
    have test := audit .confidential .withheld
    simpa [readProtocol, Charter.civilSent, firstNotice, OfficeMove.seal] using test
  · intro mandatory
    refine ⟨?_, ?_⟩
    · intro policy due duty privacy consent
      cases duty <;> simp [readProtocol, Charter.civilSent, firstNotice, mandatory]
    · intro due duty privacy consent
      cases duty <;> simp [readProtocol, consentBasedPolicy]

/-- These two protocol invariants and the equilibrium test recover exactly the
structural robustness specification, quantified over all notices and vetoes. -/
theorem charter_iff_protocol_and_game (c : Charter) :
    c.BreaksCapture ↔ Invariant (readProtocol c) 0 ∧
      disclosureEquilibrium c ∧ Invariant (readProtocol c) 6 := by
  rw [breaksCapture_iff_four_safeguards, intake_iff, disclosure_iff_mandate, referral_iff]
  exact ⟨fun ⟨a, b, d, e⟩ => ⟨a, ⟨b, d⟩, e⟩, fun ⟨a, ⟨b, d⟩, e⟩ => ⟨a, b, d, e⟩⟩

/-- Removing funding independence preserves both intake rules while replacing
disclosure with silence as the unique subgame-perfect strategy profile. -/
theorem budget_veto_witness :
    let c := omitSafeguard .freezeBudget
    Invariant (readProtocol c) 0 ∧ Invariant (readProtocol c) 6 ∧ ¬ c.BreaksCapture ∧
      ∀ s, IsSPNE (utility (evidencePenalty c)) inquiry s ↔ s = silencePlan := by
  let c := omitSafeguard .freezeBudget
  have sealedOff : firstNotice.lead ∉ c.actionable firstNotice (.seal firstNotice) := by decide
  have penalty : evidencePenalty c = 0 := ite_eq_right sealedOff
  refine ⟨(intake_iff c).2 rfl, (referral_iff c).2 rfl, ?_, ?_⟩
  · intro robust
    exact sealedOff ((lead_survives_seal_iff c firstNotice).2
      ((disclosure_iff_mandate c).1 ((charter_iff_protocol_and_game c).1 robust).2.1))
  · intro s
    change IsSPNE (utility (evidencePenalty c)) inquiry s ↔ _
    rw [penalty]
    exact spne_iff_silence_of_low_penalty (by norm_num) s

end Oversight

/-! ## A single frame for quantification, positivity and the collapse taxonomy -/

namespace Modality

open DDF.Interop.BenzmuellerModalUltrafilter
open DDF.Interop.HigherOrderModalLogicQuantifiers
open DDF.Meta.ModalCollapseMasterTaxonomy

/-- The domain at a world is exactly its population. Both translations retain
accessibility, including empty successor sets and edges between distinct worlds. -/
def domainEquiv (W C : Type*) : CreationModel W C ≃ VaryingDomainFrame W C where
  toFun M := ⟨M.frame, M.population⟩
  invFun F := ⟨F.toKripkeFrame, F.existsAt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem population_fixed_iff_barcan {W C : Type*} (M : CreationModel W C) (w : W) :
    M.L3 w ↔ ((domainEquiv W C M).BarcanAt w ∧ (domainEquiv W C M).ConverseBarcanAt w) := by
  rw [VaryingDomainFrame.barcanAt_iff, VaryingDomainFrame.converseBarcanAt_iff]
  exact ⟨fun fixed => ⟨fun v edge => (fixed v edge).le, fun v edge => (fixed v edge).ge⟩,
    fun ⟨shrink, expand⟩ v edge => Set.Subset.antisymm (shrink v edge) (expand v edge)⟩

theorem global_iff_rigid {W C E : Type*} (M : CreationModel W C)
    (P : PositivityFilter W E) (filterLaw : P.IsModalUltrafilter) :
    M.L4 ↔ PositivityRigid M.frame P :=
  modal_collapse_iff_positivity_rigidity M.frame P filterLaw

/-- Decorating the separating models with a single principal generator
preserves the exact implication row for each of the five levels. -/
theorem all_levels_with_ultrafilter (a : Level) :
    ∃ (M : CreationModel (Option Bool) Bool) (P : PositivityFilter (Option Bool) Bool),
      P.IsPrincipalModalUltrafilter false ∧ Equivalence M.frame.access ∧
      (∀ b, b.Holds M Countermodels.actual ↔ a.Entails b) ∧
      (PositivityRigid M.frame P ↔ a.Entails .globalCollapse) ∧
      (((domainEquiv _ _ M).BarcanAt Countermodels.actual ∧
        (domainEquiv _ _ M).ConverseBarcanAt Countermodels.actual) ↔ a.Entails .determinate) := by
  let M := (Countermodels.model a).toModel
  let P : PositivityFilter (Option Bool) Bool := .principal false
  have principal := PositivityFilter.principal_isPrincipalModalUltrafilter (W := Option Bool) false
  exact ⟨M, P, principal, Countermodels.equivalence_access a, Countermodels.exact_row a,
    (global_iff_rigid M P principal.1).symm.trans (Countermodels.exact_row a .globalCollapse),
    (population_fixed_iff_barcan M _).symm.trans (Countermodels.exact_row a .determinate)⟩

/-- Even *both* Barcan laws at every world and a fixed principal generator
are compatible with a contingent proposition on a reflexive, symmetric, transitive frame. -/
theorem constant_domains_without_collapse :
    ∃ (M : CreationModel Bool Unit) (P : PositivityFilter Bool Unit),
      P.IsPrincipalModalUltrafilter () ∧ Equivalence M.frame.access ∧
      (domainEquiv _ _ M).BarcanValid ∧ (domainEquiv _ _ M).ConverseBarcanValid ∧
      ¬ PositivityRigid M.frame P ∧ ¬ M.L4 := by
  let M : CreationModel Bool Unit := ⟨⟨fun _ _ => True⟩, fun _ => Set.univ⟩
  let P : PositivityFilter Bool Unit := .principal ()
  have fixed (w : Bool) : M.L3 w := fun _ _ => rfl
  have contingent : ¬ M.L4 := fun collapse =>
    Bool.noConfusion (collapse ({false} : Set Bool) (Set.mem_singleton false) true trivial)
  have principal := PositivityFilter.principal_isPrincipalModalUltrafilter (W := Bool) ()
  exact ⟨M, P, principal, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun w => ((population_fixed_iff_barcan M w).1 (fixed w)).1,
    fun w => ((population_fixed_iff_barcan M w).1 (fixed w)).2,
    fun rigid => contingent ((global_iff_rigid M P principal.1).2 rigid), contingent⟩

end Modality

/-! ## Lookup by shared structure -/

inductive StructureFamily where
  | causalOrder | information | landscape | bearerFloors | oversight | modality
  deriving DecidableEq, Repr

instance : Fintype StructureFamily where
  elems := {.causalOrder, .information, .landscape, .bearerFloors, .oversight, .modality}
  complete f := by cases f <;> decide

namespace StructureFamily

open RealityDomainLayer
open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
open DDF.Meta.ModalCollapseMasterTaxonomy (CreationModel)

/-- Participating umbrellas for the indexed comparisons. -/
def layers : StructureFamily → Finset RealityDomainLayer
  | .causalOrder => {.foundations, .physics, .history}
  | .information => {.foundations, .physics, .interop}
  | .landscape => {.foundations, .mindAndLanguage, .corruptionAndFormation, .interop}
  | .bearerFloors => {.foundations, .mindAndLanguage, .corruptionAndFormation}
  | .oversight => {.corruptionAndFormation, .interop, .meta}
  | .modality => {.foundations, .interop, .meta}

/-- A lookup returns a typed mathematical conclusion rather than a declaration name. -/
def Conclusion : StructureFamily → Prop
  | .causalOrder => ∀ (A I : Type) [Fintype I] (G : RankedDAG A) (tip : I → A),
      Stemma G → Resolved G tip → Nonempty (G.Reach ≃r
        (fun a b : Set.range (clade G tip) => b.val ⊆ a.val))
  | .information => ∀ (I : Type) [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) (p : I → ℝ)
      (hT : T ∈ doublyStochastic ℝ I) (hp : IsProbabilityOn univ p),
      entropy univ p < entropy univ (T *ᵥ p) ↔
        ∃ i, let X := Information.rowExperiment hT hp i
             X.risk X.posterior < brierLoss X.prior X.prior
  | .landscape => ∀ (d h : ℝ), 0 ≤ d →
      ((∀ b, Landscape.sweep d h (b, b) = (b, b)) ↔ |h| ≤ d)
  | .bearerFloors => ∀ bound : ℝ, ¬ ∀ (life : Life Bool Unit) (g : Grant Bool Unit),
      bound < ∑ p : Bool, g.utility (fun _ => 0) p → ∀ k, owed life (g.credit (fun _ => 0)) k = 0
  | .oversight => ∀ c : Charter, c.BreaksCapture ↔ Invariant (Oversight.readProtocol c) 0 ∧
      Oversight.disclosureEquilibrium c ∧ Invariant (Oversight.readProtocol c) 6
  | .modality => ∀ (W C : Type) (M : CreationModel W C) (w : W), M.L3 w ↔
      ((Modality.domainEquiv W C M).BarcanAt w ∧ (Modality.domainEquiv W C M).ConverseBarcanAt w)

theorem comparison : (f : StructureFamily) → f.Conclusion
  | .causalOrder => fun _ _ _ _ _ tree sample => ⟨CausalOrder.cladeIso tree sample⟩
  | .information => fun _ _ _ _ _ => Information.entropy_rises_iff_brier_improves
  | .landscape => fun _ h hd => Landscape.both_branches_stay_iff hd h
  | .bearerFloors => BearerFloors.no_aggregate_redress_threshold
  | .oversight => Oversight.charter_iff_protocol_and_game
  | .modality => fun _ _ => Modality.population_fixed_iff_barcan

/-- The dependency table covers every umbrella. Every row supplies both its
comparison proof and the imported signatures for the layers named in that row. -/
theorem master_index :
    univ.biUnion layers = univ ∧
      ∀ f : StructureFamily, f.Conclusion ∧ ∀ l ∈ f.layers, l.Signature :=
  ⟨by decide, fun f => ⟨f.comparison, fun l _ => l.certified⟩⟩

end StructureFamily

end

end DDF.DeepReality.UnifiedMathematicalFoundationsIndex
