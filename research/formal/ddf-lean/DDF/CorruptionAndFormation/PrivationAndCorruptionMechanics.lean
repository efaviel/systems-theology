import DDF.Reality.GoodPrivationAndSuffering
import DDF.Foundations.InformationAndCoding
import Mathlib

/-!
# Privation and corruption mechanics

Each component has an underlying capacity and a level of service directed to its
proper end. A diversion draws on the service still available at its target and on
the joint activity of its enabling components. It can occur in an already injured
system. The intact architecture with the same capacities supplies its reference.

Two specializations address different questions. Uniform resampling counts the
ways a conjunction of binary invariants can fail. Nonnegative linear transport
measures how much of one local loss reaches a later observation.
-/

namespace DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics

open DDF.Reality.GoodPrivationAndSuffering
open DDF.Foundations.InformationAndCoding
open scoped NNReal BigOperators Matrix

noncomputable section

variable {ι : Type*}

/-- Service is the portion of capacity presently serving its intended function.
The design requires the whole of that designated capacity at each component. -/
@[ext] structure System (ι : Type*) where
  capacity : ι → ℝ≥0
  service : ι → ℝ≥0
  bounded : ∀ i, service i ≤ capacity i

def GoodDesign (s : System ι) : Prop := ∀ i, s.service i = s.capacity i

def intact (c : ι → ℝ≥0) : System ι := ⟨c, c, fun _ ↦ le_rfl⟩

def System.profile (s : System ι) : GoodProfile Unit ι where
  capacity _ := s.capacity
  due _ := s.capacity
  realized _ := s.service
  realized_le_capacity _ := s.bounded

/-- Capacities determine a unique coherent reference, even for an injured system. -/
theorem coherent_reference (s : System ι) :
    ∃! w : System ι, GoodDesign w ∧ w.capacity = s.capacity := by
  refine ⟨intact s.capacity, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  rintro w ⟨hw, hc⟩
  exact System.ext hc ((funext hw).trans hc)

theorem damage_at (s : System ι) (i : ι) :
    damage s.profile () i = (s.capacity i : ℝ) - s.service i := by
  apply max_eq_right
  exact sub_nonneg.mpr (by exact_mod_cast s.bounded i)

/-- The support lists capacities jointly exercised in a diversion. The gain
converts their product into units of target service. A zero gain is permitted. -/
structure Diversion (ι : Type*) where
  target : ι
  support : Finset ι
  requires_support : support.Nonempty
  gain : ℝ≥0

def Diversion.draw (d : Diversion ι) (s : System ι) : ℝ≥0 :=
  min (s.service d.target) (d.gain * ∏ j ∈ d.support, s.service j)

/-- Only service at the target is diverted. The underlying capacities persist. -/
def Corrupt [DecidableEq ι] (d : Diversion ι) (s : System ι) : System ι where
  capacity := s.capacity
  service := Function.update s.service d.target (s.service d.target - d.draw s)
  bounded i := by
    by_cases h : i = d.target
    · subst i
      simpa using (tsub_le_self.trans (s.bounded d.target) :
        s.service d.target - d.draw s ≤ s.capacity d.target)
    · simpa [Function.update_of_ne h] using s.bounded i

theorem draw_pos_iff (d : Diversion ι) (s : System ι) :
    0 < d.draw s ↔ 0 < s.service d.target ∧ 0 < d.gain ∧
      ∀ j ∈ d.support, 0 < s.service j := by
  simp only [Diversion.draw, lt_min_iff, pos_iff_ne_zero, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]

section DiversionLaws

variable [DecidableEq ι]

/-- The input decomposes into surviving service and a loss concentrated at one site. -/
theorem service_balance (d : Diversion ι) (s : System ι) :
    s.service = (Corrupt d s).service + Pi.single d.target (d.draw s) := by
  funext i
  by_cases h : i = d.target
  · subst i
    simpa [Corrupt] using (tsub_add_cancel_of_le (min_le_left _ _) :
      s.service d.target - d.draw s + d.draw s = s.service d.target).symm
  · simp [Corrupt, h]

/-- Effectiveness is an observable change of state. Its numerical criterion
follows from local balance in one direction and equality of both fields in the other. -/
theorem effective_iff_draw_pos (d : Diversion ι) (s : System ι) :
    Corrupt d s ≠ s ↔ 0 < d.draw s := by
  constructor
  · intro h
    by_contra! hz
    have hzero := le_antisymm hz zero_le
    apply h
    exact System.ext rfl (by simpa [hzero] using (service_balance d s).symm)
  · intro hp heq
    have h := congrFun (service_balance d s) d.target
    rw [heq] at h
    simp [hp.ne'] at h

/-- The increase in the bearer's damage is exactly the service taken, including
when the target already had a shortfall. -/
theorem damage_increment (d : Diversion ι) (s : System ι) :
    damage (Corrupt d s).profile () d.target =
      damage s.profile () d.target + d.draw s := by
  have h := congrFun (service_balance d s) d.target
  simp only [Pi.add_apply, Pi.single_eq_same] at h
  have hr := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
  simp only [NNReal.coe_add] at hr
  rw [damage_at, damage_at]
  change (s.capacity d.target : ℝ) - _ = _
  linarith

/-- An effective corruption has a coherent reference with exactly its surviving
capacities. Every required enabler was functioning, every such capacity persists,
and the target now exhibits a grounded privation. -/
theorem corruption_presupposes_good_order (d : Diversion ι) (s : System ι)
    (act : Corrupt d s ≠ s) :
    (∃! w : System ι, GoodDesign w ∧ w.capacity = (Corrupt d s).capacity) ∧
      0 < s.service d.target ∧ Privation (Corrupt d s).profile () d.target ∧
      (∀ j ∈ d.support, 0 < s.service j ∧ PrimaryGood (Corrupt d s).profile () j) ∧
      (∃ j ∈ d.support, PrimaryGood (Corrupt d s).profile () j) := by
  have hp := (effective_iff_draw_pos d s).1 act
  obtain ⟨ht, _, hs⟩ := (draw_pos_iff d s).1 hp
  have live (j) (hj : j ∈ d.support) : PrimaryGood (Corrupt d s).profile () j :=
    (hs j hj).trans_le (s.bounded j)
  obtain ⟨j, hj⟩ := d.requires_support
  refine ⟨coherent_reference s, ht, ?_, fun k hk ↦ ⟨hs k hk, live k hk⟩, j, hj, live j hj⟩
  apply (damage_pos_iff_privation _ _ _).1
  rw [damage_increment]
  exact add_pos_of_nonneg_of_pos (le_max_left _ _) (by exact_mod_cast hp)

/-- Removing even one required enabler prevents the act, for any gain. -/
theorem missing_enabler_prevents_corruption (d : Diversion ι) (s : System ι)
    {j : ι} (hj : j ∈ d.support) (absent : s.service j = 0) : Corrupt d s = s := by
  by_contra act
  have live := ((corruption_presupposes_good_order d s act).2.2.2.1 j hj).1
  simp [absent] at live

end DiversionLaws

/-! ## The finite service budget -/

section Budget

variable [Fintype ι] [DecidableEq ι]

def totalService (s : System ι) : ℝ≥0 := ∑ i, s.service i

/-- Each diversion spends exactly its draw from the total stock of service. -/
theorem total_service_balance (d : Diversion ι) (s : System ι) :
    totalService s = totalService (Corrupt d s) + d.draw s := by
  have h := congrArg (fun v : ι → ℝ≥0 ↦ ∑ i, v i) (service_balance d s)
  simpa [totalService, Finset.sum_add_distrib, Pi.single_apply] using h

/-- Surviving service and cumulative draws account for the entire initial budget. -/
theorem trace_budget (s : ℕ → System ι) (d : ℕ → Diversion ι)
    (step : ∀ t, s (t + 1) = Corrupt (d t) (s t)) (n : ℕ) :
    totalService (s 0) = totalService (s n) + ∑ t ∈ Finset.range n, (d t).draw (s t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have oneStep := total_service_balance (d n) (s n)
    rw [← step n] at oneStep
    rw [Finset.sum_range_succ, ih, oneStep]
    ac_rfl

/-- Even one effective step rules out a closed cycle driven entirely by diversions.
The conclusion also applies when the other steps fail to draw any service. -/
theorem no_effective_cycle (s : ℕ → System ι) (d : ℕ → Diversion ι)
    (step : ∀ t, s (t + 1) = Corrupt (d t) (s t)) {t n : ℕ}
    (earlier : t < n) (act : s (t + 1) ≠ s t) : s n ≠ s 0 := by
  intro cycle
  rw [step t] at act
  have positive : 0 < ∑ k ∈ Finset.range n, (d k).draw (s k) :=
    (Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ zero_le)).2
      ⟨t, Finset.mem_range.mpr earlier, (effective_iff_draw_pos _ _).1 act⟩
  have budget := trace_budget s d step n
  rw [cycle] at budget
  exact (lt_add_of_pos_right _ positive).ne budget

end Budget

/-! ## A supported distortion -/

inductive Faculty
  | life | agency | language | trust | regularity | testimony
  deriving DecidableEq

/-- Distorting testimony uses living agency, language, trust, and physical regularity. -/
def distortTestimony : Diversion Faculty where
  target := .testimony
  support := {.life, .agency, .language, .trust, .regularity}
  requires_support := ⟨.life, by simp⟩
  gain := 1

theorem distortion_with_intact_enablers :
    let s := intact (fun _ : Faculty ↦ 1)
    let t := Corrupt distortTestimony s
    GoodDesign s ∧ t ≠ s ∧ damage t.profile () .testimony = 1 ∧
      ∀ j ∈ distortTestimony.support, t.service j = 1 := by
  dsimp only
  refine ⟨fun _ ↦ rfl, (effective_iff_draw_pos _ _).2 ?_, ?_, ?_⟩
  · norm_num [Diversion.draw, distortTestimony, intact]
  · norm_num [damage_at, Corrupt, Diversion.draw, distortTestimony, intact]
  · intro j hj
    have h : j ≠ .testimony := by
      intro heq
      subst j
      simp [distortTestimony] at hj
    simp [Corrupt, distortTestimony, intact, h]

/-! ## Simultaneous invariants under uniform resampling -/

abbrev Word (n : ℕ) := Fin n → Bool

def realizedWord {n : ℕ} (w : Word n) : System (Fin n) where
  capacity _ := 1
  service i := if w i then 1 else 0
  bounded i := by cases w i <;> simp

def fullWord (n : ℕ) : Word n := fun _ ↦ true

/-- A unit diversion at one bit draws on that bit's own service. -/
def bitFault {n : ℕ} (i : Fin n) : Diversion (Fin n) :=
  ⟨i, {i}, Finset.singleton_nonempty _, 1⟩

theorem bit_fault_is_diversion {n : ℕ} (w : Word n) (i : Fin n) :
    Corrupt (bitFault i) (realizedWord w) = realizedWord (Function.update w i false) := by
  refine System.ext rfl ?_
  funext j
  by_cases h : j = i
  · subst j
    simp [Corrupt, Diversion.draw, bitFault, realizedWord]
  · simp [Corrupt, bitFault, realizedWord, h]

theorem coherent_word_iff {n : ℕ} (w : Word n) :
    GoodDesign (realizedWord w) ↔ w = fullWord n := by
  constructor
  · intro good
    funext i
    have hi := good i
    cases h : w i <;> simp_all [realizedWord, fullWord]
  · rintro rfl
    exact fun _ ↦ rfl

/-- An isolated fault destroys global coherence even when all other bits are sound. -/
theorem single_fault_breaks_design {n : ℕ} (i : Fin n) :
    let w := Function.update (fullWord n) i false
    ¬ GoodDesign (realizedWord w) ∧ ∀ j ≠ i, w j = true := by
  dsimp only
  refine ⟨fun h ↦ ?_, fun j hj ↦ Function.update_of_ne hj ..⟩
  have hi := congrFun ((coherent_word_iff _).1 h) i
  simp [fullWord] at hi

def coherentWords (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w ↦ GoodDesign (realizedWord w)

def brokenWords (n : ℕ) : Finset (Word n) := Finset.univ \ coherentWords n

theorem coherentWords_eq (n : ℕ) : coherentWords n = {fullWord n} := by
  classical
  ext w
  simp [coherentWords, coherent_word_iff]

theorem configuration_counts (n : ℕ) :
    Fintype.card (Word n) = 2 ^ n ∧
      (coherentWords n).card = 1 ∧ (brokenWords n).card = 2 ^ n - 1 := by
  have total : Fintype.card (Word n) = 2 ^ n := by simp [Word]
  simp [total, coherentWords_eq, brokenWords, Finset.card_sdiff_of_subset]

/-- One trial redraws every bit uniformly, independently of the starting word.
The sum is over actual outcomes of the specified event. -/
def redrawMass {n : ℕ} (event : Finset (Word n)) : ℝ :=
  ∑ w ∈ event, uniformMass Finset.univ w

/-- The event sum agrees with the uniform measure on the finite sample space. -/
theorem redrawMass_eq_measure {n : ℕ} (event : Finset (Word n)) :
    redrawMass event =
      ((MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Word n))) event).toReal := by
  classical
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  simp [redrawMass, uniformMass, div_eq_mul_inv]

theorem uniform_repair_and_disruption (n : ℕ) :
    redrawMass (coherentWords n) = ((2 : ℝ) ^ n)⁻¹ ∧
      redrawMass (brokenWords n) = 1 - ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨total, good, bad⟩ := configuration_counts n
  have pos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
  simp only [redrawMass, uniformMass, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, total, good, bad, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sub pos, one_mul]
  constructor
  · trivial
  · field_simp

/-- From two bits onward a redraw is at least three times as likely to miss the
design as to hit it. One bit gives an exact tie. -/
theorem disruption_dominates_repair {n : ℕ} (hn : 2 ≤ n) :
    3 * redrawMass (coherentWords n) ≤ redrawMass (brokenWords n) ∧
      redrawMass (coherentWords n) < redrawMass (brokenWords n) := by
  obtain ⟨hg, hb⟩ := uniform_repair_and_disruption n
  rw [hg, hb]
  have four : (4 : ℝ) ≤ 2 ^ n :=
    calc
      (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have quarter : ((2 : ℝ) ^ n)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) four
  constructor <;> linarith

theorem small_system_boundaries :
    redrawMass (coherentWords 0) = 1 ∧ redrawMass (brokenWords 0) = 0 ∧
      redrawMass (coherentWords 1) = 1 / 2 ∧ redrawMass (brokenWords 1) = 1 / 2 := by
  norm_num [(uniform_repair_and_disruption 0).1, (uniform_repair_and_disruption 0).2,
    (uniform_repair_and_disruption 1).1, (uniform_repair_and_disruption 1).2]

open Filter Topology in
/-- In the limit of many required invariants, random repair vanishes and random
disruption has probability tending to one. -/
theorem redraw_limits :
    Tendsto (fun n ↦ redrawMass (coherentWords n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ redrawMass (brokenWords n)) atTop (𝓝 1) := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
  constructor
  · simpa only [(uniform_repair_and_disruption _).1, inv_pow] using decay
  · simpa only [(uniform_repair_and_disruption _).2, inv_pow, sub_zero] using decay.const_sub 1

/-- The uniform redraw has exactly one bit of entropy per invariant. Every
normalized law on these words has entropy bounded by that same number. -/
theorem redraw_entropy (n : ℕ) :
    entropy (Finset.univ : Finset (Word n)) (uniformMass Finset.univ) = n ∧
      ∀ p : Word n → ℝ, IsProbabilityOn Finset.univ p → entropy Finset.univ p ≤ n := by
  have h := entropy_uniform (Finset.univ_nonempty : (Finset.univ : Finset (Word n)).Nonempty)
  rw [Finset.card_univ, (configuration_counts n).1] at h
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  exact ⟨h, fun p hp ↦ (uniform_maximizes hp Finset.univ_nonempty).trans h.le⟩

/-- Directed restoration puts unit mass on coherent outcomes for every size.
This supplies a countermodel to extending the redraw odds to arbitrary repair laws. -/
theorem directed_repair (n : ℕ) :
    ∃ p : Word n → ℝ, IsProbabilityOn Finset.univ p ∧
      (∑ w ∈ coherentWords n, p w) = 1 ∧ entropy Finset.univ p = 0 := by
  classical
  refine ⟨fun w ↦ if w = fullWord n then 1 else 0, ?_, ?_, entropy_pointMass _ _⟩
  · exact (pointMass_isProbabilityOn_iff _ _).2 (Finset.mem_univ _)
  · simp [coherentWords_eq]

/-! ## Weighted causal dependence -/

section Composition

open CategoryTheory
universe u
variable {X Y Z : Type u}

/-- Positive transfer gives the relation from suppliers to recipients. -/
def dependency (M : Matrix Y X ℝ≥0) : RelCat.Hom X Y :=
  .ofRel {p : X × Y | 0 < M p.2 p.1}

/-- Taking positive support commutes with composition, including between layers
of different sizes. Nonnegative contributions along parallel routes cannot cancel. -/
theorem dependency_comp [Fintype Y] (A : Matrix Y X ℝ≥0) (B : Matrix Z Y ℝ≥0) :
    dependency (B * A : Matrix Z X ℝ≥0) =
      CategoryStruct.comp (obj := RelCat) (dependency A) (dependency B) := by
  apply RelCat.Hom.ext
  ext ⟨i, k⟩
  change 0 < (B * A) k i ↔ ∃ j, 0 < A j i ∧ 0 < B k j
  rw [Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ zero_le)]
  simp only [Finset.mem_univ, true_and, pos_iff_ne_zero, mul_ne_zero_iff]
  exact exists_congr fun _ ↦ and_comm

end Composition

section Cascade

variable [Fintype ι] [DecidableEq ι]

/-- Rows index recipients, columns index suppliers. Both reference capacity and
actual service are observed through the same nonnegative transport law. -/
def System.transport (s : System ι) (M : Matrix ι ι ℝ≥0) : System ι where
  capacity := M *ᵥ s.capacity
  service := M *ᵥ s.service
  bounded _ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (s.bounded j) zero_le

/-- A path of exactly the indicated length uses a positive coefficient at
every step. The path of length zero stays at its starting component. -/
def PathAt (M : Matrix ι ι ℝ≥0) : ℕ → ι → ι → Prop
  | 0, source, sink => sink = source
  | k + 1, source, sink => ∃ j, PathAt M k source j ∧ 0 < M sink j

theorem path_iff_positive_transfer (M : Matrix ι ι ℝ≥0) (k : ℕ) (source sink : ι) :
    PathAt M k source sink ↔ 0 < (M ^ k) sink source := by
  induction k generalizing sink with
  | zero =>
    by_cases h : sink = source <;> simp [PathAt, h]
  | succ k ih =>
    rw [pow_succ']
    change _ ↔ (source, sink) ∈ (dependency (M * M ^ k)).rel
    rw [dependency_comp (M ^ k) M]
    change _ ↔ ∃ j, 0 < (M ^ k) j source ∧ 0 < M sink j
    simp only [PathAt, ih]

/-- A localized deficit of size δ at i produces a deficit M j i times δ at j.
All other incoming service, including redundant supply, is accounted for on both sides. -/
theorem transfer_balance (M : Matrix ι ι ℝ≥0) {before after : ι → ℝ≥0}
    {i : ι} {δ : ℝ≥0} (localLoss : before = after + Pi.single i δ) (j : ι) :
    (M *ᵥ before) j = (M *ᵥ after) j + M j i * δ := by
  rw [localLoss, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_single]
  rfl

/-- At any horizon the additional real-valued damage is exactly the local
diversion times the total weight of paths ending at this observation. -/
theorem cascade_damage (d : Diversion ι) (s : System ι) (M : Matrix ι ι ℝ≥0)
    (k : ℕ) (j : ι) :
    damage ((Corrupt d s).transport (M ^ k)).profile () j =
      damage (s.transport (M ^ k)).profile () j + ↑((M ^ k) j d.target * d.draw s) := by
  have h := congrArg (fun a : ℝ≥0 ↦ (a : ℝ))
    (transfer_balance (M ^ k) (service_balance d s) j)
  simp only [NNReal.coe_add] at h
  simp only [damage_at, System.transport]
  change (((M ^ k) *ᵥ s.capacity) j : ℝ) - _ = _
  linarith

/-- Effective local damage propagates precisely to the causally dependent
observations at each layer. This includes systems with several paths to one recipient. -/
theorem downstream_cascade (d : Diversion ι) (s : System ι) (act : Corrupt d s ≠ s)
    (M : Matrix ι ι ℝ≥0) (k : ℕ) (j : ι) :
    damage (s.transport (M ^ k)).profile () j <
      damage ((Corrupt d s).transport (M ^ k)).profile () j ↔ PathAt M k d.target j := by
  rw [cascade_damage, lt_add_iff_pos_right, path_iff_positive_transfer]
  change 0 < (M ^ k) j d.target * d.draw s ↔ _
  exact mul_pos_iff_of_pos_right ((effective_iff_draw_pos d s).1 act)

/-- In the real linear extension, the marginal effect of withdrawing service at
one site is the negative path weight. A downstream reading is sensitive exactly
at the horizons admitting an active path. -/
theorem marginal_withdrawal (M : Matrix ι ι ℝ≥0) (k : ℕ) (v : ι → ℝ)
    (source sink : ι) (x : ℝ) :
    let W := (M ^ k).map (fun a : ℝ≥0 ↦ (a : ℝ))
    let reading := fun t : ℝ ↦ (W *ᵥ (v - Pi.single source t)) sink
    HasDerivAt reading (-(W sink source)) x ∧
      (deriv reading x < 0 ↔ PathAt M k source sink) := by
  intro W reading
  have linear : reading = fun t ↦ (W *ᵥ v) sink - W sink source * t := by
    funext t
    simp only [reading, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single]
    rfl
  have slope : HasDerivAt reading (-(W sink source)) x := by
    rw [linear]
    exact (hasDerivAt_const_mul (x := x) (W sink source)).const_sub ((W *ᵥ v) sink)
  exact ⟨slope, by rw [slope.deriv, neg_neg_iff_pos, path_iff_positive_transfer]; rfl⟩

/-- Cut one structural link in the first layer. Later layers keep their
original transfer law, so both observations use the same downstream network. -/
def sever (A : Matrix ι ι ℝ≥0) (source receiver : ι) : Matrix ι ι ℝ≥0 :=
  Matrix.of fun i j ↦ if receiver = i ∧ source = j then 0 else A i j

theorem sever_balance (A : Matrix ι ι ℝ≥0) (source receiver : ι) (v : ι → ℝ≥0) :
    A *ᵥ v = sever A source receiver *ᵥ v +
      Pi.single receiver (A receiver source * v source) := by
  have split : A = sever A source receiver + Matrix.single receiver source (A receiver source) := by
    ext i j
    by_cases h : receiver = i ∧ source = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [sever]
    · simp [sever, h]
  calc
    A *ᵥ v = (sever A source receiver + Matrix.single receiver source (A receiver source)) *ᵥ v :=
      congrArg (fun B : Matrix ι ι ℝ≥0 ↦ B *ᵥ v) split
    _ = _ := by rw [Matrix.add_mulVec, Matrix.single_mulVec]; rfl

/-- The lost reading factors into upstream flow, the removed coefficient,
and downstream gain. The product gives an exact test even for an idle link. -/
theorem severed_link_cascade (A M : Matrix ι ι ℝ≥0) (v : ι → ℝ≥0)
    (source receiver sink : ι) (k : ℕ) :
    let before := ((M ^ k) *ᵥ (A *ᵥ v)) sink
    let after := ((M ^ k) *ᵥ (sever A source receiver *ᵥ v)) sink
    before = after + (M ^ k) sink receiver * (A receiver source * v source) ∧
      (after < before ↔ 0 < v source ∧ 0 < A receiver source ∧ PathAt M k receiver sink) := by
  dsimp only
  have balance := transfer_balance (M ^ k) (sever_balance A source receiver v) sink
  refine ⟨balance, ?_⟩
  rw [balance, lt_add_iff_pos_right, path_iff_positive_transfer]
  simp only [pos_iff_ne_zero, mul_ne_zero_iff]
  tauto

end Cascade

/-- Two nonzero routes with opposite complex phases cancel exactly. Positive
support detects every loss in the nonnegative model because its paths add. -/
theorem phase_cancellation :
    ∃ (A : Matrix Bool Unit ℂ) (B : Matrix Unit Bool ℂ),
      (∀ j, B () j * A j () ≠ 0) ∧ B * A = 0 := by
  refine ⟨fun _ _ ↦ 1, fun _ j ↦ if j then Complex.I else -Complex.I, ?_, ?_⟩
  · intro j
    cases j <;> simp
  · ext i j
    change (∑ b : Bool, (if b then Complex.I else -Complex.I) * 1) = 0
    simp

/-- Each stage passes half its input to its immediate successor. -/
def halfChain : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  Matrix.of fun i j ↦ if i.val = j.val + 1 then 1 / 2 else 0

/-- Eight input units give one at the third successor. Cutting the first link
removes that unit. The recipient two further steps away is reached at depth two
and is still out of reach at depth one. -/
theorem three_stage_witness :
    let v := Pi.single (0 : Fin 4) (8 : ℝ≥0)
    ((halfChain ^ 2) *ᵥ (halfChain *ᵥ v)) 3 = 1 ∧
      ((halfChain ^ 2) *ᵥ (sever halfChain 0 1 *ᵥ v)) 3 = 0 ∧
      PathAt halfChain 2 1 3 ∧ ¬ PathAt halfChain 1 1 3 := by
  dsimp only
  simp only [path_iff_positive_transfer, pow_one, pow_two, Matrix.mulVec_apply_eq_sum,
    Matrix.mul_apply, Fin.sum_univ_succ]
  norm_num [halfChain, sever, Pi.single_apply, Fin.ext_iff]

end

end DDF.CorruptionAndFormation.PrivationAndCorruptionMechanics
