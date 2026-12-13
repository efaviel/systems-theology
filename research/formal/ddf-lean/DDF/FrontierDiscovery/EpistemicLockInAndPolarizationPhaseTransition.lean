import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Interop.StochasticMartingaleEpistemics
import Mathlib

/-!
# Information cascades and transparent Bayesian learning

Two equally likely states generate conditionally independent binary signals.
Agents maximize the probability of matching the state and follow their own
signal at indifference. An action observer integrates out the hidden signal.
A transparent observer sees the same stream without that loss of information.
-/

namespace DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Accuracy strictly between chance and perfect observation. -/
structure Accuracy where
  p : ℝ
  better : 1 / 2 < p
  imperfect : p < 1

namespace Accuracy

variable (a : Accuracy)

def q := 1 - a.p
theorem p_pos : 0 < a.p := by linarith [a.better]
theorem q_pos : 0 < a.q := sub_pos.mpr a.imperfect
theorem q_lt_p : a.q < a.p := by unfold q; linarith [a.better]
theorem total : a.p + a.q = 1 := by simp [q]
def unit : unitInterval := ⟨a.p, a.p_pos.le, a.imperfect.le⟩

end Accuracy

abbrev Stream := ℕ → Bool

def tail (x : Stream) : Stream := fun i ↦ x (i + 1)

/-- In either state a correct report has the same conditional probability. -/
def mass (a : Accuracy) (θ b : Bool) := if b = θ then a.p else a.q

abbrev coin (a : Accuracy) (θ : Bool) := bernoulliMeasure θ (!θ) a.unit
abbrev law (a : Accuracy) (θ : Bool) : Measure Stream :=
  Measure.infinitePi fun _ : ℕ ↦ coin a θ

private theorem coin_atom (a : Accuracy) (θ b : Bool) :
    (coin a θ).real {b} = mass a θ b := by
  cases θ <;> cases b <;>
    simp [Accuracy.unit, mass, Accuracy.q]

/-- The unused tail has the original law and is independent of the first draw. -/
private theorem head_tail_indep (a : Accuracy) (θ : Bool) :
    IndepFun (fun x : Stream ↦ x 0) tail (law a θ) := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ ↦ coin a θ)
    (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hd : Disjoint ({0} : Set ℕ) (Ioi 0) := by simp
  have H := h.indepFun_set _ _ hd (fun i ↦ measurable_pi_apply i)
  let headFn := fun f : ({0} : Set ℕ) → Bool ↦ f ⟨0, by simp⟩
  let tailFn := fun (f : Ioi (0 : ℕ) → Bool) (i : ℕ) ↦ f ⟨i+1, by simp⟩
  exact H.comp (show Measurable headFn by fun_prop)
    (show Measurable tailFn by fun_prop)

/-- A specified first bit followed by an arbitrary measurable tail event. -/
def prependEvent (b : Bool) (E : Set Stream) : Set Stream :=
  {x | x 0 = b ∧ tail x ∈ E}

private theorem measurable_prepend (b : Bool) {E : Set Stream} (hE : MeasurableSet E) :
    MeasurableSet (prependEvent b E) :=
  (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
    (hE.preimage (show Measurable tail by unfold tail; fun_prop))

private theorem prob_prepend (a : Accuracy) (θ b : Bool) {E : Set Stream}
    (hE : MeasurableSet E) :
    (law a θ).real (prependEvent b E) = mass a θ b * (law a θ).real E := by
  have ht : Measurable tail := by unfold tail; fun_prop
  have shift : (law a θ).map tail = law a θ :=
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i : ℕ ↦ i+1) Nat.succ_injective
  have joint := (indepFun_iff_measure_inter_preimage_eq_mul.mp (head_tail_indep a θ))
    {b} E (measurableSet_singleton _) hE
  change ((law a θ) ((fun x : Stream ↦ x 0) ⁻¹' {b} ∩ tail ⁻¹' E)).toReal = _
  rw [joint, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    ← Measure.map_apply ht hE, shift, Measure.infinitePi_map_eval, ENNReal.toReal_mul]
  exact congrArg (· * (law a θ).real E) (coin_atom a θ b)

private theorem branch_partition (E : Bool → Set Stream) :
    {x : Stream | tail x ∈ E (x 0)} =
      prependEvent false (E false) ∪ prependEvent true (E true) := by
  ext x
  cases h : x 0 <;> simp [prependEvent, h]

/-- Every binary event tree branches by conditioning on the first signal. -/
private theorem prob_branch (a : Accuracy) (θ : Bool) (E : Bool → Set Stream)
    (hE : ∀ b, MeasurableSet (E b)) :
    (law a θ).real {x | tail x ∈ E (x 0)} =
      mass a θ false * (law a θ).real (E false) +
      mass a θ true * (law a θ).real (E true) := by
  have hd : Disjoint (prependEvent false (E false)) (prependEvent true (E true)) := by
    rw [Set.disjoint_left]
    rintro x ⟨hf, _⟩ ⟨ht, _⟩
    simp_all
  rw [branch_partition, measureReal_union hd (measurable_prepend _ (hE _)),
    prob_prepend _ _ _ (hE _), prob_prepend _ _ _ (hE _)]

/-- The five distinguishable public evidence balances before the next vote. -/
inductive State
  | lowLock | low | neutral | high | highLock
  deriving DecidableEq, Repr

open State

def score : State → ℤ
  | lowLock => -2 | low => -1 | neutral => 0 | high => 1 | highLock => 2

def sign (b : Bool) : ℤ := if b then 1 else -1

/-- At posterior odds one, the agent follows the private signal. -/
def vote : State → Bool → Bool
  | lowLock, _ => false
  | highLock, _ => true
  | _, b => b

/-- The observer's update takes the public action as its sole observation. -/
def update : State → Bool → State
  | lowLock, _ => lowLock
  | low, false => lowLock
  | low, true => neutral
  | neutral, false => low
  | neutral, true => high
  | high, false => neutral
  | high, true => highLock
  | highLock, _ => highLock

/-- Likelihood of the observed vote, marginalizing over both hidden bits. -/
def actionMass (a : Accuracy) (θ : Bool) (z : State) (v : Bool) : ℝ :=
  (if vote z false = v then mass a θ false else 0) +
  (if vote z true = v then mass a θ true else 0)

def odds (a : Accuracy) (z : State) : ℝ := (a.p / a.q) ^ score z

private theorem odds_update (a : Accuracy) (z : State) (v : Bool) :
    actionMass a true z v * odds a z =
      actionMass a false z v * odds a (update z v) := by
  cases z <;> cases v <;> norm_num [actionMass, update, vote, odds, score, mass, add_comm a.q a.p] <;>
    field_simp [a.p_pos.ne', a.q_pos.ne']

def observe (z : State) (vs : List Bool) := vs.foldl update z

/-- The event that the observed public transcript is exactly the specified prefix. -/
def transcript (z : State) : List Bool → Set Stream
  | [] => univ
  | v :: vs => {x | vote z (x 0) = v ∧ tail x ∈ transcript (update z v) vs}

private theorem measurable_transcript (z : State) (vs : List Bool) :
    MeasurableSet (transcript z vs) := by
  induction vs generalizing z with
  | nil => exact MeasurableSet.univ
  | cons v vs ih =>
    change MeasurableSet ({x : Stream | vote z (x 0) = v} ∩
      tail ⁻¹' transcript (update z v) vs)
    apply MeasurableSet.inter
    · exact ((Measurable.of_discrete : Measurable (vote z)).comp (measurable_pi_apply 0))
        (measurableSet_singleton v)
    · exact (ih _).preimage (show Measurable tail by unfold tail; fun_prop)

private theorem prob_vote_and_tail (a : Accuracy) (θ : Bool) (z : State)
    (v : Bool) (T : Set Stream) (hT : MeasurableSet T) :
    (law a θ).real {x | vote z (x 0) = v ∧ tail x ∈ T} =
      actionMass a θ z v * (law a θ).real T := by
  let E := fun b ↦ if vote z b = v then T else ∅
  have heq : {x : Stream | vote z (x 0) = v ∧ tail x ∈ T} = {x | tail x ∈ E (x 0)} := by
    ext x
    by_cases h : vote z (x 0) = v <;> simp [E, h]
  rw [heq, prob_branch a θ E (fun b ↦ by
    dsimp [E]; split <;> simp [hT])]
  dsimp [E, actionMass]
  split_ifs <;> try simp
  ring

private theorem prob_transcript_cons (a : Accuracy) (θ : Bool) (z : State)
    (v : Bool) (vs : List Bool) :
    (law a θ).real (transcript z (v :: vs)) =
      actionMass a θ z v * (law a θ).real (transcript (update z v) vs) :=
  prob_vote_and_tail a θ z v _ (measurable_transcript _ _)

/-- An agent's information event contains the public history and the fresh private bit. -/
def information (z : State) (vs : List Bool) (b : Bool) : Set Stream :=
  transcript z vs ∩ {x | x vs.length = b}

private theorem joint_mass (a : Accuracy) (θ : Bool) (z : State) (vs : List Bool) (b : Bool) :
    (law a θ).real (information z vs b) =
      (law a θ).real (transcript z vs) * mass a θ b := by
  induction vs generalizing z with
  | nil =>
    have heq : information z [] b = (fun x : Stream ↦ x 0) ⁻¹' {b} := by
      ext x
      simp [information, transcript]
    rw [heq, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      Measure.infinitePi_map_eval]
    simpa [transcript, measureReal_def] using coin_atom a θ b
  | cons v vs ih =>
    have heq : information z (v :: vs) b =
        {x | vote z (x 0) = v ∧ tail x ∈ information (update z v) vs b} := by
      ext x
      simp [information, transcript, tail, and_assoc]
    have hm : MeasurableSet (information (update z v) vs b) :=
      (measurable_transcript _ _).inter
        (measurableSet_eq_fun (measurable_pi_apply vs.length) measurable_const)
    rw [heq, prob_vote_and_tail _ _ _ _ _ hm, ih, prob_transcript_cons, mul_assoc]

/-- Bayes' identity for actual transcript probabilities, including impossible prefixes. -/
theorem transcript_bayes (a : Accuracy) (z : State) (vs : List Bool) :
    (law a true).real (transcript z vs) * odds a z =
      (law a false).real (transcript z vs) * odds a (observe z vs) := by
  induction vs generalizing z with
  | nil => simp [transcript, observe]
  | cons v vs ih =>
    rw [prob_transcript_cons, prob_transcript_cons]
    change _ = _ * odds a (observe (update z v) vs)
    linear_combination
      (law a true).real (transcript (update z v) vs) * odds_update a z v +
      actionMass a false z v * ih (update z v)

/-- Joint posterior odds after public votes and one's own independent observation. -/
theorem private_posterior_odds (a : Accuracy) (vs : List Bool) (b : Bool)
    (hv : 0 < (law a false).real (transcript neutral vs)) :
    (law a true).real (information neutral vs b) /
      (law a false).real (information neutral vs b) =
      (a.p / a.q) ^ (score (observe neutral vs) + sign b) := by
  have h := transcript_bayes a neutral vs
  simp [odds, score] at h
  rw [joint_mass, joint_mass, zpow_add₀ (div_pos a.p_pos a.q_pos).ne', h]
  cases b <;> simp [mass, sign] <;> field_simp [hv.ne', a.p_pos.ne', a.q_pos.ne'] <;> rfl

/-- Exact decision criterion, including the equality case. -/
theorem vote_bayes_iff (a : Accuracy) (z : State) (b : Bool) :
    vote z b = true ↔
      1 < (a.p / a.q) ^ (score z + sign b) ∨ (score z + sign b = 0 ∧ b = true) := by
  rw [one_lt_zpow_iff_right₀ ((one_lt_div a.q_pos).2 a.q_lt_p)]
  cases z <;> cases b <;> decide

private theorem reachable_positive (a : Accuracy) (θ : Bool) (z : State) (vs : List Bool)
    {x : Stream} (hx : x ∈ transcript z vs) : 0 < (law a θ).real (transcript z vs) := by
  induction vs generalizing z x with
  | nil => simp [transcript]
  | cons v vs ih =>
    obtain ⟨hv, ht⟩ := hx
    rw [prob_transcript_cons]
    apply mul_pos _ (ih _ ht)
    subst v
    cases z <;> cases h : x 0 <;> cases θ <;>
      simp [actionMass, vote, mass] <;> positivity [a.p_pos, a.q_pos]

/-- On every realizable information set the prescribed action maximizes the probability
of matching the state. If both states have the same joint mass the private bit decides. -/
theorem rational_vote (a : Accuracy) (vs : List Bool) (b : Bool)
    {x : Stream} (hx : x ∈ transcript neutral vs) :
    vote (observe neutral vs) b = true ↔
      (law a false).real (information neutral vs b) < (law a true).real (information neutral vs b) ∨
      ((law a true).real (information neutral vs b) = (law a false).real (information neutral vs b)
        ∧ b = true) := by
  have hv := reachable_positive a false neutral vs hx
  have hp : 0 < (law a false).real (information neutral vs b) := by
    rw [joint_mass]
    apply mul_pos hv
    cases b <;> simp [mass, a.q_pos, a.p_pos]
  have hbase : 1 < a.p / a.q := (one_lt_div a.q_pos).2 a.q_lt_p
  have ht (j : ℤ) : (a.p / a.q) ^ j = 1 ↔ j = 0 := by
    rw [le_antisymm_iff, zpow_le_one_iff_right₀ hbase, one_le_zpow_iff_right₀ hbase]
    omega
  rw [vote_bayes_iff a, ← ht, ← private_posterior_odds a vs b hv,
    one_lt_div hp, div_eq_one_iff_eq hp.ne']

theorem ignores_private_iff (z : State) :
    vote z false = vote z true ↔ z = lowLock ∨ z = highLock := by
  cases z <;> decide

/-- State before agent number n+1, starting with the indicated public information. -/
def stateAt (z : State) (x : Stream) : ℕ → State
  | 0 => z
  | n+1 => stateAt (update z (vote z (x 0))) (tail x) n

private theorem locked_low (x : Stream) (n : ℕ) : stateAt lowLock x n = lowLock := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (tail x)

private theorem locked_high (x : Stream) (n : ℕ) : stateAt highLock x n = highLock := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (tail x)

/-- Either absorbing state, indexed by its permanent public vote. -/
def lock (b : Bool) := if b then highLock else lowLock

private theorem at_lock (b : Bool) (x : Stream) (n : ℕ) :
    stateAt (lock b) x n = lock b := by
  cases b
  · exact locked_low x n
  · exact locked_high x n

theorem first_pair_locks (b : Bool) (x : Stream) (h₀ : x 0 = b) (h₁ : x 1 = b)
    {k : ℕ} (hk : 2 ≤ k) : stateAt neutral x k = lock b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  cases b <;> simp [stateAt, tail, h₀, h₁, vote, update, lock, locked_low, locked_high]

/-- Two initially wrong signals force every agent from the third on to vote wrongly,
even on the counterfactual correct private signal. -/
theorem first_two_wrong_lock (θ : Bool) (x : Stream) (h₀ : x 0 = !θ) (h₁ : x 1 = !θ)
    {k : ℕ} (hk : 2 ≤ k) (b : Bool) : vote (stateAt neutral x k) b = !θ := by
  rw [first_pair_locks _ _ h₀ h₁ hk]
  cases θ <;> rfl

/-- Reaching a lock is an event on infinite streams, at an unbounded stopping time. -/
def hits (v : Bool) (z : State) : Set Stream := {x | ∃ n, stateAt z x n = lock v}

private theorem measurable_branch (E : Bool → Set Stream) (hE : ∀ b, MeasurableSet (E b)) :
    MeasurableSet {x | tail x ∈ E (x 0)} := by
  rw [branch_partition]
  exact (measurable_prepend _ (hE _)).union (measurable_prepend _ (hE _))

private theorem measurable_hits (v : Bool) (z : State) : MeasurableSet (hits v z) := by
  have hf (n : ℕ) (s : State) : MeasurableSet {x : Stream | stateAt s x n = lock v} := by
    induction n generalizing s with
    | zero => simpa only [stateAt] using (MeasurableSet.const (α := Stream) (s = lock v))
    | succ n ih =>
      exact measurable_branch (fun b ↦ {x | stateAt (update s (vote s b)) x n = lock v})
        (fun _ ↦ ih _)
  simpa [hits, ofPred_exists] using MeasurableSet.iUnion (fun n ↦ hf n z)

private theorem hit_step (a : Accuracy) (θ v : Bool) (z : State) (hz : z ≠ lock v) :
    (law a θ).real (hits v z) =
      mass a θ false * (law a θ).real (hits v (update z (vote z false))) +
      mass a θ true * (law a θ).real (hits v (update z (vote z true))) := by
  have heq : hits v z = {x | tail x ∈ hits v (update z (vote z (x 0)))} := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      cases n with
      | zero => exact (hz hn).elim
      | succ n => exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n+1, hn⟩
  rw [heq]
  exact prob_branch a θ (fun b ↦ hits v (update z (vote z b))) (fun _ ↦ measurable_hits _ _)

private theorem hit_boundary (v b : Bool) :
    hits v (lock b) = if b = v then univ else ∅ := by
  cases b <;> cases v <;> ext x <;> simp [hits, lock, locked_low, locked_high]

/-- Exact eventual hitting probability under either true state and for either lock.
Conditioning twice yields the two equal draws that stop and the two splits that restart. -/
theorem exact_cascade_probability (a : Accuracy) (θ v : Bool) :
    (law a θ).real (hits v neutral) = mass a θ v ^ 2 / (a.p ^ 2 + a.q ^ 2) := by
  have hn := hit_step a θ v neutral (by cases v <;> decide)
  change (law a θ).real (hits v neutral) =
    mass a θ false * (law a θ).real (hits v low) +
    mass a θ true * (law a θ).real (hits v high) at hn
  rw [hit_step a θ v low (by cases v <;> decide),
    hit_step a θ v high (by cases v <;> decide)] at hn
  change (law a θ).real (hits v neutral) =
    mass a θ false * (mass a θ false * (law a θ).real (hits v (lock false)) +
      mass a θ true * (law a θ).real (hits v neutral)) +
    mass a θ true * (mass a θ false * (law a θ).real (hits v neutral) +
      mass a θ true * (law a θ).real (hits v (lock true))) at hn
  rw [hit_boundary, hit_boundary] at hn
  apply (eq_div_iff (by positivity [a.p_pos] : a.p ^ 2 + a.q ^ 2 ≠ 0)).2
  cases θ <;> cases v <;> simp [mass, Accuracy.q] at hn ⊢ <;> linear_combination hn

/-- The proposed lower bound is strict throughout the open accuracy interval. -/
theorem wrong_cascade_lower_bound (a : Accuracy) (θ : Bool) :
    0 < a.q ^ 2 / (1 - a.p + a.p ^ 2) ∧
      a.q ^ 2 / (1 - a.p + a.p ^ 2) < (law a θ).real (hits (!θ) neutral) := by
  have hq := a.q_pos
  have hsmall : a.q < 1 := by linarith [a.total, a.p_pos]
  have hd : 0 < a.p ^ 2 + a.q ^ 2 := by positivity
  change 0 < a.q ^ 2 / (a.q + a.p ^ 2) ∧ _
  constructor
  · positivity
  · rw [exact_cascade_probability]
    have hm : mass a θ (!θ) = a.q := by cases θ <;> rfl
    rw [hm]
    apply div_lt_div_of_pos_left (sq_pos_of_pos hq) hd
    change a.p ^ 2 + a.q ^ 2 < a.q + a.p ^ 2
    nlinarith [mul_pos hq (sub_pos.mpr hsmall)]

private theorem stateAt_add (z : State) (x : Stream) (n m : ℕ) :
    stateAt z x (n+m) = stateAt (stateAt z x n) (fun i ↦ x (i+n)) m := by
  induction n generalizing z x with
  | zero => simp [stateAt]
  | succ n ih =>
    rw [Nat.succ_add]
    simpa [stateAt, tail, Nat.add_assoc] using ih (update z (vote z (x 0))) (tail x)

/-- Exact pathwise meaning of hitting: all subsequent decisions, under both private
signals, must agree with the herd. -/
theorem hits_iff_permanent (v : Bool) (z : State) (x : Stream) :
    x ∈ hits v z ↔ ∃ N, ∀ k ≥ N, ∀ b, vote (stateAt z x k) b = v := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk b ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [stateAt_add, hN, at_lock]
    cases v <;> rfl
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have hf := hN N le_rfl false
    have ht := hN N le_rfl true
    cases h : stateAt z x N <;> cases v <;> simp_all [vote, lock]

private theorem incompatible_locks : Disjoint (hits false neutral) (hits true neutral) := by
  apply Set.disjoint_left.2
  intro x h₀ h₁
  obtain ⟨n, hn⟩ := (hits_iff_permanent _ _ _).1 h₀
  obtain ⟨m, hm⟩ := (hits_iff_permanent _ _ _).1 h₁
  exact Bool.false_ne_true ((hn (max n m) (le_max_left _ _) true).symm.trans
    (hm (max n m) (le_max_right _ _) true))

/-- Two independent communities facing the same truth can settle permanently on
opposite actions. This is the exact probability, conditional on either state. -/
theorem independent_communities_polarize (a : Accuracy) (θ : Bool) :
    ((law a θ).prod (law a θ)).real
      ((hits false neutral ×ˢ hits true neutral) ∪ (hits true neutral ×ˢ hits false neutral)) =
      2 * (a.p * a.q / (a.p ^ 2 + a.q ^ 2)) ^ 2 := by
  have hd : Disjoint (hits false neutral ×ˢ hits true neutral)
      (hits true neutral ×ˢ hits false neutral) :=
    Set.disjoint_left.2 fun _ hx hy ↦ Set.disjoint_left.1 incompatible_locks hx.1 hy.1
  rw [measureReal_union hd ((measurable_hits _ _).prod (measurable_hits _ _)),
    measureReal_prod_prod, measureReal_prod_prod]
  simp only [exact_cascade_probability]
  cases θ <;> simp [mass] <;> ring

/-- Raw disclosure reveals the cylinder specified by the actual first n signals. -/
def rawPrefix (x : Stream) (n : ℕ) : Set Stream :=
  Set.pi (Finset.range n : Set ℕ) fun i ↦ {x i}

theorem raw_prefix_mass (a : Accuracy) (θ : Bool) (x : Stream) (n : ℕ) :
    (law a θ).real (rawPrefix x n) = ∏ i ∈ Finset.range n, mass a θ (x i) := by
  rw [measureReal_def, rawPrefix, Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton _),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl (fun i _ ↦ coin_atom a θ (x i))

theorem first_wrong_pair_probability (a : Accuracy) (θ : Bool) :
    (law a θ).real {x : Stream | x 0 = !θ ∧ x 1 = !θ} = a.q ^ 2 ∧ 0 < a.q ^ 2 := by
  have heq : {x : Stream | x 0 = !θ ∧ x 1 = !θ} = rawPrefix (fun _ ↦ !θ) 2 := by
    ext x
    simp only [rawPrefix, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_singleton_iff,
      mem_ofPred_eq]
    constructor
    · intro h i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact h.1
      · exact h.2
    · exact fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩
  rw [heq, raw_prefix_mass]
  constructor
  · cases θ <;> simp [mass, sq]
  · exact sq_pos_of_pos a.q_pos

/-- Signed excess of truth-favoring reports over misleading reports. -/
def evidence (θ b : Bool) : ℤ := if b = θ then 1 else -1

def balance (θ : Bool) (x : Stream) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, evidence θ (x i)

/-- With equal priors, posterior odds against the truth are the likelihood ratio. -/
def rawOdds (a : Accuracy) (θ : Bool) (x : Stream) (n : ℕ) : ℝ :=
  (law a (!θ)).real (rawPrefix x n) / (law a θ).real (rawPrefix x n)

def posteriorError (a : Accuracy) (θ : Bool) (x : Stream) (n : ℕ) : ℝ :=
  rawOdds a θ x n / (1 + rawOdds a θ x n)

theorem raw_odds_exact (a : Accuracy) (θ : Bool) (x : Stream) (n : ℕ) :
    rawOdds a θ x n = (a.q / a.p) ^ balance θ x n := by
  rw [rawOdds, raw_prefix_mass, raw_prefix_mass, ← Finset.prod_div_distrib]
  have bit (b : Bool) : mass a (!θ) b / mass a θ b = (a.q / a.p) ^ evidence θ b := by
    cases θ <;> cases b <;> simp [mass, evidence]
  simp_rw [bit]
  induction n with
  | zero => simp [balance]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    simp [balance, Finset.sum_range_succ, zpow_add₀ (div_pos a.q_pos a.p_pos).ne']

theorem unanimous_odds (a : Accuracy) (θ : Bool) (n : ℕ) :
    rawOdds a θ (fun _ ↦ θ) n = (a.q / a.p) ^ n := by
  simp [raw_odds_exact, balance, evidence]

theorem geometric_odds_tendsto (a : Accuracy) :
    Tendsto (fun n : ℕ ↦ (a.q / a.p) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos a.q_pos a.p_pos).le
    ((div_lt_one a.p_pos).2 a.q_lt_p)

def continueWith (x : Stream) (n : ℕ) (b : Bool) : Stream :=
  fun i ↦ if i < n then x i else b

/-- The exact recovery threshold from any specified history. -/
theorem continuation_favors_truth_iff (a : Accuracy) (θ : Bool) (x : Stream) (n m : ℕ) :
    rawOdds a θ (continueWith x n θ) (n+m) < 1 ↔ 0 < balance θ x n + m := by
  rw [raw_odds_exact, zpow_lt_one_iff_right_of_lt_one₀ (div_pos a.q_pos a.p_pos)
    ((div_lt_one a.p_pos).2 a.q_lt_p)]
  suffices h : balance θ (continueWith x n θ) (n+m) = balance θ x n + m by rw [h]
  induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero, balance]
      exact Finset.sum_congr rfl (fun i hi ↦ by simp [continueWith, Finset.mem_range.mp hi])
    | succ m ih =>
      rw [Nat.add_succ]
      simp only [balance, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      simp [continueWith, evidence, Nat.not_lt.mpr (Nat.le_add_right n m), add_assoc]

/-- Uniform recovery after n arbitrary reports requires exactly n+1 correct reports
in the worst case. The prefix consisting entirely of errors attains the bound. -/
theorem sharp_uniform_recovery (a : Accuracy) (θ : Bool) (n m : ℕ) :
    (∀ x, rawOdds a θ (continueWith x n θ) (n+m) < 1) ↔ n < m := by
  simp only [continuation_favors_truth_iff]
  constructor
  · intro h
    have hw := h (fun _ ↦ !θ)
    cases θ <;> simp [balance, evidence] at hw <;> omega
  · intro h x
    have hl : -(n : ℤ) ≤ balance θ x n := by
      calc
        -(n : ℤ) = ∑ _i ∈ Finset.range n, (-1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by unfold evidence; split <;> decide
    omega

/-- A one-signal posterior for the high state, computed with equal priors. -/
def forecast (a : Accuracy) (b : Bool) :=
  mass a true b / (mass a true b + mass a false b)

theorem forecast_injective (a : Accuracy) : Function.Injective (forecast a) := by
  have h (b : Bool) : forecast a b = if b then a.p else a.q := by
    cases b <;> simp [forecast, mass, a.total, add_comm a.q a.p]
  intro b c hbc
  rw [h, h] at hbc
  cases b <;> cases c <;> simp_all [a.q_lt_p.ne, a.q_lt_p.ne']

/-- Calibrated private reports reveal exactly the raw-signal cylinder. -/
theorem forecast_prefix_eq_raw (a : Accuracy) (x : Stream) (n : ℕ) :
    {y : Stream | ∀ i < n, forecast a (y i) = forecast a (x i)} = rawPrefix x n := by
  ext y
  simp [rawPrefix, Set.mem_pi, (forecast_injective a).eq_iff]

/-- The per-observation log odds against the true state have negative drift. -/
def logRate (a : Accuracy) : ℝ := (a.p - a.q) * Real.log (a.q / a.p)

theorem logRate_neg (a : Accuracy) : logRate a < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr a.q_lt_p)
    (Real.log_neg (div_pos a.q_pos a.p_pos) ((div_lt_one a.p_pos).2 a.q_lt_p))

/-- The strong law is applied to the actual signed reports under each state. -/
theorem balance_strong_law (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, Tendsto (fun n : ℕ ↦ (balance θ x n : ℝ) / n)
      atTop (𝓝 (a.p - a.q)) := by
  let f := fun b : Bool ↦ (evidence θ b : ℝ)
  have hf : Measurable f := Measurable.of_discrete
  have marginal (i : ℕ) : HasLaw (fun x : Stream ↦ x i) (coin a θ) (law a θ) :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ coin a θ)
    (X := fun _ ↦ f) (fun _ ↦ hf)
  have h := strong_law_ae_real (μ := law a θ) (fun i x ↦ f (x i))
    ((marginal 0).integrable_comp (integrable_bernoulliMeasure _ _ _ f))
    (fun _ _ hij ↦ hi.indepFun hij)
    (fun i ↦ ((marginal i).identDistrib (marginal 0)).comp hf)
  have havg := (marginal 0).integral_comp hf.aestronglyMeasurable
  rw [integral_bernoulliMeasure] at havg
  have mean : ∫ x : Stream, f (x 0) ∂law a θ = a.p - a.q := by
    calc
      _ = a.p * f θ + a.q * f (!θ) := havg
      _ = _ := by cases θ <;> simp [f, evidence] <;> ring
  rw [mean] at h
  simpa [balance, f] using h

/-- The exact almost-sure exponential rate for posterior odds on noisy histories. -/
theorem raw_log_rate (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, Tendsto (fun n : ℕ ↦ Real.log (rawOdds a θ x n) / n)
      atTop (𝓝 (logRate a)) := by
  filter_upwards [balance_strong_law a θ] with x hx
  have h := hx.mul_const (Real.log (a.q / a.p))
  simpa only [raw_odds_exact, Real.log_zpow, logRate, div_mul_eq_mul_div] using h

/-- Raw disclosure gives posterior consistency and its exact almost-sure log rate. -/
theorem transparent_learning (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, Tendsto (posteriorError a θ x) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.log (posteriorError a θ x n) / n)
        atTop (𝓝 (logRate a)) := by
  filter_upwards [raw_log_rate a θ] with x hx
  have hpos (n : ℕ) : 0 < rawOdds a θ x n := by
    rw [raw_odds_exact]
    exact zpow_pos (div_pos a.q_pos a.p_pos) _
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n ↦ Real.log (rawOdds a θ x n)) atTop atBot := by
    apply (hx.neg_mul_atTop (logRate_neg a) hn).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    exact div_mul_cancel₀ _ (by exact_mod_cast hn'.ne')
  have ho : Tendsto (rawOdds a θ x) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.exp_log (hpos _)] using Real.tendsto_exp_atBot.comp hlog
  have hd : Tendsto (fun n ↦ 1 + rawOdds a θ x n) atTop (𝓝 1) := by
    simpa using ho.const_add 1
  constructor
  · change Tendsto (fun n ↦ rawOdds a θ x n / (1 + rawOdds a θ x n)) atTop (𝓝 0)
    simpa only [zero_div, Pi.div_def] using ho.div hd (by norm_num : (1 : ℝ) ≠ 0)
  · have hnorm := (hd.log (by norm_num)).div_atTop hn
    have hfinal := hx.sub hnorm
    have heq (n : ℕ) : Real.log (posteriorError a θ x n) =
        Real.log (rawOdds a θ x n) - Real.log (1 + rawOdds a θ x n) :=
      Real.log_div (hpos n).ne' (by linarith [hpos n])
    simpa only [heq, sub_div, sub_zero] using hfinal

/-- Coupled comparison: the full mass of the wrong herd consists, up to a null set,
of streams on which disclosure of exactly those private signals recovers the truth. -/
theorem wrong_lock_with_transparent_learning (a : Accuracy) (θ : Bool) :
    (law a θ).real {x | (∃ N, ∀ k ≥ N, ∀ b, vote (stateAt neutral x k) b = !θ) ∧
      Tendsto (posteriorError a θ x) atTop (𝓝 0)} = a.q ^ 2 / (a.p ^ 2 + a.q ^ 2) := by
  calc
    _ = (law a θ).real (hits (!θ) neutral) := by
      apply measureReal_congr
      filter_upwards [transparent_learning a θ] with x hx
      exact ⟨fun h ↦ (hits_iff_permanent _ _ _).2 h.1,
        fun h ↦ ⟨(hits_iff_permanent _ _ _).1 h, hx.1⟩⟩
    _ = _ := by
      rw [exact_cascade_probability]
      cases θ <;> rfl

-- Check transitive foundations for every theorem added to the environment here.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Unexpected foundation {dep} in {name}"
      count := count + 1
  logInfo m!"Checked foundational dependencies of {count} local theorem declarations."

end
end DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
