import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Foundations.InformationAndCoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FinCases

/-!
# Associative memory and asynchronous recall

A configuration assigns a real spin to each site. Admissible spins are bipolar.
Only a site opposing its local field changes during recall. A zero field retains
the current spin. The energy counts each unordered interaction once.

For a repeatedly experienced pattern, Hebbian plasticity adds the product of
the two coactive spins to each off-diagonal weight, scaled by a learning rate.
Here an embodied habit is modeled as a recurring sensorimotor pattern. Its
local depth is the energy cost of reversing one component of that pattern.
-/

namespace DDF.Biology.NeuralCodingAndPlasticity

open scoped BigOperators
open Finset

noncomputable section

abbrev State (n : ℕ) := Fin n → ℝ

def Bipolar {n : ℕ} (s : State n) : Prop := ∀ i, s i = -1 ∨ s i = 1

structure Network (n : ℕ) where
  W : Fin n → Fin n → ℝ
  symm : ∀ i j, W i j = W j i
  diagonal : ∀ i, W i i = 0

variable {n : ℕ}

def Network.field (N : Network n) (s : State n) (k : Fin n) : ℝ :=
  ∑ j, N.W k j * s j

private def pairing (N : Network n) (s t : State n) : ℝ :=
  ∑ i, ∑ j, N.W i j * s i * t j

def Network.energy (N : Network n) (s : State n) : ℝ :=
  -(1 / 2) * ∑ i, ∑ j, N.W i j * s i * s j

/-- Reversing a single spin leaves all other components of the cue intact. -/
def flip (s : State n) (k : Fin n) : State n := Function.update s k (-s k)

theorem Bipolar.flip {s : State n} (hs : Bipolar s) (k : Fin n) : Bipolar (flip s k) := by
  intro i
  change Function.update s k (-s k) i = -1 ∨ Function.update s k (-s k) i = 1
  by_cases h : i = k
  · subst i
    rcases hs k with h | h <;> simp [h]
  · simpa only [Function.update_of_ne h] using hs i

private theorem weighted_update (a s : State n) (k : Fin n) (v : ℝ) :
    ∑ i, a i * Function.update s k v i = (∑ i, a i * s i) + a k * (v - s k) := by
  calc
    _ = ∑ i, (a i * s i + if i = k then a k * (v - s k) else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = k
      · subst i
        simp only [Function.update_self, ite_true]
        ring
      · simp [h]
    _ = _ := by simp [sum_add_distrib]

private theorem pairing_comm (N : Network n) (s t : State n) :
    pairing N s t = pairing N t s := by
  unfold pairing
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [N.symm j i]
  ring

private theorem pairing_eq (N : Network n) (s t : State n) :
    pairing N s t = ∑ i, N.field t i * s i := by
  unfold pairing Network.field
  simp_rw [sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The vanishing diagonal makes the field at a site independent of its own spin. -/
theorem field_update_self (N : Network n) (s : State n) (k : Fin n) (v : ℝ) :
    N.field (Function.update s k v) k = N.field s k := by
  simp [Network.field, weighted_update, N.diagonal]

/-- The two copies of the changed interaction cancel the factor of one half. -/
theorem energy_replace (N : Network n) (s : State n) (k : Fin n) (v : ℝ) :
    N.energy (Function.update s k v) - N.energy s = -(v - s k) * N.field s k := by
  let t := Function.update s k v
  have left (u : State n) :
      pairing N t u = pairing N s u + N.field u k * (v - s k) := by
    simpa only [t, pairing_eq] using weighted_update (N.field u) s k v
  have mixed : pairing N s t = pairing N s s + N.field s k * (v - s k) :=
    (pairing_comm N s t).trans (left s)
  change -(1 / 2 : ℝ) * pairing N t t - -(1 / 2) * pairing N s s = _
  rw [left, mixed, show N.field t k = N.field s k from field_update_self N s k v]
  ring

theorem energy_flip (N : Network n) (s : State n) (k : Fin n) :
    N.energy (flip s k) - N.energy s = 2 * s k * N.field s k := by
  rw [flip, energy_replace]
  ring

/-- An asynchronous inspection flips exactly a spin with negative signed field. -/
def Network.update (N : Network n) (s : State n) (k : Fin n) : State n :=
  if s k * N.field s k < 0 then flip s k else s

theorem update_sign (N : Network n) {s : State n} (hs : Bipolar s) (k : Fin n) :
    N.update s k k = if 0 < N.field s k then 1 else if N.field s k < 0 then -1 else s k := by
  unfold Network.update
  split_ifs <;> rcases hs k with h | h <;>
    simp only [flip, Function.update_self, h, neg_neg, neg_one_mul, one_mul] at * <;> linarith

theorem Bipolar.update {s : State n} (hs : Bipolar s) (N : Network n) (k : Fin n) :
    Bipolar (N.update s k) := by
  unfold Network.update
  split
  · exact hs.flip k
  · exact hs

/-- Each genuine update has the exact energy drop given by the new spin and field. -/
theorem hopfield_strict_decrease (N : Network n) {s : State n} {k : Fin n}
    (changed : N.update s k ≠ s) :
    N.energy (N.update s k) - N.energy s = -2 * N.update s k k * N.field s k ∧
      N.energy (N.update s k) < N.energy s := by
  by_cases h : s k * N.field s k < 0
  · rw [Network.update, ite_eq_left h]
    constructor
    · rw [energy_flip]
      simp [flip]
    · linarith [energy_flip N s k]
  · exact (changed (ite_eq_right h)).elim

theorem energy_update_le (N : Network n) (s : State n) (k : Fin n) :
    N.energy (N.update s k) ≤ N.energy s := by
  by_cases h : N.update s k = s
  · rw [h]
  · exact (hopfield_strict_decrease N h).2.le

def Network.Stable (N : Network n) (s : State n) := ∀ k, N.update s k = s

theorem stable_iff (N : Network n) (s : State n) :
    N.Stable s ↔ ∀ k, 0 ≤ s k * N.field s k := by
  constructor
  · intro h k
    by_contra! hneg
    have heq := h k
    rw [Network.update, ite_eq_left hneg] at heq
    have hgap := energy_flip N s k
    rw [heq, sub_self] at hgap
    linarith
  · intro h k
    exact ite_eq_right (not_lt.mpr (h k))

theorem stable_iff_local_minimum (N : Network n) (s : State n) :
    N.Stable s ↔ ∀ k, N.energy s ≤ N.energy (flip s k) := by
  rw [stable_iff]
  constructor <;> intro h k <;> linarith [h k, energy_flip N s k]

/-! ## Termination and fair schedules -/

private def cube (n : ℕ) : Finset (State n) :=
  Fintype.piFinset fun _ => {(-1 : ℝ), 1}

private theorem mem_cube (s : State n) : s ∈ cube n ↔ Bipolar s := by
  simp [cube, Fintype.mem_piFinset, Bipolar]

/-- Count admissible configurations strictly below the current energy. -/
private def rank (N : Network n) (s : State n) : ℕ :=
  ((cube n).filter fun t => N.energy t < N.energy s).card

private theorem rank_lt_card (N : Network n) {s : State n} (hs : Bipolar s) :
    rank N s < 2 ^ n := by
  have hcard : (cube n).card = 2 ^ n := by
    rw [cube, Fintype.card_piFinset_const]
    norm_num
  rw [← hcard]
  apply card_lt_card
  apply (ssubset_iff_of_subset (filter_subset _ _)).2
  exact ⟨s, (mem_cube s).2 hs, by simp⟩

private theorem rank_decreases (N : Network n) {s t : State n} (ht : Bipolar t)
    (hlt : N.energy t < N.energy s) : rank N t < rank N s := by
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).2 ⟨t, mem_filter.mpr ⟨(mem_cube t).2 ht, hlt⟩, by simp⟩
  intro z hz
  obtain ⟨hz, hzt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz, hzt.trans hlt⟩

/-- A path records only changes. Its length counts actual spin flips. -/
inductive FlipPath (N : Network n) : ℕ → State n → State n → Prop
  | nil (s) : FlipPath N 0 s s
  | cons {s t k m} : N.update s k ≠ s → FlipPath N m (N.update s k) t →
      FlipPath N (m + 1) s t

private theorem path_rank_bound (N : Network n) {s t : State n} {m : ℕ}
    (path : FlipPath N m s t) (hs : Bipolar s) : m + rank N t ≤ rank N s := by
  induction path with
  | nil => simp
  | @cons s t k m h _ ih =>
    have hnext := hs.update N k
    have := rank_decreases N hnext (hopfield_strict_decrease N h).2
    have := ih hnext
    omega

theorem flip_count_lt (N : Network n) {s t : State n} {m : ℕ}
    (hs : Bipolar s) (path : FlipPath N m s t) : m < 2 ^ n := by
  have := path_rank_bound N path hs
  have := rank_lt_card N hs
  omega

/-- From any cue, choosing an unstable site until none remains reaches a fixed point. -/
theorem exists_stable_endpoint (N : Network n) (s : State n) (hs : Bipolar s) :
    ∃ m t, FlipPath N m s t ∧ Bipolar t ∧ N.Stable t ∧ m < 2 ^ n := by
  classical
  by_cases h : N.Stable s
  · exact ⟨0, s, .nil s, hs, h, by positivity⟩
  · obtain ⟨k, hk⟩ := not_forall.mp h
    obtain ⟨m, t, path, ht, fixed, _⟩ :=
      exists_stable_endpoint N (N.update s k) (hs.update N k)
    exact ⟨m + 1, t, .cons hk path, ht, fixed, flip_count_lt N hs (.cons hk path)⟩
termination_by rank N s
decreasing_by exact rank_decreases N (hs.update N k) (hopfield_strict_decrease N hk).2

def Fair {n : ℕ} (site : ℕ → Fin n) : Prop := ∀ k T, ∃ u ≥ T, site u = k

/-- A concrete schedule for a nonempty network visits sites in cyclic order. -/
def cyclicSite (hn : 0 < n) (u : ℕ) : Fin n := ⟨u % n, Nat.mod_lt u hn⟩

theorem fair_cyclicSite (hn : 0 < n) : Fair (cyclicSite hn) := by
  intro k T
  refine ⟨k.val + T * n, ?_, Fin.ext ?_⟩
  · have hb := Nat.mul_le_mul_left T (show 1 ≤ n from hn)
    rw [Nat.mul_one] at hb
    omega
  · change (k.val + T * n) % n = k.val
    simp [Nat.mod_eq_of_lt k.isLt]

/-- Starting at the supplied cue determines the full asynchronous trajectory. -/
def Network.trajectory (N : Network n) (site : ℕ → Fin n) (s : State n) : ℕ → State n
  | 0 => s
  | u + 1 => N.update (N.trajectory site s u) (site u)

/-- Idle inspections can delay recall. Fairness ensures every site is tested
again after the last strict drop, so the eventual state is fixed at all sites. -/
theorem fair_convergence (N : Network n) (site : ℕ → Fin n) (x : ℕ → State n)
    (initial : Bipolar (x 0)) (step : ∀ u, x (u + 1) = N.update (x u) (site u))
    (fair : Fair site) : ∃ T, N.Stable (x T) ∧ ∀ u ≥ T, x u = x T := by
  classical
  have spins (u : ℕ) : Bipolar (x u) := by
    induction u with
    | zero => exact initial
    | succ u ih => rw [step]; exact ih.update N _
  have attained : ∃ r : ℕ, ∃ u, rank N (x u) = r := ⟨_, 0, rfl⟩
  obtain ⟨T, hT⟩ := Nat.find_spec attained
  have least (u : ℕ) : rank N (x T) ≤ rank N (x u) :=
    hT ▸ Nat.find_min' attained ⟨u, rfl⟩
  have tail (u : ℕ) (hu : T ≤ u) : x u = x T := by
    induction u, hu using Nat.le_induction with
    | base => rfl
    | succ u _ ih =>
      by_contra h
      have change : N.update (x u) (site u) ≠ x u := by
        rwa [← step, ih]
      have drop := (hopfield_strict_decrease N change).2
      rw [← step] at drop
      have hr := rank_decreases N (spins _) drop
      rw [ih] at hr
      exact (least _).not_gt hr
  refine ⟨T, ?_, tail⟩
  intro k
  obtain ⟨u, hu, hk⟩ := fair k T
  simpa only [tail u hu, tail (u + 1) (by omega), hk] using (step u).symm

/-! ## Hebbian plasticity and the depth of a stored pattern -/

/-- The overlap is the number of agreements minus the number of disagreements
for bipolar patterns. Each corrected component contributes two units. -/
def overlap (p s : State n) : ℝ := ∑ i, p i * s i

/-- Each mismatch removes two units from the overlap of a perfect cue. -/
theorem overlap_eq_hamming {p s : State n} (hp : Bipolar p) (hs : Bipolar s) :
    overlap p s = (n : ℝ) - 2 * hammingDist p s := by
  calc
    _ = ∑ i, (1 - 2 * (if p i ≠ s i then 1 else 0 : ℝ)) := by
      apply sum_congr rfl
      intro i _
      rcases hp i with a | a <;> rcases hs i with b | b <;> norm_num [a, b]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp [hammingDist]

theorem overlap_self {p : State n} (hp : Bipolar p) : overlap p p = n := by
  have unit (i : Fin n) : p i * p i = 1 := by rcases hp i with h | h <;> simp [h]
  simp [overlap, unit]

/-- One presentation of a pattern adds its off-diagonal outer product. -/
def Network.reinforce (N : Network n) (p : State n) (η : ℝ) : Network n where
  W i j := N.W i j + if i = j then 0 else η * p i * p j
  symm i j := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [h, Ne.symm h, ite_false, N.symm i j]
      ring
  diagonal i := by simp [N.diagonal]

theorem field_reinforce (N : Network n) (p s : State n) (η : ℝ) (k : Fin n) :
    (N.reinforce p η).field s k =
      N.field s k + η * p k * (overlap p s - p k * s k) := by
  calc
    _ = ∑ j, (N.W k j * s j + η * p k * (p j * s j) -
        if j = k then η * p k * (p k * s k) else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = k
      · subst j
        simp [Network.reinforce]
      · simp only [Network.reinforce, h, Ne.symm h, ite_false]
        ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq', ← mul_sum,
        Network.field, overlap]
      ring

/-- Training is iteration of the same local plasticity rule, once per presentation. -/
def Network.train (N : Network n) (p : State n) (η : ℝ) : ℕ → Network n
  | 0 => N
  | m + 1 => (N.train p η m).reinforce p η

theorem field_train (N : Network n) (p s : State n) (η : ℝ) (m : ℕ) (k : Fin n) :
    (N.train p η m).field s k =
      N.field s k + m * η * p k * (overlap p s - p k * s k) := by
  induction m with
  | zero => simp [Network.train]
  | succ m ih =>
    rw [Network.train, field_reinforce, ih, Nat.cast_succ]
    ring

/-- The full energy landscape changes by a quadratic function of the cue's
overlap with the practiced pattern. Removing self-couplings supplies the
constant correction of one per site. -/
theorem energy_train (N : Network n) {p s : State n} (hp : Bipolar p) (hs : Bipolar s)
    (η : ℝ) (m : ℕ) :
    (N.train p η m).energy s - N.energy s =
      -(m * η / 2) * (overlap p s ^ 2 - n) := by
  have term (i : Fin n) : (N.train p η m).field s i * s i =
      N.field s i * s i + (m * η * overlap p s) * (p i * s i) - m * η := by
    rw [field_train]
    rcases hp i with a | a <;> rcases hs i with b | b <;> rw [a, b] <;> ring
  change -(1 / 2 : ℝ) * pairing (N.train p η m) s s - -(1 / 2) * pairing N s s = _
  simp only [pairing_eq, term, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold overlap
  ring

/-- At Hamming distance `d`, the cue's energy relative to the practiced pattern
gains twice the total learning rate times `d * (n - d)`. This also accounts
for the equally reinforced sign-reversed pattern at distance `n`. -/
theorem trained_energy_gap (N : Network n) {p s : State n} (hp : Bipolar p) (hs : Bipolar s)
    (η : ℝ) (m : ℕ) :
    (N.train p η m).energy s - (N.train p η m).energy p =
      (N.energy s - N.energy p) + 2 * m * η * hammingDist p s * ((n : ℝ) - hammingDist p s) := by
  have cue := energy_train N hp hs η m
  have target := energy_train N hp hp η m
  rw [overlap_eq_hamming hp hs] at cue
  rw [overlap_self hp] at target
  linear_combination cue - target

/-- After repeated presentations, every one-spin escape from the practiced
pattern costs an additional twice the total learning rate times the peer count. -/
theorem trained_escape_cost (N : Network n) {p : State n} (hp : Bipolar p)
    (η : ℝ) (m : ℕ) (k : Fin n) :
    (N.train p η m).energy (flip p k) - (N.train p η m).energy p =
      (N.energy (flip p k) - N.energy p) + 2 * m * η * ((n : ℝ) - 1) := by
  rw [energy_flip, energy_flip, field_train, overlap_self hp]
  rcases hp k with h | h <;> rw [h] <;> ring

theorem practice_strictly_deepens (N : Network n) {p : State n} (hp : Bipolar p)
    (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) {a b : ℕ} (hab : a < b) (k : Fin n) :
    (N.train p η a).energy (flip p k) - (N.train p η a).energy p <
      (N.train p η b).energy (flip p k) - (N.train p η b).energy p := by
  rw [trained_escape_cost N hp, trained_escape_cost N hp]
  have hsize : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hcount : (a : ℝ) < b := by exact_mod_cast hab
  have gain := mul_pos (mul_pos (sub_pos.mpr hcount) hη) (sub_pos.mpr hsize)
  linarith

/-- A stable pattern becomes a strict one-spin local minimum after practice. -/
theorem trained_strict_local_minimum (N : Network n) {p : State n} (hp : Bipolar p)
    (stable : N.Stable p) (hn : 2 ≤ n) {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m)
    (k : Fin n) : (N.train p η m).energy p < (N.train p η m).energy (flip p k) := by
  have gain := practice_strictly_deepens N hp hn hη hm k
  have base := (stable_iff_local_minimum N p).mp stable k
  simp only [Network.train] at gain
  linarith

/-! ## Recall from a corrupted cue -/

def blank (n : ℕ) : Network n where
  W _ _ := 0
  symm _ _ := rfl
  diagonal _ := rfl

/-- A single stored association corrects the selected component whenever cue
agreement exceeds disagreement by at least one. Matching components persist. -/
theorem recall_update {p s : State n} (hp : Bipolar p) (hs : Bipolar s)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) (cue : 1 ≤ overlap p s) (k : Fin n) :
    ((blank n).train p η m).update s k = Function.update s k (p k) := by
  let N := (blank n).train p η m
  have signed : s k * N.field s k = ((m : ℝ) * η) * (s k * p k * overlap p s - 1) := by
    dsimp only [N]
    rw [field_train]
    simp only [Network.field, blank, zero_mul, sum_const_zero, zero_add]
    rcases hp k with a | a <;> rcases hs k with b | b <;> rw [a, b] <;> ring
  have rate : 0 < (m : ℝ) * η := mul_pos (by exact_mod_cast hm) hη
  change N.update s k = _
  by_cases h : s k = p k
  · have agree : s k * p k = 1 := by rw [h]; rcases hp k with a | a <;> simp [a]
    have keep : 0 ≤ s k * N.field s k := by
      rw [signed, agree, one_mul]
      exact mul_nonneg rate.le (sub_nonneg.mpr cue)
    rw [Network.update, ite_eq_right (not_lt.mpr keep), ← h, Function.update_eq_self]
  · have opp : -s k = p k ∧ s k * p k = -1 := by
      rcases hp k with a | a <;> rcases hs k with b | b <;>
        first | exact (h (b.trans a.symm)).elim | norm_num [a, b]
    have change : s k * N.field s k < 0 := by
      rw [signed, opp.2]
      exact mul_neg_of_pos_of_neg rate (by linarith)
    rw [Network.update, ite_eq_left change, flip, opp.1]

private theorem overlap_correct_le {p s : State n} (hp : Bipolar p) (hs : Bipolar s)
    (k : Fin n) : overlap p s ≤ overlap p (Function.update s k (p k)) := by
  unfold overlap
  rw [weighted_update]
  apply le_add_of_nonneg_right
  rcases hp k with a | a <;> rcases hs k with b | b <;> norm_num [a, b]

/-- With a single stored pattern, the whole positive-majority region belongs
to its basin under every fair order of inspection. -/
theorem fair_recall {p : State n} (hp : Bipolar p) {η : ℝ} (hη : 0 < η)
    {m : ℕ} (hm : 0 < m) (site : ℕ → Fin n) (fair : Fair site) (x : ℕ → State n)
    (initial : Bipolar (x 0)) (cue : 1 ≤ overlap p (x 0))
    (step : ∀ u, x (u + 1) = ((blank n).train p η m).update (x u) (site u)) :
    ∃ T, ∀ u ≥ T, x u = p := by
  let N := (blank n).train p η m
  have invariant (u : ℕ) : Bipolar (x u) ∧ 1 ≤ overlap p (x u) := by
    induction u with
    | zero => exact ⟨initial, cue⟩
    | succ u ih =>
      rw [step]
      refine ⟨ih.1.update N _, ?_⟩
      rw [recall_update hp ih.1 hη hm ih.2]
      exact ih.2.trans (overlap_correct_le hp ih.1 _)
  obtain ⟨T, fixed, tail⟩ := fair_convergence N site x initial step fair
  have recovered : x T = p := by
    funext k
    have h := fixed k
    change ((blank n).train p η m).update (x T) k = x T at h
    rw [recall_update hp (invariant T).1 hη hm (invariant T).2] at h
    simpa only [Function.update_self] using congrFun h.symm k
  exact ⟨T, fun u hu => (tail u hu).trans recovered⟩

/-- A concrete recall algorithm corrects every cue with fewer than half of its
components corrupted, in every nonempty single-memory network. -/
theorem cyclic_recall_of_hamming {p s : State n} (hp : Bipolar p) (hs : Bipolar s)
    {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 0 < m) (hn : 0 < n)
    (damage : 2 * hammingDist p s < n) :
    ∃ T, ∀ u ≥ T, ((blank n).train p η m).trajectory (cyclicSite hn) s u = p := by
  have gap : (2 : ℝ) * hammingDist p s + 1 ≤ n := by
    exact_mod_cast (show 2 * hammingDist p s + 1 ≤ n from damage)
  have cue : 1 ≤ overlap p s := by rw [overlap_eq_hamming hp hs]; linarith
  exact fair_recall hp hη hm _ (fair_cyclicSite hn) _ hs cue (fun _ => rfl)

/-! ## Explicit witnesses and boundary cases -/

/-- Three coactive sites store an all-positive pattern. Rechecking its first
site leaves the damaged cue unchanged indefinitely. Inspecting its last site
instead recovers the stored pattern in one flip. -/
theorem three_site_recall_and_starvation :
    ∃ (N : Network 3) (s p : State 3), Bipolar s ∧ Bipolar p ∧ s ≠ p ∧
      N.update s 0 = s ∧ N.update s 2 = p ∧ N.Stable p ∧ ¬ N.Stable s := by
  let p : State 3 := fun _ => 1
  let s : State 3 := ![1, 1, -1]
  let N := (blank 3).train p 1 1
  have hp : Bipolar p := fun _ => Or.inr rfl
  have hs : Bipolar s := by intro k; fin_cases k <;> norm_num [s]
  have cue : 1 ≤ overlap p s := by norm_num [overlap, Fin.sum_univ_three, p, s]
  have correct (k : Fin 3) : N.update s k = Function.update s k (p k) :=
    recall_update hp hs (by norm_num) (by decide) cue k
  have distinct : s ≠ p := by
    intro h
    have := congrFun h (2 : Fin 3)
    norm_num [s, p] at this
  have repair : N.update s 2 = p := by
    rw [correct]
    funext k
    fin_cases k <;> norm_num [Function.update, p, s]
  refine ⟨N, s, p, hs, hp, distinct, ?_, repair, ?_, fun h => distinct ((h 2).symm.trans repair)⟩
  · rw [correct]
    exact Function.update_eq_self 0 s
  · intro k
    have selfCue : 1 ≤ overlap p p := by rw [overlap_self hp]; norm_num
    exact (recall_update hp hp (by norm_num) (by decide) selfCue k).trans
      (Function.update_eq_self k p)

/-- On an uncoupled site, forcing a reversal on a tie preserves the energy
and can return to the first state on the next inspection. -/
theorem zero_field_cycle :
    ∃ s : State 1, Bipolar s ∧ flip s 0 ≠ s ∧ flip (flip s 0) 0 = s ∧
      (blank 1).energy (flip s 0) = (blank 1).energy s ∧ (blank 1).Stable s := by
  let s : State 1 := fun _ => 1
  refine ⟨s, fun _ => Or.inr rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h (0 : Fin 1)
    norm_num [s, flip] at this
  · funext k
    fin_cases k
    simp [flip, s]
  · simp [Network.energy, blank]
  · intro k
    simp [Network.update, Network.field, blank]

end

end DDF.Biology.NeuralCodingAndPlasticity
