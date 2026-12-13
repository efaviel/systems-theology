import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Independent testimony and copied votes

A vote records whether a voter is correct. Thus the analysis applies to either
possible truth value in a binary decision. The jury succeeds when strictly more
than half its voters are correct.

For independent Bernoulli votes, adding two voters to an odd jury changes the
verdict only at the two tallies on either side of the old majority threshold.
The two tallies have the same binomial coefficient. Their signed contribution
gives the exact increment at every odd size.

For a jury that copies one leader, the majority succeeds on precisely the
leader's success event. A product measure and a single Bernoulli source give
concrete models with the same voter competence and different majority accuracy.
-/

namespace DDF.Epistemics.TestimonyTrustAndSocialEpistemology

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

/-- The probability of exactly `j` correct votes in `n` independent trials. -/
def tallyMass (p : ℝ) (n j : ℕ) : ℝ :=
  (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

/-- The total mass of tallies strictly below `r`. -/
def lowerTail (p : ℝ) (n r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, tallyMass p n j

/-- Majority accuracy for a product jury of size `2 * k + 1`. -/
def oddAccuracy (k : ℕ) (p : ℝ) : ℝ :=
  1 - lowerTail p (2 * k + 1) (k + 1)

/-- Pascal's identity separates the cases in which the new voter succeeds or fails. -/
private theorem tallyMass_succ (p : ℝ) {n j : ℕ} (hj : j < n) :
    tallyMass p (n + 1) (j + 1) =
      p * tallyMass p n j + (1 - p) * tallyMass p n (j + 1) := by
  simp only [tallyMass, Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right, pow_succ]
  rw [show n - j = n - (j + 1) + 1 by omega, pow_succ]
  ring

/-- Moving the cutoff one place to the right includes exactly one more tally. -/
private theorem lowerTail_succ (p : ℝ) (n r : ℕ) :
    lowerTail p n (r + 1) = lowerTail p n r + tallyMass p n r :=
  Finset.sum_range_succ _ _

/-- Below the old cutoff both new-vote outcomes count. At the cutoff only a
failed new vote counts. This is the cumulative form of Pascal's identity. -/
private theorem lowerTail_add_voter (p : ℝ) (n r : ℕ) (hr : r ≤ n) :
    lowerTail p (n + 1) (r + 1) =
      lowerTail p n r + (1 - p) * tallyMass p n r := by
  induction r with
  | zero => simp [lowerTail, tallyMass, pow_succ, mul_comm]
  | succ r ih =>
    rw [lowerTail_succ p (n + 1), ih (by omega), tallyMass_succ p (by omega : r < n),
      lowerTail_succ p n]
    ring

/-- A pair of new voters can rescue an old loss only by both succeeding, and
can spoil an old win only by both failing. The two terms are their exact masses. -/
private theorem two_voter_balance (p : ℝ) (k : ℕ) :
    oddAccuracy (k + 1) p - oddAccuracy k p =
      p ^ 2 * tallyMass p (2 * k + 1) k -
        (1 - p) ^ 2 * tallyMass p (2 * k + 1) (k + 1) := by
  let n := 2 * k + 1
  have hkn : k < n := by dsimp [n]; omega
  change (1 - lowerTail p (2 * (k + 1) + 1) (k + 1 + 1)) -
    (1 - lowerTail p n (k + 1)) = _
  rw [show 2 * (k + 1) + 1 = (n + 1) + 1 by dsimp [n]; omega,
    lowerTail_add_voter p (n + 1) (k + 1) (by omega),
    lowerTail_add_voter p n k hkn.le, tallyMass_succ p hkn, lowerTail_succ p n k]
  dsimp only [n]
  ring

/-- Exact finite Condorcet increment. All factors preceding `2 * p - 1` are
strictly positive at every interior competence. -/
theorem oddAccuracy_increment (k : ℕ) (p : ℝ) :
    oddAccuracy (k + 1) p - oddAccuracy k p =
      ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) * (2 * p - 1) := by
  rw [two_voter_balance]
  simp only [tallyMass, Nat.choose_symm_half,
    show 2 * k + 1 - k = k + 1 by omega,
    show 2 * k + 1 - (k + 1) = k by omega, mul_pow, pow_succ]
  ring

private theorem pivotalFactor_pos (k : ℕ) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    0 < ((2 * k + 1).choose k : ℝ) * (p * (1 - p)) ^ (k + 1) := by
  have hc : 0 < (2 * k + 1).choose k := Nat.choose_pos (by omega)
  exact mul_pos (by exact_mod_cast hc) (pow_pos (mul_pos hp (sub_pos.mpr hq)) _)

/-- A one-voter jury returns the individual vote. -/
@[simp] theorem oddAccuracy_one_voter (p : ℝ) : oddAccuracy 0 p = p := by
  simp [oddAccuracy, lowerTail, tallyMass]

/-- Telescoping the pivotal probabilities gives the exact gain over one voter,
including the empty sum for the one-voter jury. -/
theorem oddAccuracy_gap (k : ℕ) (p : ℝ) :
    oddAccuracy k p - p =
      (∑ j ∈ Finset.range k, ((2 * j + 1).choose j : ℝ) * (p * (1 - p)) ^ (j + 1)) *
        (2 * p - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih, ← oddAccuracy_increment]
    ring

/-- The cubic's signed gap from a single vote vanishes at precisely the three
neutral competences. -/
theorem three_voter_gap (p : ℝ) :
    3 * p ^ 2 - 2 * p ^ 3 - p = p * (1 - p) * (2 * p - 1) := by
  ring

/-- Three independent voters give a cubic success probability. -/
theorem three_voter_accuracy (p : ℝ) : oddAccuracy 1 p = 3 * p ^ 2 - 2 * p ^ 3 := by
  have h := oddAccuracy_increment 0 p
  simp only [Nat.zero_add, Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one,
    oddAccuracy_one_voter, pow_one, one_mul] at h
  linarith only [h, three_voter_gap p]

/-- The three-voter cubic strictly amplifies competence on either side of chance
in the direction given by its factorization. -/
theorem three_voter_comparison {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    (p < 3 * p ^ 2 - 2 * p ^ 3 ↔ 1 / 2 < p) ∧
    (3 * p ^ 2 - 2 * p ^ 3 < p ↔ p < 1 / 2) := by
  have hw := mul_pos hp (sub_pos.mpr hq)
  constructor
  · rw [← sub_pos, three_voter_gap, mul_pos_iff_of_pos_left hw]
    constructor <;> intro h <;> linarith
  · rw [← sub_neg, three_voter_gap, mul_neg_iff]
    simp only [hw, hw.asymm, true_and, false_and, or_false]
    constructor <;> intro h <;> linarith

/-- Every larger odd independent jury is strictly more accurate above chance. -/
theorem oddAccuracy_strictMono {p : ℝ} (hp : 1 / 2 < p) (hq : p < 1) :
    StrictMono (fun k ↦ oddAccuracy k p) := by
  apply strictMono_nat_of_lt_succ
  intro k
  apply sub_pos.mp
  rw [oddAccuracy_increment]
  exact mul_pos (pivotalFactor_pos k (by linarith) hq) (by linarith)

/-- Every larger odd independent jury is strictly less accurate below chance
when an individual voter still has a positive probability of success. -/
theorem oddAccuracy_strictAnti {p : ℝ} (hp : 0 < p) (hq : p < 1 / 2) :
    StrictAnti (fun k ↦ oddAccuracy k p) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  apply sub_neg.mp
  rw [oddAccuracy_increment]
  exact mul_neg_of_pos_of_neg (pivotalFactor_pos k hp (by linarith)) (by linarith)

/-- Finite Condorcet amplification relative to the individual voter. -/
theorem condorcet_amplification {k : ℕ} (hk : 0 < k) {p : ℝ}
    (hp : 1 / 2 < p) (hq : p < 1) : p < oddAccuracy k p := by
  simpa using oddAccuracy_strictMono hp hq hk

/-- Strict reversal relative to the individual voter for every odd size at least three. -/
theorem condorcet_reversal {k : ℕ} (hk : 0 < k) {p : ℝ}
    (hp : 0 < p) (hq : p < 1 / 2) : oddAccuracy k p < p := by
  simpa using oddAccuracy_strictAnti hp hq hk

/-- Exact equality at impossibility, fair guessing, and certainty for every odd size. -/
theorem oddAccuracy_at_boundaries (k : ℕ) {p : ℝ} (h : p = 0 ∨ p = 1 / 2 ∨ p = 1) :
    oddAccuracy k p = p := by
  induction k with
  | zero => exact oddAccuracy_one_voter p
  | succ k ih =>
    have step := oddAccuracy_increment k p
    rw [ih] at step
    rcases h with h | h | h <;> subst p <;> norm_num at step ⊢ <;> linarith

section Votes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Strict majority of correct votes as an event on the underlying sample space. -/
def majorityEvent {n : ℕ} (vote : Fin n → Ω → Prop) : Set Ω :=
  {ω | n < 2 * ({i | vote i ω} : Set (Fin n)).ncard}

/-- The count of a mutually independent family of correct votes with the same
Bernoulli law has the binomial law on natural numbers. -/
theorem independent_tally_hasLaw {n : ℕ} {vote : Fin n → Ω → Prop} {p : unitInterval}
    (hind : iIndepFun vote P) (hm : ∀ i, HasLaw (vote i) (bernoulliMeasure True False p) P) :
    HasLaw (fun ω ↦ ({i | vote i ω} : Set (Fin n)).ncard) (binomial n p) P := by
  let U : Set (Fin n) := Set.univ
  have sets : IsSetBernoulli (fun ω ↦ {i | vote i ω}) U p P := by
    rw [IsSetBernoulli, setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [U, Set.mem_univ]
    exact (hasLaw_map MeasurableEquiv.setOfPred.measurable.aemeasurable).comp (hind.hasLaw_pi hm)
  have law := (hasLaw_map (P := setBernoulli U p) measurable_ncard.aemeasurable).comp sets
  have counts : (setBernoulli U p).map Set.ncard = binomial n p := by
    apply Measure.ext_of_measureReal_singleton
    intro j
    simp [map_ncard_setBernoulli_real_singleton (Set.toFinite U), binomial_real_singleton, U]
  exact counts ▸ law

/-- The upper binomial tail is the complement of the losing tallies. -/
theorem binomial_majority_probability (k : ℕ) (p : unitInterval) :
    (binomial (2 * k + 1) p).real {j | k < j} = oddAccuracy k p := by
  have cut : {j : ℕ | k < j} = (↑(Finset.range (k + 1)) : Set ℕ)ᶜ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
    omega
  rw [cut, probReal_compl_eq_one_sub .of_discrete, ← sum_measureReal_singleton]
  simp only [oddAccuracy, lowerTail, tallyMass, binomial_real_singleton]

/-- The computed polynomial is the probability of an actual majority event on
any space carrying mutually independent votes of the given competence. -/
theorem independent_majority_accuracy {k : ℕ} {vote : Fin (2 * k + 1) → Ω → Prop}
    {p : unitInterval} (hind : iIndepFun vote P)
    (hm : ∀ i, HasLaw (vote i) (bernoulliMeasure True False p) P) :
    P.real (majorityEvent vote) = oddAccuracy k p := by
  have event : majorityEvent vote = {ω | k < ({i | vote i ω} : Set (Fin (2 * k + 1))).ncard} := by
    ext ω
    change (2 * k + 1 < 2 * _) ↔ k < _
    omega
  rw [event, ← binomial_majority_probability]
  exact (independent_tally_hasLaw hind hm).measureReal_eq .of_discrete

/-- Complete classification on the probability interval for independent odd
juries of size at least three, including all cases of equality with one voter. -/
theorem finite_condorcet {k : ℕ} (hk : 0 < k) {p : unitInterval}
    {vote : Fin (2 * k + 1) → Ω → Prop} (hind : iIndepFun vote P)
    (hm : ∀ i, HasLaw (vote i) (bernoulliMeasure True False p) P) :
    let a := P.real (majorityEvent vote)
    (p.val < a ↔ 1 / 2 < p.val ∧ p.val < 1) ∧
    (a < p.val ↔ 0 < p.val ∧ p.val < 1 / 2) ∧
    (a = p.val ↔ p.val = 0 ∨ p.val = 1 / 2 ∨ p.val = 1) := by
  dsimp only
  rw [independent_majority_accuracy hind hm]
  rcases eq_or_lt_of_le p.property.1 with h | hp
  · rw [oddAccuracy_at_boundaries k (Or.inl h.symm), ← h]
    norm_num
  rcases eq_or_lt_of_le p.property.2 with h | hq
  · rw [oddAccuracy_at_boundaries k (Or.inr (Or.inr h)), h]
    norm_num
  rcases lt_trichotomy p.val (1 / 2) with h | h | h
  · have loss := condorcet_reversal hk hp h
    grind
  · rw [oddAccuracy_at_boundaries k (Or.inr (Or.inl h)), h]
    norm_num
  · have gain := condorcet_amplification hk h hq
    grind

/-- An explicit product model realizes the independence and marginal hypotheses
simultaneously for every jury size and every competence. -/
theorem product_jury_witness (n : ℕ) (p : unitInterval) :
    let μ := Measure.pi (fun _ : Fin n ↦ bernoulliMeasure True False p)
    let vote := fun (i : Fin n) (ω : Fin n → Prop) ↦ ω i
    iIndepFun vote μ ∧ ∀ i, HasLaw (vote i) (bernoulliMeasure True False p) μ := by
  constructor
  · exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  · exact fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure True False p) i).hasLaw

omit [MeasurableSpace Ω] in
/-- For any positive headcount, even or odd, a unanimous copy succeeds on
exactly the same sample points as the leader. -/
theorem copied_majority_event {n : ℕ} (hn : 0 < n) (leader : Ω → Prop) :
    majorityEvent (fun _ : Fin n ↦ leader) = {ω | leader ω} := by
  ext ω
  by_cases h : leader ω <;> simp [majorityEvent, h]
  omega

/-- Copied reports preserve the leader's accuracy for every probability law. -/
theorem echo_chamber_collapse {n : ℕ} (hn : 0 < n) {leader : Ω → Prop} {p : ℝ}
    (h : P.real {ω | leader ω} = p) :
    P.real (majorityEvent (fun _ : Fin n ↦ leader)) = p := by
  rw [copied_majority_event hn, h]

/-- Two copies of a nondegenerate leader have excess joint success probability
`p * (1 - p)` over the product of the two marginal probabilities. -/
theorem copied_joint_excess {leader : Ω → Prop} {p : ℝ}
    (h : P.real {ω | leader ω} = p) (hp : 0 < p) (hq : p < 1) :
    let s := {ω | leader ω}
    P.real (s ∩ s) - P.real s * P.real s = p * (1 - p) ∧ 0 < p * (1 - p) := by
  dsimp only
  rw [Set.inter_self, h]
  exact ⟨by ring, mul_pos hp (sub_pos.mpr hq)⟩

end Votes

/-- A two-outcome source realizes any desired competence, with the same
accuracy at every positive copied headcount simultaneously. -/
theorem bernoulli_echo_witness (p : unitInterval) :
    let μ := bernoulliMeasure True False p
    μ.real {b : Prop | b} = p ∧
      ∀ n : ℕ, 0 < n → μ.real (majorityEvent (fun _ : Fin n ↦ id)) = p := by
  have h : (bernoulliMeasure True False p).real {b : Prop | b} = p :=
    bernoulliMeasure_real_apply_of_mem_of_notMem p .of_discrete trivial id
  exact ⟨h, fun _ hn ↦ echo_chamber_collapse hn h⟩

/-- With the same three marginal competences of three quarters, the independent
jury attains 27/32 and the jury of copies stays at 3/4. -/
theorem three_voter_countermodel :
    let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure True False p
    let ν := Measure.pi (fun _ : Fin 3 ↦ μ)
    let vote := fun (i : Fin 3) (ω : Fin 3 → Prop) ↦ ω i
    (∀ i, HasLaw (vote i) μ ν) ∧
      ν.real (majorityEvent vote) = 27 / 32 ∧
      μ.real (majorityEvent (fun _ : Fin 3 ↦ id)) = 3 / 4 := by
  dsimp only
  let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  obtain ⟨hind, hm⟩ := product_jury_witness 3 p
  refine ⟨hm, ?_, (bernoulli_echo_witness p).2 3 (by decide)⟩
  rw [independent_majority_accuracy (k := 1) hind hm, three_voter_accuracy]
  norm_num [p]

/-- Below chance, three independent voters of competence one quarter have
accuracy 5/32, while any positive number of copies attains one quarter. -/
theorem below_chance_witness :
    oddAccuracy 1 (1 / 4) = 5 / 32 ∧
      ∃ μ : Measure Prop, IsProbabilityMeasure μ ∧
        ∀ n : ℕ, 0 < n → μ.real (majorityEvent (fun _ : Fin n ↦ id)) = 1 / 4 := by
  let p : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  exact ⟨by rw [three_voter_accuracy]; norm_num,
    bernoulliMeasure True False p, inferInstance, (bernoulli_echo_witness p).2⟩

end

end DDF.Epistemics.TestimonyTrustAndSocialEpistemology
