import DDF.Foundations.InformationAndCoding
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# Effective information under finite coarse interventions

All entropies use bits. A macro intervention chooses a label uniformly and
then chooses a micro state uniformly in its fibre. We compare that experiment
with the uniform micro intervention. For a conserved label, the exact gain is
the divergence of its size-biased law from uniform, less the information
retained by the dynamics within its fibres.
-/

namespace DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure

open Finset DDF.Foundations.InformationAndCoding
open scoped BigOperators

noncomputable section

variable {n m : ℕ}

/-- A finite Markov matrix, with a probability law for every intervention. -/
@[ext] structure Transition (n : ℕ) where
  row : Fin n → Fin n → ℝ
  stochastic : ∀ x, IsProbabilityOn univ (row x)

/-- Uniform interventions on the individual states. -/
def U (n : ℕ) : Fin n → ℝ := uniformMass univ

@[simp] theorem U_apply (x : Fin n) : U n x = (n : ℝ)⁻¹ := by simp [U, uniformMass]

theorem U_law [NeZero n] : IsProbabilityOn univ (U n) :=
  uniformMass_isProbabilityOn univ_nonempty

theorem U_maximizes [NeZero n] {p : Fin n → ℝ} (hp : IsProbabilityOn univ p) :
    entropy univ p ≤ entropy univ (U n) := uniform_maximizes hp univ_nonempty

theorem entropy_U [NeZero n] : entropy univ (U n) = Real.logb 2 n := by
  simpa only [U, card_univ, Fintype.card_fin] using
    (entropy_uniform (univ_nonempty : (univ : Finset (Fin n)).Nonempty))

/-- Information transmitted when inputs are drawn from the intervention law `p`. -/
def information (T : Transition n) (p : Fin n → ℝ) :=
  mutualInformation (channelJoint p T.row)

/-- Effective information is mutual information for the uniform intervention. -/
def EI (T : Transition n) : ℝ := information T (U n)

def output (T : Transition n) (p : Fin n → ℝ) :=
  secondMarginal (channelJoint p T.row)

theorem output_law (T : Transition n) {p : Fin n → ℝ} (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (output T p) :=
  secondMarginal_isProbabilityOn (channelJoint_isProbabilityOn hp T.stochastic)

theorem input_marginal (T : Transition n) (p : Fin n → ℝ) :
    firstMarginal (channelJoint p T.row) = p := by
  funext x
  simp [firstMarginal, channelJoint, ← Finset.mul_sum, (T.stochastic x).2]

/-- Forward chain rule. It also works at zero-mass inputs and outputs. -/
theorem information_eq (T : Transition n) (p : Fin n → ℝ) :
    information T p = entropy univ (output T p) - ∑ x, p x * entropy univ (T.row x) := by
  have hj : entropy univ (channelJoint p T.row) =
      entropy univ p + ∑ x, p x * entropy univ (T.row x) := by
    simp only [entropy, Fintype.sum_prod_type, channelJoint, entropyTerm_mul,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      fun x ↦ (T.stochastic x).2, one_mul]
  unfold information mutualInformation conditionalEntropy
  rw [input_marginal, hj]
  unfold output
  ring

def identityTransition (n : ℕ) : Transition n where
  row x y := if y = x then 1 else 0
  stochastic x := (pointMass_isProbabilityOn_iff ..).2 (mem_univ x)

theorem information_identity (p : Fin n → ℝ) :
    information (identityTransition n) p = entropy univ p := by
  have ho : output (identityTransition n) p = p := by
    funext y
    simp [output, secondMarginal, channelJoint, identityTransition, mul_ite]
  rw [information_eq, ho]
  simp [identityTransition, entropy_pointMass]

theorem EI_identity [NeZero n] : EI (identityTransition n) = Real.logb 2 n := by
  rw [EI, information_identity, entropy_U]

/-- A proper coarse graining uses every macro label. -/
structure Graining (n m : ℕ) where
  label : Fin n → Fin m
  onto : Function.Surjective label
  smaller : m < n

namespace Graining

variable (c : Graining n m)

def fiber (a : Fin m) : Finset (Fin n) := univ.filter (fun x ↦ c.label x = a)

@[simp] theorem mem_fiber {a : Fin m} {x : Fin n} : x ∈ c.fiber a ↔ c.label x = a := by
  simp [fiber]

theorem fiber_pos (a : Fin m) : 0 < ((c.fiber a).card : ℝ) := by
  obtain ⟨x, hx⟩ := c.onto a
  exact_mod_cast Finset.card_pos.mpr ⟨x, c.mem_fiber.mpr hx⟩

/-- The label distribution induced by a specified micro law. -/
def push (p : Fin n → ℝ) (a : Fin m) := ∑ x ∈ c.fiber a, p x

theorem push_law {p : Fin n → ℝ} (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (c.push p) := by
  refine ⟨fun a _ ↦ sum_nonneg fun x _ ↦ hp.1 x (mem_univ x), ?_⟩
  exact (sum_fiberwise univ c.label p).trans hp.2

/-- Conditional choice of micro input after the experimenter sets label `a`. -/
def within (a : Fin m) (x : Fin n) : ℝ :=
  if c.label x = a then ((c.fiber a).card : ℝ)⁻¹ else 0

theorem within_law (a : Fin m) : IsProbabilityOn univ (c.within a) := by
  refine ⟨fun x _ ↦ ite_nonneg (by positivity) le_rfl, ?_⟩
  have hc := (c.fiber_pos a).ne'
  simp [fiber] at hc
  simp [within, ← Finset.sum_filter, fiber, hc]

/-- Distribution of labels seen under a uniform micro intervention. -/
def labelLaw := c.push (U n)

theorem labelLaw_apply (a : Fin m) : c.labelLaw a = (c.fiber a).card * (n : ℝ)⁻¹ := by
  simp [labelLaw, push]

theorem labelLaw_pos [NeZero n] (a : Fin m) : 0 < c.labelLaw a := by
  rw [c.labelLaw_apply]
  exact mul_pos (c.fiber_pos a) (inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)))

theorem disintegrate_atom (a : Fin m) (x : Fin n) :
    c.labelLaw a * c.within a x = if c.label x = a then U n x else 0 := by
  by_cases hx : c.label x = a
  · simp only [within, hx, ite_true, labelLaw_apply, U_apply]
    rw [mul_right_comm, mul_inv_cancel₀ (c.fiber_pos a).ne', one_mul]
  · simp [within, hx]

/-- Realize a macro intervention on the original state space. -/
def lift (q : Fin m → ℝ) (x : Fin n) := ∑ a, q a * c.within a x

theorem lift_apply (q : Fin m → ℝ) (x : Fin n) :
    c.lift q x = q (c.label x) * ((c.fiber (c.label x)).card : ℝ)⁻¹ := by
  simp [lift, within, mul_ite]

theorem push_lift (q : Fin m → ℝ) : c.push (c.lift q) = q := by
  funext a
  calc
    _ = ∑ _x ∈ c.fiber a, q a * ((c.fiber a).card : ℝ)⁻¹ := by
      exact sum_congr rfl fun x hx ↦ by rw [c.lift_apply, c.mem_fiber.mp hx]
    _ = q a := by
      simp only [sum_const, nsmul_eq_mul]
      field_simp [(c.fiber_pos a).ne']

theorem lift_law {q : Fin m → ℝ} (hq : IsProbabilityOn univ q) :
    IsProbabilityOn univ (c.lift q) := by
  refine ⟨fun x _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hq.1 a (mem_univ _))
    ((c.within_law a).1 x (mem_univ _)), ?_⟩
  unfold lift
  rw [sum_comm]
  simp only [← mul_sum, fun a ↦ (c.within_law a).2, mul_one, hq.2]

theorem lift_labelLaw : c.lift c.labelLaw = U n := by
  funext x
  simp [lift, c.disintegrate_atom]

theorem disintegrate_sum (q : Fin m → ℝ) (g : Fin n → ℝ) :
    ∑ a, q a * (∑ x, c.within a x * g x) = ∑ x, c.lift q x * g x := by
  simp only [lift, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- Average the micro rows in the intervened fibre, then project the output. -/
def coarse (T : Transition n) : Transition m where
  row a := c.push (output T (c.within a))
  stochastic a := c.push_law (output_law T (c.within_law a))

/-- A conserved coarse label can be recovered from the output with certainty. -/
def Preserves (T : Transition n) : Prop :=
  ∀ x y, c.label y ≠ c.label x → T.row x y = 0

theorem block_output_zero {T : Transition n} (h : c.Preserves T)
    {a : Fin m} {y : Fin n} (hy : c.label y ≠ a) : output T (c.within a) y = 0 := by
  unfold output secondMarginal
  apply sum_eq_zero
  intro x _
  by_cases hx : c.label x = a
  · have hxy : c.label y ≠ c.label x := hx ▸ hy
    simp [channelJoint, h x y hxy]
  · simp [channelJoint, within, hx]

theorem coarse_identity {T : Transition n} (h : c.Preserves T) :
    c.coarse T = identityTransition m := by
  apply Transition.ext
  funext a b
  change (∑ y ∈ c.fiber b, output T (c.within a) y) = if b = a then 1 else 0
  split_ifs with hab
  · subst b
    rw [← (output_law T (c.within_law a)).2]
    exact sum_subset (subset_univ _) fun y _ hy ↦ c.block_output_zero h (c.mem_fiber.not.mp hy)
  · exact sum_eq_zero fun y hy ↦ c.block_output_zero h ((c.mem_fiber.mp hy).symm ▸ hab)

theorem output_factor {T : Transition n} (h : c.Preserves T) (q : Fin m → ℝ) (y : Fin n) :
    output T (c.lift q) y = q (c.label y) * output T (c.within (c.label y)) y := by
  change (∑ x, c.lift q x * T.row x y) = _
  rw [← c.disintegrate_sum q (fun x ↦ T.row x y)]
  apply sum_eq_single (c.label y)
  · intro b _ hb
    change q b * output T (c.within b) y = 0
    rw [c.block_output_zero h (Ne.symm hb), mul_zero]
  · simp

/-- Entropy chain rule for mixing laws carried by disjoint fibres. -/
theorem entropy_disjoint (q : Fin m → ℝ) (r : Fin m → Fin n → ℝ)
    (hr : ∀ a, IsProbabilityOn univ (r a)) (hs : ∀ a y, c.label y ≠ a → r a y = 0) :
    entropy univ (fun y ↦ q (c.label y) * r (c.label y) y) =
      entropy univ q + ∑ a, q a * entropy univ (r a) := by
  have atom (y : Fin n) : (∑ a, entropyTerm (q a * r a y)) =
      entropyTerm (q (c.label y) * r (c.label y) y) := by
    apply sum_eq_single (c.label y)
    · intro b _ hb
      simp [hs b y (Ne.symm hb), entropyTerm]
    · simp
  unfold entropy
  simp_rw [← atom]
  rw [sum_comm]
  simp only [entropyTerm_mul, sum_add_distrib, ← sum_mul, ← mul_sum,
    fun a ↦ (hr a).2, one_mul]

/-- Exact separation into information about the label and information about
which micro state was selected after the label was specified. -/
theorem information_lift {T : Transition n} (h : c.Preserves T) (q : Fin m → ℝ) :
    information T (c.lift q) = entropy univ q + ∑ a, q a * information T (c.within a) := by
  have ho := funext (c.output_factor h q)
  rw [information_eq, ho, c.entropy_disjoint _ _
    (fun a ↦ output_law T (c.within_law a)) (fun _ _ hy ↦ c.block_output_zero h hy)]
  simp_rw [information_eq, mul_sub, sum_sub_distrib, c.disintegrate_sum]
  ring

theorem EI_decomposition {T : Transition n} (h : c.Preserves T) :
    EI T = entropy univ c.labelLaw + ∑ a, c.labelLaw a * information T (c.within a) := by
  simpa only [c.lift_labelLaw, EI] using c.information_lift h c.labelLaw

/-- A block carries no residual information precisely when its rows agree.
Strict positivity of the conditional intervention on every member is essential. -/
theorem within_information_zero_iff (T : Transition n) (a : Fin m) :
    information T (c.within a) = 0 ↔
      ∀ x ∈ c.fiber a, ∀ z ∈ c.fiber a, T.row x = T.row z := by
  rw [information, mutualInformation_eq_zero_iff
    (channelJoint_isProbabilityOn (c.within_law a) T.stochastic), input_marginal]
  constructor
  · intro h x hx z hz
    have agree (i : Fin n) (hi : i ∈ c.fiber a) : T.row i = output T (c.within a) := by
      funext y
      have hh := h (i, y)
      change c.within a i * T.row i y = c.within a i * output T (c.within a) y at hh
      apply mul_left_cancel₀ _ hh
      simp [within, c.mem_fiber.mp hi, (c.fiber_pos a).ne']
    exact (agree x hx).trans (agree z hz).symm
  · rintro h ⟨x,y⟩
    change c.within a x * T.row x y = c.within a x * (∑ z, c.within a z * T.row z y)
    by_cases hx : x ∈ c.fiber a
    · congr 1
      calc
        T.row x y = ∑ z, c.within a z * T.row x y := by
          rw [← sum_mul, (c.within_law a).2, one_mul]
        _ = _ := by
          apply sum_congr rfl
          intro z _
          by_cases hz : z ∈ c.fiber a
          · rw [h x hx z hz]
          · simp [within, c.mem_fiber.not.mp hz]
    · simp [within, c.mem_fiber.not.mp hx]

/-- The divergence in bits between the induced and freshly intervened label laws. -/
def imbalance := klDivergence univ c.labelLaw (U m)

private theorem uniform_support [NeZero m] (p : Fin m → ℝ) : SupportIncluded univ p (U m) :=
  fun a _ _ ↦ by
    rw [U_apply]
    exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))

theorem imbalance_eq [NeZero n] [NeZero m] :
    c.imbalance = Real.logb 2 m - entropy univ c.labelLaw := by
  have hp := c.push_law (U_law (n := n))
  change IsProbabilityOn univ c.labelLaw at hp
  rw [imbalance, klDivergence_eq_crossEntropy_sub_entropy hp (uniform_support _)]
  simp [← sum_mul, hp.2]

theorem imbalance_nonneg [NeZero n] [NeZero m] : 0 ≤ c.imbalance :=
  klDivergence_nonneg (c.push_law U_law) U_law (uniform_support _)

/-- Zero imbalance is exactly the equal-size condition in integer arithmetic. -/
theorem imbalance_zero_iff [NeZero n] [NeZero m] :
    c.imbalance = 0 ↔ ∀ a, (c.fiber a).card * m = n := by
  have hp : IsProbabilityOn univ c.labelLaw := c.push_law U_law
  rw [imbalance, klDivergence_eq_zero_iff hp U_law (uniform_support _)]
  simp only [mem_univ, forall_const, c.labelLaw_apply, U_apply]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  apply forall_congr'
  intro a
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_mul]
  field_simp

/-- Every bit still transmitted within a fibre costs one bit of potential gain. -/
theorem gain_formula [NeZero n] [NeZero m] {T : Transition n} (h : c.Preserves T) :
    EI (c.coarse T) - EI T =
      c.imbalance - ∑ a, c.labelLaw a * information T (c.within a) := by
  rw [c.coarse_identity h, EI_identity, c.EI_decomposition h, c.imbalance_eq]
  ring

theorem gain_le_imbalance [NeZero n] [NeZero m] {T : Transition n} (h : c.Preserves T) :
    EI (c.coarse T) - EI T ≤ c.imbalance := by
  rw [c.gain_formula h]
  exact sub_le_self _ (sum_nonneg fun a _ ↦ mul_nonneg (c.labelLaw_pos a).le
    (mutualInformation_nonneg (channelJoint_isProbabilityOn (c.within_law a) T.stochastic)))

/-- Complete characterization of the maximizers over all label-preserving chains. -/
theorem gain_eq_imbalance_iff [NeZero n] [NeZero m] {T : Transition n} (h : c.Preserves T) :
    EI (c.coarse T) - EI T = c.imbalance ↔
      ∀ x z, c.label x = c.label z → T.row x = T.row z := by
  rw [c.gain_formula h, sub_eq_self]
  have hn (a : Fin m) : 0 ≤ information T (c.within a) :=
    mutualInformation_nonneg (channelJoint_isProbabilityOn (c.within_law a) T.stochastic)
  rw [sum_eq_zero_iff_of_nonneg (fun a _ ↦ mul_nonneg (c.labelLaw_pos a).le (hn a))]
  constructor
  · intro hz x z hxz
    have ha := hz (c.label z) (mem_univ _)
    have hi := (mul_eq_zero.mp ha).resolve_left (c.labelLaw_pos _).ne'
    exact (c.within_information_zero_iff T _).mp hi x (c.mem_fiber.mpr hxz) z (by simp)
  · intro he a _
    apply mul_eq_zero_of_right
    apply (c.within_information_zero_iff T a).mpr
    intro x hx z hz
    exact he x z ((c.mem_fiber.mp hx).trans (c.mem_fiber.mp hz).symm)

/-- Resampling uniformly in the current fibre attains the bound for every partition. -/
def reset : Transition n where
  row x := c.within (c.label x)
  stochastic x := c.within_law (c.label x)

theorem reset_preserves : c.Preserves c.reset := by
  intro x y hy
  simp [reset, within, hy]

theorem reset_gain [NeZero n] [NeZero m] : EI (c.coarse c.reset) - EI c.reset = c.imbalance :=
  (c.gain_eq_imbalance_iff c.reset_preserves).mpr (fun _ _ hx ↦ congrArg c.within hx)

/-- A partition permits a strict gain in the conserved-label class exactly
when its fibre sizes are unbalanced. This includes all balanced edge cases. -/
theorem exists_gain_iff [NeZero n] [NeZero m] :
    (∃ T, c.Preserves T ∧ EI T < EI (c.coarse T)) ↔ ∃ a, (c.fiber a).card * m ≠ n := by
  constructor
  · rintro ⟨T, hp, hlt⟩
    by_contra! he
    have hz := c.imbalance_zero_iff.mpr he
    linarith [c.gain_le_imbalance hp]
  · rintro ⟨a, ha⟩
    have hne : c.imbalance ≠ 0 := fun he ↦ ha (c.imbalance_zero_iff.mp he a)
    exact ⟨c.reset, c.reset_preserves, sub_pos.mp (c.reset_gain.trans_gt
      (lt_of_le_of_ne c.imbalance_nonneg (Ne.symm hne)))⟩

end Graining

/-! ## A noisy four-state system with two strictly improved causal scores -/

/-- State zero is isolated. The other three states share one label. -/
def classOf (x : Fin 4) : Fin 2 := if x = 0 then 0 else 1

def threeToOne : Graining 4 2 where
  label := classOf
  onto a := by
    fin_cases a
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  smaller := by decide

/-- Positive on all three members of the large fibre, with one preferred output. -/
def noisyRow (y : Fin 4) : ℝ := if y = 0 then 0 else if y = 1 then 1 / 2 else 1 / 4

def micro : Transition 4 where
  row x y := if x = 0 then (if y = 0 then 1 else 0) else noisyRow y
  stochastic x := by
    constructor
    · intro y _
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : y = 1 <;>
        norm_num [hx, hy, hz, noisyRow]
    · by_cases hx : x = 0 <;> norm_num [hx, noisyRow, Fin.sum_univ_succ]

theorem micro_preserves : threeToOne.Preserves micro := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp_all [threeToOne, classOf, micro, noisyRow]

theorem micro_constant_on_fibers {x z : Fin 4} (h : threeToOne.label x = threeToOne.label z) :
    micro.row x = micro.row z := by
  by_cases hx : x = 0 <;> by_cases hz : z = 0 <;>
    simp_all [threeToOne, classOf, micro]

theorem induced_macro : threeToOne.coarse micro = identityTransition 2 :=
  threeToOne.coarse_identity micro_preserves

/-- Keeping the intervention fixed preserves all transmitted information in
this example, for every macro prior including priors with a null atom. -/
theorem matched_interventions (q : Fin 2 → ℝ) :
    information micro (threeToOne.lift q) = information (threeToOne.coarse micro) q := by
  have hz (a : Fin 2) : information micro (threeToOne.within a) = 0 := by
    apply (threeToOne.within_information_zero_iff micro a).mpr
    intro x hx z hz
    exact micro_constant_on_fibers ((threeToOne.mem_fiber.mp hx).trans
      (threeToOne.mem_fiber.mp hz).symm)
  simp [threeToOne.information_lift micro_preserves, hz, induced_macro, information_identity]

theorem labelLaw_values (a : Fin 2) : threeToOne.labelLaw a =
    if a = 0 then 1 / 4 else 3 / 4 := by
  have h₀ : (threeToOne.fiber 0).card = 1 := by decide
  have h₁ : (threeToOne.fiber 1).card = 3 := by decide
  fin_cases a <;> norm_num [Graining.labelLaw_apply, h₀, h₁]

private theorem log_two_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)

private theorem log_two_four : Real.logb 2 4 = 2 := by
  convert Real.logb_pow 2 2 2 using 1 <;> norm_num [log_two_two]

theorem EI_macro : EI (threeToOne.coarse micro) = 1 := by
  rw [induced_macro, EI_identity]
  exact log_two_two

theorem EI_micro_entropy : EI micro = binaryEntropy (1 / 4) := by
  have h := (threeToOne.gain_eq_imbalance_iff micro_preserves).mpr
    (fun _ _ hx ↦ micro_constant_on_fibers hx)
  rw [EI_macro, threeToOne.imbalance_eq] at h
  have he : entropy univ threeToOne.labelLaw = binaryEntropy (1 / 4) := by
    norm_num [entropy, Fin.sum_univ_two, labelLaw_values, binaryEntropy_eq]
  rw [he] at h
  change 1 - EI micro = Real.logb 2 2 - _ at h
  linarith [log_two_two]

/-- Exact effective information of the noisy four-state mechanism in bits. -/
theorem EI_micro : EI micro = 2 - 3 / 4 * Real.logb 2 3 := by
  rw [EI_micro_entropy, binaryEntropy_eq]
  norm_num only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, entropyTerm_eq,
    Real.logb_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.logb_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.logb_one, log_two_four]
  ring

theorem exact_gain :
    EI (threeToOne.coarse micro) - EI micro = 3 / 4 * Real.logb 2 3 - 1 := by
  rw [EI_macro, EI_micro]
  ring

/-- The gap is strictly positive by strict maximality of fair binary entropy. -/
theorem strict_gain : EI micro < EI (threeToOne.coarse micro) := by
  rw [EI_macro, EI_micro_entropy, binaryEntropy, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_lt_log_two.mpr (by norm_num)

/-- A fully specified stochastic four-state chain and a proper two-label
surjection witness strict effective-information emergence. -/
theorem exists_strict_causal_emergence :
    ∃ (T : Transition 4) (c : Graining 4 2), c.Preserves T ∧
      (∃ x y z, y ≠ z ∧ 0 < T.row x y ∧ 0 < T.row x z) ∧ EI T < EI (c.coarse T) := by
  refine ⟨micro, threeToOne, micro_preserves, ⟨1, 1, 2, ?_, ?_, ?_⟩, strict_gain⟩ <;>
    norm_num [micro, noisyRow]

/-- Conditional output entropy under the uniform intervention. -/
def rowUncertainty (T : Transition n) : ℝ := ∑ x, U n x * entropy univ (T.row x)

/-- Normalized determinism discounts the mean uncertainty in a transition row. -/
def determinism (T : Transition n) : ℝ := 1 - rowUncertainty T / Real.logb 2 n

/-- Complement of normalized degeneracy, measured by relative output entropy. -/
def nondegeneracy (T : Transition n) : ℝ := entropy univ (output T (U n)) / Real.logb 2 n

theorem output_entropy_eq (T : Transition n) :
    entropy univ (output T (U n)) = EI T + rowUncertainty T := by
  rw [EI, information_eq, rowUncertainty]
  ring

theorem rowUncertainty_identity (k : ℕ) : rowUncertainty (identityTransition k) = 0 := by
  simp [rowUncertainty, identityTransition, entropy_pointMass]

private theorem entropy_noisyRow : entropy univ noisyRow = 3 / 2 := by
  norm_num [entropy, noisyRow, Fin.sum_univ_succ, entropyTerm_eq, log_two_two, log_two_four,
    Real.logb_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.logb_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]

theorem rowUncertainty_micro : rowUncertainty micro = 9 / 8 := by
  norm_num [rowUncertainty, micro, Fin.sum_univ_succ, entropy_noisyRow, entropy_pointMass]

theorem macro_scores :
    determinism (threeToOne.coarse micro) = 1 ∧ nondegeneracy (threeToOne.coarse micro) = 1 := by
  rw [determinism, nondegeneracy, output_entropy_eq, EI_macro, induced_macro,
    rowUncertainty_identity]
  norm_num [log_two_two]

theorem micro_scores : determinism micro = 7 / 16 ∧
    nondegeneracy micro = (25 / 8 - 3 / 4 * Real.logb 2 3) / 2 := by
  rw [determinism, nondegeneracy, output_entropy_eq, EI_micro, rowUncertainty_micro]
  norm_num [log_two_four]
  ring

/-- Both normalized components improve strictly for this asymmetric reset law. -/
theorem both_scores_improve : determinism micro < determinism (threeToOne.coarse micro) ∧
    nondegeneracy micro < nondegeneracy (threeToOne.coarse micro) := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (x := (2 : ℝ) ^ 3) (by norm_num)
    (show (2 : ℝ) ^ 3 < 3 ^ 2 by norm_num)
  rw [Real.logb_pow, Real.logb_pow, log_two_two] at h
  norm_num at h
  rw [micro_scores.1, micro_scores.2, macro_scores.1, macro_scores.2]
  constructor <;> linarith

/-- On the very same partition, a micro identity retains all within-fibre
information. The sign reverses and the coarse description loses a full bit. -/
theorem identity_loses_one_bit :
    EI (threeToOne.coarse (identityTransition 4)) - EI (identityTransition 4) = -1 := by
  have hp : threeToOne.Preserves (identityTransition 4) := by
    intro x y h
    have hyx : y ≠ x := fun he ↦ h (congrArg threeToOne.label he)
    simp [identityTransition, hyx]
  rw [threeToOne.coarse_identity hp, EI_identity, EI_identity]
  norm_num [log_two_two, log_two_four]

end

end DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure

/- Check every local theorem, including private and generated proofs. -/
run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let witness := ``DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure.exists_strict_causal_emergence
  unless locals.contains witness do throwError "Missing emergence witness in the local environment"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."
