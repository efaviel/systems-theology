import DDF.Foundations.FiniteProbabilityAndTilting
import DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
import DDF.FrontierDiscovery.EmergentDownwardCausationInformationMeasure

/-!
# Uniform fibre recognition and adaptive label traces

All laws are finite and logarithms are natural. Recognition restricts the
conditional micro law on each fibre. Trace comparison instead restricts the
one-step discrepancy of the observed labels under each available action.
-/

namespace DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum

open Finset DDF.Foundations.InformationAndCoding
open DDF.DeepReality.ActiveInferenceAndFreeEnergyBound
open scoped BigOperators

noncomputable section

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

def fiber (c : X → A) (a : A) := univ.filter (fun x ↦ c x = a)

omit [Fintype A] in
@[simp] theorem mem_fiber {c : X → A} {a : A} {x : X} :
    x ∈ fiber c a ↔ c x = a := by simp [fiber]

def push (c : X → A) (p : X → ℝ) (a : A) := ∑ x ∈ fiber c a, p x

theorem sum_push (c : X → A) (p : X → ℝ) : ∑ a, push c p a = ∑ x, p x :=
  sum_fiberwise univ c p

theorem push_law (c : X → A) {p : X → ℝ} (hp : IsProbabilityOn univ p) :
    IsProbabilityOn univ (push c p) :=
  ⟨fun _ _ ↦ sum_nonneg fun x _ ↦ hp.1 x (mem_univ _), (sum_push c p).trans hp.2⟩

section Recognition

variable (c : X → A) (hc : Function.Surjective c)
include hc

omit [Fintype A] in
private theorem fiber_inhabited (a : A) : (fiber c a).Nonempty := by
  obtain ⟨x, hx⟩ := hc a
  exact ⟨x, mem_fiber.mpr hx⟩

/-- Mass of an individual member under the uniform law on this fibre. -/
def atom (a : A) : ℝ := ((fiber c a).card : ℝ)⁻¹

omit [Fintype A] in
private theorem atom_pos (a : A) : 0 < atom c a :=
  inv_pos.mpr (by exact_mod_cast (fiber_inhabited c hc a).card_pos)

omit [Fintype A] in
private theorem sum_atom (a : A) : ∑ _x ∈ fiber c a, atom c a = 1 :=
  (uniformMass_isProbabilityOn (fiber_inhabited c hc a)).2

def lift (q : A → ℝ) (x : X) := q (c x) * atom c (c x)

omit [Fintype A] in
theorem push_lift (q : A → ℝ) : push c (lift c q) = q := by
  funext a
  calc
    _ = ∑ x ∈ fiber c a, q a * atom c a :=
      sum_congr rfl fun x hx ↦ by rw [lift, mem_fiber.mp hx]
    _ = q a := by rw [← mul_sum, sum_atom c hc, mul_one]

theorem lift_law {q : A → ℝ} (hq : IsProbabilityOn univ q) :
    IsProbabilityOn univ (lift c q) := by
  refine ⟨fun x _ ↦ mul_nonneg (hq.1 _ (mem_univ _)) (atom_pos c hc _).le, ?_⟩
  rw [← sum_push c, push_lift c hc, hq.2]

/-- Relative entropy of the uniform law against the conditional posterior,
summed only over the members of the fibre. -/
def fiberKL (p : X → ℝ) (a : A) : ℝ :=
  ∑ x ∈ fiber c a, atom c a * Real.log (atom c a / (p x / push c p a))

def tiltedMass (p : X → ℝ) (a : A) := push c p a * Real.exp (-fiberKL c p a)

def partition (p : X → ℝ) := evidence (tiltedMass c p)

def optimizer (p : X → ℝ) := posterior (tiltedMass c p)

omit [Fintype A] in
private theorem marginal_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) (a : A) :
    0 < push c p a := sum_pos (fun x _ ↦ hp x) (fiber_inhabited c hc a)

omit [Fintype A] in
private theorem tilted_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) (a : A) :
    0 < tiltedMass c p a := mul_pos (marginal_pos c hc hp a) (Real.exp_pos _)

private theorem lift_kl_eq_macro_add_fiber {p : X → ℝ} (hp : ∀ x, 0 < p x) (q : A → ℝ) :
    klNats (lift c q) p =
      DDF.Foundations.FiniteProbabilityAndTilting.klNats q (push c p) +
        ∑ a, q a * fiberKL c p a := by
  unfold klNats DDF.Foundations.FiniteProbabilityAndTilting.klNats
  rw [← sum_push c, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  change ∑ x ∈ fiber c a, lift c q x * Real.log (lift c q x / p x) = _
  by_cases hq : q a = 0
  · rw [hq, zero_mul, zero_mul, add_zero]
    exact sum_eq_zero fun x hx ↦ by simp [lift, mem_fiber.mp hx, hq]
  have hu := (atom_pos c hc a).ne'
  have hm := (marginal_pos c hc hp a).ne'
  have hlog (x : X) (hx : x ∈ fiber c a) :
      lift c q x * Real.log (lift c q x / p x) =
        atom c a * (q a * Real.log (q a / push c p a)) +
        q a * (atom c a * Real.log (atom c a / (p x / push c p a))) := by
    rw [lift, mem_fiber.mp hx, Real.log_div (mul_ne_zero hq hu) (hp x).ne',
      Real.log_mul hq hu, Real.log_div hq hm, Real.log_div hu (div_ne_zero (hp x).ne' hm),
      Real.log_div (hp x).ne' hm]
    ring
  rw [sum_congr rfl hlog, sum_add_distrib, ← sum_mul, sum_atom c hc, one_mul, ← mul_sum]
  rfl

/-- Disintegration followed by exponential tilting gives an unnormalized
macro free energy. Each null macro atom contributes zero on both sides. -/
theorem lift_kl_eq_tilted_freeEnergy {p : X → ℝ} (hp : ∀ x, 0 < p x) (q : A → ℝ) :
    klNats (lift c q) p = freeEnergy q (tiltedMass c p) := by
  rw [lift_kl_eq_macro_add_fiber c hc hp q]
  unfold DDF.Foundations.FiniteProbabilityAndTilting.klNats freeEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases hq : q a = 0
  · simp [hq]
  · have hm := (marginal_pos c hc hp a).ne'
    rw [tiltedMass, Real.log_div hq (mul_ne_zero hm (Real.exp_pos _).ne'),
      Real.log_mul hm (Real.exp_pos _).ne', Real.log_exp, Real.log_div hq hm]
    ring

variable [Nonempty X] {j : X → ℝ}

omit hc in
private theorem evidence_pos {S : Type*} [Fintype S] [Nonempty S] {f : S → ℝ}
    (hf : ∀ x, 0 < f x) : 0 < evidence f := sum_pos (fun x _ ↦ hf x) univ_nonempty

omit hc in
private theorem post_pos (hj : ∀ x, 0 < j x) (x : X) : 0 < posterior j x :=
  div_pos (hj x) (evidence_pos hj)

private theorem partition_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) : 0 < partition c p := by
  let : Nonempty A := Nonempty.map c inferInstance
  exact evidence_pos (tilted_pos c hc hp)

theorem optimizer_law (hj : ∀ x, 0 < j x) :
    IsProbabilityOn univ (optimizer c (posterior j)) :=
  posterior_isProbabilityOn (fun a ↦ (tilted_pos c hc (post_pos hj) a).le)
    (partition_pos c hc (post_pos hj))

/-- The entire objective gap is the forward macro KL to the optimizer. -/
theorem coarse_recognition_gap (hj : ∀ x, 0 < j x) {q : A → ℝ} (hq : IsProbabilityOn univ q) :
    freeEnergy (lift c q) j = -Real.log (evidence j) - Real.log (partition c (posterior j)) +
      klNats q (optimizer c (posterior j)) := by
  let p := posterior j
  have hp_law : IsProbabilityOn univ p :=
    posterior_isProbabilityOn (fun x ↦ (hj x).le) (evidence_pos hj)
  let pLaw := DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn
    (push_law c hp_law)
  let qLaw := DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn hq
  have hZ : DDF.Foundations.FiniteProbabilityAndTilting.partitionZ
      pLaw (fun a ↦ -fiberKL c p a) 1 = partition c p := by
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.partitionZ, partition, evidence,
      tiltedMass, pLaw, DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn]
    exact sum_congr rfl fun a _ ↦ by rw [one_mul]
  have hopt : (DDF.Foundations.FiniteProbabilityAndTilting.tiltedLaw
      pLaw (fun a ↦ -fiberKL c p a) 1).prob = optimizer c p := by
    funext a
    dsimp only [DDF.Foundations.FiniteProbabilityAndTilting.tiltedLaw]
    rw [hZ]
    dsimp only [pLaw, DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn,
      optimizer, posterior, partition, tiltedMass]
    rw [one_mul]
  have hgibbs := DDF.Foundations.FiniteProbabilityAndTilting.gibbs_variational_identity
    pLaw qLaw (fun a ↦ -fiberKL c p a) 1 (fun a _ ↦ marginal_pos c hc (post_pos hj) a)
  rw [hZ, hopt, one_mul,
    DDF.Foundations.FiniteProbabilityAndTilting.expectation_neg] at hgibbs
  have hfe := freeEnergy_decomposition (lift_law c hc hq) (fun x _ _ ↦ hj x) (evidence_pos hj)
  rw [lift_kl_eq_macro_add_fiber c hc (post_pos hj) q] at hfe
  change DDF.Foundations.FiniteProbabilityAndTilting.klNats q (push c p) -
      -(∑ a, q a * fiberKL c p a) + Real.log (partition c p) =
    klNats q (optimizer c p) at hgibbs
  change freeEnergy (lift c q) j =
    DDF.Foundations.FiniteProbabilityAndTilting.klNats q (push c p) +
      (∑ a, q a * fiberKL c p a) - Real.log (evidence j) at hfe
  change freeEnergy (lift c q) j =
    -Real.log (evidence j) - Real.log (partition c p) + klNats q (optimizer c p)
  linarith

/-- Sharp lower bound on the entire simplex, with its equality case. -/
theorem coarse_recognition_minimum (hj : ∀ x, 0 < j x) {q : A → ℝ}
    (hq : IsProbabilityOn univ q) :
    let p := posterior j;
    -Real.log (evidence j) - Real.log (partition c p) ≤ freeEnergy (lift c q) j ∧
    (freeEnergy (lift c q) j = -Real.log (evidence j) - Real.log (partition c p) ↔
      q = optimizer c p) := by
  dsimp only
  rw [coarse_recognition_gap c hc hj hq]
  let qLaw := DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn hq
  let oLaw := DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn
    (optimizer_law c hc hj)
  have hpos : ∀ a, 0 < oLaw.prob a := fun a ↦
    div_pos (tilted_pos c hc (post_pos hj) a) (partition_pos c hc (post_pos hj))
  exact ⟨le_add_of_nonneg_right
      (DDF.Foundations.FiniteProbabilityAndTilting.klNats_nonneg_of_pos qLaw oLaw hpos),
    add_eq_left.trans
      (DDF.Foundations.FiniteProbabilityAndTilting.klNats_eq_zero_iff_of_pos qLaw oLaw hpos)⟩

/-- Zero optimum excess is equivalent to equal posterior masses for every
pair of micro states with the same label. -/
theorem coarse_excess_zero_iff (hj : ∀ x, 0 < j x) :
    -Real.log (partition c (posterior j)) = 0 ↔
      ∀ x y, c x = c y → posterior j x = posterior j y := by
  let p := posterior j
  have hp : IsProbabilityOn univ p := posterior_isProbabilityOn (fun x ↦ (hj x).le) (evidence_pos hj)
  let q := optimizer c p
  have hq : IsProbabilityOn univ q := optimizer_law c hc hj
  have he := ((coarse_recognition_minimum c hc hj hq).2).2 rfl
  constructor
  · intro hz
    have hv : freeEnergy (lift c q) j = -Real.log (evidence j) := by linarith
    have hh := (freeEnergy_eq_surprisal_iff (lift_law c hc hq) (fun x ↦ (hj x).le)
      (fun x _ _ ↦ hj x) (evidence_pos hj)).mp hv
    intro x y hxy
    rw [← hh]
    simp [lift, hxy]
  · intro h
    have hl : lift c (push c p) = p := by
      funext x
      have hsum : push c p (c x) = ∑ _y ∈ fiber c (c x), p x :=
        sum_congr rfl fun y hy ↦ h y x (mem_fiber.mp hy)
      rw [lift, hsum, sum_mul, ← mul_sum, sum_atom c hc, mul_one]
    have hlow := (coarse_recognition_minimum c hc hj (push_law c hp)).1
    rw [hl, freeEnergy_posterior (fun x ↦ (hj x).le) (evidence_pos hj)] at hlow
    have hsur := surprisal_le_freeEnergy (lift_law c hc hq) (fun x ↦ (hj x).le)
      (fun x _ _ ↦ hj x) (evidence_pos hj)
    linarith

end Recognition

/-- On finite ordinal partitions this is the existing uniform intervention lift. -/
theorem lift_eq_graining_lift {n m : ℕ}
    (g : EmergentDownwardCausationInformationMeasure.Graining n m) (q : Fin m → ℝ) :
    lift g.label q = g.lift q := by
  funext x
  rw [g.lift_apply]
  rfl

section Laws

variable {I B T : Type*} [Fintype I] [Fintype B] [Fintype T]

/-- A finite law, with normalization retained through every history update. -/
@[ext] structure Law (I : Type*) [Fintype I] where
  mass : I → ℝ
  prob : IsProbabilityOn univ mass

namespace Law

private def toFiniteLaw (p : Law I) :
    DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw ℝ I :=
  DDF.Foundations.FiniteProbabilityAndTilting.FiniteLaw.ofIsProbabilityOn p.prob

theorem nonneg (p : Law I) (i : I) : 0 ≤ p.mass i := p.prob.1 i (mem_univ _)

@[simp] theorem total (p : Law I) : ∑ i, p.mass i = 1 := p.prob.2

def point [DecidableEq I] (i : I) : Law I :=
  ⟨fun k ↦ if k = i then 1 else 0, (pointMass_isProbabilityOn_iff ..).2 (mem_univ i)⟩

def project [DecidableEq B] (p : Law I) (c : I → B) : Law B :=
  ⟨push c p.mass, push_law c p.prob⟩

@[simp] theorem project_id [DecidableEq I] (p : Law I) : p.project id = p := by
  ext i
  simp [project, push, fiber, sum_filter]

def mix (p : Law I) (f : I → Law T) : Law T where
  mass z := ∑ i, p.mass i * (f i).mass z
  prob := by
    refine ⟨fun z _ ↦ sum_nonneg fun i _ ↦ mul_nonneg (p.nonneg i) ((f i).nonneg z), ?_⟩
    rw [sum_comm]
    simp only [← mul_sum, total, mul_one]

@[simp] theorem mix_point [DecidableEq I] (i : I) (f : I → Law T) :
    (point i).mix f = f i := by
  ext z
  simp [mix, point, ite_mul]

/-- Attach the observed current label to a tail trace. -/
def prepend [DecidableEq B] (b : B) (p : Law T) : Law (B × T) where
  mass z := if z.1 = b then p.mass z.2 else 0
  prob := by
    refine ⟨fun z _ ↦ ite_nonneg (p.nonneg _) le_rfl, ?_⟩
    rw [Fintype.sum_prod_type]
    simp [sum_ite_irrel]

end Law

/-- Finite total variation, defined independently by the half L1 norm. -/
def tv (p q : Law I) : ℝ := (∑ i, |p.mass i - q.mass i|) / 2

def overlap (p q : Law I) := ∑ i, min (p.mass i) (q.mass i)

theorem tv_eq_one_sub_overlap (p q : Law I) : tv p q = 1 - overlap p q := by
  have h := DDF.Foundations.FiniteProbabilityAndTilting.tvDist_eq_one_sub_overlap
    (Law.toFiniteLaw p) (Law.toFiniteLaw q)
  change (1 / 2 : ℝ) * ∑ i, |p.mass i - q.mass i| = 1 - overlap p q at h
  unfold tv
  linarith

@[simp] theorem overlap_self (p : Law I) : overlap p p = 1 :=
  DDF.Foundations.FiniteProbabilityAndTilting.overlap_self (Law.toFiniteLaw p)

@[simp] theorem overlap_prefix [DecidableEq B] (b : B) (p q : Law T) :
    overlap (Law.prepend b p) (Law.prepend b q) = overlap p q := by
  simp [overlap, Law.prepend, Fintype.sum_prod_type, apply_ite₂ min, sum_ite_irrel]

theorem overlap_point [DecidableEq I] (i : I) (q : Law I) :
    overlap (Law.point i) q = q.mass i := by
  unfold overlap
  rw [sum_eq_single i]
  · simp [Law.point, min_eq_right (q.prob.le_one (mem_univ _))]
  · intro k _ hk
    simp [Law.point, hk, min_eq_left (q.nonneg k)]
  · simp

end Laws

section StepCoupling

variable {B T : Type*} [Fintype B] [Fintype T]
variable (c : X → A) (p : Law X) (q : Law A)

/-- Micro mass on the agreeing diagonal of the maximal next-label coupling.
Within each output label the accepted mass is split in micro proportions. -/
def matched (x : X) : ℝ :=
  p.mass x * (min ((p.project c).mass (c x)) (q.mass (c x)) / (p.project c).mass (c x))

theorem matched_nonneg (x : X) : 0 ≤ matched c p q x :=
  mul_nonneg (p.nonneg _) (div_nonneg (le_min ((p.project c).nonneg _) (q.nonneg _))
    ((p.project c).nonneg _))

theorem matched_le (x : X) : matched c p q x ≤ p.mass x := by
  apply mul_le_of_le_one_right (p.nonneg _)
  rcases ((p.project c).nonneg (c x)).eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).2 (min_le_left ..)

/-- The coupling saturates the largest possible agreeing mass at each label. -/
theorem push_matched (a : A) :
    push c (matched c p q) a = min ((p.project c).mass a) (q.mass a) := by
  let m := (p.project c).mass a
  have he : push c (matched c p q) a =
      (∑ x ∈ fiber c a, p.mass x) * (min m (q.mass a) / m) := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx ↦ by simp [matched, mem_fiber.mp hx, m]
  rw [he]
  change m * (min m (q.mass a) / m) = min m (q.mass a)
  by_cases hm : m = 0
  · simp [hm, min_eq_left (q.nonneg _)]
  · field_simp

theorem matched_total : ∑ x, matched c p q x = overlap (p.project c) q := by
  rw [← sum_push c]
  simp only [push_matched, overlap]

/-- Complete the diagonal to a full coupling by independently pairing its
two residual marginals. Real division gives zero when both residuals vanish. -/
def stepCoupling (x : X) (b : A) : ℝ :=
  (if c x = b then matched c p q x else 0) +
  (p.mass x - matched c p q x) *
    (q.mass b - push c (matched c p q) b) / (1 - overlap (p.project c) q)

theorem stepCoupling_nonneg (x : X) (b : A) : 0 ≤ stepCoupling c p q x b := by
  have hm := matched_le c p q x
  have hb : push c (matched c p q) b ≤ q.mass b := by rw [push_matched]; exact min_le_right ..
  have ho : overlap (p.project c) q ≤ 1 :=
    DDF.Foundations.FiniteProbabilityAndTilting.overlap_le_one
      (Law.toFiniteLaw (p.project c)) (Law.toFiniteLaw q)
  exact add_nonneg (ite_nonneg (matched_nonneg c p q x) le_rfl)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hb)) (sub_nonneg.mpr ho))

private theorem residual_reconstruction {I : Type*} [Fintype I] (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (i : I) : r i * (∑ k, r k) / (∑ k, r k) = r i := by
  by_cases h : (∑ k, r k) = 0
  · have hi := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ hr k)).mp h i (mem_univ _)
    simp [hi]
  · field_simp

theorem stepCoupling_left (x : X) : ∑ b, stepCoupling c p q x b = p.mass x := by
  let s := matched c p q
  have hr : ∑ i, (p.mass i - s i) = 1 - overlap (p.project c) q := by
    rw [sum_sub_distrib, p.total, matched_total]
  have hs : ∑ b, (q.mass b - push c s b) = 1 - overlap (p.project c) q := by
    rw [sum_sub_distrib, q.total, sum_push, matched_total]
  simp only [stepCoupling, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div, ← mul_sum]
  change s x + (p.mass x - s x) * (∑ b, (q.mass b - push c s b)) / _ = _
  rw [hs, ← hr, residual_reconstruction _ (fun i ↦ sub_nonneg.mpr (matched_le c p q i))]
  ring

theorem stepCoupling_right (b : A) : ∑ x, stepCoupling c p q x b = q.mass b := by
  let s := matched c p q
  have hr : ∑ i, (p.mass i - s i) = 1 - overlap (p.project c) q := by
    rw [sum_sub_distrib, p.total, matched_total]
  have hs : ∑ a, (q.mass a - push c s a) = 1 - overlap (p.project c) q := by
    rw [sum_sub_distrib, q.total, sum_push, matched_total]
  have hn (a : A) : 0 ≤ q.mass a - push c s a := by
    rw [show s = matched c p q from rfl, push_matched]
    exact sub_nonneg.mpr (min_le_right ..)
  simp only [stepCoupling, sum_add_distrib, ← sum_filter, ← sum_div, ← sum_mul]
  change push c s b + (∑ i, (p.mass i - s i)) * (q.mass b - push c s b) / _ = _
  rw [hr, mul_comm, ← hs, residual_reconstruction _ hn]
  ring

theorem stepCoupling_diag (x : X) : stepCoupling c p q x (c x) = matched c p q x := by
  simp only [stepCoupling, ite_true, push_matched]
  rcases le_total ((p.project c).mass (c x)) (q.mass (c x)) with h | h
  · rw [min_eq_left h]
    by_cases hz : (p.project c).mass (c x) = 0
    · have hp : p.mass x = 0 := le_antisymm (hz ▸
          (single_le_sum (f := p.mass) (fun i _ ↦ p.nonneg i)
            (show x ∈ fiber c (c x) by simp)) : p.mass x ≤ 0) (p.nonneg _)
      simp [matched, hp]
    · simp [matched, min_eq_left h, div_self hz]
  · simp [min_eq_right h]

/-- Couple the next labels maximally, then keep the common continuation
mass on matching draws. Unmatched draws impose no condition on the tails. -/
theorem mix_overlap_ge (f : X → Law T) (g : A → Law T) {r : ℝ}
    (ht : ∀ x, r ≤ overlap (f x) (g (c x))) :
    overlap (p.project c) q * r ≤ overlap (p.mix f) (q.mix g) := by
  let s := matched c p q
  have hz (z : T) : ∑ x, s x * min ((f x).mass z) ((g (c x)).mass z) ≤
      min ((p.mix f).mass z) ((q.mix g).mass z) := by
    let J := stepCoupling c p q
    let w x b := J x b * min ((f x).mass z) ((g b).mass z)
    have diag (x : X) : s x * min ((f x).mass z) ((g (c x)).mass z) ≤ ∑ b, w x b := by
      rw [show s x = J x (c x) from (stepCoupling_diag c p q x).symm]
      exact single_le_sum (f := w x) (fun b _ ↦ mul_nonneg (stepCoupling_nonneg c p q x b)
        (le_min ((f x).nonneg z) ((g b).nonneg z))) (mem_univ (c x))
    apply (sum_le_sum (fun x _ ↦ diag x)).trans
    apply le_min
    · apply sum_le_sum
      intro x _
      calc
        ∑ b, w x b ≤ ∑ b, J x b * (f x).mass z := sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (min_le_left ..) (stepCoupling_nonneg c p q x b)
        _ = p.mass x * (f x).mass z := by rw [← sum_mul, stepCoupling_left]
    · rw [sum_comm]
      apply sum_le_sum
      intro b _
      calc
        ∑ x, w x b ≤ ∑ x, J x b * (g b).mass z := sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (min_le_right ..) (stepCoupling_nonneg c p q x b)
        _ = q.mass b * (g b).mass z := by rw [← sum_mul, stepCoupling_right]
  calc
    _ = ∑ x, s x * r := by rw [← matched_total, sum_mul]
    _ ≤ ∑ x, s x * overlap (f x) (g (c x)) := sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (ht x) (matched_nonneg c p q x)
    _ = ∑ z, ∑ x, s x * min ((f x).mass z) ((g (c x)).mass z) := by
      simp only [overlap, mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun z _ ↦ hz z

end StepCoupling

section Traces

universe v

/-- A trace through `t` transitions contains the initial label and all
`t` subsequent labels, in temporal order. -/
def Trace (A : Type v) : ℕ → Type v
  | 0 => A
  | t + 1 => A × Trace A t

instance traceFintype (A : Type v) [Fintype A] : (t : ℕ) → Fintype (Trace A t)
  | 0 => inferInstanceAs (Fintype A)
  | t + 1 => @instFintypeProd _ _ _ (traceFintype A t)

instance traceDecidableEq (A : Type v) [DecidableEq A] : (t : ℕ) → DecidableEq (Trace A t)
  | 0 => inferInstanceAs (DecidableEq A)
  | t + 1 => @instDecidableEqProd _ _ _ (traceDecidableEq A t)

variable {U : Type*} [Fintype U]

/-- A policy returns an action law after observing the chronological prefix
up to and including the current label. Point masses give deterministic control. -/
abbrev Policy (A U : Type*) [Fintype U] := List A → Law U

/-- The ordinary generative trace law conditional on the current state.
The incoming history contains exactly the labels preceding that state. -/
def traceFrom (c : X → A) (K : U → X → Law X) (π : Policy A U) :
    (t : ℕ) → List A → X → Law (Trace A t)
  | 0, _, x => Law.point (c x)
  | t + 1, past, x =>
    let h := past ++ [c x]
    Law.prepend (c x) ((π h).mix fun u ↦ (K u x).mix (traceFrom c K π t h))

def traceLaw (c : X → A) (K : U → X → Law X) (π : Policy A U) (p : Law X) (t : ℕ) :=
  p.mix (traceFrom c K π t [])

private theorem common_action_overlap {T : Type*} [Fintype T] (p : Law U)
    (f g : U → Law T) {r : ℝ} (hr : ∀ u, r ≤ overlap (f u) (g u)) :
    r ≤ overlap (p.mix f) (p.mix g) := by
  classical
  simpa using mix_overlap_ge id p p f g hr

private theorem traceFrom_overlap (c : X → A) (K : U → X → Law X)
    (L : U → A → Law A) (π : Policy A U) {ε : ℝ} (hε : ε ≤ 1)
    (hstep : ∀ u x, tv ((K u x).project c) (L u (c x)) ≤ ε) (t : ℕ) :
    ∀ past x, (1 - ε) ^ t ≤
      overlap (traceFrom c K π t past x) (traceFrom id L π t past (c x)) := by
  induction t with
  | zero => intro past x; simp [traceFrom]
  | succ t ih =>
    intro past x
    simp only [traceFrom, id_eq]
    change _ ≤ @overlap (A × Trace A t) _ (Law.prepend _ _) (Law.prepend _ _)
    rw [overlap_prefix]
    apply common_action_overlap
    intro u
    rw [pow_succ']
    apply le_trans _ (mix_overlap_ge c (K u x) (L u (c x)) _ _ (ih (past ++ [c x])))
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr hε) _)
    have h := hstep u x
    rw [tv_eq_one_sub_overlap] at h
    linarith

/-- Matching initial label laws permit the initial micro state to be hidden.
The estimate holds for every randomized label-history policy and horizon. -/
theorem adaptive_macro_trace_tv_le (c : X → A) (K : U → X → Law X)
    (L : U → A → Law A) (π : Policy A U) (p : Law X) (q : Law A)
    (hinit : p.project c = q) {ε : ℝ} (hε : ε ≤ 1)
    (hstep : ∀ u x, tv ((K u x).project c) (L u (c x)) ≤ ε) (t : ℕ) :
    tv (traceLaw c K π p t) (traceLaw id L π q t) ≤ 1 - (1 - ε) ^ t := by
  unfold traceLaw
  rw [tv_eq_one_sub_overlap]
  apply sub_le_sub_left
  have h := mix_overlap_ge c p q _ _ (traceFrom_overlap c K L π hε hstep t [])
  simpa only [hinit, overlap_self, one_mul] using h

end Traces

namespace Escape

/-- The comparison model can escape from false to the absorbing true label. -/
def kernel (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (_ : Unit) (x : Bool) : Law Bool :=
  if x then Law.point true else
    ⟨fun y ↦ if y then ε else 1 - ε, by
      constructor
      · intro y _
        cases y <;> simp [hε.1, hε.2]
      · simp⟩

def stay (_ : Unit) (x : Bool) : Law Bool := Law.point x

def policy : Policy Bool Unit := fun _ ↦ Law.point ()

def safeTrace : (t : ℕ) → Trace Bool t
  | 0 => false
  | t + 1 => (false, safeTrace t)

private theorem prepend_point {B T : Type*} [Fintype B] [Fintype T] [DecidableEq B]
    [DecidableEq T] (b : B) (z : T) :
    Law.prepend b (Law.point z) = Law.point (b, z) := by
  ext ⟨b', z'⟩
  by_cases hb : b' = b <;> simp [Law.prepend, Law.point, hb]

private theorem stay_trace (t : ℕ) (past : List Bool) :
    traceFrom id stay policy t past false = Law.point (safeTrace t) := by
  induction t generalizing past with
  | zero => rfl
  | succ t ih =>
    simp only [traceFrom, id_eq, policy, stay, Law.mix_point, ih, safeTrace]
    exact prepend_point ..

private theorem safe_probability (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (t : ℕ)
    (past : List Bool) (x : Bool) :
    (traceFrom id (kernel ε hε) policy t past x).mass (safeTrace t) =
      if x then 0 else (1 - ε) ^ t := by
  induction t generalizing past x with
  | zero =>
    cases x <;> simp [traceFrom, Law.point, safeTrace]
    rfl
  | succ t ih =>
    cases x <;> simp [traceFrom, policy, kernel, Law.mix, Law.prepend, Law.point,
      safeTrace, ih, pow_succ']

/-- All row errors satisfy the assumed tolerance, with equality at the
initial label, and the full trace distance attains the bound at every horizon. -/
theorem absorbing_escape_attains (ε : ℝ) (hε : ε ∈ Set.Icc 0 1) (t : ℕ) :
    (∀ u x, tv ((stay u x).project id) (kernel ε hε u x) ≤ ε) ∧
    tv (traceLaw id stay policy (Law.point false) t)
      (traceLaw id (kernel ε hε) policy (Law.point false) t) = 1 - (1 - ε) ^ t := by
  constructor
  · intro u x
    rw [Law.project_id, tv_eq_one_sub_overlap, stay, overlap_point]
    cases x <;> simp [kernel, Law.point, hε.1]
  · rw [tv_eq_one_sub_overlap]
    simp only [traceLaw, Law.mix_point, stay_trace, overlap_point, safe_probability, Bool.false_eq_true,
      ite_false]

end Escape

end

end DDF.FrontierDiscovery.CoarseGrainingVariationalFreeEnergyMinimum

/- Check the transitive dependencies of every theorem elaborated in this module. -/
run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."

