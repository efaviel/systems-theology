import DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Four binary readers with unequal rates

Masks 0 through 7 encode the first three readers in little-endian order.
The fourth reader has color false. Pair coordinates run 01, 02, 03, 12, 13, 23.
On each arm the six rates leave precisely the parity moment free. The
calibration amplitudes are signed, and a simultaneous complement reverses
their sign during compression.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.FourReaderParity

open Finset
open DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
open DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion (compress)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (phased)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)

noncomputable section

abbrev V := Fin 4 → ℝ
abbrev Rates := Fin 6 → ℝ
abbrev Mass := Fin 8 → ℝ

def distance (v : Rates) : Fin 4 → Fin 4 → ℝ :=
  ![![0,v 0,v 1,v 2], ![v 0,0,v 3,v 4], ![v 1,v 3,0,v 5], ![v 2,v 4,v 5,0]]

def paint : Fin 8 → Fin 4 → Bool :=
  ![![false,false,false,false], ![true,false,false,false],
    ![false,true,false,false], ![true,true,false,false],
    ![false,false,true,false], ![true,false,true,false],
    ![false,true,true,false], ![true,true,true,false]]

def tag (f : Fin 4 → Bool) : Fin 8 :=
  let high := f 2 ≠ f 3
  let mid := f 1 ≠ f 3
  let low := f 0 ≠ f 3
  if high then
    if mid then (if low then 7 else 6) else (if low then 5 else 4)
  else
    if mid then (if low then 3 else 2) else (if low then 1 else 0)

set_option maxHeartbeats 800000 in
theorem color_rule (f : Fin 4 → Bool) (i : Fin 4) :
    f i = if f 3 then !(paint (tag f) i) else paint (tag f) i := by
  fin_cases i <;> cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> cases h₃ : f 3 <;>
    simp [tag, paint, h₀, h₁, h₂, h₃]

private theorem sum8 (v : Mass) :
    ∑ k, v k = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by
  simp [Fin.sum_univ_succ, add_assoc]

def parity : Mass := ![1,-1,-1,1,-1,1,1,-1]

def moment (p : Mass) := ∑ k, parity k * p k

/-- Eight times the weight with the parity term removed.
Each coordinate of t is the sign correlation of the corresponding pair. -/
def base (v : Rates) : Mass :=
  let t := fun i => 1 - 2 * v i
  ![1+t 0+t 1+t 2+t 3+t 4+t 5, 1-t 0-t 1-t 2+t 3+t 4+t 5,
    1-t 0+t 1+t 2-t 3-t 4+t 5, 1+t 0-t 1-t 2-t 3-t 4+t 5,
    1+t 0-t 1+t 2-t 3+t 4-t 5, 1-t 0+t 1-t 2-t 3+t 4-t 5,
    1-t 0-t 1+t 2+t 3-t 4-t 5, 1+t 0+t 1-t 2+t 3-t 4-t 5]

def weights (v : Rates) (θ : ℝ) (k : Fin 8) : ℝ :=
  (base v k + parity k * θ) / 8

def Matches (v : Rates) (p : Mass) : Prop :=
  (∀ i j, distance v i j = ∑ k, if paint k i = paint k j then 0 else p k) ∧
  ∑ k, p k = 1

theorem moment_weights (v : Rates) (θ : ℝ) : moment (weights v θ) = θ := by
  simp [moment, sum8, weights, base, parity]
  ring

set_option maxHeartbeats 1400000 in
theorem matches_weights (v : Rates) (θ : ℝ) : Matches v (weights v θ) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [distance, paint, sum8, weights, base, parity] <;> ring
  · simp [sum8, weights, base, parity]
    ring

set_option maxHeartbeats 1400000 in
theorem recover (v : Rates) (p : Mass) (h : Matches v p) : p = weights v (moment p) := by
  obtain ⟨pairs, total⟩ := h
  have h01 := pairs 0 1
  have h02 := pairs 0 2
  have h03 := pairs 0 3
  have h12 := pairs 1 2
  have h13 := pairs 1 3
  have h23 := pairs 2 3
  simp [sum8, distance, paint] at h01 h02 h03 h12 h13 h23 total
  funext k
  fin_cases k <;> simp [weights, base, parity, moment, sum8] <;>
    linarith only [h01, h02, h03, h12, h13, h23, total]

/-- The parameter is unique for a specified mass vector. -/
theorem weights_iff (v : Rates) (p : Mass) :
    Matches v p ↔ ∃! θ, p = weights v θ := by
  constructor
  · intro h
    refine ⟨moment p, recover v p h, fun θ eq => ?_⟩
    rw [eq, moment_weights]
  · rintro ⟨θ, rfl, _⟩
    exact matches_weights v θ

def Bias (a : V) (u : Mass) : Prop :=
  ∀ i, 1 - 2 * a i = ∑ k, if paint k i then -u k else u k

def Test (a : V) (d r : Rates) : Prop :=
  ∃ θ φ : ℝ, (∀ k, 0 ≤ weights d θ k) ∧ (∀ k, 0 ≤ weights r φ k) ∧
    ∃ u : Mass, Bias a u ∧ ∀ k, (u k)^2 ≤ weights d θ k * weights r φ k

def Realizable (a : V) (d r : Rates) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : Fin 4 → W → Bool),
    (∀ i, M.errorRate (qubitState false) Z (f i) = a i) ∧
    (∀ i k, M.disagreement (qubitState false) (f i) (f k) = distance d i k) ∧
    (∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = distance r i k)

/-- No assumption of symmetry across the readers or their calibration errors. -/
theorem four_iff (a : V) (d r : Rates) : Realizable a d r ↔ Test a d r := by
  unfold Realizable
  rw [signed_iff]
  constructor
  · rintro ⟨J, inst, C, h⟩
    obtain ⟨D, col, b, x, y⟩ := compress C a _ _ h
      (fun j => tag (C.color j)) (fun j => C.color j 3) paint (fun j => color_rule _)
    rw [col] at b x y
    have dp := recover d D.p ⟨x, D.total⟩
    have rq := recover r D.q ⟨y, D.total'⟩
    refine ⟨moment D.p, moment D.q, ?_, ?_, D.u, b, ?_⟩
    · rw [← dp]
      exact D.pos
    · rw [← rq]
      exact D.pos'
    · rw [← dp, ← rq]
      exact D.bound
  · rintro ⟨θ, φ, hp, hq, u, bias, bound⟩
    obtain ⟨x, t⟩ := matches_weights d θ
    obtain ⟨y, v⟩ := matches_weights r φ
    exact ⟨Fin 8, inferInstance, ⟨weights d θ, weights r φ, u, paint, hp, hq,
      bound, t, v⟩, bias, x, y⟩

/-! ## A projected inequality and a robust obstruction -/

open DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion (linear)

def sumBias (a : V) : ℝ := 4 - 2 * (a 0 + a 1 + a 2 + a 3)

theorem sum_bias_eq {a : V} {u : Mass} (bias : Bias a u) :
    sumBias a = 4 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 4 - 2 * u 7 := by
  have h0 := bias 0
  have h1 := bias 1
  have h2 := bias 2
  have h3 := bias 3
  simp [sum8, paint] at h0 h1 h2 h3
  unfold sumBias
  linarith only [h0, h1, h2, h3]

def cap (p q : Mass) : ℝ :=
  2 * (p 0 + q 0) + (p 1 + q 1) + (p 2 + q 2) + (2 * p 4 + q 4 / 2) + (p 7 + q 7)

/-- Use a different tangent in cell 4 and reverse the sign in cell 7. -/
theorem weighted_bound {a : V} {p q u : Mass}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    (bias : Bias a u) (bound : ∀ k, (u k)^2 ≤ p k * q k) :
    sumBias a ≤ cap p q := by
  rw [sum_bias_eq bias]
  unfold cap
  have line (k : Fin 8) := linear (hp k) (hq k) (bound k)
  linarith only [line 0 1, line 1 1, line 2 1, line 4 (1/2), line 7 (-1)]

/-- Both parity coefficients vanish after adding two nonnegative cell terms. -/
def pairScore (d r : Rates) : ℝ :=
  4*d 1 - 2*d 3 + 6*d 4 - 2*d 5 + 3*r 0 + r 1 + r 3 + 4*r 5

theorem cap_identity (d r : Rates) (θ φ : ℝ) :
    cap (weights d θ) (weights r φ) + 3 * weights d θ 5 + 3/2 * weights r φ 3 =
      4 - pairScore d r / 4 := by
  simp [weights, cap, base, parity, pairScore]
  ring

/-- A linear necessary condition in the observed rates alone. -/
theorem projected_inequality {a : V} {d r : Rates} (h : Realizable a d r) :
    pairScore d r ≤ 8 * (a 0 + a 1 + a 2 + a 3) := by
  obtain ⟨θ, φ, hp, hq, u, bias, bound⟩ := (four_iff a d r).mp h
  have upper := weighted_bound hp hq bias bound
  unfold sumBias at upper
  linarith only [upper, cap_identity d r θ φ, hp 5, hq 3]

def errors : V := ![8/32, 12/32, 13/32, 6/32]
def ordinary : Rates := ![14/32, 22/32, 15/32, 18/32, 21/32, 11/32]
def phase : Rates := ![15/32, 17/32, 11/32, 22/32, 10/32, 20/32]

theorem exact_gap :
    pairScore ordinary phase - 8 * (errors 0 + errors 1 + errors 2 + errors 3) = 1/4 := by
  norm_num [pairScore, ordinary, phase, errors]

theorem impossible : ¬ Realizable errors ordinary phase := by
  intro h
  linarith only [projected_inequality h, exact_gap]

/-- The coefficient sum is 55. This is a certified open radius for this
particular separating inequality. No statistical assumptions enter. -/
theorem robust_impossible {a : V} {d r : Rates}
    (ha : ∀ i, |a i - errors i| < 1/220)
    (hd : ∀ j, |d j - ordinary j| < 1/220)
    (hr : ∀ j, |r j - phase j| < 1/220) :
    ¬ Realizable a d r := by
  intro h
  have upper := projected_inequality h
  have gap := exact_gap
  unfold pairScore at upper gap
  linarith only [upper, gap,
    (abs_lt.mp (ha 0)).2, (abs_lt.mp (ha 1)).2, (abs_lt.mp (ha 2)).2, (abs_lt.mp (ha 3)).2,
    (abs_lt.mp (hd 1)).1, (abs_lt.mp (hd 3)).2, (abs_lt.mp (hd 4)).1, (abs_lt.mp (hd 5)).2,
    (abs_lt.mp (hr 0)).1, (abs_lt.mp (hr 1)).1, (abs_lt.mp (hr 3)).1, (abs_lt.mp (hr 5)).1]

/-! ## The four proper triples are all feasible -/

namespace T
open DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion
  (centers intervals three_iff)

def readers : Fin 4 → Fin 3 → Fin 4 :=
  ![![0,1,2], ![0,1,3], ![0,2,3], ![1,2,3]]

def pairs : Fin 4 → Fin 3 → Fin 6 :=
  ![![0,1,3], ![0,2,4], ![1,2,5], ![3,4,5]]

private theorem pair_order (v : Rates) (m : Fin 4) (i j : Fin 3) :
    distance v (readers m i) (readers m j) =
    ThreeReaderCriterion.distance (v ∘ pairs m) i j := by
  fin_cases m <;> fin_cases i <;> fin_cases j <;> rfl

def centerChoice : Fin 4 → ℝ := ![21/32, 49/64, 27/32, 43/64]

set_option maxHeartbeats 3000000 in
theorem triple_passes (m : Fin 4) :
    ThreeReaderCriterion.Test (errors ∘ readers m) (ordinary ∘ pairs m) (phase ∘ pairs m) := by
  have hp (k) : 0 ≤ ThreeReaderCriterion.weights (ordinary ∘ pairs m) k := by
    fin_cases m <;> fin_cases k <;>
      norm_num [ThreeReaderCriterion.weights, ordinary, pairs]
  have hq (k) : 0 ≤ ThreeReaderCriterion.weights (phase ∘ pairs m) k := by
    fin_cases m <;> fin_cases k <;>
      norm_num [ThreeReaderCriterion.weights, phase, pairs]
  let radiusSq := fun k => 4 * ThreeReaderCriterion.weights (ordinary ∘ pairs m) k *
    ThreeReaderCriterion.weights (phase ∘ pairs m) k
  refine ⟨hp, hq, (intervals (centers (errors ∘ readers m)) radiusSq
    (fun k => mul_nonneg (mul_nonneg (by norm_num) (hp k)) (hq k))).mp
      ⟨centerChoice m, fun k => ?_⟩⟩
  unfold radiusSq
  fin_cases m <;> fin_cases k <;>
    norm_num [centers, errors, readers, ThreeReaderCriterion.weights, ordinary, phase, pairs,
      centerChoice]

/-- Each deletion has a finite qubit realization. The full panel does not. -/
theorem all_triples :
    (∀ m : Fin 4, ∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W)
      (f : Fin 3 → W → Bool),
      (∀ i, M.errorRate (qubitState false) Z (f i) = errors (readers m i)) ∧
      (∀ i j, M.disagreement (qubitState false) (f i) (f j) =
        distance ordinary (readers m i) (readers m j)) ∧
      (∀ i j, (phased M Z).disagreement (qubitState false) (f i) (f j) =
        distance phase (readers m i) (readers m j))) ∧
    ¬ Realizable errors ordinary phase := by
  refine ⟨fun m => ?_, impossible⟩
  simp_rw [pair_order]
  exact (three_iff _ _ _).mpr (triple_passes m)

end T

set_option maxHeartbeats 1000000 in
/-- The exact intervals are nondegenerate on both arms. -/
theorem arm_intervals (θ φ : ℝ) :
    ((∀ k, 0 ≤ weights ordinary θ k) ↔ 1/16 ≤ θ ∧ θ ≤ 9/16) ∧
    ((∀ k, 0 ≤ weights phase φ k) ↔ -(9/16) ≤ φ ∧ φ ≤ 3/16) := by
  constructor
  · constructor
    · intro h
      have lo := h 5
      have hi := h 7
      norm_num [weights, base, parity, ordinary] at lo hi
      constructor <;> linarith
    · rintro ⟨lo, hi⟩ k
      fin_cases k <;> norm_num [weights, base, parity, ordinary] <;> linarith
  · constructor
    · intro h
      have lo := h 3
      have hi := h 7
      norm_num [weights, base, parity, phase] at lo hi
      constructor <;> linarith
    · rintro ⟨lo, hi⟩ k
      fin_cases k <;> norm_num [weights, base, parity, phase] <;> linarith

/-! ## Eliminating all eight calibration amplitudes by convex separation -/

/-- Each column specifies the effect of its signed mass on all four biases. -/
def column (k : Fin 8) : V := fun i => if paint k i then -1 else 1

def combine : Mass →ₗ[ℝ] V where
  toFun := fun u => ∑ k, u k • column k
  map_add' := by
    intro x y
    simp [add_smul, sum_add_distrib]
  map_smul' := by
    intro c x
    simp [Finset.smul_sum, smul_smul]

def target (a : V) : V := fun i => 1 - 2 * a i

theorem combine_iff (u : Mass) (a : V) : combine u = target a ↔ Bias a u := by
  rw [funext_iff]
  change (∀ i, (∑ k, u k • column k) i = 1 - 2 * a i) ↔ _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column, mul_ite, mul_neg, mul_one]
  exact forall_congr' fun _ => eq_comm

def radius (p q : Mass) : Mass := fun k => Real.sqrt (p k * q k)

theorem cell_box {p q : Mass} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (u : Mass) :
    (∀ k, (u k)^2 ≤ p k * q k) ↔ u ∈ Set.Icc (-(radius p q)) (radius p q) := by
  have comp (k) : (u k)^2 ≤ p k * q k ↔
      -(radius p q k) ≤ u k ∧ u k ≤ radius p q k := by
    rw [← abs_le, ← sq_le_sq₀ (abs_nonneg _) (show 0 ≤ radius p q k from Real.sqrt_nonneg _),
      sq_abs, show (radius p q k)^2 = p k * q k from Real.sq_sqrt (mul_nonneg (hp k) (hq k))]
  exact (forall_congr' comp).trans forall_and

/-- The support function of the box after taking its linear image. -/
def support (b : Mass) (f : V →L[ℝ] ℝ) := ∑ k, b k * |f (column k)|

private theorem sum_form (f : V →L[ℝ] ℝ) (u : Mass) :
    f (combine u) = ∑ k, u k * f (column k) := by
  change f (∑ k, u k • column k) = _
  simp only [map_sum, map_smul, smul_eq_mul]

theorem support_iff (b : Mass) (hb : ∀ k, 0 ≤ b k) (t : V) :
    t ∈ combine '' Set.Icc (-b) b ↔ ∀ f : V →L[ℝ] ℝ, f t ≤ support b f := by
  constructor
  · rintro ⟨u, hu, rfl⟩ f
    rw [sum_form]
    refine Finset.sum_le_sum fun k _ => ?_
    have hu' : |u k| ≤ b k := abs_le.mpr ⟨hu.1 k, hu.2 k⟩
    calc
      u k * f (column k) ≤ |u k * f (column k)| := le_abs_self _
      _ = |u k| * |f (column k)| := abs_mul _ _
      _ ≤ b k * |f (column k)| := mul_le_mul_of_nonneg_right hu' (abs_nonneg _)
  · intro h
    by_contra outside
    have cv : Convex ℝ (combine '' Set.Icc (-b) b) :=
      (convex_Icc _ _).linear_image combine
    have cl : IsClosed (combine '' Set.Icc (-b) b) :=
      (isCompact_Icc.image combine.continuous_of_finiteDimensional).isClosed
    obtain ⟨f, c, small, large⟩ := geometric_hahn_banach_closed_point cv cl outside
    let u : Mass := fun k => if f (column k) < 0 then -b k else b k
    have hu : u ∈ Set.Icc (-b) b := by
      constructor <;> intro k <;>
        simp only [u, Pi.neg_apply] <;> split <;> linarith only [hb k]
    have attains : f (combine u) = support b f := by
      rw [sum_form]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [u]
      split
      · next neg => rw [abs_of_neg neg, mul_neg, neg_mul]
      · next pos => rw [abs_of_nonneg (le_of_not_gt pos)]
    have lt := small _ ⟨u, hu, rfl⟩
    rw [attains] at lt
    exact (lt.trans large).not_ge (h f)

/-- Exact two-parameter criterion. Each pair of arm parameters must satisfy
all weighted tests simultaneously. The arbitrary functional is the test
direction in four dimensions. -/
theorem four_support_iff (a : V) (d r : Rates) :
    Realizable a d r ↔
    ∃ θ φ : ℝ, (∀ k, 0 ≤ weights d θ k) ∧ (∀ k, 0 ≤ weights r φ k) ∧
      ∀ f : V →L[ℝ] ℝ, f (target a) ≤ support (radius (weights d θ) (weights r φ)) f := by
  rw [four_iff]
  constructor
  · rintro ⟨θ, φ, hp, hq, u, bias, bound⟩
    exact ⟨θ, φ, hp, hq, (support_iff _ (fun _ => Real.sqrt_nonneg _) _).mp
      ⟨u, (cell_box hp hq u).mp bound, (combine_iff u a).mpr bias⟩⟩
  · rintro ⟨θ, φ, hp, hq, inequalities⟩
    obtain ⟨u, hu, eq⟩ := (support_iff (radius (weights d θ) (weights r φ))
      (fun _ => Real.sqrt_nonneg _) _).mpr inequalities
    exact ⟨θ, φ, hp, hq, u, (combine_iff u a).mp eq, (cell_box hp hq u).mpr hu⟩

/-! ## The same criterion in ordinary scalar coordinates -/

set_option maxHeartbeats 700000 in
theorem correlation_formula (v : Rates) (θ : ℝ) (k : Fin 8) :
    let s := column k
    8 * weights v θ k = 1 + s 0 * s 1 * (1 - 2*v 0) + s 0 * s 2 * (1 - 2*v 1) +
      s 0 * s 3 * (1 - 2*v 2) + s 1 * s 2 * (1 - 2*v 3) +
      s 1 * s 3 * (1 - 2*v 4) + s 2 * s 3 * (1 - 2*v 5) + s 0 * s 1 * s 2 * θ := by
  fin_cases k <;> simp [column, paint, weights, base, parity] <;> ring

def pairing (w : V) : V →L[ℝ] ℝ := ∑ i, w i • ContinuousLinearMap.proj i

theorem pairing_apply (w x : V) : pairing w x = ∑ i, w i * x i := by
  simp [pairing]

theorem pairing_surjective (f : V →L[ℝ] ℝ) : ∃ w, pairing w = f := by
  let e := fun i : Fin 4 => (Pi.single i 1 : V)
  refine ⟨fun i => f (e i), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have expand : (∑ i, x i • e i) = x := by
    funext j
    simp [e, Finset.sum_apply, Pi.single_apply]
  rw [pairing_apply]
  calc
    _ = f (∑ i, x i • e i) := by simp [map_sum, mul_comm]
    _ = f x := congrArg f expand

/-- The same two parity moments must work for every choice of the four
direction coefficients. Directions can have either sign and arbitrary scale. -/
theorem four_directions_iff (a : V) (d r : Rates) :
    Realizable a d r ↔
    ∃ θ φ : ℝ, (∀ k, 0 ≤ weights d θ k) ∧ (∀ k, 0 ≤ weights r φ k) ∧
      ∀ w : V, (∑ i, w i * (1 - 2 * a i)) ≤
        ∑ k, Real.sqrt (weights d θ k * weights r φ k) * |∑ i, w i * column k i| := by
  rw [four_support_iff]
  constructor
  · rintro ⟨θ, φ, hp, hq, h⟩
    exact ⟨θ, φ, hp, hq, fun w => by
      simpa only [pairing_apply, support, target, radius] using h (pairing w)⟩
  · rintro ⟨θ, φ, hp, hq, h⟩
    refine ⟨θ, φ, hp, hq, fun f => ?_⟩
    obtain ⟨w, rfl⟩ := pairing_surjective f
    simpa only [pairing_apply, support, target, radius] using h w

end
end DDF.UnifiedReality.QuantumAndRelativity.FourReaderParity
