import DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion

/-!
# Testing a panel by weighted averages of binary reports

A coloring produces a signed score. The expected square of this score in
each arm depends only on pair disagreements. Two affine functions of the
square certify a bound on calibration for every common device. Five readers
can violate this bound even when each four-reader restriction has a model
and both individual second moment tests pass.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.PanelEnvelope

open Finset
open DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
open DDF.UnifiedReality.QuantumAndRelativity.ThreeReaderCriterion (linear)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion (discriminant phased)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def score (w : I → ℝ) (f : I → Bool) := ∑ i, if f i then -w i else w i

def moment (w : I → ℝ) (d : I → I → ℝ) :=
  ∑ i, ∑ k, w i * w k * (1 - 2 * d i k)

def bias (w a : I → ℝ) := ∑ i, w i * (1 - 2*a i)

theorem square (w : I → ℝ) (f : I → Bool) :
    (score w f)^2 = ∑ i, ∑ k, w i * w k * (1 - 2 * (if f i = f k then (0 : ℝ) else 1)) := by
  simp only [score, pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  cases f i <;> cases f k <;> simp <;> ring

theorem moment_sum (w : I → ℝ) (f : J → I → Bool) (p : J → ℝ) (d : I → I → ℝ)
    (total : ∑ j, p j = 1)
    (h : ∀ i k, d i k = ∑ j, if f j i = f j k then 0 else p j) :
    moment w d = ∑ j, (score w (f j))^2 * p j := by
  simp only [moment, square, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => ∑ k,
    w i * w k * (1 - 2 * (if f j i = f j k then (0 : ℝ) else 1)) * p j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset J))]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv => lhs; rhs; lhs; rw [← total]
  rw [h, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

theorem bias_sum (C : Cells I J) {a : I → ℝ} {d r : I → I → ℝ}
    (h : Fits C a d r) (w : I → ℝ) :
    bias w a = ∑ j, score w (C.color j) * C.u j := by
  simp only [bias, h.1, score, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split <;> ring

theorem arm (f : J → I → Bool) (p q u : J → ℝ) (w : I → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j)
    (b : ∀ j, (u j)^2 ≤ p j * q j) (tq : ∑ j, q j = 1) :
    (∑ j, score w (f j) * u j)^2 ≤ ∑ j, (score w (f j))^2 * p j := by
  have m : (∑ j, score w (f j) * u j)^2 ≤ (∑ j, (score w (f j))^2 * p j) * ∑ j, q j := by
    apply discriminant (sum_nonneg fun j _ => hq j)
    intro t
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => linear (mul_nonneg (sq_nonneg _) (hp j)) (hq j) ?_ t
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b j) (sq_nonneg _)
  simpa only [tq, mul_one] using m

/-- Positive semidefiniteness for both arms, with unrestricted real weights. -/
theorem weighted_law (C : Cells I J) {a : I → ℝ} {d r : I → I → ℝ}
    (h : Fits C a d r) (w : I → ℝ) :
    (bias w a)^2 ≤ moment w d ∧ (bias w a)^2 ≤ moment w r := by
  rw [bias_sum C h, moment_sum w C.color C.p d C.total h.2.1,
    moment_sum w C.color C.q r C.total' h.2.2]
  exact ⟨arm C.color C.p C.q C.u w C.pos C.pos' C.bound C.total',
    arm C.color C.q C.p C.u w C.pos' C.pos (fun j => by rw [mul_comm]; exact C.bound j) C.total⟩

theorem cell {x u p q l m : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : u^2 ≤ p*q)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (b : x^2 ≤ l*m) :
    2*x*u ≤ l*p + m*q := by
  have h : (x*u)^2 ≤ l*p * (m*q) := by
    rw [mul_pow, mul_mul_mul_comm l p m q]
    exact mul_le_mul b hu (sq_nonneg _) (mul_nonneg hl hm)
  have v := linear (mul_nonneg hl hp) (mul_nonneg hm hq) h 1
  linarith

/-- A dual certificate needs only one scalar check for each attainable score square. -/
theorem dual_bound (C : Cells I J) {a : I → ℝ} {d r : I → I → ℝ}
    (h : Fits C a d r) (w : I → ℝ) (A B D E : ℝ)
    (cert : ∀ f : I → Bool, let s := (score w f)^2
      0 ≤ A*s+B ∧ 0 ≤ D*s+E ∧ s ≤ (A*s+B)*(D*s+E)) :
    2*bias w a ≤ (A*moment w d+B) + (D*moment w r+E) := by
  have affine (p : J → ℝ) (t : ∑ j, p j = 1) (k b : ℝ) :
      k*(∑ j, (score w (C.color j))^2 * p j)+b =
        ∑ j, (k*(score w (C.color j))^2+b)*p j := by
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, t, mul_one]
  rw [bias_sum C h, moment_sum w C.color C.p d C.total h.2.1,
    moment_sum w C.color C.q r C.total' h.2.2, affine _ C.total, affine _ C.total',
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨l,m,v⟩ := cert (C.color j)
  rw [← mul_assoc]
  exact cell (C.pos j) (C.pos' j) (C.bound j) l m v

/-- Equal error and constant off-diagonal arm rates. -/
def UniformPanel (n : ℕ) (a d r : ℝ) :=
  ∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : Fin n → W → Bool),
    (∀ i, M.errorRate (qubitState false) Z (f i) = a) ∧
    (∀ i k, M.disagreement (qubitState false) (f i) (f k) = if i = k then 0 else d) ∧
    (∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = if i = k then 0 else r)

/-- Five cells suffice on every four-reader subset, by relabeling. -/
theorem four : UniformPanel 4 (2/25) (2/17) (25/136) := by
  let p : Fin 5 → ℝ := ![13/17,1/17,1/17,1/17,1/17]
  let q : Fin 5 → ℝ := ![43/68,25/272,25/272,25/272,25/272]
  let u : Fin 5 → ℝ := ![589/850,5/68,5/68,5/68,5/68]
  let f : Fin 5 → Fin 4 → Bool := fun j i => decide (j.val = i.val+1)
  apply (signed_iff (fun _ : Fin 4 => 2/25)
    (fun i k => if i = k then 0 else 2/17) (fun i k => if i = k then 0 else 25/136)).mpr
  refine ⟨Fin 5, inferInstance, ⟨p,q,u,f,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro j
    fin_cases j <;> norm_num [p]
  · intro j
    fin_cases j <;> norm_num [q]
  · intro j
    fin_cases j <;> norm_num [p,q,u]
  · norm_num [p, Fin.sum_univ_succ]
  · norm_num [q, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [f, u, Fin.sum_univ_succ]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [f, p, Fin.sum_univ_succ]
  · intro i k
    fin_cases i <;> fin_cases k <;> norm_num [f, q, Fin.sum_univ_succ]

theorem five_scores (f : Fin 5 → Bool) :
    let s := (score (fun _ => 1/5) f)^2
    0 ≤ 25/128*s+87/128 ∧ 0 ≤ 29/28*s+3/28 ∧ s ≤ (25/128*s+87/128)*(29/28*s+3/28) := by
  have h : (score (fun _ => 1/5) f)^2 ∈ ({1, 9/25, 1/25} : Set ℝ) := by
    norm_num [score, Fin.sum_univ_succ]
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;> cases f 4 <;> norm_num
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  dsimp only
  rcases h with h | h | h <;> rw [h] <;> norm_num

theorem five_cap {a : ℝ} (h : UniformPanel 5 a (2/17) (25/136)) : 1-2*a ≤ 57/68 := by
  unfold UniformPanel at h
  obtain ⟨J, inst, C, fits⟩ := (signed_iff (fun _ : Fin 5 => a)
    (fun i k => if i = k then 0 else 2/17)
    (fun i k => if i = k then 0 else 25/136)).mp h
  have b := dual_bound C fits (fun _ => 1/5) (25/128) (87/128) (29/28) (3/28) five_scores
  norm_num [bias, moment, Fin.sum_univ_succ] at b
  linarith

theorem four_but_not_five :
    UniformPanel 4 (2/25) (2/17) (25/136) ∧
    (1 - 2*(2/25 : ℝ))^2 < 1 - 8/5*(2/17) ∧
    (1 - 2*(2/25 : ℝ))^2 < 1 - 8/5*(25/136) ∧
    ¬ UniformPanel 5 (2/25) (2/17) (25/136) := by
  refine ⟨four, by norm_num, by norm_num, fun h => ?_⟩
  have v := five_cap h
  norm_num at v

end
end DDF.UnifiedReality.QuantumAndRelativity.PanelEnvelope
