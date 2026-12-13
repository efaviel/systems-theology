/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
import Lean.Util.CollectAxioms

/-!
# Four Observable Rates for a Pair of Binary Records

Use the same downstream device and preparation for three protocols.
Ordinary trials give disagreement `d`. A sharp reference measurement
before the device gives error rates `a` and `b` against the saved bit.
A coherent relative sign on the reference subspaces before the device
gives disagreement `r`. There is no measurement of the reference in that
third protocol. This is an ideal phase operation, not time reversal.

The proof splits the record space into agreements and disagreements.
Each part separately obeys a Cauchy-Schwarz constraint. A qubit
construction below tests whether those two constraints leave any gaps.

## For Mathematical & Formal-Methods Researchers
This module proves an exact, gap-free characterization (`realizable_iff`) of the
four-dimensional quantum observable region `Region` of tuples `(a, b, d, r)`
arising from a single preparation and downstream two-bit recording device under
ordinary, reference-measured, and sign-gated (`signGate`, `sign_unitary`)
protocols. Splitting the Kraus record space into agreement and disagreement
sectors yields two independent Cauchy-Schwarz inequalities (`necessary`,
`discriminant`) governing `(a, b, d, r)`, and an explicit constructive qubit
realization (`Block`, `factor`) proves sufficiency across the entire region with
exact phase-control interval characterization (`phase_control`, `phase_ceiling`,
`extremal_prediction`, `phase_interval_iff`). No hidden approximation or
numerical interpolation enters the boundary characterization.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
illustrates how coherent physical law constrains joint testimony and record
reliability with exact geometric precision. Two witnesses (or binary record
channels) reading the same underlying quantum preparation cannot exhibit
arbitrary error and disagreement rates simultaneously: their ordinary
disagreement `d`, individual error rates `a` and `b`, and coherent phase
response `r` are bound by tight quadratic inequalities, proving that objective
physical reality imposes sharp, non-arbitrary discipline on every valid record.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Malachi 3:16** (*"a book of remembrance was written before him"*): Resonates
  with `realizable_iff`, where true physical records of a shared preparation must
  jointly inhabit an exact consistency region rather than taking arbitrary values.
- **Matthew 10:26** (*"nothing is covered that will not be revealed"*): Resonates
  with `phase_control` and `phase_interval_iff`, showing how coherent phase
  structure leaves exact, testable statistical signatures in observable rates.
- **Psalm 139:1-12** (*"even the darkness is not dark to you"*): Resonates with
  the exact lawful structure linking underlying quantum states, reference
  records, and observable agreement statistics across every protocol.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open Matrix Finset
open scoped Matrix

noncomputable section

def Region (a b d r : ℝ) : Prop :=
  d ∈ Set.Icc (0:ℝ) 1 ∧ r ∈ Set.Icc (0:ℝ) 1 ∧
  (1 - a - b)^2 ≤ (1-d)*(1-r) ∧ (b-a)^2 ≤ d*r

section Necessary

variable {S R W : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
  (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
  (f g : W → Bool)

def signGate := P.proj false - P.proj true

theorem sign_unitary : IsUnitary (signGate P) := by
  have eq := P.complete
  rw [Fintype.sum_bool, add_comm] at eq
  rw [IsUnitary, signGate, conjTranspose_sub, (P.hermitian _).eq, (P.hermitian _).eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, P.idempotent, P.idempotent,
    P.orthogonal _ _ (by decide), P.orthogonal _ _ (by decide), sub_zero,
    zero_sub, sub_neg_eq_add, eq]

def phased : Device S R W where
  K w := M.K w * signGate P
  complete := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, M.complete, Matrix.one_mul]
    exact sign_unitary P

theorem phase_weight (w : W) :
    (phased M P).prob ρ w = 2 * weight M ρ P w - M.prob ρ w := by
  let X := M.K w * P.proj false
  let Y := M.K w * P.proj true
  have join : M.K w = X + Y := (split_amplitude M P w false).symm
  have sub : (phased M P).K w = X - Y := Matrix.mul_sub _ _ _
  have total : weight M ρ P w = ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y) := rfl
  rw [total, Device.prob, Device.prob, Device.effect, Device.effect, sub, join]
  simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Density.expect_add, Density.expect_sub]
  ring

theorem range_disagreement : M.disagreement ρ f g ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun w _ => by split <;> first | exact le_rfl | exact M.nonneg ρ w
  · rw [← M.total ρ]
    exact Finset.sum_le_sum fun w _ => by split <;> first | exact le_rfl | exact M.nonneg ρ w

def part (p : ℝ) (w : W) := if f w = g w then 0 else p

theorem local_pair (w : W) (t : ℝ) :
    let x := reference M ρ P w (!(f w))
    let y := reference M ρ P w (!(g w))
    let p := M.prob ρ w
    let q := (phased M P).prob ρ w
    2*t*(weight M ρ P w - (x+y)) ≤ (p - part f g p w) + t^2*(q - part f g q w) ∧
    2*t*(y-x) ≤ part f g p w + t^2 * part f g q w := by
  dsimp only
  have bound := branch_bound M ρ P f f w t
  rw [← phase_weight, ite_eq_left rfl, sub_zero] at bound
  by_cases e : f w = g w
  · simp only [part, e, ↓reduceIte, sub_zero, sub_self, mul_zero, add_zero, le_refl, and_true]
    rwa [e] at bound
  · have sum : reference M ρ P w (!(f w)) + reference M ρ P w (!(g w)) = weight M ρ P w := by
      cases h : f w <;> cases k : g w <;> simp_all [weight, add_comm]
    simp only [part, ite_eq_right e, sum, sub_self, mul_zero, add_zero, le_refl, true_and]
    rw [← sum] at bound
    linarith

theorem discriminant {x p q : ℝ} (hq : 0 ≤ q)
    (bound : ∀ t : ℝ, 2*t*x ≤ p + t^2*q) : x^2 ≤ p*q := by
  rcases hq.eq_or_lt with zero | pos
  · subst q
    by_cases h : x = 0
    · simp [h]
    have v := bound ((p+1)/(2*x))
    rw [mul_zero, add_zero, mul_assoc, div_mul_eq_mul_div] at v
    have k : (p+1)*x/(2*x) = (p+1)/2 := by field_simp
    rw [k] at v
    linarith
  · have v := bound (x/q)
    field_simp at v
    linarith

/-- Each inequality compares different experiments. No empirical
conditional distribution or hidden value for the reference is used. -/
theorem necessary :
    Region (M.errorRate ρ P f) (M.errorRate ρ P g)
      (M.disagreement ρ f g) ((phased M P).disagreement ρ f g) := by
  have lim := range_disagreement (phased M P) ρ f g
  refine ⟨range_disagreement M ρ f g, lim, discriminant (sub_nonneg.mpr lim.2) ?_,
    discriminant lim.1 ?_⟩
  · intro t
    have h := Finset.sum_le_sum (s := univ) (fun w _ => (local_pair M ρ P f g w t).1)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, weight_total, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, M.total, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Device.total] at h
    rw [sub_sub]
    exact h
  · intro t
    have h := Finset.sum_le_sum (s := univ) (fun w _ => (local_pair M ρ P f g w t).2)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h

end Necessary

namespace Realization

/-- Two ordinary amplitudes and one extra amplitude for the component
orthogonal to the input. The zero-mass boundary is handled explicitly. -/
structure Block where
  x : ℝ
  y : ℝ
  z : ℝ

theorem factor {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : c^2 ≤ p*q) :
    ∃ B : Block, B.x^2 = p ∧ B.y^2 + B.z^2 = q ∧ B.x * B.y = c := by
  rcases hp.eq_or_lt with h | h
  · subst p
    have zero : c = 0 := by nlinarith [sq_nonneg c]
    exact ⟨⟨0,0,Real.sqrt q⟩, by simp, by simp [Real.sq_sqrt hq], by simp [zero]⟩
  · have pos := Real.sqrt_pos.mpr h
    have bound : (c / Real.sqrt p)^2 ≤ q := by
      rw [div_pow, Real.sq_sqrt hp, div_le_iff₀ h, mul_comm q]
      exact hc
    refine ⟨⟨Real.sqrt p, c / Real.sqrt p, Real.sqrt (q - (c / Real.sqrt p)^2)⟩,
      Real.sq_sqrt hp, ?_, ?_⟩
    · dsimp only
      rw [Real.sq_sqrt (sub_nonneg.mpr bound)]
      ring
    · exact mul_div_cancel₀ c pos.ne'

abbrev Port := Bool × Bool × Bool

def left (w : Port) := w.2.2
def right (w : Port) := if w.1 then !(w.2.2) else w.2.2

variable (B : Bool → Block)

/-- Four pairs of ports allow an independent residual amplitude in
both sectors. Each pair uses opposite signs, making the columns
orthogonal in the plus and minus basis. -/
def row (w : Port) (b : Bool) : ℝ :=
  let L := B w.1
  let x := if w.2.1 then 0 else L.x
  let y := if w.2.1 then L.z else L.y
  (x + if w.2.2 = b then y else -y)/2

def amplitude (w : Port) : Matrix Unit Bool ℂ := fun _ b => row B w b

theorem amp_apply (w : Port) (i : Unit) (b : Bool) :
    amplitude B w i b = (row B w b : ℂ) := rfl

variable (xnorm : (B false).x^2 + (B true).x^2 = 1)
  (ynorm : ((B false).y^2 + (B false).z^2) + ((B true).y^2 + (B true).z^2) = 1)

set_option maxHeartbeats 1000000 in
def machine (xnorm : (B false).x^2 + (B true).x^2 = 1)
    (ynorm : ((B false).y^2 + (B false).z^2) + ((B true).y^2 + (B true).z^2) = 1) :
    Device Bool Unit Port where
  K := amplitude B
  complete := by
    have u : ((B false).x : ℂ)^2 + ((B true).x : ℂ)^2 = 1 := by exact_mod_cast xnorm
    have v : (((B false).y : ℂ)^2 + ((B false).z : ℂ)^2) +
        (((B true).y : ℂ)^2 + ((B true).z : ℂ)^2) = 1 := by exact_mod_cast ynorm
    ext i j
    cases i <;> cases j <;>
      simp [Port, Matrix.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply, amp_apply, row]
    · linear_combination u/2 + v/2
    · linear_combination u/2 - v/2
    · linear_combination u/2 - v/2
    · linear_combination u/2 + v/2

theorem ordinary_port (w : Port) :
    (machine B xnorm ynorm).prob (qubitState false) w = (row B w false + row B w true)^2 / 2 :=
  Tight.real_row_prob (machine B xnorm ynorm) w (row B w) (fun _ => rfl)

theorem phase_port (w : Port) :
    (phased (machine B xnorm ynorm) Z).prob (qubitState false) w = (row B w false - row B w true)^2 / 2 := by
  let u := fun b : Bool => if b then -row B w b else row B w b
  have h (b : Bool) : (phased (machine B xnorm ynorm) Z).K w () b = (u b : ℂ) := by
    cases b <;> simp [phased, machine, signGate, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply,
      amp_apply, u]
  rw [Tight.real_row_prob _ w u h]
  simp [u, sub_eq_add_neg]

theorem reference_port (w : Port) (b : Bool) :
    reference (machine B xnorm ynorm) (qubitState false) Z w b = (row B w b)^2 / 2 := by
  let L := (Device.measure Z).follow (fun _ => (machine B xnorm ynorm))
  have h (a : Bool) : L.K (b,w) () a = ((if b = a then row B w b else 0 : ℝ) : ℂ) := by
    cases a <;> cases b <;> simp [L, Device.follow, Device.measure, machine, amp_apply, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
  change L.prob _ _ = _
  rw [Tight.real_row_prob L (b,w) (fun a => if b = a then row B w b else 0) h]
  cases b <;> simp

theorem ordinary :
    (machine B xnorm ynorm).disagreement (qubitState false) left right = (B true).x^2 := by
  simp [Device.disagreement, Port, Fintype.sum_prod_type, left, right, ordinary_port, row]
  ring

theorem reversed :
    (phased (machine B xnorm ynorm) Z).disagreement (qubitState false) left right = (B true).y^2 + (B true).z^2 := by
  simp [Device.disagreement, Port, Fintype.sum_prod_type, left, right, phase_port, row]
  ring

theorem error_left :
    (machine B xnorm ynorm).errorRate (qubitState false) Z left =
      (1 - (B false).x * (B false).y - (B true).x * (B true).y) / 2 := by
  change (∑ w, reference (machine B xnorm ynorm) (qubitState false) Z w (!(left w))) = _
  simp [reference_port, Port, Fintype.sum_prod_type, left, row]
  linear_combination xnorm/4 + ynorm/4

theorem error_right :
    (machine B xnorm ynorm).errorRate (qubitState false) Z right =
      (1 - (B false).x * (B false).y + (B true).x * (B true).y) / 2 := by
  change (∑ w, reference (machine B xnorm ynorm) (qubitState false) Z w (!(right w))) = _
  simp [reference_port, Port, Fintype.sum_prod_type, right, row]
  linear_combination xnorm/4 + ynorm/4

end Realization

open Realization

/-- Complete region. Necessity holds for every finite input and residual
system. For sufficiency only a fixed pure qubit, a fixed Z reference and
eight real-amplitude ports are needed. No fitted probability table. -/
theorem realizable_iff (a b d r : ℝ) :
    (∃ M : Device Bool Unit Port,
      M.errorRate (qubitState false) Z left = a ∧
      M.errorRate (qubitState false) Z right = b ∧
      M.disagreement (qubitState false) left right = d ∧
      (phased M Z).disagreement (qubitState false) left right = r) ↔ Region a b d r := by
  constructor
  · rintro ⟨M, rfl, rfl, rfl, rfl⟩
    exact necessary M (qubitState false) Z left right
  · rintro ⟨hd, hr, h₀, h₁⟩
    obtain ⟨L, p, q, u⟩ := factor (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hr.2) h₀
    obtain ⟨K, s, t, v⟩ := factor hd.1 hr.1 h₁
    let B : Bool → Block := fun j => if j then K else L
    have x : (B false).x^2 + (B true).x^2 = 1 := by simp [B, p, s]
    have y : ((B false).y^2 + (B false).z^2) + ((B true).y^2 + (B true).z^2) = 1 := by
      change (L.y^2 + L.z^2) + (K.y^2 + K.z^2) = 1
      rw [q, t, sub_add_cancel]
    refine ⟨machine B x y, ?_, ?_, ?_, ?_⟩
    · rw [error_left]
      simp only [B, Bool.false_eq_true, ↓reduceIte, u, v]
      ring
    · rw [error_right]
      simp only [B, Bool.false_eq_true, ↓reduceIte, u, v]
      ring
    · rw [ordinary]
      exact s
    · rw [reversed]
      exact t


/-- The reference trial itself supplies a second consistency check. The
disagreement rate when the saved reference is ignored is the mean of
the rates with and without the coherent sign change. -/
theorem phase_control {S R W : Type*} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool) (f g : W → Bool) :
    M.disagreement ρ f g + (phased M P).disagreement ρ f g =
      2 * ((Device.measure P).follow (fun _ => M)).disagreement ρ
        (fun z => f z.2) (fun z => g z.2) := by
  unfold Device.disagreement
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [phase_weight]
  by_cases eq : f w = g w
  · simp [eq]
  · simp only [ite_eq_right eq, weight, reference]
    ring

/-- A quantitative prediction for an additional intervention, even when
the experiment only approaches the sharp upper boundary. -/
theorem phase_ceiling {a b d r : ℝ} (h : Region a b d r) (hd : d < 1) :
    r ≤ (1 - d - (1 - (a+b))^2) / (1-d) := by
  rw [le_div_iff₀ (sub_pos.mpr hd)]
  linarith [h.2.2.1]

/-- Saturation below unit disagreement forces equal calibration errors
and perfect agreement in the coherent sign-change experiment. -/
theorem extremal_prediction {a b d r : ℝ} (h : Region a b d r) (hd : d < 1)
    (sat : d + (1 - (a+b))^2 = 1) : r = 0 ∧ a = b := by
  have cap := phase_ceiling h hd
  rw [show 1 - d - (1 - (a+b))^2 = 0 by linarith, zero_div] at cap
  have zero := le_antisymm cap h.2.1.1
  have e := h.2.2.2
  rw [zero, mul_zero] at e
  exact ⟨zero, by nlinarith [sq_nonneg (b-a)]⟩

/-- Before the phase experiment is run, the first two protocols predict
this exact closed interval. The polynomial Region also covers d = 0, 1. -/
theorem phase_interval_iff {a b d r : ℝ} (h₀ : 0 < d) (h₁ : d < 1) :
    Region a b d r ↔ (b-a)^2 / d ≤ r ∧ r ≤ 1 - (1-a-b)^2 / (1-d) := by
  have pos := sub_pos.mpr h₁
  rw [div_le_iff₀ h₀, le_sub_comm, div_le_iff₀ pos]
  constructor
  · intro h
    exact ⟨by rw [mul_comm]; exact h.2.2.2, by rw [mul_comm]; exact h.2.2.1⟩
  · rintro ⟨lo, hi⟩
    have r₀ : 0 ≤ r := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans lo) h₀
    have r₁ : 0 ≤ 1-r := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hi) pos
    exact ⟨⟨h₀.le, h₁.le⟩, ⟨r₀, sub_nonneg.mp r₁⟩,
      by rw [mul_comm]; exact hi, by rw [mul_comm]; exact lo⟩

end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
