import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion

/-!
# A common quantum device for arbitrary binary readers

Ordinary and phase arms have a common list of colored cells, with one
positive semidefinite real two-by-two matrix per cell. The diagonal
entries are the two arm masses. The off-diagonal entry contributes to
each calibration bias, with sign determined by that reader's color.
Repeated colors and zero probabilities are allowed.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells

open DDF.Physics.QuantumCore
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection (Z)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion.Realization
open scoped Matrix
open Finset

noncomputable section

variable {I J : Type} [Fintype J]

structure Cells (I J : Type) [Fintype J] where
  p : J → ℝ
  q : J → ℝ
  u : J → ℝ
  color : J → I → Bool
  pos : ∀ j, 0 ≤ p j
  pos' : ∀ j, 0 ≤ q j
  bound : ∀ j, (u j)^2 ≤ p j * q j
  total : ∑ j, p j = 1
  total' : ∑ j, q j = 1

def Fits (C : Cells I J) (a : I → ℝ) (d r : I → I → ℝ) :=
  (∀ i, 1 - 2 * a i = ∑ j, if C.color j i then -C.u j else C.u j) ∧
  (∀ i k, d i k = ∑ j, if C.color j i = C.color j k then 0 else C.p j) ∧
  (∀ i k, r i k = ∑ j, if C.color j i = C.color j k then 0 else C.q j)

theorem extract_cells {S R W : Type} [Fintype S] [DecidableEq S] [Fintype R] [Fintype W]
    (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f : I → W → Bool) :
    ∃ C : Cells I W, Fits C (fun i => M.errorRate ρ P (f i))
      (fun i k => M.disagreement ρ (f i) (f k))
      (fun i k => (phased M P).disagreement ρ (f i) (f k)) := by
  let u := fun w => reference M ρ P w false - reference M ρ P w true
  have bound (w : W) : (u w)^2 ≤ M.prob ρ w * (phased M P).prob ρ w := by
    apply discriminant ((phased M P).nonneg ρ w)
    intro t
    have b := (local_pair M ρ P (fun _ => false) (fun _ => false) w t).1
    simp only [part, ↓reduceIte, sub_zero, Bool.not_false, weight] at b
    unfold u
    linarith only [b]
  refine ⟨⟨M.prob ρ, (phased M P).prob ρ, u, fun w i => f i w,
    M.nonneg ρ, (phased M P).nonneg ρ, bound, M.total ρ, (phased M P).total ρ⟩,
    ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro i
  change 1 - 2*(∑ w, reference M ρ P w (!(f i w))) = ∑ w, if f i w then -u w else u w
  rw [← weight_total M ρ P, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases h : f i w <;> simp [weight, u] <;> ring

abbrev Output (J : Type) := J × Bool × Bool

section Build

variable (B : J → Block)

def amp (w : Output J) := amplitude (fun _ => B w.1) (false, w.2)

def value (w : Output J) := row (fun _ => B w.1) (false, w.2)

omit [Fintype J] in
set_option maxHeartbeats 800000 in
theorem block_effect (j : J) (i k : Bool) :
    (∑ v : Bool × Bool, ((amp B (j,v))ᴴ * amp B (j,v)) i k) =
      ((B j).x : ℂ)^2/2 + (if i = k then 1 else -1 : ℂ) *
        (((B j).y : ℂ)^2 + ((B j).z : ℂ)^2)/2 := by
  cases i <;> cases k <;>
    simp [amp, Fintype.sum_prod_type, Matrix.mul_apply, amp_apply, row] <;> ring

variable (xp : (∑ j, (B j).x^2) = 1) (yq : (∑ j, ((B j).y^2+(B j).z^2)) = 1)

def device (xp : (∑ j, (B j).x^2) = 1) (yq : (∑ j, ((B j).y^2+(B j).z^2)) = 1) :
    Device Bool Unit (Output J) where
  K := amp B
  complete := by
    have hx : (∑ j, ((B j).x : ℂ)^2) = 1 := by exact_mod_cast xp
    have hy : (∑ j, (((B j).y : ℂ)^2+((B j).z : ℂ)^2)) = 1 := by exact_mod_cast yq
    ext i k
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp_rw [block_effect, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, hx, Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at hy
    rw [hy]
    cases i <;> cases k <;> norm_num

theorem prob (w : Output J) :
    (device B xp yq).prob (qubitState false) w = (value B w false + value B w true)^2 / 2 :=
  Tight.real_row_prob _ w (value B w) (fun _ => rfl)

theorem sign_prob (w : Output J) :
    (phased (device B xp yq) Z).prob (qubitState false) w = (value B w false - value B w true)^2 / 2 := by
  let u := fun b : Bool => if b then -value B w b else value B w b
  have h (b : Bool) : (phased (device B xp yq) Z).K w () b = (u b : ℂ) := by
    cases b <;> simp [phased, device, signGate, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply,
      amp, amp_apply, u, value]
  rw [Tight.real_row_prob _ w u h]
  simp [u, sub_eq_add_neg]

theorem ref_prob (w : Output J) (b : Bool) :
    reference (device B xp yq) (qubitState false) Z w b = (value B w b)^2 / 2 := by
  let L := (Device.measure Z).follow (fun _ => (device B xp yq))
  have h (a : Bool) : L.K (b,w) () a = ((if b = a then value B w b else 0 : ℝ) : ℂ) := by
    cases a <;> cases b <;> simp [L, Device.follow, Device.measure, device, amp, amp_apply, value, Z,
      DDF.Physics.QuantumStatesAndObservables.coordinateMeasurement, Matrix.mul_apply]
  change L.prob _ _ = _
  rw [Tight.real_row_prob L (b,w) (fun a => if b = a then value B w b else 0) h]
  cases b <;> simp

def reader (c : J → I → Bool) (i : I) (w : Output J) :=
  if c w.1 i then !(w.2.2) else w.2.2

theorem ordinary_pair (c : J → I → Bool) (i k : I) :
    (device B xp yq).disagreement (qubitState false) (reader c i) (reader c k) =
      ∑ j, if c j i = c j k then 0 else (B j).x^2 := by
  rw [Device.disagreement, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hi : c j i <;> cases hk : c j k <;>
    simp [Fintype.sum_prod_type, prob, reader, value, hi, hk, row] <;> ring

theorem phase_pair (c : J → I → Bool) (i k : I) :
    (phased (device B xp yq) Z).disagreement (qubitState false) (reader c i) (reader c k) =
      ∑ j, if c j i = c j k then 0 else (B j).y^2 + (B j).z^2 := by
  rw [Device.disagreement, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hi : c j i <;> cases hk : c j k <;>
    simp [Fintype.sum_prod_type, sign_prob, reader, value, hi, hk, row] <;> ring

theorem bias (c : J → I → Bool) (i : I) :
    1 - 2 * (device B xp yq).errorRate (qubitState false) Z (reader c i) =
      ∑ j, if c j i then -((B j).x * (B j).y) else (B j).x * (B j).y := by
  have one : (1 : ℝ) = ∑ j, ((B j).x^2+((B j).y^2+(B j).z^2))/2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, xp, yq]
    norm_num
  change 1 - 2 * (∑ w, reference (device B xp yq) (qubitState false) Z w (!(reader c i w))) = _
  rw [one, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : c j i <;> simp [Fintype.sum_prod_type, ref_prob, reader, value, h, row] <;> ring

end Build

/-- A finite signed decomposition is exact. The forward implication works
even for arbitrary finite input and output spaces by extract_cells. The
reverse implication needs only four real rows per supplied cell. -/
theorem signed_iff (a : I → ℝ) (d r : I → I → ℝ) :
    (∃ (W : Type) (_ : Fintype W) (M : Device Bool Unit W) (f : I → W → Bool),
       (∀ i, M.errorRate (qubitState false) Z (f i) = a i) ∧
       (∀ i k, M.disagreement (qubitState false) (f i) (f k) = d i k) ∧
       (∀ i k, (phased M Z).disagreement (qubitState false) (f i) (f k) = r i k)) ↔
    ∃ (J : Type) (_ : Fintype J) (C : Cells I J), Fits C a d r := by
  constructor
  · rintro ⟨W, inst, M, f, ha, hd, hr⟩
    obtain ⟨C, h⟩ := extract_cells M (qubitState false) Z f
    simp only [ha, hd, hr] at h
    exact ⟨W, inst, C, h⟩
  · rintro ⟨J, inst, C, ha, hd, hr⟩
    choose B hp hq hu using fun j => factor (C.pos j) (C.pos' j) (C.bound j)
    have xp : (∑ j, (B j).x^2) = 1 := by simp_rw [hp]; exact C.total
    have yq : (∑ j, ((B j).y^2+(B j).z^2)) = 1 := by simp_rw [hq]; exact C.total'
    refine ⟨Output J, inferInstance, device B xp yq, reader C.color, ?_, ?_, ?_⟩
    · intro i
      have h := bias B xp yq C.color i
      simp_rw [hu] at h
      linarith only [h, ha i]
    · intro i k
      rw [ordinary_pair, hd i k]
      simp_rw [hp]
    · intro i k
      rw [phase_pair, hr i k]
      simp_rw [hq]

end
end DDF.UnifiedReality.QuantumAndRelativity.SignedRecordCells
