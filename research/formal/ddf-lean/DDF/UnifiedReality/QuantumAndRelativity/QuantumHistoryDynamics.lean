import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
import DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
import Lean.Util.CollectAxioms

/-!
# Shared quantum records and the boundary of individual prediction

Two uses of "one history" must be tested separately. A retained record
can have one reconstruction even if the state before observation allows
several inequivalent records. Here a history assigns values only to the
sharp questions actually covered by the experiment. An observer index is
a destination for physical records. A conscious experience, persistence
of a person, or selection of an actual branch is never a field of a device.

All comparisons concern one protocol whose records can ultimately be
read together. Joint readability is a physical condition. Agreement,
a pre-existing joint valuation, and a mechanism that picks one run are
not assumed. Noncommuting interventions can also be applied sequentially,
but their later effects must then be calculated for that sequence.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics

open DDF.Physics.QuantumCore
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.PersonalActuality
open Matrix Finset
open scoped Matrix ComplexOrder

noncomputable section

variable {S R T W V I E A B : Type*}
  [Fintype S] [DecidableEq S] [Fintype R] [Fintype T] [Fintype W] [Fintype V]
  [Fintype A] [DecidableEq A] [Fintype B]

section Reports

variable {D : Device S R W} {see : I → E → Prop} {f : I → E → W → A}
  {P : E → ProjectiveMeasurement S A}

/-- No comparison between observers occurs in this premise. Every
addressed readout is calibrated on the corresponding prepared subspaces. -/
def Accurate (D : Device S R W) (see : I → E → Prop) (f : I → E → W → A)
    (P : E → ProjectiveMeasurement S A) : Prop :=
  ∀ i p, see i p → D.Calibrated (f i p) (P p)

def report (f : I → E → W → A) (w : W) : I → E → A := fun i p => f i p w

/-- An apparatus-independent support test. A nonzero component of the
input is detected by a matrix whose rows lie in the specified joint
eigenspace. This is a statement about amplitudes, with no observer data. -/
def InSupport (ρ : Density S) (P : E → ProjectiveMeasurement S A) (x : E → A) : Prop :=
  ∃ X : Operator S, X * ρ.matrix ≠ 0 ∧ ∀ p, X * (P p).proj (x p) = X

/-- Nonzero joint weight forces overlap agreement. In particular the
input does not include the old Compatible premise. -/
theorem compatible (h : Accurate D see f P) (ρ : Density S) {w : W}
    (hw : 0 < D.prob ρ w) : Compatible see (report f w) := by
  intro i j p hi hj
  by_contra ne
  have z := (h i p hi).agreement (h j p hj) (w := w) ne
  exact hw.ne' ((D.zero_iff ρ w).mpr (by rw [z, Matrix.zero_mul]))

/-- Reconstruction is unique per supported record under coverage.
This proof also works for an empty event type, with no default value. -/
theorem one_reconstruction (h : Accurate D see f P) (cover : ∀ p, ∃ i, see i p)
    (ρ : Density S) {w : W} (hw : 0 < D.prob ρ w) :
    ∃! x, Fits see (report f w) x := by
  choose owner seen using cover
  have ok := compatible h ρ hw
  refine ⟨fun p => report f w (owner p) p, fun i p hi => ok _ i p (seen p) hi, ?_⟩
  exact fun _ hx => funext fun p => hx (owner p) p (seen p)

/-- Exact support of the reconstructed *whole* history, including
correlations between questions seen by disjoint groups. The condition on
the right does not refer to a protocol, an observer, or a record label. -/
theorem history_support_iff (h : Accurate D see f P) (cover : ∀ p, ∃ i, see i p)
    (ρ : Density S) (x : E → A) :
    (∃ w, 0 < D.prob ρ w ∧ Fits see (report f w) x) ↔ InSupport ρ P x := by
  constructor
  · rintro ⟨w, hw, fit⟩
    refine ⟨D.effect w, ?_, fun p => ?_⟩
    · intro z
      apply hw.ne'
      rw [Device.prob, Density.expect, Matrix.trace_mul_comm, z]
      simp
    · obtain ⟨i, hi⟩ := cover p
      rw [(h i p hi).effect_right, fit i p hi, report, ite_eq_left rfl]
  · rintro ⟨X, nz, hx⟩
    have some : ∃ w, X * D.effect w * ρ.matrix ≠ 0 := by
      by_contra! none
      apply nz
      have z := Finset.sum_eq_zero (s := Finset.univ) (fun w _ => none w)
      rw [← Matrix.sum_mul, ← Matrix.mul_sum,
        show ∑ w, D.effect w = 1 from D.complete, Matrix.mul_one] at z
      exact z
    obtain ⟨w, live⟩ := some
    refine ⟨w, ?_, ?_⟩
    · refine lt_of_le_of_ne (D.nonneg ρ w) fun eq => live ?_
      have z := (D.zero_iff ρ w).mp eq.symm
      simp only [Device.effect, Matrix.mul_assoc, z, Matrix.mul_zero]
    · intro i p hi
      change x p = f i p w
      by_contra ne
      apply live
      rw [← hx p, Matrix.mul_assoc X, (h i p hi).effect_left,
        ite_eq_right (Ne.symm ne), Matrix.mul_zero, Matrix.zero_mul]

/-- One possible history before looking is strictly stronger than one
reconstruction after looking. This holds even for mixed initial states
and arbitrary refinements of each recorded history. -/
theorem unique_prediction_iff (h : Accurate D see f P) (cover : ∀ p, ∃ i, see i p)
    (ρ : Density S) :
    (∃! x, ∃ w, 0 < D.prob ρ w ∧ Fits see (report f w) x) ↔
      ∃ x : E → A, ∀ p, (P p).proj (x p) * ρ.matrix = ρ.matrix := by
  constructor
  · rintro ⟨x, _, unique⟩
    refine ⟨x, fun p => ?_⟩
    obtain ⟨i, hi⟩ := cover p
    apply ((h i p hi).certain_iff ρ (x p)).mp
    intro w hw
    obtain ⟨y, fit, _⟩ := one_reconstruction h cover ρ hw
    rw [← unique y ⟨w, hw, fit⟩]
    exact (fit i p hi).symm
  · rintro ⟨x, fixed⟩
    have fits (w : W) (hw : 0 < D.prob ρ w) : Fits see (report f w) x :=
      fun i p hi => (((h i p hi).certain_iff ρ (x p)).mpr (fixed p) w hw).symm
    obtain ⟨w, hw⟩ := D.supported ρ
    refine ⟨x, ⟨w, hw, fits w hw⟩, ?_⟩
    rintro y ⟨v, hv, hit⟩
    exact (one_reconstruction h cover ρ hv).unique hit (fits v hv)

/-- What an individual can infer from their own evidence, even about
events seen only by someone else. Agreement with the local data filters
the *joint spectral support*, not the product of marginal possibilities. -/
theorem personal_completion_iff (h : Accurate D see f P) (cover : ∀ p, ∃ i, see i p)
    (ρ : Density S) (i : I) (data x : E → A) :
    (∃ w, 0 < D.prob ρ w ∧ Fits see (report f w) x ∧ ∀ p, see i p → f i p w = data p) ↔
    InSupport ρ P x ∧ ∀ p, see i p → x p = data p := by
  constructor
  · rintro ⟨w, hw, fit, same⟩
    exact ⟨(history_support_iff h cover ρ x).mp ⟨w, hw, fit⟩,
      fun p hp => (fit i p hp).trans (same p hp)⟩
  · rintro ⟨allowed, same⟩
    obtain ⟨w, hw, fit⟩ := (history_support_iff h cover ρ x).mpr allowed
    exact ⟨w, hw, fit, fun p hp => (fit i p hp).symm.trans (same p hp)⟩

/-- Different allocations of access and different devices induce the
same distribution on the covered sharp coordinates. The chosen witnesses
pick a reader of each coordinate, never a measurement outcome. -/
theorem allocations_same_law [Fintype E] {J : Type*} {G : Device S T V}
    {see' : J → E → Prop} {g : J → E → V → A}
    (h : Accurate D see f P) (k : Accurate G see' g P)
    (u : E → I) (v : E → J) (hu : ∀ p, see (u p) p) (hv : ∀ p, see' (v p) p)
    (ρ : Density S) (x : E → A) :
    (∑ w, if (fun p => f (u p) p w) = x then D.prob ρ w else 0) =
    ∑ z, if (fun p => g (v p) p z) = x then G.prob ρ z else 0 :=
  Device.same_history_law (f := fun p => f (u p) p) (g := fun p => g (v p) p)
    (fun p => h (u p) p (hu p)) (fun p => k (v p) p (hv p)) ρ x

end Reports

section Sequence

variable [DecidableEq R]

/-- An earlier supported record always has a supported continuation.
This is a finite support result, with no assertion of actualization. -/
theorem extends_iff (D : Device S R W) (N : W → Device R T V) (ρ : Density S) (w : W) :
    (∃ v, 0 < (D.follow N).prob ρ (w,v)) ↔ 0 < D.prob ρ w := by
  constructor
  · rintro ⟨v, hv⟩
    rw [← D.prefix_consistency N ρ w]
    exact lt_of_lt_of_le hv (single_le_sum
      (f := fun b => (D.follow N).prob ρ (w,b)) (fun b _ => Device.nonneg _ _ _) (mem_univ v))
  · intro hw
    obtain ⟨v, hv⟩ := (N w).supported (D.posterior ρ w hw)
    exact ⟨v, by rw [D.conditional_chain N ρ w hw v]; exact mul_pos hw hv⟩

/-- A specified, retained fine outcome fixes the next sharp answer
exactly when the corresponding updated state lies in that eigenspace. -/
theorem future_certain_iff (D : Device S R W) (N : W → Device R T V) (ρ : Density S)
    (w : W) (hw : 0 < D.prob ρ w) {read : V → A} {Q : ProjectiveMeasurement R A}
    (h : (N w).Calibrated read Q) (a : A) :
    (∀ v, 0 < (D.follow N).prob ρ (w,v) → read v = a) ↔
    Q.proj a * (D.posterior ρ w hw).matrix = (D.posterior ρ w hw).matrix := by
  simp_rw [D.conditional_chain N ρ w hw, mul_pos_iff_of_pos_left hw]
  exact h.certain_iff _ _

/-- The evidence available to a recipient is a set of indistinguishable
fine records. Only this sum of branch states may be used when the hidden
Kraus index was not observed. This assumes classical coarse graining of
an instrument outcome, not coherent erasure before any readout. -/
def mass (D : Device S R W) (ρ : Density S) (t : Finset W) := ∑ w ∈ t, D.prob ρ w

def conditioned (D : Device S R W) (ρ : Density S) (t : Finset W)
    (ht : 0 < mass D ρ t) : Density R where
  matrix := (mass D ρ t : ℂ)⁻¹ • ∑ w ∈ t, D.branch ρ w
  positive := (Matrix.posSemidef_sum t (fun w _ =>
    ρ.positive.mul_mul_conjTranspose_same (D.K w))).smul
    (by rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr ht.le, rfl⟩)
  trace_one := by
    rw [trace_smul, trace_sum, smul_eq_mul]
    simp_rw [D.branch_trace]
    rw [← Complex.ofReal_sum]
    exact inv_mul_cancel₀ (by exact_mod_cast ht.ne' : (mass D ρ t : ℂ) ≠ 0)

/-- Conditioning on a coarse personal record agrees with summing over
all compatible paths in a subsequent experiment. The later instrument
is the same on this information set, without access to a hidden index. -/
theorem coarse_chain (D : Device S R W) (ρ : Density S) (t : Finset W)
    (ht : 0 < mass D ρ t) (M : Device R T V) (v : V) :
    (∑ w ∈ t, (D.follow (fun _ => M)).prob ρ (w,v)) =
      mass D ρ t * M.prob (conditioned D ρ t ht) v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, ← M.branch_trace]
  simp_rw [← (D.follow (fun _ => M)).branch_trace]
  have ne : (mass D ρ t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Device.branch, conditioned, Device.follow, conjTranspose_mul,
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ ne,
    Matrix.mul_sum, Matrix.sum_mul, trace_sum, Matrix.mul_assoc]

/-- A personal record determines a future answer precisely when the
*coarse* posterior is supported on that eigenspace. -/
theorem personal_future_iff (D : Device S R W) (ρ : Density S) (t : Finset W)
    (ht : 0 < mass D ρ t) {M : Device R T V} {read : V → A}
    {Q : ProjectiveMeasurement R A} (h : M.Calibrated read Q) (a : A) :
    (∀ w ∈ t, ∀ v, 0 < (D.follow (fun _ => M)).prob ρ (w,v) → read v = a) ↔
    Q.proj a * (conditioned D ρ t ht).matrix = (conditioned D ρ t ht).matrix := by
  rw [← h.certain_iff]
  constructor
  · intro all v hv
    by_contra ne
    have z := Finset.sum_nonpos (s := t)
      (f := fun w => (D.follow (fun _ => M)).prob ρ (w,v))
      (fun w hw => le_of_not_gt fun pos => ne (all w hw v pos))
    rw [coarse_chain D ρ t ht M v] at z
    exact (mul_pos ht hv).not_ge z
  · intro pred w hw v hv
    apply pred v
    have pos := lt_of_lt_of_le hv (single_le_sum
      (f := fun u => (D.follow (fun _ => M)).prob ρ (u,v)) (fun _ _ => Device.nonneg _ _ _) hw)
    rwa [coarse_chain D ρ t ht M v, mul_pos_iff_of_pos_left ht] at pos

end Sequence

section Disturbance

/-- Heisenberg action of a nonselective Lüders measurement. -/
def pinch (P : ProjectiveMeasurement S A) (X : Operator S) : Operator S :=
  ∑ a, P.proj a * X * P.proj a

omit [DecidableEq A] in
theorem pinch_fixed_iff (P : ProjectiveMeasurement S A) (X : Operator S) :
    pinch P X = X ↔ ∀ a, Commute (P.proj a) X := by
  constructor
  · intro eq b
    have left : P.proj b * pinch P X = P.proj b * X * P.proj b := by
      rw [pinch, Matrix.mul_sum]
      rw [Fintype.sum_eq_single b (fun a ha => by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          P.orthogonal b a (Ne.symm ha), Matrix.zero_mul, Matrix.zero_mul])]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P.idempotent]
    have right : pinch P X * P.proj b = P.proj b * X * P.proj b := by
      rw [pinch, Matrix.sum_mul]
      rw [Fintype.sum_eq_single b (fun a ha => by
        rw [Matrix.mul_assoc, P.orthogonal a b ha, Matrix.mul_zero])]
      rw [Matrix.mul_assoc, P.idempotent]
    rw [eq] at left right
    exact left.trans right.symm
  · intro c
    calc
      _ = ∑ a, X * P.proj a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [(c a).eq, Matrix.mul_assoc, P.idempotent]
      _ = X := by rw [← Matrix.mul_sum, P.complete, Matrix.mul_one]

omit [DecidableEq A] in
theorem intervening_measurement (P : ProjectiveMeasurement S A) (Q : ProjectiveMeasurement S B)
    (ρ : Density S) (b : B) :
    (∑ a, ((Device.measure P).follow (fun _ => Device.measure Q)).prob ρ (a,b)) =
      ρ.expect (pinch P (Q.proj b)) := by
  unfold Device.prob
  rw [← Density.expect_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Device.effect, Device.follow, Device.measure, conjTranspose_mul,
    (P.hermitian a).eq, (Q.hermitian b).eq]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Q.proj b), Q.idempotent, Matrix.mul_assoc]

end Disturbance


end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumHistoryDynamics

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
