import DDF.Physics.QuantumCore
import Lean.Util.CollectAxioms

/-!
# From calibrated quantum instruments to shared records

Finite complex Hilbert spaces in an orthonormal basis. A device is given
only by its branch amplitudes and completeness. All output combinations,
including conflicting readouts, are initially allowed. The label w is a
possible final instrument result in one experimental context. No underlying
sample of definite values for unperformed measurements is postulated.

The empirical calibration test concerns *each* pointer separately in the
actual joint experiment. Prepare a vector in a sharp eigenspace and check
the total probability of any wrong indication for that pointer. This is
stronger than calibration in isolation, or on one particular input state.
Unnormalized test vectors use the homogeneous extension of the Born rule.
See Ozawa, arXiv:1911.10893, for related intersubjectivity results.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement

open DDF.Physics.QuantumCore
open Matrix Finset
open scoped Matrix ComplexOrder

noncomputable section

variable {S R T W V A B I : Type*}
  [Fintype S] [DecidableEq S] [Fintype R] [Fintype T]
  [Fintype W] [Fintype V] [Fintype A] [Fintype B]

/-- A finite instrument in Kraus form. R includes all residual indices.
One may refine a pointer outcome by a hidden Kraus index and then forget
that index with the pointer map. No orthogonality is imposed on branches. -/
structure Device (S R W : Type*) [Fintype S] [DecidableEq S] [Fintype R] [Fintype W] where
  K : W → Matrix R S ℂ
  complete : ∑ w, (K w)ᴴ * K w = 1

namespace Device

variable (D : Device S R W)

/-- Stacking the Kraus matrices gives an isometry. -/
def dilation : Matrix (W × R) S ℂ := fun wr i => D.K wr.1 wr.2 i

theorem isometry : D.dilationᴴ * D.dilation = 1 := by
  rw [← D.complete]
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, dilation, Fintype.sum_prod_type, Matrix.sum_apply]

def effect (w : W) : Operator S := (D.K w)ᴴ * D.K w

def prob (ρ : Density S) (w : W) := ρ.expect (D.effect w)

theorem nonneg (ρ : Density S) (w : W) : 0 ≤ D.prob ρ w :=
  ρ.expect_nonneg (posSemidef_conjTranspose_mul_self _)

theorem total (ρ : Density S) : ∑ w, D.prob ρ w = 1 := by
  unfold prob effect
  rw [← Density.expect_sum, D.complete, Density.expect_one]

theorem supported (ρ : Density S) : ∃ w, 0 < D.prob ρ w := by
  by_contra! bad
  have h := Finset.sum_nonpos (s := univ) (fun w _ => bad w)
  rw [D.total] at h
  exact one_pos.not_ge h

/-- Exact support test for a mixed input, including rank-deficient states. -/
theorem zero_iff (ρ : Density S) (w : W) :
    D.prob ρ w = 0 ↔ D.K w * ρ.matrix = 0 := by
  let X := D.K w
  have cyc : D.prob ρ w = (X * ρ.matrix * Xᴴ).trace.re := by
    unfold prob effect Density.expect
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [cyc]
  change _ ↔ X * ρ.matrix = 0
  constructor
  · intro h
    have pos := ρ.positive.mul_mul_conjTranspose_same X
    have z : X * ρ.matrix * Xᴴ = 0 := by
      apply pos.trace_eq_zero_iff.mp
      exact Complex.ext h (Complex.nonneg_iff.mp pos.trace_nonneg).2.symm
    have k : ρ.matrix * Xᴴ = 0 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [zero_mulVec, ← mulVec_mulVec, ← ρ.positive.dotProduct_mulVec_zero_iff,
        star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, z, zero_mulVec, dotProduct_zero]
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, ρ.hermitian, conjTranspose_zero]
      using congrArg Matrix.conjTranspose k
  · intro h
    simp [h]

/-- An ideal projective readout with Lüders branch amplitudes. -/
def measure (P : ProjectiveMeasurement S A) : Device S S A where
  K := P.proj
  complete := by
    simp only [fun a => (P.hermitian a).eq, P.idempotent, P.complete]

/-- Arbitrary feedback at the next time, including a different instrument
for every earlier result. The earlier record is retained. -/
def follow [DecidableEq R] (N : W → Device R T V) : Device S T (W × V) where
  K wv := (N wv.1).K wv.2 * D.K wv.1
  complete := by
    rw [Fintype.sum_prod_type, ← D.complete]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc]
    rw [← Matrix.sum_mul, (N w).complete, Matrix.one_mul]

/-- Causality of the outcome law. Summing out a later, even adaptive,
intervention recovers the earlier probability, without a joint-fit premise. -/
theorem prefix_consistency [DecidableEq R] (N : W → Device R T V) (ρ : Density S) (w : W) :
    ∑ v, (D.follow N).prob ρ (w,v) = D.prob ρ w := by
  unfold prob
  rw [← Density.expect_sum]
  congr 1
  simp only [effect, follow, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, (N w).complete, Matrix.one_mul]

/-- Subnormalized posterior in the retained branch. -/
def branch (ρ : Density S) (w : W) : Operator R :=
  D.K w * ρ.matrix * (D.K w)ᴴ

theorem branch_trace (ρ : Density S) (w : W) :
    (D.branch ρ w).trace = (D.prob ρ w : ℂ) := by
  have h := (Complex.nonneg_iff.mp (ρ.positive.mul_mul_conjTranspose_same (D.K w)).trace_nonneg).2
  apply Complex.ext
  · rw [Complex.ofReal_re, prob, effect, Density.expect, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rfl
  · exact h.symm

/-- A state update for *any specified* positive-probability branch.
The positivity proof is not a choice of the branch realized in a run. -/
def posterior (ρ : Density S) (w : W) (hw : 0 < D.prob ρ w) : Density R where
  matrix := (D.prob ρ w : ℂ)⁻¹ • D.branch ρ w
  positive := (ρ.positive.mul_mul_conjTranspose_same (D.K w)).smul
    (by rw [← Complex.ofReal_inv]; exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hw.le, rfl⟩)
  trace_one := by
    rw [trace_smul, branch_trace, smul_eq_mul, inv_mul_cancel₀ (by exact_mod_cast hw.ne')]

theorem conditional_chain [DecidableEq R] (N : W → Device R T V) (ρ : Density S)
    (w : W) (hw : 0 < D.prob ρ w) (v : V) :
    (D.follow N).prob ρ (w,v) =
      D.prob ρ w * (N w).prob (D.posterior ρ w hw) v := by
  have eq : (D.follow N).branch ρ (w,v) = (N w).K v * D.branch ρ w * ((N w).K v)ᴴ := by
    simp only [branch, follow, conjTranspose_mul, Matrix.mul_assoc]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← branch_trace, ← branch_trace (N w), eq]
  unfold branch
  simp only [posterior, branch, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [mul_inv_cancel_left₀ (by exact_mod_cast hw.ne' : (D.prob ρ w : ℂ) ≠ 0)]

/-- A test on a single pointer only. The quantity is the total squared
amplitude of its wrong readouts on one vector in the prepared eigenspace. -/
def wrong [DecidableEq A] (read : W → A) (a : A) (v : S → ℂ) : ℝ :=
  ∑ w, if read w = a then 0 else ∑ r, ‖(D.K w *ᵥ v) r‖ ^ 2

def Calibrated [DecidableEq A] (read : W → A) (P : ProjectiveMeasurement S A) : Prop :=
  ∀ a v, P.proj a *ᵥ v = v → D.wrong read a v = 0

variable [DecidableEq A] {D : Device S R W} {read : W → A} {P : ProjectiveMeasurement S A}

omit [Fintype A] in
theorem wrong_zero_iff (a : A) (v : S → ℂ) :
    D.wrong read a v = 0 ↔ ∀ w, read w ≠ a → D.K w *ᵥ v = 0 := by
  unfold wrong
  rw [Finset.sum_eq_zero_iff_of_nonneg (by intro w _; split <;> positivity)]
  constructor
  · intro h w hw
    have z := h w (mem_univ _)
    rw [ite_eq_right hw, Finset.sum_eq_zero_iff_of_nonneg (by intros; positivity)] at z
    exact funext fun r => by simpa using z r (mem_univ r)
  · intro h w _
    split
    · rfl
    · rename_i hw
      simp [h w hw]

theorem calibration_iff :
    D.Calibrated read P ↔ ∀ w a, D.K w * P.proj a = if read w = a then D.K w else 0 := by
  constructor
  · intro h
    have miss (w : W) (a : A) (ha : read w ≠ a) : D.K w * P.proj a = 0 := by
      apply Matrix.ext_iff_mulVec.mpr
      intro v
      rw [zero_mulVec, ← mulVec_mulVec]
      exact (wrong_zero_iff _ _).mp (h a _ (by rw [mulVec_mulVec, P.idempotent])) w ha
    intro w a
    split
    · rename_i hw
      have eq : (∑ b, D.K w * P.proj b) = D.K w * P.proj a :=
        Fintype.sum_eq_single a (fun b hb => miss w b (by rw [hw]; exact Ne.symm hb))
      rw [← Matrix.mul_sum, P.complete, Matrix.mul_one] at eq
      exact eq.symm
    · exact miss w a ‹_›
  · intro h a v hv
    apply (wrong_zero_iff a v).mpr
    intro w hw
    rw [← hv, mulVec_mulVec, h w a, ite_eq_right hw, zero_mulVec]

namespace Calibrated

variable (h : D.Calibrated read P)
include h

theorem effect_right (w : W) (a : A) :
    D.effect w * P.proj a = if read w = a then D.effect w else 0 := by
  rw [effect, Matrix.mul_assoc, calibration_iff.mp h w a]
  split <;> simp

theorem effect_left (w : W) (a : A) :
    P.proj a * D.effect w = if read w = a then D.effect w else 0 := by
  simpa only [conjTranspose_mul, (P.hermitian a).eq, apply_ite Matrix.conjTranspose,
    effect, conjTranspose_conjTranspose, conjTranspose_zero] using
    congrArg Matrix.conjTranspose (h.effect_right w a)

theorem marginal (a : A) :
    ∑ w, (if read w = a then D.effect w else 0) = P.proj a := by
  simp_rw [← h.effect_right]
  rw [← Matrix.sum_mul, show ∑ w, D.effect w = 1 from D.complete, one_mul]

theorem born_marginal (ρ : Density S) (a : A) :
    ∑ w, (if read w = a then D.prob ρ w else 0) = ρ.expect (P.proj a) := by
  rw [← h.marginal a, Density.expect_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split <;> simp [prob, Density.expect]

/-- No premise here equates two outputs or assumes joint sharpness. -/
theorem commute [DecidableEq B] {other : W → B} {Q : ProjectiveMeasurement S B}
    (k : D.Calibrated other Q) (a : A) (b : B) :
    Commute (P.proj a) (Q.proj b) := by
  show P.proj a * Q.proj b = Q.proj b * P.proj a
  rw [← k.marginal b, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · rw [h.effect_left, h.effect_right]
  · simp

theorem agreement {other : W → A} (k : D.Calibrated other P)
    {w : W} (different : read w ≠ other w) : D.K w = 0 := by
  have eq := (calibration_iff.mp h w (read w)).symm.trans (calibration_iff.mp k w (read w))
  simpa [Ne.symm different] using eq


/-- Certainty of a pointer value is exactly a support condition on the
input density matrix. Several internal outcomes may encode that value. -/
theorem certain_iff (ρ : Density S) (a : A) :
    (∀ w, 0 < D.prob ρ w → read w = a) ↔ P.proj a * ρ.matrix = ρ.matrix := by
  constructor
  · intro all
    calc
      P.proj a * ρ.matrix = (∑ w, D.effect w) * ρ.matrix := by
        rw [← h.marginal a, Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases eq : read w = a
        · simp [eq]
        have z := (D.zero_iff ρ w).mp
          (le_antisymm (le_of_not_gt fun hw => eq (all w hw)) (D.nonneg ρ w))
        simp [eq, effect, Matrix.mul_assoc, z]
      _ = ρ.matrix := by rw [show ∑ w, D.effect w = 1 from D.complete, Matrix.one_mul]
  · intro fixed w hw
    by_contra ne
    apply hw.ne'
    apply (D.zero_iff ρ w).mpr
    rw [← fixed, ← Matrix.mul_assoc, calibration_iff.mp h, ite_eq_right ne, Matrix.zero_mul]

/-- Retaining a record protects its calibration against every later
trace-preserving instrument, even one controlled by the earlier record. -/
theorem retain [DecidableEq R] (N : W → Device R T V) :
    (D.follow N).Calibrated (fun z => read z.1) P := by
  apply calibration_iff.mpr
  intro z a
  simp only [follow, Matrix.mul_assoc, calibration_iff.mp h]
  split <;> simp

end Calibrated

theorem measure_calibrated (P : ProjectiveMeasurement S A) :
    (measure P).Calibrated id P := by
  apply calibration_iff.mpr
  intro w a
  change P.proj w * P.proj a = if w = a then P.proj w else 0
  split
  · subst a
    exact P.idempotent w
  · exact P.orthogonal w a ‹_›

omit [DecidableEq A] in
theorem second_calibrated [DecidableEq B] (P : ProjectiveMeasurement S A)
    (Q : ProjectiveMeasurement S B) (c : ∀ a b, Commute (P.proj a) (Q.proj b)) :
    ((measure P).follow (fun _ => measure Q)).Calibrated Prod.snd Q := by
  apply calibration_iff.mpr
  intro z b
  simp only [follow, measure]
  rw [Matrix.mul_assoc, (c _ _).eq, ← Matrix.mul_assoc]
  split
  · subst b
    rw [Q.idempotent]
  · rw [Q.orthogonal _ _ ‹_›, Matrix.zero_mul]

section Joint

variable {G : Device S T V} {F : I → ProjectiveMeasurement S A}
  {f : I → W → A} {g : I → V → A}

/-- Distinct claimed histories have orthogonal effects even across
*different* calibrated apparatus designs. No prior distribution over
histories, joint eigenbasis, or common branch labels are supplied. -/
theorem disjoint_profiles (hd : ∀ i, D.Calibrated (f i) (F i))
    (hg : ∀ i, G.Calibrated (g i) (F i)) (w : W) (v : V)
    (hne : (fun i => f i w) ≠ (fun i => g i v)) :
    D.effect w * G.effect v = 0 := by
  obtain ⟨i, ne⟩ := Function.ne_iff.mp hne
  have right := (hd i).effect_right w (f i w)
  have left := (hg i).effect_left v (f i w)
  simp only [↓reduceIte] at right
  rw [ite_eq_right (Ne.symm ne)] at left
  rw [← right, Matrix.mul_assoc, left, Matrix.mul_zero]

variable [Fintype I]

/-- The joint law is forced by the sharp questions and input state.
The instruments may have unrelated residual systems and Kraus refinements. -/
theorem same_history_law (hd : ∀ i, D.Calibrated (f i) (F i))
    (hg : ∀ i, G.Calibrated (g i) (F i)) (ρ : Density S) (x : I → A) :
    (∑ w, if (fun i => f i w) = x then D.prob ρ w else 0) =
    ∑ v, if (fun i => g i v) = x then G.prob ρ v else 0 := by
  have h : (∑ w, if (fun i => f i w) = x then D.effect w else 0) =
      ∑ v, if (fun i => g i v) = x then G.effect v else 0 := by
    calc
      _ = (∑ w, if (fun i => f i w) = x then D.effect w else 0) *
          (∑ v, G.effect v) := by rw [show ∑ v, G.effect v = 1 from G.complete, Matrix.mul_one]
      _ = (∑ w, D.effect w) * (∑ v, if (fun i => g i v) = x then G.effect v else 0) := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Matrix.mul_sum, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases eq : (fun i => f i w) = (fun i => g i v)
        · rw [eq]
          split <;> simp
        · split_ifs <;> simp [disjoint_profiles hd hg w v eq]
      _ = _ := by rw [show ∑ w, D.effect w = 1 from D.complete, Matrix.one_mul]
  have k := congrArg ρ.expect h
  rw [Density.expect_sum, Density.expect_sum] at k
  simpa only [apply_ite ρ.expect, show ρ.expect 0 = 0 by simp [Density.expect], prob] using k

end Joint

section Realization

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] [Nonempty X]
  (F : I → ProjectiveMeasurement S X)

/-- Existence concerns a physical instrument, with the completeness law
on amplitudes. The output alphabet is built as part of the witness. -/
def Recordable (t : Finset I) : Prop :=
  ∃ (Ω : Type u) (_ : Fintype Ω) (M : Device S S Ω) (readout : I → Ω → X),
    ∀ i ∈ t, M.Calibrated (readout i) (F i)

omit [Nonempty X] in
theorem recordable_necessary {t : Finset I} (h : Recordable F t) :
    ∀ i ∈ t, ∀ j ∈ t, ∀ a b, Commute ((F i).proj a) ((F j).proj b) := by
  obtain ⟨_, _, _, _, cal⟩ := h
  exact fun i hi j hj => (cal i hi).commute (cal j hj)

/-- Sharp joint recordability is equivalent to pairwise commutation.
Sufficiency constructs a sequential device for every finite family. -/
theorem recordable_iff (t : Finset I) :
    Recordable F t ↔ ∀ i ∈ t, ∀ j ∈ t, ∀ a b, Commute ((F i).proj a) ((F j).proj b) := by
  classical
  refine ⟨recordable_necessary F, ?_⟩
  induction t using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨PUnit, inferInstance, ⟨fun _ => 1, by simp⟩,
      fun _ _ => Classical.arbitrary X, by simp⟩
  | @insert i t _ ih =>
    intro c
    obtain ⟨Ω, inst, M, old, cal⟩ := ih fun j hj k hk =>
      c j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    refine ⟨X × Ω, inferInstance, (measure (F i)).follow (fun _ => M),
      fun j z => if j = i then z.1 else old j z.2, ?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      simpa only [↓reduceIte, id_eq] using (measure_calibrated (F i)).retain (fun _ => M)
    have hj' := (mem_insert.mp hj).resolve_left e
    apply calibration_iff.mpr
    intro z a
    simp only [follow, measure, ite_eq_right e]
    rw [Matrix.mul_assoc, (c i (mem_insert_self _ _) j hj _ _).eq, ← Matrix.mul_assoc,
      calibration_iff.mp (cal j hj')]
    split <;> simp

end Realization

section Noise

/-- Disagreement probability in the actual experiment. -/
def disagreement (M : Device S R W) (ρ : Density S) (f g : W → Bool) : ℝ :=
  ∑ w, if f w = g w then 0 else M.prob ρ w

/-- A separate calibration experiment. Measure P first, then compare the
saved bit against this pointer. This includes the disturbance from P. -/
def errorRate (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f : W → Bool) : ℝ :=
  ∑ w, ((measure P).follow (fun _ => M)).prob ρ (!(f w), w)

omit [DecidableEq S] in
theorem sum_amplitude_bound (ρ : Density S) (X Y : Matrix R S ℂ) :
    ρ.expect ((X + Y)ᴴ * (X + Y)) ≤
      2 * (ρ.expect (Xᴴ * X) + ρ.expect (Yᴴ * Y)) := by
  have h := ρ.expect_nonneg (posSemidef_conjTranspose_mul_self (X - Y))
  simp only [conjTranspose_add, conjTranspose_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_add, Matrix.mul_sub, Density.expect_add, Density.expect_sub] at h ⊢
  linarith

/-- A noise-tolerant test with no perfect calibration or commutation
hypothesis. Coherent amplitudes can add before squaring, hence the factor
two. The right side uses two observable rates in the calibration experiment. -/
theorem disagreement_bound (M : Device S R W) (ρ : Density S)
    (P : ProjectiveMeasurement S Bool) (f g : W → Bool) :
    M.disagreement ρ f g ≤ 2 * (M.errorRate ρ P f + M.errorRate ρ P g) := by
  unfold disagreement errorRate
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  split
  · exact mul_nonneg (by norm_num) (add_nonneg (nonneg _ _ _) (nonneg _ _ _))
  · rename_i ne
    have c : P.proj (!(f w)) + P.proj (!(g w)) = 1 := by
      have eq := P.complete
      rw [Fintype.sum_bool] at eq
      cases hf : f w <;> cases hg : g w <;> simp_all [add_comm]
    have b := sum_amplitude_bound ρ (M.K w * P.proj (!(f w))) (M.K w * P.proj (!(g w)))
    rw [← Matrix.mul_add, c, Matrix.mul_one] at b
    exact b

end Noise

end Device

end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
