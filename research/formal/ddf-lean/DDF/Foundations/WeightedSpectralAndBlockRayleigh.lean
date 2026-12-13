import DDF.Foundations.DiscreteAffineDynamics
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination

namespace DDF.Foundations.WeightedSpectralAndBlockRayleigh

open scoped BigOperators Matrix
noncomputable section

variable {I : Type*} [Fintype I]

def l2Sq (x : I → ℝ) : ℝ := ∑ i, (x i)^2
def l1Norm (x : I → ℝ) : ℝ := ∑ i, |x i|

private theorem l2Sq_nonneg (x : I → ℝ) : 0 ≤ l2Sq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private theorem l2Sq_pos {x : I → ℝ} (hx : x ≠ 0) : 0 < l2Sq x := by
  apply lt_of_le_of_ne (l2Sq_nonneg x)
  intro h
  apply hx
  exact dotProduct_self_eq_zero.mp (by simpa only [l2Sq, dotProduct, sq] using h.symm)

def weightedDirichletN (w : I → I → ℝ) (x : I → ℝ) : ℝ :=
  (1/2) * ∑ i, ∑ j, w i j * (x i-x j)^2

def weightedSpectralGapN (w : I → I → ℝ) : ℝ :=
  sInf {r | ∃ x : I → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧ weightedDirichletN w x / l2Sq x = r}

/-- Pointwise conductance increases cannot lower the variational gap. -/
theorem weightedSpectralGapN_mono {w v : I → I → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (le : ∀ i j, w i j ≤ v i j) : weightedSpectralGapN w ≤ weightedSpectralGapN v := by
  let admissible (x : I → ℝ) := (∑ i, x i) = 0 ∧ x ≠ 0
  by_cases existsVec : ∃ x, admissible x
  · obtain ⟨z, hz, nz⟩ := existsVec
    unfold weightedSpectralGapN
    apply le_csInf (s := {r | ∃ x : I → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
      weightedDirichletN v x / l2Sq x = r}) ⟨_, z, hz, nz, rfl⟩
    rintro r ⟨x, hx, nx, rfl⟩
    have bound : BddBelow {r | ∃ x : I → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
        weightedDirichletN w x / l2Sq x = r} := by
      refine ⟨0, ?_⟩
      rintro r ⟨y, _, _, rfl⟩
      apply div_nonneg _ (l2Sq_nonneg y)
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (hw i j) (sq_nonneg _))
    apply (csInf_le bound ⟨x, hx, nx, rfl⟩).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le i j) (sq_nonneg _))
      (by norm_num)) (l2Sq_nonneg x)
  · have empty (k : I → I → ℝ) : {r | ∃ x : I → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
        weightedDirichletN k x / l2Sq x = r} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨x, hx, nx, _⟩
      exact existsVec ⟨x, hx, nx⟩
    simp [weightedSpectralGapN, empty]

def lamMin2x2 (a b c : ℝ) : ℝ := (a+c-Real.sqrt ((a-c)^2+4*b^2))/2

/-- Sharp lower Rayleigh bound for a real symmetric two by two block, with an attaining vector
also in the repeated-eigenvalue and diagonal cases. -/
theorem sym2x2_rayleigh_exact (a b c : ℝ) :
    let m := lamMin2x2 a b c
    (∀ x y : ℝ, m*(x^2+y^2) ≤ a*x^2+2*b*x*y+c*y^2) ∧
    ∃ x y : ℝ, 0 < x^2+y^2 ∧ m*(x^2+y^2) = a*x^2+2*b*x*y+c*y^2 := by
  let m := lamMin2x2 a b c
  have sqroot := Real.sq_sqrt (by positivity : 0 ≤ (a-c)^2+4*b^2)
  have bound : |a-c| ≤ Real.sqrt ((a-c)^2+4*b^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
  have ha : 0 ≤ a-m := by dsimp [m, lamMin2x2]; linarith [neg_abs_le (a-c)]
  have hc : 0 ≤ c-m := by dsimp [m, lamMin2x2]; linarith [le_abs_self (a-c)]
  have det : (a-m)*(c-m) = b^2 := by dsimp [m, lamMin2x2]; nlinarith only [sqroot]
  change (∀ x y : ℝ, m*_ ≤ _) ∧ ∃ x y : ℝ, _ ∧ m*_ = _
  rcases ha.eq_or_lt with zero | pos
  · have hb : b = 0 := by rw [← zero, zero_mul] at det; exact sq_eq_zero_iff.mp det.symm
    subst b
    refine ⟨fun x y => ?_, 1, 0, by norm_num, by simpa using (sub_eq_zero.mp zero.symm).symm⟩
    nlinarith [mul_nonneg hc (sq_nonneg y), congrArg (fun z : ℝ => z*x^2) zero]
  · have identity (x y : ℝ) : (a-m)*(a*x^2+2*b*x*y+c*y^2-m*(x^2+y^2)) =
        ((a-m)*x+b*y)^2 := by linear_combination y^2 * det
    refine ⟨fun x y => ?_, -b, a-m, by positivity, ?_⟩
    · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((identity x y).symm ▸ sq_nonneg _) pos)
    · have h := identity (-b) (a-m)
      rw [show (a-m)*(-b)+b*(a-m) = 0 by ring, zero_pow (by decide)] at h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos.ne')).symm

/-- Orthogonal modal coordinates on a finite real state space. -/
structure OrthogonalModeBasis (I : Type*) [Fintype I] where
  coords : (I → ℝ) ≃ₗ[ℝ] (I → ℝ)
  orthogonal : ∀ x y, coords x ⬝ᵥ coords y = x ⬝ᵥ y

namespace OrthogonalModeBasis

def applyModes (B : OrthogonalModeBasis I) (multiplier x : I → ℝ) : I → ℝ :=
  B.coords.symm (fun i => multiplier i * B.coords x i)

theorem parseval (B : OrthogonalModeBasis I) (x : I → ℝ) : l2Sq (B.coords x) = l2Sq x := by
  simpa [l2Sq, dotProduct, sq] using B.orthogonal x x

theorem quadratic (B : OrthogonalModeBasis I) (d x : I → ℝ) :
    x ⬝ᵥ B.applyModes d x = ∑ i, d i * (B.coords x i)^2 := by
  rw [← B.orthogonal, applyModes, LinearEquiv.apply_symm_apply]
  exact Finset.sum_congr rfl fun i _ => by dsimp; ring

end OrthogonalModeBasis

/-- Positive definiteness is tested on individual modes. Restricting to a set of modes
raises the exact minimum to the least surviving eigenvalue. -/
theorem spectral_rayleigh_posDef_and_subspace_jump (B : OrthogonalModeBasis I) (d : I → ℝ) :
    ((∀ x : I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ B.applyModes d x) ↔ ∀ i, 0 < d i) ∧
    (∀ (active : Set I) (j : I), j ∈ active → (∀ i ∈ active, d j ≤ d i) →
      IsLeast {r | ∃ x : I → ℝ, x ≠ 0 ∧ (∀ i ∉ active, B.coords x i = 0) ∧
        (x ⬝ᵥ B.applyModes d x) / l2Sq x = r} (d j)) := by
  classical
  let unit (j : I) := B.coords.symm (fun i => if i = j then (1 : ℝ) else 0)
  have unitCoords (j i : I) : B.coords (unit j) i = if i = j then 1 else 0 := by simp [unit]
  have nz (j) : unit j ≠ 0 := by
    intro h
    have := unitCoords j j
    simp [h] at this
  have energy (j) : unit j ⬝ᵥ B.applyModes d (unit j) = d j := by
    simp [B.quadratic, unitCoords, apply_ite]
  have size (j) : l2Sq (unit j) = 1 := by
    rw [← B.parseval]
    simp [l2Sq, unitCoords]
  constructor
  · constructor
    · intro pos j; rw [← energy j]; exact pos _ (nz j)
    · intro pos x hx
      rw [B.quadratic]
      have existsCoord : ∃ i, B.coords x i ≠ 0 := by
        by_contra! zero
        exact hx (B.coords.map_eq_zero_iff.mp (funext zero))
      obtain ⟨j, hj⟩ := existsCoord
      exact Finset.sum_pos' (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (pos j) (sq_pos_of_ne_zero hj)⟩
  · intro active j hj least
    refine ⟨⟨unit j, nz j, fun i hi => by simp [unitCoords, show i ≠ j from fun e => hi (e ▸ hj)],
      by rw [energy, size, div_one]⟩, ?_⟩
    rintro r ⟨x, hx, killed, rfl⟩
    rw [le_div_iff₀ (l2Sq_pos hx), B.quadratic, ← B.parseval, l2Sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases live : i ∈ active
    · exact mul_le_mul_of_nonneg_right (least i live) (sq_nonneg _)
    · simp [killed i live]

namespace OrthogonalModeBasis

/-- State after n applications of the same multiplier in modal coordinates. -/
def orbit (B : OrthogonalModeBasis I) (d x : I → ℝ) (n : ℕ) : I → ℝ :=
  B.applyModes (fun i => (d i)^n) x

theorem orbit_succ (B : OrthogonalModeBasis I) (d x : I → ℝ) (n : ℕ) :
    B.orbit d x (n+1) = B.applyModes d (B.orbit d x n) := by
  simp only [orbit, applyModes, LinearEquiv.apply_symm_apply]
  congr 1
  funext i
  rw [pow_succ]
  ring

theorem orbit_energy (B : OrthogonalModeBasis I) (d x : I → ℝ) (n : ℕ) :
    l2Sq (B.orbit d x n) = ∑ i, ((d i)^2)^n * (B.coords x i)^2 := by
  rw [← B.parseval, orbit, applyModes, LinearEquiv.apply_symm_apply, l2Sq]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, pow_right_comm]

end OrthogonalModeBasis

/-- A state supported on faster modes eventually beats any state retaining a slower mode,
in both the physical squared Euclidean norm and the physical one-norm. -/
theorem spectral_mode_killing_overtakes_l2_and_l1 (B : OrthogonalModeBasis I) (d x y : I → ℝ)
    (j : I) (loaded : B.coords y j ≠ 0) (fast : ℝ) (hf : 0 ≤ fast) (gap : fast < |d j|)
    (killed : ∀ i, B.coords x i ≠ 0 → |d i| ≤ fast) :
    ∃ N, ∀ n ≥ N, l2Sq (B.orbit d x n) < l2Sq (B.orbit d y n) ∧
      l1Norm (B.orbit d x n) < l1Norm (B.orbit d y n) := by
  have slow : 0 < (d j)^2 := sq_pos_of_ne_zero (abs_pos.mp (hf.trans_lt gap))
  have ratio : fast^2 / (d j)^2 < 1 := by
    apply (div_lt_one slow).mpr
    simpa only [sq_abs] using pow_lt_pow_left₀ gap hf (by decide : 2 ≠ 0)
  let C := ((Fintype.card I : ℝ)+1)*l2Sq x
  have cpos : 0 ≤ C := mul_nonneg (by positivity) (l2Sq_nonneg _)
  obtain ⟨N, small⟩ := DiscreteAffineDynamics.geom_envelope_eventually_lt
    (div_nonneg (sq_nonneg fast) slow.le) ratio cpos
    (u := fun n : ℕ => C*(fast^2/(d j)^2)^n) (fun _ => le_rfl) (sq_pos_of_ne_zero loaded)
  refine ⟨N, fun n hn => ?_⟩
  have upper : l2Sq (B.orbit d x n) ≤ (fast^2)^n * l2Sq x := by
    rw [B.orbit_energy, ← B.parseval x, l2Sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases zero : B.coords x i = 0
    · simp [zero]
    · have hsq : (d i)^2 ≤ fast^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d i)) (killed i zero) 2
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hsq n) (sq_nonneg _)
  have lower : ((d j)^2)^n * (B.coords y j)^2 ≤ l2Sq (B.orbit d y n) := by
    rw [B.orbit_energy]
    exact Finset.single_le_sum (f := fun i => ((d i)^2)^n * (B.coords y i)^2)
      (fun i _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)) (Finset.mem_univ j)
  have strict := small n hn
  rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos slow n)] at strict
  have dim : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
  have cap : ((Fintype.card I : ℝ)+1)*l2Sq (B.orbit d x n) < l2Sq (B.orbit d y n) := calc
    _ ≤ ((Fintype.card I : ℝ)+1)*((fast^2)^n*l2Sq x) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = C*(fast^2)^n := by dsimp [C]; ring
    _ < ((d j)^2)^n * (B.coords y j)^2 := by simpa only [mul_comm] using strict
    _ ≤ _ := lower
  have nn := l2Sq_nonneg (B.orbit d x n)
  refine ⟨by nlinarith [mul_nonneg dim nn], ?_⟩
  have oneUpper (v : I → ℝ) : (l1Norm v)^2 ≤ (Fintype.card I : ℝ)*l2Sq v := by
    simpa [l1Norm, l2Sq, sq_abs] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |v i|)
  have oneLower (v : I → ℝ) : l2Sq v ≤ (l1Norm v)^2 := by
    simpa [l1Norm, l2Sq, sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg
      (s := Finset.univ) (f := fun i => |v i|) (fun i _ => abs_nonneg (v i))
  have strictSq : (l1Norm (B.orbit d x n))^2 < (l1Norm (B.orbit d y n))^2 := by
    linarith [oneUpper (B.orbit d x n), oneLower (B.orbit d y n)]
  exact lt_of_pow_lt_pow_left₀ 2 (Finset.sum_nonneg fun _ _ => abs_nonneg _) strictSq

open DiscreteAffineDynamics

/-- Reconstruction from alternating affine updates in a common orthogonal basis. -/
def switchedModeOrbit (B : OrthogonalModeBasis I) (a b : Bool → I → ℝ)
    (sched : ℕ → Bool) (x : I → ℝ) (n : ℕ) : I → ℝ :=
  B.coords.symm (fun i => switchedAffineIter (fun j => a j i) (fun j => b j i) sched (B.coords x i) n)

/-- The two-step multiplier is the product of the modal slopes. Even and odd observations
have separate centers, with an exact geometric transient and an explicit commutator gap. -/
theorem switched_spectral_floquet_two_cycle_law (B : OrthogonalModeBasis I) (a b : Bool → I → ℝ)
    (x : I → ℝ) (nonresonant : ∀ i, a true i * a false i ≠ 1) :
    let run := switchedModeOrbit B a b (fun n => decide (n % 2 = 1)) x
    let e := fun i => altEvenFixedPoint (a false i) (b false i) (a true i) (b true i)
    let o := fun i => altEvenFixedPoint (a true i) (b true i) (a false i) (b false i)
    ∀ i n, let multiplier := a true i * a false i
      B.coords (run (2*n)) i = e i + multiplier^n * (B.coords x i-e i) ∧
      B.coords (run (2*n+1)) i = o i + a false i * multiplier^n * (B.coords x i-e i) ∧
      o i-e i = ((1-a true i)*b false i-(1-a false i)*b true i)/(1-multiplier) := by
  intro run e o i n multiplier
  have modes (m) : B.coords (run m) i =
      altAffineIter (a false i) (b false i) (a true i) (b true i) (B.coords x i) m := by
    simp only [run, switchedModeOrbit, LinearEquiv.apply_symm_apply, altAffineIter]
    congr 1 <;> funext j <;> cases j <;> rfl
  obtain ⟨even, odd⟩ := altAffineIter_pair (a false i) (b false i) (a true i) (b true i) (B.coords x i) n
  have transient := affineIter_closed_form (nonresonant i) (a true i*b false i+b true i) (B.coords x i) n
  have phase := altFixedPoint_commutator_gap (a false i) (b false i) (a true i) (b true i) (nonresonant i)
  refine ⟨(modes _).trans (even.trans transient), ?_, phase.2.2.1⟩
  rw [modes, odd, transient]
  change a false i * (e i + multiplier^n * (B.coords x i-e i)) + b false i = _
  have center : a false i*e i+b false i=o i := phase.1
  rw [← center]
  ring

end

end DDF.Foundations.WeightedSpectralAndBlockRayleigh
