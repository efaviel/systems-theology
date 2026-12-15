module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelRestore

/-!
# A uniform conditioning rate for qubit readouts

A three-dimensional restriction of the Hilbert-Schmidt frame inequality
suffices. The test can use a different ensemble for each output word.
The constants here are deliberately looser than in the spectral proof.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace Conditioning
variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : Table I V E} {N : Table I W E}

variable {T A S B : Finset I} {d H : ℝ} {x y : E}

variable [Fintype I] {τ : ℝ}

abbrev Coeff := Fin 3 → ℝ

def hs (a : Coeff) := (a 0)^2+2*(a 1)^2+2*(a 2)^2

def response (M : Table I V E) (x y : E) (w : Finset I) (a : Coeff) :=
  let z := ⟪M.block univ w x, M.block univ w y⟫_ℂ
  a 0 * M.mass univ w y + 2*a 1*z.re + 2*a 2*z.im

/-- Test the three-dimensional subspace of Hermitian matrices with zero
xx entry in a basis (x,y). A full lower singular value bound gives all
these inequalities with the same constant. -/
def RestrictedFrame (M : Table I V E) (τ : ℝ) : Prop :=
  ∀ y, ‖y‖ = 1 → ∃ x, ‖x‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧
    ∀ a : Coeff, τ^2*hs a ≤ ∑ w, (response M x y w a)^2

theorem hs_pos {a : Coeff} (ha : a ≠ 0) : 0 < hs a := by
  by_contra! l
  unfold hs at l
  have h (i : Fin 3) : a i = 0 := by
    have z : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases z with rfl|rfl|rfl <;> nlinarith [sq_nonneg (a 0),sq_nonneg (a 1),sq_nonneg (a 2)]
  exact ha (funext h)

theorem response_bound (m : M.Complete) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (w : Finset I) (a : Coeff) :
    (response M x y w a)^2 ≤ 6*hs a*M.mass univ w y := by
  let z := ⟪M.block univ w x,M.block univ w y⟫_ℂ
  let p := M.mass univ w y
  have z₁ : z.re^2+z.im^2 ≤ p := by
    have h : ‖z‖ ≤ ‖M.block univ w x‖*‖M.block univ w y‖ := norm_inner_le_norm ..
    have b := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,block_sq,block_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at b
    have u := M.upper m univ w x
    rw [nx,one_pow] at u
    unfold p
    linarith [mul_le_of_le_one_left (M.nonneg univ w y) u]
  have z₂ : p^2 ≤ p := by
    have u := M.upper m univ w y
    rw [ny,one_pow] at u
    unfold p
    nlinarith [M.nonneg univ w y]
  have t (b c d : ℝ) : (b+c+d)^2 ≤ 3*(b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  apply (t (a 0 * p) (2*a 1*z.re) (2*a 2*z.im)).trans
  change _ ≤ 6*hs a*p
  unfold hs
  have r : z.re^2 ≤ p := by linarith [sq_nonneg z.im]
  have i : z.im^2 ≤ p := by linarith [sq_nonneg z.re]
  linarith only [mul_le_mul_of_nonneg_left z₂ (sq_nonneg (a 0)),
    mul_le_mul_of_nonneg_left r (sq_nonneg (a 1)),
    mul_le_mul_of_nonneg_left i (sq_nonneg (a 2)),sq_nonneg (a 0*p)]

theorem annihilate (M : Table I V E) (x y : E) (U : Finset (Finset I)) (c : U.card < 3) :
    ∃ a : Coeff, a ≠ 0 ∧ ∀ w ∈ U, response M x y w a = 0 := by
  let f : Coeff →ₗ[ℝ] (↥U → ℝ) :=
    { toFun := fun a w => response M x y w a
      map_add' := by intros; funext; simp [response]; ring
      map_smul' := by intros; funext; simp [response]; ring }
  have h : finrank ℝ (↥U → ℝ) < finrank ℝ Coeff := by simpa [Coeff] using c
  obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) h)
  exact ⟨a,ne,fun w hw => congrFun (LinearMap.mem_ker.mp ha) ⟨w,hw⟩⟩

theorem spread_of_frame (m : M.Complete) (few : Fintype.card V ≤ 6)
    (ht : 0 < τ) (frame : RestrictedFrame M τ) : Spread M (τ^2/40) := by
  intro y ny
  obtain ⟨x,nx,_,f⟩ := frame y ny
  let L := univ.image M.label
  let U := L.filter fun w => τ^2/40 ≤ M.mass univ w y
  have c : 3 ≤ U.card := by
    by_contra! h
    obtain ⟨a,ne,z⟩ := annihilate M x y U h
    have hp := hs_pos ne
    have l : τ^2 * hs a ≤ ∑ w ∈ L, (response M x y w a)^2 := by
      apply (f a).trans
      apply le_of_eq
      symm
      apply sum_subset (subset_univ _)
      intro w _ hw
      have em : M.bucket univ w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have eq := (mem_filter.mp hv).2
        rw [inter_univ] at eq
        exact hw (mem_image.mpr ⟨v,mem_univ _,eq⟩)
      have b := response_bound m nx ny w a
      rw [mass,em,sum_empty,mul_zero] at b
      exact b.antisymm (sq_nonneg _)
    have k (w) (hw : w ∈ L) : (response M x y w a)^2 ≤ 6*hs a*(τ^2/40) := by
      by_cases t : τ^2/40 ≤ M.mass univ w y
      · rw [z w (mem_filter.mpr ⟨hw,t⟩),zero_pow (by decide : 2 ≠ 0)]
        positivity
      exact (response_bound m nx ny w a).trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge t) (by positivity))
    have b := l.trans (sum_le_sum k)
    rw [sum_const,nsmul_eq_mul] at b
    have cl : (L.card:ℝ) ≤ 6 := by
      exact_mod_cast (show L.card ≤ 6 from
        card_image_le.trans ((card_univ (α:=V)).le.trans few))
    linarith only [b,mul_le_mul_of_nonneg_right cl
      (show 0 ≤ 6*hs a*(τ^2/40) by positivity),show 0 < τ^2*hs a by positivity]
  have existsV (w) (hw : w ∈ U) : ∃ v, M.label v = w := by
    obtain ⟨v,_,e⟩ := mem_image.mp (mem_filter.mp hw).1
    exact ⟨v,e⟩
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by omega)
  let : Nonempty V := ⟨(existsV w hw).choose⟩
  let r := Function.invFun M.label
  have eq (w) (hw : w ∈ U) : M.label (r w) = w := Function.invFun_eq (existsV w hw)
  refine ⟨U.image r,?_,?_,?_⟩
  · rw [card_image_of_injOn]
    · exact c
    · intro u hu v hv he
      exact (eq u hu).symm.trans ((congrArg M.label he).trans (eq v hv))
  · intro i hi j hj e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [eq u hu,eq v hv] at e
    rw [e]
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    rw [eq u hu]
    exact (mem_filter.mp hu).2

/-- No promise on the competitor beyond normalization and closeness on pairs.
The cost of conditioning is additive to the cost of record length. -/
theorem general_rate [Nonempty I] [FiniteDimensional ℂ E]
    (m : M.Complete) (n : N.Complete) (dim : finrank ℂ E = 2)
    (few : Fintype.card V ≤ 6) (hd : 0 ≤ d) (pairs : Ends M N 2 d)
    (ht : 0 < τ) (hu : τ ≤ 1) (frame : RestrictedFrame M τ)
    {K : Type} [Fintype K] (t : Probe.Test M N K) :
    Probe.loss t ≤ min 1 (6*Fintype.card I*d+2*10^27*(d/τ^2)) := by
  apply le_min (Probe.cap t)
  have g := triples m n dim few hd pairs (spread_of_frame m few ht frame) (by positivity)
    (by nlinarith)
  have g₄ := grow (by positivity) g (by omega)
  have g₅ := grow (by positivity) g₄ (by omega)
  have g₆ := grow (by positivity) g₅ (by omega)
  apply (supported_loss t (by positivity) few (fun _ h =>
    restore few pairs hd g₆ (by positivity) h)).trans
  push_cast
  have e : 100000000000000000000*d/(τ^2/40) = 4*10^21*(d/τ^2) := by
    field_simp
    ring
  rw [e]
  linarith only [show 0 ≤ d/τ^2 by positivity]
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
