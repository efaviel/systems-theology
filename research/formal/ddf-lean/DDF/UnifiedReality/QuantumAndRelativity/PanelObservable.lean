module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelMemory

/-!
# Certifying a qubit calibration from the measured responses

Separate the observable margin from the simultaneous error guarantee on
the measurements. Their combination supplies the frame hypothesis for the
uniform reconstruction theorem.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace SelfTest
variable {I : Type} [DecidableEq I] {S : Finset (Finset I)}
  {k : ℕ} {f : Finset I → ℝ} {h : ℝ}

open Conditioning Trade
variable [Fintype I] {g : Finset I → ℝ}


/-- A detected response on even one cell is a lower bound on the total
energy after allowing for the number of words that cell can contain. -/
theorem noisy_cell {s : ℕ} (c : S.card ≤ s) (supp : ∀ w ∉ S, f w = 0)
    {T A : Finset I} {m e u : ℝ} (measured : |m - proj f T A| ≤ e)
    (margin : u + e ≤ |m|) (hu : 0 ≤ u) :
    u^2 ≤ s * normSq f := by
  have b : u ≤ |proj f T A| := by
    rw [abs_le] at measured
    have a := le_abs_self (proj f T A)
    have t := neg_le_abs (proj f T A)
    rcases le_total 0 m with p|p
    · rw [abs_of_nonneg p] at margin; linarith
    · rw [abs_of_nonpos p] at margin; linarith
  have l : proj f T A = ∑ w ∈ S with w ∩ T = A, f w := by
    unfold proj
    symm
    apply sum_subset (filter_subset_filter _ (subset_univ _))
    intro w hw hn
    exact supp w (fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hw).2⟩))
  have v := pow_le_pow_left₀ hu b 2
  rw [sq_abs,l] at v
  exact (v.trans (cell_sq c T A f)).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)) (by positivity))

theorem ceiling (supp : ∀ w ∉ S, f w = 0) (c : S.card ≤ 6)
    (hp : 0 ≤ h) (small : ∀ T : Finset I, T.card ≤ 2 → ∀ A ⊆ T, |proj f T A| ≤ h) :
    normSq f ≤ 21*h^2 := by
  have e : normSq f = ∑ w ∈ S, (f w)^2 := by
    symm
    exact sum_subset (subset_univ _) (fun w _ hw => by simp [supp w hw])
  rw [e]
  refine six ?_ hp c
  intro T ht A ha
  have z : ∑ w ∈ S with w ∩ T = A, f w = proj f T A := by
    apply sum_subset (filter_subset_filter _ (subset_univ _))
    intro w hw hn
    exact supp w (fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hw).2⟩))
  rw [z]
  exact small T ht A ha

/-- With a known absolute tail budget the same test tolerates leakage. -/
theorem leakage (c : S.card ≤ 6) {T A : Finset I} {m e u l : ℝ}
    (measured : |m - proj f T A| ≤ e) (margin : u+e+l ≤ |m|) (hu : 0 ≤ u)
    (tail : ∑ w ∈ Sᶜ, |f w| ≤ l) : u^2 ≤ 6*normSq f := by
  let v (w) := if w ∈ S then f w else 0
  have q : |proj f T A - proj v T A| ≤ l := by
    unfold proj
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have t : ∑ w, |f w - v w| = ∑ w ∈ Sᶜ, |f w| := by
      have eq (w) : |f w - v w| = if w ∈ Sᶜ then |f w| else 0 := by
        by_cases h : w ∈ S <;> simp [v,h]
      simp_rw [eq]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => abs_nonneg _)).trans
    exact t.le.trans tail
  have j : normSq v ≤ normSq f := by
    apply sum_le_sum
    intro w _
    by_cases a : w ∈ S
    · simp [v,a]
    simpa [v,a] using sq_nonneg (f w)
  have b : |m - proj v T A| ≤ e+l := by
    rw [abs_le] at measured q ⊢
    constructor <;> linarith
  have z := noisy_cell c (f:=v) (fun w hw => by simp [v,hw]) b (by linarith : u + (e+l) ≤ |m|) hu
  norm_num at z
  linarith

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype V] [Fintype W] {M : Table I V E} {N : Table I W E} {τ d : ℝ}

def direction (M : Table I V E) (x y : E) (a : Coeff) (w : Finset I) :=
  response M x y w a

theorem supported (M : Table I V E) (x y : E) (a : Coeff) :
    ∀ w ∉ univ.image M.label, direction M x y a w = 0 := by
  intro w hw
  have empty : M.bucket univ w = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have l := (mem_filter.mp hi).2
    rw [inter_univ] at l
    exact hw (mem_image.mpr ⟨i,mem_univ _,l⟩)
  have z : M.mass univ w y = 0 := by rw [mass,empty,sum_empty]
  have zy : M.block univ w y = 0 := by
    rw [← norm_eq_zero,← sq_eq_zero_iff,block_sq,z]
  simp [direction,response,zy,z]

structure Report (I E : Type) where
  read : E → E → Coeff → Finset I → Finset I → ℝ
  error : E → E → Coeff → Finset I → Finset I → ℝ

def Valid (M : Table I V E) (p : Report I E) : Prop :=
  ∀ x y a, ∀ T : Finset I, T.card ≤ 2 → ∀ A ⊆ T,
  |p.read x y a T A - proj (direction M x y a) T A| ≤ p.error x y a T A

variable {p : Report I E}

/-- A margin check on the reported directions. The pair and its answer
may depend on the direction. The error can include systematic bias. -/
def Margins (p : Report I E) (τ : ℝ) : Prop :=
  ∀ y : E, ‖y‖ = 1 → ∃ x : E, ‖x‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧ ∀ a : Coeff,
    ∃ T : Finset I, T.card ≤ 2 ∧ ∃ A ⊆ T, ∃ u : ℝ,
      u + p.error x y a T A ≤ |p.read x y a T A| ∧
        0 ≤ u ∧ 6*τ^2*hs a ≤ u^2

theorem certify (few : Fintype.card V ≤ 6) (valid : Valid M p) (observed : Margins p τ) :
    RestrictedFrame M τ := by
  intro y ny
  obtain ⟨x,nx,o,b⟩ := observed y ny
  refine ⟨x,nx,o,?_⟩
  intro a
  obtain ⟨T,t,A,q,u,s,k,d⟩ := b a
  have l : (univ.image M.label).card ≤ 6 :=
    card_image_le.trans ((card_univ (α:=V)).le.trans few)
  have z := noisy_cell l (supported M x y a) (valid x y a T t A q) s k
  norm_num [normSq,direction] at z
  linarith

theorem from_pairs [Nonempty I] [FiniteDimensional ℂ E]
    (m : M.Complete) (n : N.Complete) (dim : finrank ℂ E = 2)
    (few : Fintype.card V ≤ 6) (hd : 0 ≤ d) (pairs : Ends M N 2 d)
    (ht : 0 < τ) (hu : τ ≤ 1) (valid : Valid M p) (observed : Margins p τ)
    {K : Type} [Fintype K] (t : Probe.Test M N K) :
    Probe.loss t ≤ min 1 (6*Fintype.card I*d+2*10^27*(d/τ^2)) :=
  general_rate m n dim few hd pairs ht hu (certify few valid observed) t

/-- Half-sums and half-differences of the errors on positive and negative
Pauli probes give a Frobenius error even for inconsistent estimates. -/
theorem pauli (a b c x y z e : ℝ)
    (p : |a+x| ≤ e) (q : |a-x| ≤ e) (r : |b+y| ≤ e)
    (s : |b-y| ≤ e) (u : |c+z| ≤ e) (v : |c-z| ≤ e) :
    2*(((a+b+c)/3)^2+x^2+y^2+z^2) ≤ 6*e^2 := by
  have sqb (t : ℝ) (h : |t| ≤ e) : t^2 ≤ e^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith only [sqb _ p,sqb _ q,sqb _ r,sqb _ s,sqb _ u,sqb _ v,
    sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c),sq_nonneg (a+b+c)]
end SelfTest
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
