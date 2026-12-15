module

public import DDF.UnifiedReality.QuantumAndRelativity.PanelRowBound
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Seven rows are necessary and sufficient on a complex qubit

The two three-bit tables have the same seven scalar amplitudes. Four equal
rows exchange parity classes. The other three rows both complete the frame
and make each table informationally complete. No search oracle is used.
-/

@[expose] public section

set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Seven
open Finset
noncomputable section
open scoped Classical
open Table

abbrev Input := ℂ × ℂ
abbrev Word := Finset (Fin 3)

def amp (a b : ℂ) : Input →ₗ[ℂ] ℂ where
  toFun x := a * x.1 + b * x.2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

def rows : Fin 7 → Input →ₗ[ℂ] ℂ :=
  ![amp (1/4) 0, amp (1/4) 0, amp (1/4) 0, amp (1/4) 0,
    amp (1/2) (1/2), amp (1/2) (Complex.I/2), amp (1/2) (-(1+Complex.I)/2)]

def even : Table (Fin 3) (Fin 7) Input :=
  ⟨![∅,{0,1},{0,2},{1,2},{0},{1},{2}], rows⟩

def odd : Table (Fin 3) (Fin 7) Input :=
  ⟨![{0,1,2},{0},{1},{2},{0},{1},{2}], rows⟩

def Normalized {V : Type} [Fintype V] (M : Table (Fin 3) V Input) : Prop :=
  ∀ x : Input, M.mass ∅ ∅ x = Complex.normSq x.1 + Complex.normSq x.2

private theorem tight (x : Input) :
    ∑ i, Complex.normSq (rows i x) = Complex.normSq x.1 + Complex.normSq x.2 := by
  norm_num [rows, Fin.sum_univ_succ, amp, Complex.normSq_apply, Complex.div_re,
    Complex.div_im]
  ring

theorem even_normalized : Normalized even := by
  intro x
  simpa [mass,bucket,even] using tight x

theorem odd_normalized : Normalized odd := by
  intro x
  simpa [mass,bucket,odd] using tight x

private def count (b : Finset (Fin 7)) : ℕ :=
  (if 0 ∈ b then 1 else 0) + (if 1 ∈ b then 1 else 0) +
  (if 2 ∈ b then 1 else 0) + (if 3 ∈ b then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
private theorem counts : ∀ T : Word, T.card ≤ 2 → ∀ A ∈ T.powerset,
    count (even.bucket T A) = count (odd.bucket T A) := by decide

private def common (T A : Word) (x : Input) :=
  (if ({0} : Word) ∩ T = A then Complex.normSq (rows 4 x) else 0) +
  (if ({1} : Word) ∩ T = A then Complex.normSq (rows 5 x) else 0) +
  (if ({2} : Word) ∩ T = A then Complex.normSq (rows 6 x) else 0)

private theorem formula (M : Table (Fin 3) (Fin 7) Input) (hm : M = even ∨ M = odd)
    (T A : Word) (x : Input) :
    M.mass T A x = (count (M.bucket T A) : ℝ) * Complex.normSq (rows 0 x) + common T A x := by
  rcases hm with rfl|rfl <;>
    simp [mass, bucket, sum_filter, count, Fin.sum_univ_succ, even, odd, rows, common,
      add_mul, ite_mul] <;> ring_nf

theorem pair_agreement : even.Agree odd 2 := by
  intro T ht A ha x
  rw [formula even (.inl rfl), formula odd (.inr rfl), counts T ht A ha]

theorem different :
    even.mass univ ∅ (1,0) = 1/16 ∧ odd.mass univ ∅ (1,0) = 0 := by
  have a : even.bucket univ ∅ = {0} := by decide
  have b : odd.bucket univ ∅ = ∅ := by decide
  simp only [mass,a,b,sum_singleton,sum_empty]
  norm_num [even,rows,amp,Complex.normSq_apply,Complex.div_re,Complex.div_im]

private def seed (i : Fin 4) : Fin 7 := ![0,4,5,6] i

set_option maxHeartbeats 900000 in
private theorem independent (c : Fin 4 → ℝ)
    (h : ∀ x, ∑ i, c i * Complex.normSq (rows (seed i) x) = 0) :
    ∀ i, c i = 0 := by
  have a := h (1,0)
  have b := h (0,1)
  have d := h (1,1)
  have e := h (1,Complex.I)
  norm_num [Fin.sum_univ_succ,seed,rows,amp,Complex.normSq_apply,
    Complex.div_re,Complex.div_im] at a b d e
  intro i
  fin_cases i <;> simp <;> linarith

theorem even_ic : even.IndependentWords 4 := by
  let a : Fin 4 → Word := ![∅,{0},{1},{2}]
  have ha : ∀ i, even.bucket univ (a i) = {seed i} := by decide
  refine ⟨a,fun c hc => independent c (fun x => ?_)⟩
  have e := hc x
  simp only [mass,ha,sum_singleton] at e
  exact e

theorem odd_ic : odd.IndependentWords 4 := by
  let a : Fin 4 → Word := ![{0,1,2},{0},{1},{2}]
  have h0 : odd.bucket univ (a 0) = {0} := by decide
  have h1 : odd.bucket univ (a 1) = {1,4} := by decide
  have h2 : odd.bucket univ (a 2) = {2,5} := by decide
  have h3 : odd.bucket univ (a 3) = {3,6} := by decide
  refine ⟨a,fun c hc => ?_⟩
  let d : Fin 4 → ℝ := ![c 0 + c 1 + c 2 + c 3, c 1,c 2,c 3]
  have hd : ∀ i, d i = 0 := by
    apply independent
    intro x
    have e := hc x
    simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two] at e ⊢
    norm_num [mass,h0,h1,h2,h3] at e
    simp [d,seed,rows,odd] at e ⊢
    linarith
  have e := hd 0
  have f := hd 1
  have g := hd 2
  have j := hd 3
  simp [d] at e f g j
  intro i
  fin_cases i <;> simp <;> linarith

/-- A single sharp statement with an arbitrary reader set on the lower-bound
side and normalized three-reader qubit witnesses on the upper-bound side. -/
theorem seven_row_threshold :
    (∀ {I V W : Type} [DecidableEq I] [Fintype I] [Fintype V] [Fintype W]
       (M : Table I V Input) (N : Table I W Input),
       M.Agree N 2 → M.IndependentWords 4 →
       (∃ A x, M.mass univ A x ≠ N.mass univ A x) → 7 ≤ Fintype.card V) ∧
    (∃ M N : Table (Fin 3) (Fin 7) Input,
       Normalized M ∧ Normalized N ∧ M.IndependentWords 4 ∧ N.IndependentWords 4 ∧
       M.Agree N 2 ∧ M.mass univ ∅ (1,0) = 1/16 ∧ N.mass univ ∅ (1,0) = 0) := by
  constructor
  · intro I V W _ _ _ _ M N h hi bad
    obtain ⟨A,x,hx⟩ := bad
    by_contra! lt
    exact hx (M.six_rows N h (by omega) hi A x)
  · exact ⟨even,odd,even_normalized,odd_normalized,even_ic,odd_ic,pair_agreement,different⟩

end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Seven

end
