module

public import DDF.UnifiedReality.QuantumAndRelativity.PanelCertificate
public import DDF.UnifiedReality.QuantumAndRelativity.SevenRows

/-!
# Sharp joint calibration error from pairs and one missing word

The two normalized qubit tables attain both coefficients together for
every nontrivial, unsaturated pair of error budgets. The upper estimate
for ordinary laws is Table.missing_word in PanelCertificate.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Seven.Counter
open Finset Table
noncomputable section

def scaled (s : ℝ) : Input →ₗ[ℂ] Input where
  toFun x := ((s:ℂ)*x.1,x.2)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp; ring

def pureRow (v : ℝ) : Input →ₗ[ℂ] ℂ := amp (Real.sqrt v) 0

theorem pure_prob {v : ℝ} (h : 0 ≤ v) (x : Input) :
    Complex.normSq (pureRow v x) = v * Complex.normSq x.1 := by
  simp [pureRow,amp,Complex.normSq_mul,Complex.normSq_ofReal,← sq,Real.sq_sqrt h]

def labels (alt : Bool) : Fin 7 → Word :=
  if alt then ![{0,1,2},{0},{1},{2},{0,1},{0,2},{1,2}]
  else ![∅,{0,1},{0,2},{1,2},{0,1},{0,2},{1,2}]

def frame (alt : Bool) (s c δ : ℝ) : Table (Fin 3) (Fin 7) Input :=
  ⟨labels alt, ![pureRow (c + (if alt then 0 else 3)*δ),
    pureRow (c + (if alt then 2 else 1)*δ), pureRow (c + (if alt then 2 else 1)*δ),
    pureRow (c + (if alt then 2 else 1)*δ),
    (rows 4).comp (scaled s),(rows 5).comp (scaled s),(rows 6).comp (scaled s)]⟩

private def cell (alt : Bool) (T A : Word) :=
  (univ : Finset (Fin 7)).filter fun i => labels alt i ∩ T = A

private def n (V : Finset (Fin 7)) (i : Fin 7) : ℕ := if i ∈ V then 1 else 0

private def count (V : Finset (Fin 7)) := n V 0 + n V 1 + n V 2 + n V 3

private def slope (alt : Bool) (V : Finset (Fin 7)) :=
  n V 0 * (if alt then 0 else 3) +
  (n V 1 + n V 2 + n V 3) * (if alt then 2 else 1)

private def extra (s : ℝ) (T A : Word) (x : Input) :=
  (if ({0,1} : Word) ∩ T = A then Complex.normSq (rows 4 (scaled s x)) else 0) +
  (if ({0,2} : Word) ∩ T = A then Complex.normSq (rows 5 (scaled s x)) else 0) +
  (if ({1,2} : Word) ∩ T = A then Complex.normSq (rows 6 (scaled s x)) else 0)

set_option maxHeartbeats 1000000 in
private theorem formula (alt : Bool) (s : ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (T A : Word) (x : Input) :
    (frame alt s c δ).mass T A x =
      (count (cell alt T A)*c + slope alt (cell alt T A)*δ) * Complex.normSq x.1 +
      extra s T A x := by
  have a : 0 ≤ c + 3*δ := by positivity
  have b : 0 ≤ c + 2*δ := by positivity
  have d : 0 ≤ c + δ := by positivity
  cases alt <;> simp [mass,bucket,frame,labels,sum_filter,Fin.sum_univ_succ,
    extra,count,cell,n,slope,pure_prob a,pure_prob b,pure_prob d,pure_prob hc,
    add_mul,ite_mul] <;> simp only [show ∀ (p : Prop) [Decidable p] (y z : ℝ),
      (if p then y+z else 0) = (if p then y else 0) + (if p then z else 0) by
      intros; split <;> simp] <;> ring_nf <;> ring!

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
private theorem edges : ∀ T : Word, T.card ≤ 2 → ∀ A ∈ T.powerset,
    count (cell false T A) = count (cell true T A) ∧
    slope false (cell false T A) ≤ slope true (cell true T A) + 1 ∧
    slope true (cell true T A) ≤ slope false (cell false T A) + 1 := by decide

set_option maxHeartbeats 1000000 in
theorem normalized (alt : Bool) {s c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (eq : 3*s^2 + 4*(4*c+6*δ) = 4) : Normalized (frame alt s c δ) := by
  intro x
  rw [formula _ _ hc hd]
  have t : count (cell alt ∅ ∅) = 4 ∧ slope alt (cell alt ∅ ∅) = 6 := by
    cases alt <;> decide
  rw [t.1,t.2]
  have h := congrArg (fun u : ℝ => u * (x.1.re^2 + x.1.im^2)) eq
  norm_num [extra,rows,amp,scaled,Complex.normSq_apply,Complex.div_re,Complex.div_im]
  linarith

theorem small (s : ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (T : Word) (ht : T.card ≤ 2) (A : Word) (ha : A ⊆ T) (x : Input) :
    |(frame false s c δ).gap (frame true s c δ) T A x| ≤
      δ*(Complex.normSq x.1 + Complex.normSq x.2) := by
  obtain ⟨f,l,r⟩ := edges T ht A (mem_powerset.mpr ha)
  rw [gap,formula _ _ hc hd,formula _ _ hc hd,f,add_sub_add_right_eq_sub,← sub_mul,
    add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hd,
    abs_of_nonneg (Complex.normSq_nonneg _)]
  have a : |(slope false (cell false T A) : ℝ) - slope true (cell true T A)| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> apply sub_le_iff_le_add.mpr <;> exact_mod_cast (by omega)
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a hd)
    (Complex.normSq_nonneg x.1)
  linarith [mul_nonneg hd (Complex.normSq_nonneg x.2)]

theorem missing (s δ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : Input) :
    (frame false s c δ).mass univ univ x = 0 ∧
    (frame true s c δ).mass univ univ x = c * Complex.normSq x.1 := by
  have h : (frame false s c δ).bucket univ univ = ∅ := by unfold bucket; change cell false univ univ = _; decide
  have g : (frame true s c δ).bucket univ univ = {0} := by unfold bucket; change cell true univ univ = _; decide
  simp only [mass,h,g,sum_empty,sum_singleton]
  simp [frame,pure_prob hc]

def win : Fin 4 → Word := ![∅,{0,1},{0,2},{1,2}]

theorem attainment (s : ℝ) {c δ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ δ) :
    ∑ i, (frame false s c δ).gap (frame true s c δ) univ (win i) (1,0) = 4*c + 6*δ := by
  have e : ∀ i, (count (cell false univ (win i)) = 1 ∧
      count (cell true univ (win i)) = 0 ∧
      slope false (cell false univ (win i)) = if i = 0 then 3 else 1) ∧
      slope true (cell true univ (win i)) = 0 := by decide
  have b (i : Fin 4) :
      (frame false s c δ).gap (frame true s c δ) univ (win i) (1,0) =
      c + (if i = 0 then 3 else 1)*δ := by
    simp [gap,formula _ _ hc hd,(e i).1.1,(e i).1.2.1,(e i).1.2.2,(e i).2]
  simp [b,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 1200000 in
private theorem separate {s : ℝ} (hs : 0 < s) (u v w z : ℝ)
    (rel : ∀ x : Input, u * Complex.normSq x.1 +
      v * Complex.normSq (rows 4 (scaled s x)) +
      w * Complex.normSq (rows 5 (scaled s x)) +
      z * Complex.normSq (rows 6 (scaled s x)) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  have a := rel (1,0)
  have b := rel (0,1)
  have d := rel (1,1)
  have e := rel (1,Complex.I)
  norm_num [rows,amp,scaled,Complex.normSq_apply,Complex.div_re,Complex.div_im] at a b d e
  have vw : s*v = s*z := by linarith
  have wz : s*w = s*z := by linarith
  have p := mul_left_cancel₀ hs.ne' vw
  have p' := mul_left_cancel₀ hs.ne' wz
  have zz : z = 0 := by linarith
  rw [p,p',zz] at a ⊢
  exact ⟨by linarith,rfl,rfl,rfl⟩

private def chosen (alt : Bool) : Fin 4 → Word :=
  ![if alt then {0} else ∅,{0,1},{0,2},{1,2}]

private def coeff (alt : Bool) (c δ : ℝ) (A : Word) :=
  count (cell alt univ A)*c + slope alt (cell alt univ A)*δ

set_option maxHeartbeats 1500000 in
theorem ic (alt : Bool) {s c δ : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hd : 0 ≤ δ)
    (pos : 0 < 4*c+6*δ) : (frame alt s c δ).IndependentWords 4 := by
  refine ⟨chosen alt, ?_⟩
  intro f h
  let u := ∑ i, f i * coeff alt c δ (chosen alt i)
  have r : ∀ x : Input, u * Complex.normSq x.1 +
      f 1 * Complex.normSq (rows 4 (scaled s x)) +
      f 2 * Complex.normSq (rows 5 (scaled s x)) +
      f 3 * Complex.normSq (rows 6 (scaled s x)) = 0 := by
    intro x
    have l := h x
    simp only [formula _ _ hc hd] at l
    cases alt <;> simp +decide [u,Fin.sum_univ_succ,coeff,extra,chosen] at l ⊢ <;> linarith
  obtain ⟨h0,h1,h2,h3⟩ := separate hs _ _ _ _ r
  simp [u,Fin.sum_univ_succ,h1,h2,h3] at h0
  have l : 0 < coeff alt c δ (chosen alt 0) := by
    have t : count (cell alt univ (chosen alt 0)) = 1 ∧
        slope alt (cell alt univ (chosen alt 0)) = if alt then 2 else 3 := by
      cases alt <;> decide
    rw [coeff,t.1,t.2]
    cases alt <;> norm_num <;> linarith
  have z := h0.resolve_right l.ne'
  intro i
  fin_cases i <;> simp [z,h1,h2,h3]

/-- Joint sharpness of both coefficients. The missing rate on a uniform
mixture is p. On the first basis input the event of even parity attains
the entire bound. Each table has seven rows and identifies the qubit. -/
theorem sharp {p δ : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ δ)
    (pos : 0 < 8*p + 6*δ) (room : 8*p + 6*δ < 1) :
    ∃ M N : Table (Fin 3) (Fin 7) Input,
      Normalized M ∧ Normalized N ∧ M.IndependentWords 4 ∧ N.IndependentWords 4 ∧
      (∀ T : Word, T.card ≤ 2 → ∀ A ⊆ T, ∀ x,
        |M.gap N T A x| ≤ δ * (Complex.normSq x.1 + Complex.normSq x.2)) ∧
      (∀ x, M.mass univ univ x = 0) ∧
      (N.mass univ univ (1,0) + N.mass univ univ (0,1))/2 = p ∧
      Function.Injective win ∧ (∑ i, M.gap N univ (win i) (1,0)) = 8*p + 6*δ := by
  let c := 2*p
  have hc : 0 ≤ c := by unfold c; positivity
  have h : 4*c+6*δ = 8*p+6*δ := by unfold c; ring
  let s := Real.sqrt ((4-4*(4*c+6*δ))/3)
  have m : 0 < (4-4*(4*c+6*δ))/3 := by linarith
  have hs : 0 < s := Real.sqrt_pos.mpr m
  have e : 3*s^2 + 4*(4*c+6*δ) = 4 := by
    rw [show s = Real.sqrt ((4-4*(4*c+6*δ))/3) from rfl,Real.sq_sqrt m.le]
    ring
  have v : 0 < 4*c+6*δ := h.symm ▸ pos
  refine ⟨frame false s c δ,frame true s c δ,normalized _ hc hd e,normalized _ hc hd e,
    ic _ hs hc hd v,ic _ hs hc hd v,small s hc hd,fun x => (missing s δ hc x).1,?_,?_,
    (attainment s hc hd).trans h⟩
  · rw [(missing s δ hc _).2,(missing s δ hc _).2]
    simp [c]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Seven.Counter
end
