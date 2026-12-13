import DeckDegrees.SignedRows
import DeckDegrees.ProjectionData
import DeckDegrees.Residue

/-! Mixed binomial moments through degree eight determine every signed
table of absolute mass at most thirty on the triangle of side fourteen. -/

namespace ThreeProblems.DeckDegrees

open Finset

def lineValue (c : Row 120) (s : Fin 8) (r : Fin 7) : ℤ := pairing c (indicator s r)

theorem weighted_lines (c : Row 120) (s : Fin 8) (f : Fin 7 → ℤ) :
    (∑ r, f r * lineValue c s r) = pairing c (fun j => f (residue s j)) := by
  calc
    _ = ∑ r : Fin 7, ∑ j : Fin 120, if residue s j = r then c j*f r else 0 := by
      apply sum_congr rfl
      intro r _
      unfold lineValue pairing indicator
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases h : residue s j = r <;> simp [h, mul_comm]
    _ = _ := by rw [sum_comm]; simp [pairing]

theorem mass_lines (c : Row 120) (s : Fin 8) : (∑ r, |lineValue c s r|) ≤ mass c := by
  calc
    _ ≤ ∑ r : Fin 7, ∑ j : Fin 120, if residue s j = r then |c j| else 0 := by
      apply sum_le_sum
      intro r _
      apply le_trans (abs_sum_le_sum_abs (fun j => c j * indicator s r j) univ)
      apply sum_le_sum
      intro j _
      by_cases h : residue s j = r <;> simp [indicator,h]
    _ = _ := by rw [sum_comm]; simp [mass]

theorem base_moments (c : Row 120)
    (hm : ∀ a b : ℕ, a+b ≤ 8 → pairing c (binomialRow a b) = 0) :
    ∀ s, pairing c (momentBase s) = 0 := by
  intro s
  by_cases h : s < 45
  · let t : Fin 45 := ⟨s,h⟩
    have eq : momentBase s = binomialRow (powers t).1 (powers t).2 := by
      funext z
      simp only [momentBase, h, ite_true]
      exact design_moment t z
    rw [eq]
    exact hm _ _ (powers_bound t)
  · simp [pairing, momentBase, h]

theorem projected_mod (c : Row 120) (h : ∀ i, pairing c (momentBase i) = 0)
    (s : Fin 8) (t : Fin 9) : pairing c (projected s t) % modulus t = 0 := by
  have e : pairing c (combination momentBase (projectionRule s t)) ≡
      pairing c (projected s t) [ZMOD modulus t] := by
    apply Int.ModEq.sum
    intro j _
    exact Int.ModEq.mul_left _ (projectionRule_checked s t j)
  rw [pairing_combination c momentBase h] at e
  simpa [Int.ModEq] using e.symm

theorem zero_lines (c : Row 120) (hc : mass c ≤ 30)
    (hm : ∀ a b : ℕ, a+b ≤ 8 → pairing c (binomialRow a b) = 0)
    (s : Fin 8) : ∀ r, lineValue c s r = 0 := by
  let v := lineValue c s
  let w := fun r => v r / 7
  have moduli := projected_mod c (base_moments c hm) s
  have seven (r : Fin 7) : 7*w r = v r := by
    have hr := r.isLt
    have e := moduli ⟨r.val,by omega⟩
    have eq : v r % 7 = 0 := by
      have heq : projected s ⟨r.val,by omega⟩ = indicator s r := by
        funext z
        simp [projected, indicator, hr, Fin.val_inj]
      rw [heq] at e
      simpa [v, lineValue, modulus, hr] using e
    dsimp [w]
    omega
  have scale (f : Fin 7 → ℤ) :
      (∑ r, f r * v r) = 7 * ∑ r, f r * w r := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← seven r]
    ring
  have hmass := (mass_lines c s).trans hc
  have scaledMass : (∑ r, |v r|) = 7 * ∑ r, |w r| := by
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    rw [← seven r,abs_mul]
    norm_num
  change (∑ r, |v r|) ≤ 30 at hmass
  have bound : (∑ r, |w r|) ≤ 4 := by omega
  have sum0 : (∑ r, v r) = 0 := by
    have h := weighted_lines c s (fun _ => 1)
    have m := hm 0 0 (by decide)
    simpa [v, pairing, binomialRow] using h.trans (by simpa [pairing,binomialRow] using m)
  have low := weighted_lines c s (fun r => (r.val : ℤ))
  have high := weighted_lines c s (fun r => ((r.val.choose 2 : ℕ) : ℤ))
  have sum1 : (∑ r, (r.val : ℤ) * v r) % 49 = 0 := by
    change (∑ r, (r.val : ℤ) * lineValue c s r) % 49 = 0
    rw [low]
    have eq : projected s 7 = fun j => ((residue s j).val : ℤ) := by funext j; rfl
    have e := moduli 7
    rw [eq] at e
    simpa [modulus] using e
  have sum2 : (∑ r, ((r.val.choose 2 : ℕ) : ℤ) * v r) % 49 = 0 := by
    change (∑ r, ((r.val.choose 2 : ℕ) : ℤ) * lineValue c s r) % 49 = 0
    rw [high]
    have eq : projected s 8 = fun j => (((residue s j).val.choose 2 : ℕ) : ℤ) := by funext j; rfl
    have e := moduli 8
    rw [eq] at e
    simpa [modulus] using e
  have sc0 := scale (fun _ => 1)
  simp only [one_mul] at sc0
  rw [scale] at sum1 sum2
  have small := seven_sparse w bound (by omega) (by omega) (by omega)
  intro r
  change v r = 0
  rw [← seven r, small r, mul_zero]

theorem moments_separate (c : Fin 120 → ℤ) (hc : mass c ≤ 30)
    (hm : ∀ a b : ℕ, a+b ≤ 8 → pairing c (binomialRow a b) = 0) :
    ∀ j, c j = 0 := by
  apply from_design c hc
  intro s
  by_cases h : s < 45
  · have eq : momentBase s = design s := by funext z; simp [momentBase,h]
    simpa only [eq] using base_moments c hm s
  by_cases hs : s < 101
  · let t : Fin 8 := ⟨(s-45)/7,by omega⟩
    let r : Fin 7 := ⟨(s-45)%7,Nat.mod_lt _ (by decide)⟩
    have e : 45+7*t.val+r.val=s := by dsimp [t,r]; omega
    have eq : design s = indicator t r := by
      funext z
      simpa only [e] using design_line t r z
    rw [eq]
    exact zero_lines c hc hm t r
  · simp [pairing,design,hs]

#print axioms moments_separate

end ThreeProblems.DeckDegrees
