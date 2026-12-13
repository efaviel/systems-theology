import Mathlib.Tactic

/-!
# The degree estimate for partially specified color patterns

The two assumptions on the cost are the full weighted pair bound and the
partial bound after separating off one unit from each color frequency.
-/

namespace DeckTwins.ColorBudget

private theorem inc {q g a : ℤ} (hga : g ≤ a) (haq : a ≤ q) :
    g * (2*q-1-g) ≤ a * (2*q-1-a) := by
  by_cases eq : g = a
  · rw [eq]
  · have hg : 0 ≤ a-g := by omega
    have hq : 0 ≤ 2*q-1-g-a := by omega
    nlinarith [mul_nonneg hg hq]

theorem quarter {q s g d : ℤ} (hq : 0 ≤ q) (hs : 0 ≤ s)
    (alphabet : g ≤ q) (markers : g ≤ s+2)
    (partialBound : 2*d ≤ g*(2*q-1-g)+s*(s-1))
    (fullBound : 2*d ≤ (q+s)*(q-1)) :
    4*d ≤ (q+s-1)^2+12 := by
  by_cases large : s+2 ≤ q
  · have cap := inc markers large
    nlinarith [sq_nonneg (q-s-5)]
  by_cases eq : q=s+1
  · have cap := inc alphabet (le_refl q)
    subst q
    nlinarith
  have spread : 0 ≤ (s-q)*(s+q) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Natural form. The hypotheses avoid truncated subtraction. -/
theorem quarter_nat {q s g d : ℕ} (positive : 0 < q)
    (alphabet : g ≤ q) (markers : g ≤ s+2)
    (partialBound : 2*d + g*g + g + s ≤ 2*g*q + s*s)
    (fullBound : 2*d + q + s ≤ (q+s)*q) :
    d ≤ (q+s-1)^2/4+3 := by
  have sub : q+s-1+1 = q+s := by omega
  zify at alphabet markers partialBound fullBound sub
  have hp : 2*(d:ℤ) ≤ (g:ℤ)*(2*(q:ℤ)-1-g)+(s:ℤ)*(s-1) := by nlinarith
  have hf : 2*(d:ℤ) ≤ ((q:ℤ)+s)*(q-1) := by nlinarith
  have h := quarter (q := (q:ℤ)) (s := (s:ℤ)) (g := (g:ℤ)) (d := (d:ℤ))
    (by positivity) (by positivity) alphabet markers hp hf
  have hnat : 4*d ≤ (q+s-1)^2+12 := by
    zify
    have hbase : ((q+s-1 : ℕ) : ℤ) = (q:ℤ)+s-1 := by omega
    rw [hbase]
    exact h
  omega

#print axioms quarter_nat

end DeckTwins.ColorBudget

