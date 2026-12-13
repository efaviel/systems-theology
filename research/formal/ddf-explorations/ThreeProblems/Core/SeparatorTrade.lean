import Mathlib.Tactic

/-! Integral separator histograms that seven binomial moments cannot
distinguish. This is a numerical obstruction to recovering twin pairs
from moments alone, without asserting realizability by orders. -/

namespace ThreeProblems.Core.SeparatorTrade

def left : Fin 10 → ℕ := ![1,0,20,0,14,14,0,20,0,1]
def right : Fin 10 → ℕ := ![0,7,0,28,0,0,28,0,7,0]

def moment (v : Fin 10 → ℕ) (j : ℕ) : ℕ := ∑ i,v i * i.val.choose j

theorem trade : moment left 0=70 ∧ moment right 0=70 ∧ left 0=1 ∧ right 0=0 ∧
    ∀ j : Fin 8,moment left j.val=moment right j.val := by decide +kernel

def padded (v : Fin 10 → ℕ) (i : Fin 10) : ℕ := v i + if i=1 then 35 else 0

theorem fifteen_pair_budget :
    moment (padded left) 0=(15 : ℕ).choose 2 ∧ moment (padded right) 0=(15 : ℕ).choose 2 ∧
    padded left 0≠padded right 0 ∧ ∀ j : Fin 8,moment (padded left) j.val=moment (padded right) j.val := by
  decide +kernel

#print axioms trade
#print axioms fifteen_pair_budget

end ThreeProblems.Core.SeparatorTrade
