import Mathlib.Tactic

namespace DeckLocal.Seventeen

/-- A degree color shared by the two largest interior groups accounts for
at most one of the v interior colors. One of the two endpoint tests then
fits within half the total number of vertices. -/
theorem endpoint_budget {p q v l u a b n : ℕ} (left : 0<l) (right : 0<u)
    (size : p+q+v+l+u≤n) (al : a≤v) (bl : b≤v) (cross : a+b≤v+1) :
    max (max p a) ((p+v+1)/2)+min l q≤n/2 ∨
      max (max q b) ((q+v+1)/2)+min u p≤n/2 := by
  omega

#print axioms endpoint_budget

end DeckLocal.Seventeen
