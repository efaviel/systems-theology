import Core.Preserve
import KDelta.LongBound

/-!
# Integral denominators for the improving-neighbor estimates

Each theorem turns a strictly positive rational comparison from the ascent
proof into an explicit lower bound. The hypotheses are on integer parameters.
The denominators are polynomial in the order of the graph.
-/

namespace ThreeProblems.KProof.Greedy

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open ThreeProblems.KSearch
open ThreeProblems.Head
open ThreeProblems.KDelta

set_option maxHeartbeats 3500000

private theorem lower_of_integral (x d : ℚ) (z : ℤ) (hd : 0 < d)
    (hz : d*x = z) (hx : 0 < x) : 1/d ≤ x := by
  have hz0 : (0 : ℚ) < z := hz ▸ mul_pos hd hx
  have hz1 : (1 : ℤ) ≤ z := by exact_mod_cast hz0
  apply (div_le_iff₀ hd).mpr
  rw [mul_comm, hz]
  exact_mod_cast hz1

private def floorNum (R q S : ℤ) : ℤ :=
  let z := S-R*(R+1)
  R*(R^2-3*R-4*q-6)*q*(R+1) +
    2*(R*(R+1)*(R+2)+2*q*(2*R*(R+1)-q-1))*z + 4*(R+q+2)*z^2

private theorem floor_scale (R q S : ℤ) (hR : 1 ≤ (R : ℚ)) (hq : 1 ≤ (q : ℚ)) :
    ((4*q*(R+1)*(R+2) : ℤ) : ℚ)*gapFloor R q S = floorNum R q S := by
  unfold floorNum gapFloor
  push_cast
  have h0 : 0 < (q : ℚ) := by linarith
  have h1 : 0 < (R : ℚ)+1 := by linarith
  have h2 : 0 < (R : ℚ)+2 := by linarith
  field_simp
  ring

theorem first_gap_unit (R q S : ℤ) (hR : 1 ≤ (R : ℚ)) (hq : 1 ≤ (q : ℚ))
    (hp : 0 < gapFloor R q S) :
    1 / ((4*q*(R+1)*(R+2) : ℤ) : ℚ) ≤ gapFloor R q S :=
  lower_of_integral _ _ _ (by push_cast; positivity) (floor_scale R q S hR hq) hp

theorem head_unit (R q S e : ℤ) (hR : 2 ≤ (R : ℚ)) (hq : 1 ≤ (q : ℚ)) :
    let u := -gapFloor ((R : ℚ)-1) q S - 2*(e : ℚ)^2/((R : ℚ)+2)*(1-1/(q : ℚ))
    0 < u → 1 / ((4*q*R*(R+1)*(R+2) : ℤ) : ℚ) ≤ u := by
  dsimp only
  intro hp
  have hf := floor_scale (R-1) q S (by push_cast; linarith) hq
  push_cast at hf
  rw [sub_add_cancel,show (R : ℚ)-1+2=R+1 by ring] at hf
  apply lower_of_integral _ _ (-(R+2)*floorNum (R-1) q S - 8*e^2*(q-1)*R*(R+1)) _ _ hp
  · push_cast
    positivity
  · push_cast
    have h0 : 0 < (q : ℚ) := by linarith
    have h2 : 0 < (R : ℚ)+2 := by linarith
    rw [← hf]
    field_simp
    ring

def medianRate (R q K D H : ℚ) : ℚ :=
  D*(5*q-R-2)/(5*q*(R+1)*(R+2))-K/(H*(H-1))-(R+q+2)/((R+1)*(R+2))

theorem median_unit (R q K D H : ℤ) (hR : 1 ≤ (R : ℚ)) (hq : 1 ≤ (q : ℚ))
    (hH : 2 ≤ (H : ℚ)) (hp : 0 < medianRate R q K D H) :
    1 / ((5*q*(R+1)*(R+2)*H*(H-1) : ℤ) : ℚ) ≤ medianRate R q K D H := by
  apply lower_of_integral _ _ (D*(5*q-R-2)*H*(H-1)-5*q*(R+1)*(R+2)*K-
    5*q*(R+q+2)*H*(H-1)) _ _ hp
  · push_cast
    have hx : 0 < (H : ℚ)-1 := by linarith
    positivity
  · unfold medianRate
    push_cast
    have h0 : 0 < (q : ℚ) := by linarith
    have h1 : 0 < (R : ℚ)+1 := by linarith
    have h2 : 0 < (R : ℚ)+2 := by linarith
    have h3 : 0 < (H : ℚ) := by linarith
    have h4 : 0 < (H : ℚ)-1 := by linarith
    field_simp

theorem rough_unit (R q h G d : ℤ) (hR : 1 ≤ (R : ℚ)) (hq : 2 ≤ (q : ℚ))
    (hG : 1 ≤ (G : ℚ)) (hp : 0 < roughBound R q h G d) :
    1 / ((12*R*q^2*(q-1)*(R+1)*(R+1+G) : ℤ) : ℚ) ≤ roughBound R q h G d := by
  let Q : ℤ := R+1
  let H : ℤ := Q+G
  let Z : ℤ := max (d-q*G) 0
  have h0 : 0 < (R : ℚ) := by linarith
  have h1 : 0 < (q : ℚ) := by linarith
  have h2 : 0 < (q : ℚ)-1 := by linarith
  have h3 : 0 < (R : ℚ)+1 := by linarith
  have h4 : 0 < (R : ℚ)+1+G := by linarith
  apply lower_of_integral _ _
    (12*R*q^2*(q-1)*Q*G*(G-1) - 12*(R-3*q)*h*G*q*(q-1)*Q*H -
      6*R*q*h*G*(G+1)*Q*H - 16*R*q^2*(q-1)*H^2 + 3*R*(q-1)*Q^2*(2*h+2*G+1)*Z) _ _ hp
  · push_cast
    positivity
  · dsimp only [Q,H,Z,roughBound]
    push_cast
    field_simp
    ring

def pineappleDenom (t r : ℤ) : ℤ := (r+1)*(2*t+r*(r-1))

private def pineNum (t r : ℤ) : ℤ :=
  (t-3)*pineappleDenom t r + 2*(2*t+r*(r-1)) + t*(2*r+1)*(r+1)

private theorem pine_scale (t r : ℤ) (ht : 1 ≤ (t : ℚ)) (hr : 2 ≤ (r : ℚ)) :
    (pineappleDenom t r : ℚ)*pineappleK t r = pineNum t r := by
  unfold pineNum pineappleDenom pineappleK
  push_cast
  have h1 : 0 < (r : ℚ)-1 := by linarith
  have h2 : 0 < (r : ℚ)+1 := by linarith
  have h3 : 0 < 2*(t : ℚ)+r*(r-1) := by positivity
  field_simp

theorem pineapple_unit (t r u : ℤ) (ht : 1 ≤ (t : ℚ)) (hr : 2 ≤ (r : ℚ))
    (hu : 2 ≤ (u : ℚ)) (hp : 0 < pineappleK t u - pineappleK t r) :
    1 / ((pineappleDenom t r * pineappleDenom t u : ℤ) : ℚ) ≤ pineappleK t u - pineappleK t r := by
  apply lower_of_integral _ _ (pineappleDenom t r * pineNum t u - pineappleDenom t u * pineNum t r) _ _ hp
  · unfold pineappleDenom
    push_cast
    have h1 : 0 < (r : ℚ)-1 := by linarith
    have h2 : 0 < (u : ℚ)-1 := by linarith
    positivity
  · push_cast
    rw [← pine_scale _ _ ht hr, ← pine_scale _ _ ht hu]
    ring

theorem short_unit (m b E S : ℤ) (hm : 2 ≤ (m : ℚ)) (hb : 1 ≤ (b : ℚ))
    (hv : (S : ℚ) = ((m : ℚ)+1)*(m+2)/2 + b*m + E) (hp : 0 < shortBound m b E) :
    1 / ((4*(m-1)*m*(m+1)*(m+2)*(b+2+m) : ℤ) : ℚ) ≤ shortBound m b E := by
  let j := b+2
  let A := m*(m-3)*(m-1)*(m+1)+4*(2*(S-j)-m*(m+1))
  let B := (m+1)*(m-2)*m*(m+2)+4*(2*S-(m+1)*(m+2))
  let C := 2*E*(S-E)-S*m*(m-1)
  apply lower_of_integral _ _
    (S*A*m*(m+2)*(j+m)-(S-j)*(B*(m-1)*(m+1)*(j+m)+4*(m+1)*(m+2)*C)-
      8*j*E^2*(m-2)*m*(m+1)*(m+2)) _ _ hp
  · push_cast
    have h1 : 0 < (m : ℚ)-1 := by linarith
    positivity
  · unfold shortBound
    dsimp only
    rw [← hv]
    dsimp only [A,B,C,j,headTerm,suffixHead]
    push_cast
    have h1 : 0 < (m : ℚ)-1 := by linarith
    have h2 : 0 < (m : ℚ)+1 := by linarith
    have h3 : 0 < (m : ℚ)+2 := by linarith
    have h4 : 0 < (b : ℚ)+2+m := by linarith
    have h5 : 0 < (m : ℚ) := by linarith
    rw [show 1+((m : ℚ)-1)=m by ring, show 1+(m : ℚ)+1=m+2 by ring]
    field_simp
    ring

#print axioms first_gap_unit
#print axioms pineapple_unit
#print axioms head_unit
#print axioms short_unit
#print axioms median_unit

#print axioms rough_unit

end ThreeProblems.KProof.Greedy

