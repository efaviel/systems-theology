import DeckLocal.SeventeenDisconnectedMoments
import DeckLocal.SeventeenDisconnectedPairs
import DeckLocal.SeventeenDisconnectedBudget

/-! Lines through the two endpoint colors of an isolated chain. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound

def direction (t : ℕ) (x : Color) : Option ℚ :=
  if x.2=0 then none else some (((x.1:ℚ)-t)/x.2)

def through (p q : Color) : Line :=
  ⟨(p.1:ℤ)*q.2-(q.1:ℤ)*p.2,(p.2:ℤ)-q.2,(q.1:ℤ)-p.1⟩

theorem through_left (p q : Color) : (through p q).eval p=0 := by
  dsimp [through,Line.eval]
  ring

theorem through_right (p q : Color) : (through p q).eval q=0 := by
  dsimp [through,Line.eval]
  ring

private theorem through_live {t : ℕ} {p q : Color} (hp : p≠(t,0)) (hq : q≠(t,0))
    (hd : direction t p≠direction t q) : (through p q).eval (t,0)≠0 := by
  intro zero
  have z : ((p.1:ℚ)-t)*q.2=((q.1:ℚ)-t)*p.2 := by
    exact_mod_cast (show ((p.1:ℤ)-t)*q.2=((q.1:ℤ)-t)*p.2 by
      dsimp [through,Line.eval] at zero
      linarith)
  apply hd
  by_cases P : p.2=0 <;> by_cases Q : q.2=0
  · simp [direction,P,Q]
  · have np : (p.1:ℚ)≠t := by exact_mod_cast (fun e => hp (Prod.ext e P) : p.1≠t)
    simp [P] at z
    exact False.elim (z.elim (sub_ne_zero.mpr np) Q)
  · have nq : (q.1:ℚ)≠t := by exact_mod_cast (fun e => hq (Prod.ext e Q) : q.1≠t)
    simp [Q] at z
    exact False.elim (z.elim (sub_ne_zero.mpr nq) P)
  · simp only [direction,P,Q,ite_false,Option.some.injEq]
    exact (div_eq_div_iff (by exact_mod_cast P : (p.2:ℚ)≠0)
      (by exact_mod_cast Q : (q.2:ℚ)≠0)).mpr z

theorem line_cover (S : Finset Color) (t d : ℕ) (no : (t,0)∉S) (total : S.card≤2*d)
    (bnd : ∀ g,(group S (direction t) g).card≤d) :
    ∃ L : List Line,L.length≤d ∧ value L (t,0)≠0 ∧ ∀ z∈S,value L z=0 := by
  have one (x : Color) (hx : x∈S) : ∃ f : Line,f.eval (t,0)≠0 ∧ f.eval x=0 := by
    by_cases h : x.1=t
    · have ne : x.2≠0 := fun hz => no ((show x=(t,0) from Prod.ext h hz) ▸ hx)
      exact ⟨⟨-(x.2:ℤ),0,1⟩,by simpa [Line.eval] using ne,by simp [Line.eval]⟩
    · exact ⟨⟨-(x.1:ℤ),1,0⟩,by simp [Line.eval]; omega,by simp [Line.eval]⟩
  obtain ⟨L,le,good,cover⟩ := pair_cover S (direction t) (fun (f : Line) x => f.eval x=0)
    (fun f => f.eval (t,0)≠0) one (fun x hx y hy ne =>
    ⟨through x y,through_live (fun e => no (e ▸ hx)) (fun e => no (e ▸ hy)) ne,through_left ..,through_right ..⟩)
    d total bnd
  refine ⟨L,le,?_,?_⟩
  · exact List.prod_ne_zero (by simpa [List.mem_map] using fun z hz => good z hz)
  · intro z hz
    obtain ⟨f,hf,h⟩ := cover z hz
    exact List.prod_eq_zero (List.mem_map.mpr ⟨f,hf,h⟩)

theorem direction_pair_injective {t : ℕ} (ht : 0<t) {x y : Color} (xx : 0<x.1) (xy : 0<x.2)
    (yx : 0<y.1) (yy : 0<y.2) (baseline : x.1+x.2≠t)
    (one : direction t x=direction t y) (two : direction t x.swap=direction t y.swap) : x=y := by
  have d {p q : Color} (p0 : 0<p.2) (q0 : 0<q.2) (same : direction t p=direction t q) :
      ((p.1:ℚ)-t)*q.2=((q.1:ℚ)-t)*p.2 := by
    simp only [direction,p0.ne',q0.ne',ite_false,Option.some.injEq] at same
    exact (div_eq_div_iff (by exact_mod_cast p0.ne' : (p.2:ℚ)≠0)
      (by exact_mod_cast q0.ne' : (q.2:ℚ)≠0)).mp same
  have ha := d xy yy one
  have hb := d xx yx two
  change ((x.2:ℚ)-t)*y.1=((y.2:ℚ)-t)*x.1 at hb
  have cancel : (t:ℚ)*((x.1:ℚ)+x.2-y.1-y.2)=0 := by linear_combination ha+hb
  have s := (mul_eq_zero.mp cancel).resolve_left (by exact_mod_cast ht.ne')
  have v : ((x.1:ℚ)+x.2-t)*((x.1:ℚ)-y.1)=0 := by linear_combination ha+((x.1:ℚ)-t)*s
  have c := (mul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr (by exact_mod_cast baseline))
  have xe : (x.1:ℚ)=y.1 := sub_eq_zero.mp c
  exact Prod.ext (by exact_mod_cast xe) (by exact_mod_cast (show (x.2:ℚ)=y.2 by linarith))

#print axioms line_cover
#print axioms direction_pair_injective

end DeckLocal.Seventeen
