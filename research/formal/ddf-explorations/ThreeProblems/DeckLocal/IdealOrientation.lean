import DeckLocal.IdealCapacity
import DeckLocal.IdealExchange

/-! When both target degrees tie, exchanging the two whole columns
preserves the indexed degrees and gives an isomorphic target relation. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type} [Fintype α] {a b c d : α}

theorem same_target_rows (P : BoundedCausalSet α) [DecidableRel P.before]
    (sq : Crossing P.before a b c d) (comp : ComparableOutside P.before c d)
    (eqn : outDeg P.before c=outDeg P.before d) (z : α) : P.before c z ↔ P.before d z := by
  classical
  by_cases incl : ∀ y, P.before c y → P.before d y
  · exact equal_pred_of_sub incl eqn z
  push Not at incl
  obtain ⟨y,cy,dy⟩ := incl
  have yc : y≠c := fun e => P.irrefl c (e ▸ cy)
  have yd : y≠d := fun e => (sq.target_apart P).1 (e ▸ cy)
  apply (equal_pred_of_sub (p := P.before d) (q := P.before c) ?_ eqn.symm z).symm
  intro x dx
  rcases comp y yc yd x with lo | hi
  · exact (dy (lo d dx)).elim
  · exact hi c cy

theorem TwoColumns.iso_of_kept {s : α → α → Prop} [DecidableRel s]
    (P : BoundedCausalSet α) [DecidableRel P.before] (h : TwoColumns P.before s c d)
    (sq : Crossing P.before a b c d) (comp : ComparableOutside P.before c d)
    (outEq : outDeg P.before c=outDeg P.before d) (inEq : inDeg P.before c=inDeg P.before d)
    (matched : (kept P.before s c d).val.map (inDeg P.before) =
      (kept P.before s d c).val.map (inDeg P.before)) : Nonempty (P.before ≃r s) := by
  classical
  obtain ⟨cd,dc⟩ := sq.target_apart P
  have same {x : α} (xc : ¬P.before x c) (xd : ¬P.before x d) (z : α) : s x z ↔ P.before x z := by
    have places := h.places x
    have nc : ¬s x c := by intro sc; simp [mark,xc,xd,sc] at places; omega
    have neg : x∉lost P.before s c := fun g => xc (mem_lost.mp g).1
    have pos : x∉lost s P.before c := fun g => nc (mem_lost.mp g).1
    exact (h.agree_outside_loss neg pos z).symm
  have twin (z : α) : s c z ↔ s d z :=
    (same (P.irrefl c) cd z).trans ((same_target_rows P sq comp outEq z).trans (same dc (P.irrefl d) z).symm)
  let e := Equiv.swap c d
  let t := fun x y => s x (e y)
  let _ : DecidableRel t := fun x y => inferInstanceAs (Decidable (s x (e y)))
  have iso : t ≃r s := by
    refine ⟨e,fun {x y} => ?_⟩
    change s (e x) (e y) ↔ s x (e y)
    by_cases xc : x=c
    · subst x
      rw [show e c=d from Equiv.swap_apply_left _ _]
      exact (twin _).symm
    by_cases xd : x=d
    · subst x
      rw [show e d=c from Equiv.swap_apply_right _ _]
      exact twin _
    rw [show e x=x from Equiv.swap_apply_of_ne_of_ne xc xd]
  have row (x : α) : outDeg t x=outDeg s x := by
    have g := Fintype.sum_equiv e (fun y => mark (s x (e y))) (fun y => mark (s x y)) (fun _ => rfl)
    simpa [mark,t,outDeg] using g
  have data : TwoColumns P.before t c d := by
    refine ⟨h.distinct,fun x => (h.outgoing x).trans (row x).symm,?_,?_⟩
    · intro x
      change inDeg P.before x=inDeg s (e x)
      by_cases xc : x=c
      · subst x
        exact (show e c = d from Equiv.swap_apply_left _ _) ▸ inEq.trans (h.incoming d)
      by_cases xd : x=d
      · subst x
        exact (show e d = c from Equiv.swap_apply_right _ _) ▸ inEq.symm.trans (h.incoming c)
      rw [show e x=x from Equiv.swap_apply_of_ne_of_ne xc xd]
      exact h.incoming x
    · intro x y yc yd
      change P.before x y ↔ s x (e y)
      rw [show e y=y from Equiv.swap_apply_of_ne_of_ne yc yd]
      exact h.away x y yc yd
  have ls : lost P.before t c=kept P.before s c d := by
    ext x
    simp only [mem_lost,mem_kept,t,e,Equiv.swap_apply_left]
    have cells := h.places x
    by_cases rc : P.before x c <;> by_cases rd : P.before x d <;>
      by_cases sc : s x c <;> by_cases sd : s x d <;> simp_all [mark]
  have rs : lost t P.before c=kept P.before s d c := by
    ext x
    simp only [mem_lost,mem_kept,t,e,Equiv.swap_apply_left]
    have cells := h.places x
    by_cases rc : P.before x c <;> by_cases rd : P.before x d <;>
      by_cases sc : s x c <;> by_cases sd : s x d <;> simp_all [mark]
  obtain ⟨f⟩ := data.iso_of_matched P.toCausalSet comp (by rw [ls,rs]; exact matched)
  exact ⟨f.trans iso⟩

#print axioms TwoColumns.iso_of_kept

end DeckLocal.Ideal

