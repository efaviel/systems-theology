import DeckFork.SeventeenAnchorFlags
import DeckLocal.ComponentsConnected

/-! A connected fifteen-point directed order with no fixed vertex. Each of
the three ranks is a pentagon. Successors in the next rank have equal or
next cyclic index. -/

namespace DeckFork.SeventeenAnchor.Pentagon
open DeckLocal.Overlaps

def rank (x : Fin 15) : ℕ := x.val / 5
def index (x : Fin 15) : ℕ := x.val % 5
def R (x y : Fin 15) : Prop :=
  rank x < rank y ∧ (index y+5-index x)%5 ≤ rank y-rank x

instance : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem no_loops : ∀ x,¬R x x := by decide +kernel
theorem transitive : ∀ x y z,R x y → R y z → R x z := by decide +kernel

/-- No two vertices have the same incoming and outgoing comparison rows. -/
theorem twin_free : ∀ x y : Fin 15,(∀ z,R x z ↔ R y z) → (∀ z,R z x ↔ R z y) → x=y := by
  decide +kernel

private def step (x y : Fin 15) := x=y ∨ R x y ∨ R y x
private instance : DecidableRel step := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem connected : DeckLocal.Components.Connected R := by
  have routes : ∀ y : Fin 15,∃ z w,step 0 z ∧ step z w ∧ step w y := by decide +kernel
  have link {x y : Fin 15} (h : step x y) : Relation.EqvGen R x y := by
    rcases h with rfl|h|h
    · exact .refl _
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)
  have root (x : Fin 15) : Relation.EqvGen R 0 x := by
    obtain ⟨z,w,h,g,f⟩ := routes x
    exact .trans _ _ _ (link h) (.trans _ _ _ (link g) (link f))
  exact ⟨⟨0⟩,fun x y => .trans _ _ _ (.symm _ _ (root x)) (root y)⟩

def action (flip : Bool) (g : Fin 5) (x : Fin 15) : Fin 15 :=
  Fin.ofNat 15 (5*rank x + (if flip then g.val+rank x+5-index x else g.val+index x)%5)

private theorem action_injective : ∀ b g x y,action b g x=action b g y → x=y := by decide +kernel
private theorem action_relation : ∀ b g x y,R (action b g x) (action b g y) ↔ R x y := by decide +kernel

noncomputable def motion (b : Bool) (g : Fin 5) : R ≃r R where
  toEquiv := Equiv.ofBijective (action b g) (Finite.injective_iff_bijective.1 (action_injective b g))
  map_rel_iff' := action_relation b g _ _

@[simp] theorem motion_apply (b : Bool) (g : Fin 5) (x : Fin 15) : motion b g x=action b g x := rfl

theorem no_fixed : ∀ x : Fin 15, action false 1 x≠x := by decide +kernel

/-- Any nonempty named template has either zero or multiple occurrences. -/
theorem no_unique_named {M : Type} [Nonempty M] (H : M → M → Bool) (a : M → Fin 15) :
    ¬(∀ z,IsCopy H R z ↔ z=a) := by
  intro h
  have hc := (h a).2 rfl
  have e := (h _).1 (map_copy (motion false 1) hc)
  obtain ⟨i⟩ := ‹Nonempty M›
  exact no_fixed (a i) (congrFun e i)

def anchor : Fin 5 → Fin 15 := ![0,5,6,11,1]
def H (i j : Fin 5) : Bool := decide (R (anchor i) (anchor j))

theorem anchor_copy : IsCopy H R anchor := by
  refine ⟨?_,fun _ _ => rfl⟩
  intro i j h
  exact (show ∀ i j,anchor i=anchor j → i=j by decide +kernel) _ _ h

private def mode (u v : Fin 15) := decide (index u ≠ index v)
private def prime (u : Fin 15) := Fin.ofNat 5 (index u)

/-- Every directed diamond has one of ten specified orientations. -/
private theorem diamond : ∀ u v w t : Fin 15,R u v → R u w → R v t → R w t → v≠w →
    let f := action (mode u v) (prime u)
    f 0=u ∧ f 5=v ∧ f 6=w ∧ f 11=t := by
  decide +kernel

private theorem extensionVertex : ∀ x : Fin 15,R x 6 → ¬R x 5 → x=1 := by decide +kernel

theorem anchor_orbit (z : Fin 5 → Fin 15) (hz : IsCopy H R z) : ∃ e : R ≃r R,z=e ∘ anchor := by
  have rel (i j : Fin 5) : R (z i) (z j) ↔ R (anchor i) (anchor j) :=
    decide_eq_decide.1 (hz.2 i j)
  have uv := (rel 0 1).2 (by decide +kernel)
  have uw := (rel 0 2).2 (by decide +kernel)
  have vt := (rel 1 3).2 (by decide +kernel)
  have wt := (rel 2 3).2 (by decide +kernel)
  obtain ⟨hu,hv,hw,ht⟩ := diamond _ _ _ _ uv uw vt wt (fun eq => (by decide : (1:Fin 5)≠2) (hz.1 eq))
  let e := motion (mode (z 0) (z 1)) (prime (z 0))
  have he0 : e 0=z 0 := hu
  have he1 : e 5=z 1 := hv
  have he2 : e 6=z 2 := hw
  have he3 : e 11=z 3 := ht
  have plus : R (e.symm (z 4)) 6 := by
    apply e.map_rel_iff.1
    simpa only [RelIso.apply_symm_apply,he2] using (rel 4 2).2 (by decide +kernel)
  have minus : ¬R (e.symm (z 4)) 5 := by
    intro bad
    have h := e.map_rel_iff.2 bad
    rw [RelIso.apply_symm_apply,he1] at h
    exact (by decide +kernel : ¬R (anchor 4) (anchor 1)) ((rel 4 1).1 h)
  have he4 : e 1=z 4 := (congrArg e (extensionVertex _ plus minus)).symm.trans (e.apply_symm_apply _)
  refine ⟨e,?_⟩
  funext i
  fin_cases i
  · exact he0.symm
  · exact he1.symm
  · exact he2.symm
  · exact he3.symm
  · exact he4.symm

#print axioms no_unique_named
#print axioms anchor_orbit
#print axioms connected
#print axioms twin_free
end DeckFork.SeventeenAnchor.Pentagon

