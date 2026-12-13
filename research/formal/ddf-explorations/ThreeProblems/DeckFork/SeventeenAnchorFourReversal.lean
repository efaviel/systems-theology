import Mathlib.Tactic

/-! A reversing permutation of a strict four-point order has square acting
within the twin classes. This small group fact permits independent
adjustments of the two attachment profiles on four fixed points. -/

namespace DeckFork.SeventeenAnchor.FourReversal

def SameRows {V : Type} (r : V→V→Prop) (x y : V) := ∀ z,(r x z ↔ r y z) ∧ (r z x ↔ r z y)

/-- The alternatives concern only permutations of a four-element set. -/
private theorem routes : ∀ p : Fin 4 → Fin 4,(∀ x y,p x=p y → x=y) →
    (∀ u,p (p (p u))=u) ∨ ((∀u,p (p (p (p u)))=u) ∧
      ∀x y,p (p x)=x ∨ y=x ∨ y=p (p x) ∨
        (p y=p (p x) ∧ p x=y) ∨ (p (p (p y))=p (p x) ∧ p (p (p x))=y)) := by
  decide +kernel

private theorem outward (r : Fin 4 → Fin 4 → Prop) (irr : ∀ x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (p : Equiv.Perm (Fin 4))
    (anti : ∀x y,r (p y) (p x) ↔ r x y) (x y : Fin 4) : r (p (p x)) y ↔ r x y := by
  have twice (a b) : r (p (p a)) (p (p b)) ↔ r a b := (anti _ _).trans (anti a b)
  have thrice (a b) : r (p (p (p b))) (p (p (p a))) ↔ r a b := (anti _ _).trans (twice a b)
  rcases routes p (fun _ _ h => p.injective h) with odd|⟨four,path⟩
  · have none (a b) : ¬r a b := by
      intro h
      have back := (thrice a b).2 h
      rw [odd,odd] at back
      exact irr a (tr h back)
    simp [none]
  · have blocked (a) : ¬r a (p (p a)) ∧ ¬r (p (p a)) a := by
      constructor
      · intro h
        have back := (twice a (p (p a))).2 h
        rw [four] at back
        exact irr a (tr h back)
      · intro h
        have back := (twice (p (p a)) a).2 h
        rw [four] at back
        exact irr a (tr back h)
    rcases path x y with hx|rfl|rfl|⟨hy,hx⟩|⟨hy,hx⟩
    · rw [hx]
    · simp [irr,(blocked y).2]
    · simp [irr,(blocked x).1]
    · simpa only [hy,hx] using anti x y
    · simpa only [hy,hx] using thrice x y

theorem square_twins (r : Fin 4 → Fin 4 → Prop) (irr : ∀ x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (p : Equiv.Perm (Fin 4))
    (anti : ∀x y,r (p y) (p x) ↔ r x y) (x : Fin 4) : SameRows r (p (p x)) x := by
  intro z
  exact ⟨outward r irr tr p anti x z,outward (fun i j => r j i) irr (fun h g => tr g h) p (fun i j => anti j i) x z⟩

#print axioms square_twins
end DeckFork.SeventeenAnchor.FourReversal

