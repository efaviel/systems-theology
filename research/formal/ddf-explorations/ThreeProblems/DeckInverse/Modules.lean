import Mathlib.Data.Set.Basic
import Mathlib.Tactic

/-! In a comparability graph a module becomes an order module after
adjoining all outside points that lie between two of its members. -/
namespace DeckInverse

variable {α : Type*}

def betweenClosure (r : α → α → Prop) (R : Set α) : Set α :=
  {y | y∈R ∨ ((∃ a∈R, r a y) ∧ (∃ b∈R, r y b))}

theorem module_absorption (r : α → α → Prop) (R : Set α)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (modR : ∀ z∉R, (∀ y∈R, r z y ∨ r y z) ∨ (∀ y∈R, ¬ r z y ∧ ¬ r y z)) :
    R ⊆ betweenClosure r R ∧
    (∀ z∉betweenClosure r R, (∀ y∈betweenClosure r R, r z y) ∨
      (∀ y∈betweenClosure r R, r y z) ∨ (∀ y∈betweenClosure r R, ¬ r z y ∧ ¬ r y z)) ∧
    (∀ z∉R, (∀ y∈R, ¬ r z y ∧ ¬ r y z) → z∉betweenClosure r R) := by
  classical
  refine ⟨fun _ hy => Or.inl hy,?_,?_⟩
  · intro z out
    have zr : z∉R := fun h => out (Or.inl h)
    rcases modR z zr with linked | none
    · by_cases before : ∃ x∈R,r z x
      · have lower (y : α) (hy : y∈R) : r z y :=
          (linked y hy).resolve_right (fun bad => out (Or.inr ⟨⟨y,hy,bad⟩,before⟩))
        left
        intro y hy
        rcases hy with h | ⟨⟨w,hw,wy⟩,_⟩
        · exact lower _ h
        · exact trans (lower _ hw) wy
      · have upper (y : α) (hy : y∈R) : r y z :=
          (linked y hy).resolve_left (fun bad => before ⟨y,hy,bad⟩)
        right; left
        intro y hy
        rcases hy with h | ⟨_,⟨w,hw,yw⟩⟩
        · exact upper _ h
        · exact trans yw (upper _ hw)
    · right; right
      intro y hy
      rcases hy with h | ⟨⟨a,ha,ay⟩,⟨b,hb,yb⟩⟩
      · exact none _ h
      · exact ⟨fun zy => (none _ hb).1 (trans zy yb),fun yz => (none _ ha).2 (trans ay yz)⟩
  · intro z out no hz
    rcases hz with h | ⟨⟨a,ha,az⟩,_⟩
    · exact out h
    · exact (no _ ha).2 az

end DeckInverse

#print axioms DeckInverse.module_absorption

