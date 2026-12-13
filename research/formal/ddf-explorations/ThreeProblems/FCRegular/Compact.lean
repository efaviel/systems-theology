import FCRegular.Regular

/-!
# Sparse checks for triangle-free witness edges

A color row can store either its allowed neighbors or a list of forbidden
neighbors. The empty forbidden list accepts every color. Two allowed lists
separate when disjoint. An allowed list and a forbidden list separate when
the first is contained in the second.
-/

namespace ThreeProblems.FCRegular.Compact

open ThreeProblems.FCSearch

inductive Adjacency where
  | allow (neighbors : Finset ℕ)
  | forbid (neighbors : Finset ℕ)

def Adjacency.accept (s : Adjacency) (t : ℕ) : Prop :=
  match s with
  | .allow ns => t ∈ ns
  | .forbid ns => t ∉ ns

def separates (a b : Adjacency) : Prop :=
  match a,b with
  | .allow s,.allow t => Disjoint s t
  | .allow s,.forbid t => s ⊆ t
  | .forbid s,.allow t => t ⊆ s
  | .forbid _,.forbid _ => False

theorem separates_sound {a b : Adjacency} (h : separates a b) (t : ℕ) :
    a.accept t → ¬b.accept t := by
  cases a with
  | allow s =>
    cases b with
    | allow u => exact fun hs hu => Finset.disjoint_left.mp h hs hu
    | forbid u => exact fun hs hu => hu (h hs)
  | forbid s =>
    cases b with
    | allow u => exact fun hs hu => hs (h hu)
    | forbid u => exact h.elim

def chart (ch : TriangleChart) (table : ℕ → ℕ → Adjacency) : TriangleChart :=
  { ch with arc := fun k a b => (table k a).accept b }

theorem admitted (ch : TriangleChart) (table : ℕ → ℕ → Adjacency)
    (B : Blocks 9) (k : ℕ)
    (edges : ∀ l ≤ k, ∀ i j : Fin 9, i ≠ j →
      (table l (ch.rooted B i j)).accept (ch.rooted B j i))
    (removed : ∃ i j : Fin 9, i ≠ j ∧
      separates (table k (ch.rooted B i j)) (table k (ch.rooted B j i))) :
    (chart ch table).Admitted B k := by
  obtain ⟨i,j,ne,h⟩ := removed
  exact ⟨edges,i,j,ne,separates_sound h⟩

#print axioms admitted

end ThreeProblems.FCRegular.Compact
