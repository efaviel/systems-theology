import DeckLocal.FiberCommon
import DeckLocal.CardCount

/-! Ordinary directed deck obstruction, including the two global bounds. -/
namespace DeckLocal.Fiber

open scoped Classical
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def reindex {α β : Type} (e : α ≃ β) (r : Rel α) : Rel β :=
  fun x y => r (e.symm x) (e.symm y)

def reindexIso {α β : Type} (e : α ≃ β) (r : Rel α) : reindex e r ≃r r :=
  { toEquiv := e.symm, map_rel_iff' := Iff.rfl }

/-- The production ordinary k-deck determines the counts used in the cut formulas. -/
theorem through_of_sameDeck {α β : Type} [Fintype α] [Fintype β]
    {n k : ℕ} (ea : α ≃ Fin n) (eb : β ≃ Fin n) (a : Rel α) (b : Rel β)
    (h : SameDeck (reindex ea a) (reindex eb b) k) (hkn : k ≤ n) : Through a b k := by
  intro θ _ hθ t
  rw [← count_iso_target t (reindexIso ea a), ← count_iso_target t (reindexIso eb b)]
  exact congrArg (fun z : ℕ => (z : ℤ)) (DeckLocal.patternCount_eq h hkn t hθ)

def joinCongr {α β γ η : Type} (cross : Prop) {a : Rel α} {b : Rel β}
    {c : Rel γ} {d : Rel η} (f : a ≃r c) (g : b ≃r d) :
    join cross a b ≃r join cross c d where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact f.map_rel_iff
    · exact Iff.rfl
    · exact Iff.rfl
    · exact g.map_rel_iff

def disjointComm {α β : Type} (a : Rel α) (b : Rel β) : join False a b ≃r join False b a where
  toEquiv := Equiv.sumComm _ _
  map_rel_iff' := by rintro (x | x) (y | y) <;> exact Iff.rfl

abbrev tip : Rel Unit := fun _ _ => False
abbrev bounded {α : Type} (a : Rel α) := join True tip (join True a tip)

def boundedCongr {α β : Type} {a : Rel α} {b : Rel β} (f : a ≃r b) :
    bounded a ≃r bounded b := joinCongr True (RelIso.refl _) (joinCongr True f (RelIso.refl _))

theorem through_bounded {α β : Type} [Fintype α] [Fintype β] (a : Rel α) (b : Rel β) (k : ℕ) :
    Through (bounded a) (bounded b) k ↔ Through a b k :=
  (through_common_left True _ _ _ _).trans (through_common_right True _ _ _ _)

/-- A four-block exchange of nonempty finite strict orders sharing the ordinary
k-deck and giving nonisomorphic bounded orders has at least 2k+4 events. -/
theorem bounded_rectangle_size {α β γ η : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty η] {n k : ℕ}
    (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel η)
    (ha : ∀ i, ¬a i i) (hb : ∀ i, ¬b i i) (hc : ∀ i, ¬c i i) (hd : ∀ i, ¬d i i)
    (e : (Unit ⊕ (((α ⊕ β) ⊕ (γ ⊕ η)) ⊕ Unit)) ≃ Fin n)
    (f : (Unit ⊕ (((α ⊕ η) ⊕ (γ ⊕ β)) ⊕ Unit)) ≃ Fin n)
    (hne : ¬Nonempty (bounded (rectangle a b c d) ≃r bounded (rectangle a d c b)))
    (hdeck : SameDeck (reindex e (bounded (rectangle a b c d)))
      (reindex f (bounded (rectangle a d c b))) k) (hkn : k ≤ n) : 2*k+4 ≤ n := by
  have ac : ¬Nonempty (a ≃r c) := by
    rintro ⟨i⟩
    apply hne
    exact ⟨boundedCongr ((joinCongr False (joinCongr True i (RelIso.refl b))
      (joinCongr True i.symm (RelIso.refl d))).trans (disjointComm _ _))⟩
  have bd : ¬Nonempty (b ≃r d) := by
    rintro ⟨i⟩
    exact hne ⟨boundedCongr (joinCongr False (joinCongr True (RelIso.refl a) i)
      (joinCongr True (RelIso.refl c) i.symm))⟩
  have sep := rectangle_size k a b c d ha hb hc hd ac bd
    ((through_bounded _ _ _).mp (through_of_sameDeck e f _ _ hdeck hkn))
  have size := Fintype.card_congr e
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin] at size
  omega

#print axioms through_of_sameDeck
#print axioms bounded_rectangle_size

end DeckLocal.Fiber

