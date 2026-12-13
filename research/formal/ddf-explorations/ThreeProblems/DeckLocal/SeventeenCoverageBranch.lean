import DeckLocal.CardCount
import DeckLocal.ComponentsCancel
import Mathlib.Data.Fin.Tuple.Reflection

/-! Four-point detection of branching in an undirected Hasse diagram. -/

namespace DeckLocal.SeventeenCoverage

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α β : Type} {r : α → α → Prop} {s : β → β → Prop}

def Adjacent (r : α → α → Prop) (x y : α) : Prop := r x y ∨ r y x

def Between (r : α → α → Prop) (x y z : α) : Prop :=
  (r x y ∧ r y z) ∨ (r z y ∧ r y x)

def OnOneArm (r : α → α → Prop) (x a b : α) : Prop :=
  a=b ∨ Between r x a b ∨ Between r x b a

def HasseEdge (r : α → α → Prop) (x y : α) : Prop :=
  Adjacent r x y ∧ ∀ z,¬Between r x z y

def StarFree (r : α → α → Prop) : Prop :=
  ∀ x a b c,Adjacent r x a → Adjacent r x b → Adjacent r x c →
    OnOneArm r x a b ∨ OnOneArm r x a c ∨ OnOneArm r x b c

/-- A geometric description valid at every point of an oriented path or cycle.
On either arm any two comparable-to-the-root points lie along one directed chain. -/
def TwoArms (r : α → α → Prop) : Prop :=
  ∀ x,∃ side : α → Bool,∀ a b,Adjacent r x a → Adjacent r x b → side a=side b → OnOneArm r x a b

theorem TwoArms.starFree (h : TwoArms r) : StarFree r := by
  intro x a b c ha hb hc
  obtain ⟨t,linear⟩ := h x
  by_cases ab : t a=t b
  · exact Or.inl (linear a b ha hb ab)
  by_cases ac : t a=t c
  · exact Or.inr (Or.inl (linear a c ha hc ac))
  have bc : t b=t c := by cases p : t a <;> cases q : t b <;> cases u : t c <;> simp_all
  exact Or.inr (Or.inr (linear b c hb hc bc))

theorem arm_map (f : r ↪r s) (x a b : α) :
    OnOneArm s (f x) (f a) (f b) ↔ OnOneArm r x a b := by
  simp [OnOneArm,Between,f.map_rel_iff]

/-- The prohibition transfers between arbitrary finite carriers by four-point
induced embeddings. It does not require a prior degree bound on the target. -/
theorem starFree_transfer {k : ℕ} [Finite α] [Finite β]
    (counts : Components.CountsThrough k r s) (budget : 4≤k)
    (irr : ∀ x,¬s x x) (free : StarFree r) : StarFree s := by
  classical
  intro x a b c ha hb hc
  by_contra! fail
  have neq (z : β) (hz : Adjacent s x z) : x≠z := by
    rintro rfl
    exact hz.elim (irr x) (irr x)
  have xa := neq a ha
  have xb := neq b hb
  have xc := neq c hc
  have ab : a≠b := fun e => fail.1 (Or.inl e)
  have ac : a≠c := fun e => fail.2.1 (Or.inl e)
  have bc : b≠c := fun e => fail.2.2 (Or.inl e)
  let g : Fin 4 → β := ![x,a,b,c]
  let p (i j : Fin 4) := s (g i) (g j)
  have inject : Function.Injective g := by
    intro i j eqn
    fin_cases i <;> fin_cases j <;> simp_all [g,Ne.symm]
  let e : p ↪r s := ⟨⟨g,inject⟩,Iff.rfl⟩
  have npos : 0<Nat.card (p ↪r r) := by
    rw [counts _ p (by simpa using budget)]
    exact Nat.card_pos_iff.mpr ⟨⟨e⟩,inferInstance⟩
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp npos).1
  have cmp (i : Fin 4) (hi : Adjacent p 0 i) : Adjacent r (f 0) (f i) :=
    hi.elim (fun h => Or.inl (f.map_rel_iff.mpr h)) (fun h => Or.inr (f.map_rel_iff.mpr h))
  rcases free (f 0) (f 1) (f 2) (f 3) (cmp 1 ha) (cmp 2 hb) (cmp 3 hc) with first|second|third
  · exact fail.1 ((arm_map e 0 1 2).mpr ((arm_map f 0 1 2).mp first))
  · exact fail.2.1 ((arm_map e 0 1 3).mpr ((arm_map f 0 1 3).mp second))
  · exact fail.2.2 ((arm_map e 0 2 3).mpr ((arm_map f 0 2 3).mp third))

theorem starFree_of_deck {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (room : k≤n) (budget : 4≤k)
    (irr : ∀ x,¬s x x) (free : StarFree r) : StarFree s :=
  starFree_transfer (fun _ _ p hp => DeckLocal.patternCount_eq deck room p hp) budget irr free

noncomputable def neighbors [Fintype α] (r : α → α → Prop) (x : α) : Finset α :=
  by classical exact univ.filter (HasseEdge r x)

theorem hasse_degree_le_two [Fintype α] (h : StarFree r) (x : α) : (neighbors r x).card≤2 := by
  classical
  by_contra! big
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  have A : HasseEdge r x a := (mem_filter.mp ha).2
  have B : HasseEdge r x b := (mem_filter.mp hb).2
  have C : HasseEdge r x c := (mem_filter.mp hc).2
  have off {y z : α} (Y : HasseEdge r x y) (Z : HasseEdge r x z) (ne : y≠z) : ¬OnOneArm r x y z :=
    fun h => h.elim ne (fun w => w.elim (Z.2 y) (Y.2 z))
  exact (h x a b c A.1 B.1 C.1).elim (off A B ab) (fun w => w.elim (off A C ac) (off B C bc))

#print axioms starFree_transfer
#print axioms hasse_degree_le_two

end DeckLocal.SeventeenCoverage

