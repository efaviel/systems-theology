import DeckLocal.Components
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Logic.Relation

/-! Maximal comparability-connected suborders and their recognizable one-point extensions. -/

namespace DeckLocal.Components

open Relation
open scoped Classical

variable {A B C : Type}

/-- Equivalence closure of the directed comparisons is undirected connectivity. -/
def Connected (r : A → A → Prop) : Prop := Nonempty A ∧ ∀ x y, EqvGen r x y

/-- The largest connected induced suborder has fewer than k vertices. -/
def SmallComponents (r : A → A → Prop) (k : ℕ) : Prop :=
  ∀ S : Set A, Connected (restrict r S) → S.ncard < k

private theorem walk_map {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (pres : ∀ x y, r x y → s (f x) (f y))
    {x y : A} (h : EqvGen r x y) : EqvGen s (f x) (f y) := by
  induction h with
  | rel a b h => exact .rel _ _ (pres a b h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ hp hq => exact .trans _ _ _ hp hq

theorem connected_iso {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s)
    (h : Connected r) : Connected s := by
  refine ⟨h.1.map e,?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  exact walk_map e (fun _ _ => e.map_rel_iff.mpr) (h.2 x y)

theorem singleton_connected (r : A → A → Prop) (v : A) :
    Connected (restrict r ({v} : Set A)) := by
  refine ⟨⟨⟨v,rfl⟩⟩,?_⟩
  intro x y
  have eq : x=y := Subtype.ext (x.property.trans y.property.symm)
  exact eq ▸ EqvGen.refl x

theorem insert_connected {r : A → A → Prop} {S : Set A}
    (h : Connected (restrict r S)) {x y : A} (hx : x∈S)
    (adj : r x y ∨ r y x) : Connected (restrict r (insert y S)) := by
  let f : S → ↥(insert y S) := fun t => ⟨t.val,Set.mem_insert_of_mem _ t.property⟩
  let u : ↥(insert y S) := f ⟨x,hx⟩
  let v : ↥(insert y S) := ⟨y,Set.mem_insert _ _⟩
  have uv : EqvGen (restrict r (insert y S)) u v := by
    rcases adj with e|e
    · exact .rel _ _ e
    · exact .symm _ _ (.rel _ _ e)
  have root (z : ↥(insert y S)) : EqvGen (restrict r (insert y S)) u z := by
    rcases z.property with eq|hz
    · have he : z=v := Subtype.ext eq
      exact he ▸ uv
    · exact walk_map (r:=restrict r S) (s:=restrict r (insert y S)) f
        (fun _ _ e => e) (h.2 ⟨x,hx⟩ ⟨z.val,hz⟩)
  exact ⟨⟨u⟩,fun z w => .trans _ _ _ (.symm _ _ (root z)) (root w)⟩

noncomputable def imageIso {r : A → A → Prop} {s : B → B → Prop} (e : r ↪r s) :
    r ≃r restrict s (Set.range e) :=
  ⟨Equiv.ofInjective e e.injective,e.map_rel_iff⟩

def inclusion (r : A → A → Prop) (S : Set A) : restrict r S ↪r r :=
  ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩

/-- The hypothesis quantifies over all connected induced subsets of just
the first relation. It imposes no restriction on another host. -/
theorem exists_largest [Finite A] [Nonempty A] (r : A → A → Prop) :
    ∃ S : Set A, Connected (restrict r S) ∧
      ∀ U : Set A, Connected (restrict r U) → U.ncard ≤ S.ncard := by
  classical
  let T := {S : Set A // Connected (restrict r S)}
  let v : A := Classical.arbitrary A
  let : Nonempty T := ⟨⟨{v},singleton_connected r v⟩⟩
  obtain ⟨S,hS⟩ := Finite.exists_max (fun t : T => t.val.ncard)
  exact ⟨S.val,S.property,fun U hu => hS ⟨U,hu⟩⟩

theorem largest_cut [Finite A] {r : A → A → Prop} {S : Set A}
    (conn : Connected (restrict r S)) (largest : ∀ U : Set A, Connected (restrict r U) → U.ncard ≤ S.ncard) :
    matchesCut False False r S := by
  intro x hx y hy
  have no : ¬(r x y ∨ r y x) := by
    intro h
    have le := largest _ (insert_connected conn hx h)
    rw [Set.ncard_insert_of_notMem hy] at le
    omega
  exact ⟨iff_false_intro fun h => no (.inl h),iff_false_intro fun h => no (.inr h)⟩

theorem bounded_suborder {r : A → A → Prop} {k : ℕ} (small : SmallComponents r k) (T : Set A) :
    SmallComponents (restrict r T) k := by
  intro S conn
  let e := (inclusion (restrict r T) S).trans (inclusion r T)
  let z := imageIso e
  have h := small _ (connected_iso z conn)
  exact (Nat.card_congr z.toEquiv).trans_lt h

end DeckLocal.Components
