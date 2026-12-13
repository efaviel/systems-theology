import DeckLocal.ComponentsConnected

/-! A connected set contains connected subsets of each admissible size through any specified vertex. -/

namespace DeckLocal.Components

open Relation
open scoped Classical

variable {A I : Type}

theorem walk_keeps {p : I → I → Prop} (P : I → Prop)
    (edge : ∀ x y, p x y → (P x ↔ P y)) {x y : I}
    (h : EqvGen p x y) : P x ↔ P y := by
  induction h with
  | rel a b e => exact edge a b e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hp hq => exact hp.trans hq

theorem crossing_edge {r : A → A → Prop} {T U : Set A}
    (whole : Connected (restrict r T)) (sub : U ⊆ T) (nonempty : U.Nonempty)
    (shorter : U.ncard < T.ncard) :
    ∃ y∈T, y∉U ∧ ∃ x∈U, r x y ∨ r y x := by
  by_contra missing
  have invariant (a b : T) (h : restrict r T a b) : a.val∈U ↔ b.val∈U := by
    constructor
    · intro ha
      by_contra hb
      exact missing ⟨b.val,b.property,hb,a.val,ha,.inl h⟩
    · intro hb
      by_contra ha
      exact missing ⟨a.val,a.property,ha,b.val,hb,.inr h⟩
  obtain ⟨v,hv⟩ := nonempty
  have eq : U=T := Set.Subset.antisymm sub (by
    intro z hz
    exact (walk_keeps (fun t : T => t.val∈U) invariant (whole.2 ⟨v,sub hv⟩ ⟨z,hz⟩)).mp hv)
  exact shorter.ne (congrArg Set.ncard eq)

theorem connected_subset_through [Finite A] {r : A → A → Prop} {T : Set A}
    (whole : Connected (restrict r T)) {v : A} (hv : v∈T) (n : ℕ) (hn : n+1 ≤ T.ncard) :
    ∃ U : Set A, U ⊆ T ∧ v∈U ∧ U.ncard=n+1 ∧ Connected (restrict r U) := by
  induction n with
  | zero => exact ⟨{v},Set.singleton_subset_iff.mpr hv,rfl,Set.ncard_singleton _,singleton_connected r v⟩
  | succ n ih =>
    obtain ⟨U,sub,hit,size,conn⟩ := ih (by omega)
    obtain ⟨y,hyT,hy,x,hx,adj⟩ := crossing_edge whole sub ⟨v,hit⟩ (by omega)
    refine ⟨insert y U,Set.insert_subset hyT sub,Set.mem_insert_of_mem _ hit,?_,insert_connected conn hx adj⟩
    rw [Set.ncard_insert_of_notMem hy,size]

theorem image_one_side {p : I → I → Prop} {r : A → A → Prop} {S : Set A}
    (cut : matchesCut False False r S) (conn : Connected p) (f : p ↪r r) :
    Set.range f ⊆ S ∨ Set.range f ⊆ Sᶜ := by
  have invariant (x y : I) (h : p x y) : f x∈S ↔ f y∈S := by
    have edge := f.map_rel_iff.mpr h
    constructor
    · intro hx
      by_contra hy
      exact (cut _ hx _ hy).1.mp edge
    · intro hy
      by_contra hx
      exact (cut _ hy _ hx).2.mp edge
  obtain ⟨x⟩ := conn.1
  by_cases hx : f x∈S
  · left
    rintro _ ⟨y,rfl⟩
    exact (walk_keeps (fun u => f u∈S) invariant (conn.2 x y)).mp hx
  · right
    rintro _ ⟨y,rfl⟩ hy
    exact hx ((walk_keeps (fun u => f u∈S) invariant (conn.2 x y)).mpr hy)

end DeckLocal.Components
