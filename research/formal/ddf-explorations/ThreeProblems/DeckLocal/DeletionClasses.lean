import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-! Induced decks as multisets of isomorphism classes of binary relations.
Adding one extreme point gives a triangular recurrence with leading
coefficient one, even if the old relation already had an extreme point. -/

namespace DeckLocal.Deletion

open Finset

structure Presentation where
  carrier : Type
  rel : carrier → carrier → Prop

def presentationSetoid : Setoid Presentation where
  r p q := Nonempty (p.rel ≃r q.rel)
  iseqv := ⟨fun p => ⟨RelIso.refl p.rel⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Shape := Quotient presentationSetoid

def shape {α : Type} (r : α → α → Prop) : Shape :=
  Quotient.mk presentationSetoid ⟨α,r⟩

theorem shape_eq_iff {α β : Type} {r : α → α → Prop} {s : β → β → Prop} :
    shape r = shape s ↔ Nonempty (r ≃r s) := Quotient.eq

abbrev restrict {α : Type} (r : α → α → Prop) (S : Finset α) :=
  fun x y : S => r x.val y.val

def induced {α : Type} (r : α → α → Prop) (S : Finset α) (j : ℕ) : Multiset Shape :=
  (S.powersetCard j).val.map fun T => shape (restrict r T)

def insertRel {α : Type} (high : Bool) (r : α → α → Prop) :
    Option α → Option α → Prop
  | none, none => False
  | none, some _ => high = false
  | some _, none => high = true
  | some x, some y => r x y

def extendShape (high : Bool) : Shape → Shape :=
  Quotient.map (fun p => ⟨Option p.carrier,insertRel high p.rel⟩) (by
    rintro p q ⟨e⟩
    refine ⟨⟨e.toEquiv.optionCongr,?_⟩⟩
    rintro (_|x) (_|y)
    · rfl
    · rfl
    · rfl
    · exact e.map_rel_iff)

def Extreme {α : Type} (high : Bool) (r : α → α → Prop) (x : α) (S : Finset α) : Prop :=
  ¬r x x ∧ ∀ y ∈ S, (r x y ↔ high = false) ∧ (r y x ↔ high = true)

theorem Extreme.mono {α : Type} {h : Bool} {r : α → α → Prop} {x : α} {T S : Finset α}
    (he : Extreme h r x S) (sub : T ⊆ S) : Extreme h r x T :=
  ⟨he.1,fun y hy => he.2 y (sub hy)⟩

private def insertVal {α : Type} [DecidableEq α] (x : α) (S : Finset α) :
    Option S → ↥(insert x S)
  | none => ⟨x,mem_insert_self _ _⟩
  | some y => ⟨y.val,mem_insert_of_mem y.property⟩

private theorem insertVal_bijective {α : Type} [DecidableEq α] {x : α} {S : Finset α}
    (hx : x ∉ S) : Function.Bijective (insertVal x S) := by
  constructor
  · rintro (_|a) (_|b) h
    · rfl
    · have eq : x = b.val := congrArg (fun v : ↥(insert x S : Finset α) => v.val) h
      exact (hx (eq.symm ▸ b.property)).elim
    · have eq : a.val = x := congrArg (fun v : ↥(insert x S : Finset α) => v.val) h
      exact (hx (eq ▸ a.property)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun v : ↥(insert x S : Finset α) => v.val) h))
  · rintro ⟨y,hy⟩
    rcases mem_insert.mp hy with rfl | h
    · exact ⟨none,rfl⟩
    · exact ⟨some ⟨y,h⟩,rfl⟩

theorem shape_insert {α : Type} [DecidableEq α] {r : α → α → Prop} {x : α} {S : Finset α}
    {h : Bool} (hx : x ∉ S) (he : Extreme h r x S) :
    shape (restrict r (insert x S)) = extendShape h (shape (restrict r S)) := by
  symm
  change shape (insertRel h (restrict r S)) = _
  apply shape_eq_iff.mpr
  refine ⟨⟨Equiv.ofBijective (insertVal x S) (insertVal_bijective hx),?_⟩⟩
  rintro (_|a) (_|b)
  · exact iff_false_intro he.1
  · exact (he.2 b.val b.property).1
  · exact (he.2 a.val a.property).2
  · rfl

theorem induced_insert {α : Type} [DecidableEq α] {r : α → α → Prop} {x : α} {S : Finset α}
    {h : Bool} (hx : x ∉ S) (he : Extreme h r x S) (j : ℕ) :
    induced r (insert x S) (j+1) =
      induced r S (j+1) + (induced r S j).map (extendShape h) := by
  classical
  have avoids {k : ℕ} (T : Finset α) (hT : T ∈ S.powersetCard k) : x ∉ T :=
    fun h => hx ((mem_powersetCard.mp hT).1 h)
  have dis : Disjoint (S.powersetCard (j+1)) ((S.powersetCard j).image (insert x)) := by
    apply disjoint_left.mpr
    rintro _ hm hi
    obtain ⟨T,_,rfl⟩ := mem_image.mp hi
    exact avoids _ hm (mem_insert_self _ _)
  have inj : Set.InjOn (insert x) (S.powersetCard j : Set (Finset α)) := by
    intro T hT V hV e
    simpa only [erase_insert (avoids T hT),erase_insert (avoids V hV)] using
      congrArg (fun A : Finset α => A.erase x) e
  simp only [induced,powersetCard_succ_insert hx,← disjUnion_eq_union _ _ dis,
    disjUnion_val,image_val_of_injOn inj,Multiset.map_add,Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun T hT =>
    shape_insert (avoids T hT) (he.mono (mem_powersetCard.mp hT).1)

theorem induced_zero {α β : Type} (r : α → α → Prop) (s : β → β → Prop)
    (S : Finset α) (T : Finset β) : induced r S 0 = induced s T 0 := by
  classical
  simp only [induced,powersetCard_zero,singleton_val,Multiset.map_singleton,
    Multiset.singleton_inj]
  apply shape_eq_iff.mpr
  refine ⟨⟨Equiv.equivOfIsEmpty _ _,?_⟩⟩
  intro x
  exact False.elim (notMem_empty _ x.property)

/-- A common least or greatest point can be added or removed while preserving
equality of all directed induced decks up to any specified size. -/
theorem cancel_extreme {α β : Type} [DecidableEq α] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} {x : α} {y : β} {S : Finset α} {T : Finset β}
    {h : Bool} (hx : x ∉ S) (hy : y ∉ T) (hr : Extreme h r x S) (hs : Extreme h s y T)
    (k : ℕ) :
    (∀ j ≤ k, induced r (insert x S) j = induced s (insert y T) j) ↔
    (∀ j ≤ k, induced r S j = induced s T j) := by
  constructor
  · intro full j
    induction j with
    | zero => exact fun _ => induced_zero _ _ _ _
    | succ j ih =>
      intro bound
      have prev := ih (by omega)
      have eq := full (j+1) bound
      rw [induced_insert hx hr,induced_insert hy hs,prev] at eq
      exact add_right_cancel eq
  · rintro small (_|j) bound
    · exact induced_zero _ _ _ _
    · rw [induced_insert hx hr,induced_insert hy hs,small j (by omega),small (j+1) bound]

#print axioms induced_insert
#print axioms cancel_extreme

end DeckLocal.Deletion
