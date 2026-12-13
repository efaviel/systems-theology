import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckSeparation.Graph
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldConnected

/-! An isomorphism or duality of the bounded orders preserves their missing graphs. -/

namespace DeckSeparation

open DeckParity
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {t L n : ℕ} {ε other : Bit}

def Mapped (rev : Bool) (e : Carrier t L ε ≃ Carrier t L other) := ∀ x y,
  Before x y ↔ if rev then Before (e y) (e x) else Before (e x) (e y)

private def Inside (x : Carrier t L ε) := (∃ y, Before y x) ∧ ∃ y, Before x y

private theorem inside_iff (x : Carrier t L ε) : Inside x ↔ ∃ y, x = .inr y := by
  rcases x with b | x
  · constructor
    · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
      cases b
      · rcases p with b | p <;> simp [Before] at hp
      · rcases q with b | q <;> simp [Before] at hq
    · rintro ⟨_,eq⟩
      exact (Sum.inl_ne_inr eq).elim
  · exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨⟨.inl false,rfl⟩,⟨.inl true,rfl⟩⟩⟩

private theorem inside_map {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other}
    (h : Mapped rev e) (x : Carrier t L ε) : Inside (e x) ↔ Inside x := by
  cases rev <;> simp only [Mapped, Bool.false_eq_true, ite_false, ite_true] at h
  · constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact ⟨⟨a,(h _ _).2 ha⟩,⟨b,(h _ _).2 hb⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨⟨e a,(h _ _).1 ha⟩,⟨e b,(h _ _).1 hb⟩⟩
  · constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact ⟨⟨b,(h _ _).2 hb⟩,⟨a,(h _ _).2 ha⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨⟨e b,(h _ _).1 hb⟩,⟨e a,(h _ _).1 ha⟩⟩

private noncomputable def markInterior : I t L ε ≃ {x : Carrier t L ε // Inside x} where
  toFun x := ⟨.inr x,(inside_iff _).2 ⟨_,rfl⟩⟩
  invFun x := ((inside_iff x.val).mp x.property).choose
  left_inv x := Sum.inr.inj (((inside_iff _).mp ((inside_iff _).2 ⟨x,rfl⟩)).choose_spec.symm)
  right_inv x := Subtype.ext (((inside_iff x.val).mp x.property).choose_spec.symm)

noncomputable def strip {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other} (h : Mapped rev e) :
    I t L ε ≃ I t L other :=
  markInterior.trans ((e.subtypeEquiv (fun x => (inside_map h x).symm)).trans markInterior.symm)

private theorem strip_eq {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other} (h : Mapped rev e)
    (x : I t L ε) : e (.inr x) = .inr (strip h x) := by
  have eq := Equiv.apply_symm_apply (markInterior (t:=t) (L:=L) (ε:=other))
    ((e.subtypeEquiv (fun z => (inside_map h z).symm)) (markInterior x))
  exact (congrArg Subtype.val eq).symm

private theorem interior_rel {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other} (h : Mapped rev e)
    (x y : I t L ε) : Before (.inr x) (.inr y) ↔
      if rev then Before (.inr (strip h y)) (.inr (strip h x))
      else Before (.inr (strip h x)) (.inr (strip h y)) := by
  simpa only [strip_eq h] using h (.inr x) (.inr y)

theorem color {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other} (h : Mapped rev e)
    (ht : 3 ≤ t) (hL : 2 ≤ L) (x : I t L ε) :
    Lower x ↔ if rev then ¬Lower (strip h x) else Lower (strip h x) := by
  rw [DeckPaths.Fold.lower_iff_successor ht hL x]
  cases rev
  · simp only [Bool.false_eq_true,ite_false]
    rw [DeckPaths.Fold.lower_iff_successor ht hL]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨_,(interior_rel h x y).1 hy⟩
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := (strip h).surjective y
      exact ⟨_,(interior_rel h x y).2 hy⟩
  · simp only [ite_true]
    rw [DeckPaths.Fold.upper_iff_predecessor ht hL]
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨_,(interior_rel h x y).1 hy⟩
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := (strip h).surjective y
      exact ⟨_,(interior_rel h x y).2 hy⟩

theorem strip_tr {rev : Bool} {e : Carrier t L ε ≃ Carrier t L other} (h : Mapped rev e)
    (ht : 3 ≤ t) (hL : 2 ≤ L) : Tr (strip h) := by
  intro x y
  rw [adj_interpret,adj_interpret]
  have cx := color h ht hL x
  have cy := color h ht hL y
  have xy := interior_rel h x y
  have yx := interior_rel h y x
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> tauto

theorem raw_of_numbered (e : Carrier t L ε ≃ Fin n) (g : Carrier t L other ≃ Fin n)
    (h : IsoOrDual (bounded e).before (bounded g).before) :
    ∃ (rev : Bool) (f : Carrier t L ε ≃ Carrier t L other), Mapped rev f := by
  rcases h with z | z
  · obtain ⟨z⟩ := z
    refine ⟨false,e.trans (z.toEquiv.trans g.symm),?_⟩
    intro x y
    have h' := z.map_rel_iff (a := e x) (b := e y)
    change Before (g.symm (z (e x))) (g.symm (z (e y))) ↔
      Before (e.symm (e x)) (e.symm (e y)) at h'
    change Before x y ↔ Before (g.symm (z (e x))) (g.symm (z (e y)))
    simpa only [Equiv.symm_apply_apply] using h'.symm
  · obtain ⟨z⟩ := z
    refine ⟨true,e.trans (z.toEquiv.trans g.symm),?_⟩
    intro x y
    have h' := z.map_rel_iff (a := e x) (b := e y)
    change Before (g.symm (z (e y))) (g.symm (z (e x))) ↔
      Before (e.symm (e x)) (e.symm (e y)) at h'
    change Before x y ↔ Before (g.symm (z (e y))) (g.symm (z (e x)))
    simpa only [Equiv.symm_apply_apply] using h'.symm

end DeckSeparation

