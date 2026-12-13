import DeckLocal.FiberTrade

/-! A size bound for a nontrivial four-block exchange. -/
namespace DeckLocal.Fiber

open scoped Classical

def Seen {α β : Type} [Fintype α] [Fintype β] (a : Rel α) (b : Rel β) (m : ℕ) : Prop :=
  ∃ x : Rel (Fin m), count x a ≠ count x b

private theorem singleton_count {α : Type} [Fintype α] (r : Rel α) (hr : ∀ i, ¬r i i) :
    count (fun _ _ : Fin 1 => False) r = Fintype.card α := by
  let e : ((fun _ _ : Fin 1 => False) ↪r r) ≃ α := {
    toFun f := f 0
    invFun x := {
      toFun := fun _ => x
      inj' := fun _ _ _ => Subsingleton.elim _ _
      map_rel_iff' := fun {_ _} => iff_false_intro (hr x) }
    left_inv := by intro f; ext i; exact congrArg f (Subsingleton.elim _ _)
    right_inv := fun _ => rfl }
  simp only [count,Nat.card_eq_fintype_card]
  exact congrArg (fun n : ℕ => (n : ℤ)) (Fintype.card_congr e)

private theorem full_witness {α β : Type} [Fintype α] [Fintype β] (a : Rel α) (b : Rel β)
    (hsize : Fintype.card α = Fintype.card β) (hne : ¬Nonempty (a ≃r b)) :
    Seen a b (Fintype.card α) := by
  let e := Fintype.equivFin α
  let p : Rel (Fin (Fintype.card α)) := fun x y => a (e.symm x) (e.symm y)
  let iso : p ≃r a := {toEquiv := e.symm, map_rel_iff' := Iff.rfl}
  refine ⟨p, ?_⟩
  rw [count_iso_source a iso, count_iso_source b iso]
  have hp : Nonempty (a ↪r a) := ⟨RelEmbedding.refl _⟩
  have hz : IsEmpty (a ↪r b) := ⟨fun f => hne ⟨{
    toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective,hsize⟩)
    map_rel_iff' := f.map_rel_iff }⟩⟩
  simp [count,Nat.card_eq_fintype_card]

private theorem zero_unseen {α β : Type} [Fintype α] [Fintype β] (a : Rel α) (b : Rel β) :
    ¬Seen a b 0 := by
  rintro ⟨p,hp⟩
  have ho {γ : Type} [Fintype γ] (s : Rel γ) : count p s = 1 := by
    let : Unique (p ↪r s) := {
      default := {toFun := Fin.elim0, inj' := fun x => x.elim0, map_rel_iff' := fun {x _} => x.elim0}
      uniq := fun f => RelEmbedding.ext fun x => x.elim0 }
    simp [count,Nat.card_eq_fintype_card]
  exact hp ((ho a).trans (ho b).symm)

/-- A first distinguishing pattern uses at most half the combined size of two
nonempty finite strict orders. Its certificate permits arbitrary finite test carriers. -/
theorem first_witness {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (a : Rel α) (b : Rel β) (ha : ∀ i, ¬a i i) (hb : ∀ i, ¬b i i)
    (hne : ¬Nonempty (a ≃r b)) :
    ∃ m, 0 < m ∧ 2*m ≤ Fintype.card α + Fintype.card β ∧
      AgreeBelow a b m ∧ Seen a b m := by
  have upper : ∃ j, 2*j ≤ Fintype.card α + Fintype.card β ∧ Seen a b j := by
    by_cases hs : Fintype.card α = Fintype.card β
    · exact ⟨Fintype.card α,by omega,full_witness a b hs hne⟩
    · have h1 := Fintype.card_pos_iff.mpr (inferInstance : Nonempty α)
      have h2 := Fintype.card_pos_iff.mpr (inferInstance : Nonempty β)
      refine ⟨1,by omega,fun _ _ => False,?_⟩
      rw [singleton_count a ha, singleton_count b hb]
      exact_mod_cast hs
  obtain ⟨j,hj,hsep⟩ := upper
  let w : ∃ j, Seen a b j := ⟨j,hsep⟩
  have hit := Nat.find_spec w
  have mpos : 0 < Nat.find w := by
    by_contra! hz
    exact zero_unseen _ _ ((Nat.eq_zero_of_le_zero hz) ▸ hit)
  refine ⟨Nat.find w,mpos,by have := Nat.find_min' w hsep; omega,?_,hit⟩
  intro θ _ hθ t
  let e := Fintype.equivFin θ
  let t' : Rel (Fin (Fintype.card θ)) := fun x y => t (e.symm x) (e.symm y)
  let iso : t' ≃r t := { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  by_contra h
  apply Nat.find_min w hθ
  exact ⟨t',by rwa [count_iso_source a iso,count_iso_source b iso]⟩

/-- The two ways to attach the ordered lower and upper blocks to two disconnected components. -/
abbrev rectangle {α β γ δ : Type} (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel δ) :=
  join False (join True a b) (join True c d)

/-- Agreement of all induced pattern counts through order k. -/
def Through {α β : Type} [Fintype α] [Fintype β] (p : Rel α) (q : Rel β) (k : ℕ) : Prop :=
  ∀ (θ : Type) [Fintype θ], Fintype.card θ ≤ k → ∀ x : Rel θ, count x p = count x q

/-- Nonisomorphic block pairs force a distinguishing pattern at most half
the number of interior vertices. This bound uses only the directed deck. -/
theorem rectangle_size {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ] (k : ℕ)
    (a : Rel α) (b : Rel β) (c : Rel γ) (d : Rel δ)
    (ha : ∀ i, ¬a i i) (hb : ∀ i, ¬b i i) (hc : ∀ i, ¬c i i) (hd : ∀ i, ¬d i i)
    (hac : ¬Nonempty (a ≃r c)) (hbd : ¬Nonempty (b ≃r d))
    (decks : Through (rectangle a b c d) (rectangle a d c b) k) :
    2*(k+1) ≤ Fintype.card α + Fintype.card β + Fintype.card γ + Fintype.card δ := by
  obtain ⟨l,hl,hl',hlo,x,hx⟩ := first_witness a c ha hc hac
  obtain ⟨m,hm,hm',hmo,y,hy⟩ := first_witness b d hb hd hbd
  let : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have lower : k < l+m := by
    by_contra! h
    have sep := rectangle_difference a b c d x y (by simpa using hlo) (by simpa using hmo)
    have eq := decks (Fin l ⊕ Fin m) (by simpa using h) (join True x y)
    change count _ (rectangle a b c d) - count _ (rectangle a d c b) = _ at sep
    rw [eq,sub_self] at sep
    exact (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)) sep.symm
  omega

#print axioms first_witness
#print axioms rectangle_size

end DeckLocal.Fiber

