import DeckLocal.RigidCoreRank

namespace DeckLocal.RigidCore


variable {J : Type*}

def pairedRelation (off : Bool) : J ⊕ J → J ⊕ J → Prop
  | .inl i, .inr j => if off then i ≠ j else i = j
  | _, _ => False

abbrev crown := @pairedRelation J true

def crownRole : Bool → J → J ⊕ J
  | false, i => .inl i
  | true, i => .inr i

private theorem incoming [Nontrivial J] (off : Bool) (i : J) : ∃ j, pairedRelation off (.inl j) (.inr i) := by
  cases off with
  | false => exact ⟨i,rfl⟩
  | true => exact exists_ne i

private theorem outgoing [Nontrivial J] (off : Bool) (i : J) : ∃ j, pairedRelation off (.inl i) (.inr j) := by
  cases off with
  | false => exact ⟨i,rfl⟩
  | true =>
    obtain ⟨z,h⟩ := exists_ne i
    exact ⟨z,h.symm⟩

theorem paired_free [Nontrivial J] (off : Bool) : TwinFree (@pairedRelation J off) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      apply congrArg Sum.inl
      have e := Iff.of_eq (congrArg Prod.fst (congrFun eq (.inr j)))
      cases off with
      | false => exact e.mpr rfl
      | true => by_contra diff; exact e.mp diff rfl
    | inr j =>
      obtain ⟨z,hz⟩ := outgoing off i
      have e := congrArg Prod.fst (congrFun eq (.inr z))
      exact False.elim ((Iff.of_eq e).mp hz)
  | inr i =>
    cases y with
    | inl j =>
      obtain ⟨z,hz⟩ := outgoing off j
      have e := congrArg Prod.fst (congrFun eq (.inr z))
      exact False.elim ((Iff.of_eq e).mpr hz)
    | inr j =>
      apply congrArg Sum.inr
      have e := Iff.of_eq (congrArg Prod.snd (congrFun eq (.inl i)))
      cases off with
      | false => exact e.mp rfl
      | true => by_contra diff; exact e.mpr diff rfl

theorem paired_action [Fintype J] [Nontrivial J] (off : Bool) (g : @pairedRelation J off ≃r pairedRelation off) :
    ∃ e : J ≃ J, ∀ t i, g (crownRole t i) = crownRole t (e i) := by
  classical
  have lower (i : J) : ∃ j, g (.inl i) = .inl j := by
    cases h : g (.inl i) with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      obtain ⟨z,hz⟩ := outgoing off i
      have bad := g.map_rel_iff.mpr hz
      rw [h] at bad
      cases g (.inr z) <;> cases bad
  have upper (i : J) : ∃ j, g (.inr i) = .inr j := by
    cases h : g (.inr i) with
    | inr j => exact ⟨j,rfl⟩
    | inl j =>
      obtain ⟨z,hz⟩ := incoming off i
      have bad := g.map_rel_iff.mpr hz
      rw [h] at bad
      obtain ⟨w,hw⟩ := lower z
      rw [hw] at bad
      exact False.elim bad
  choose f hf using lower
  choose f' hf' using upper
  have inj : Function.Injective f := by
    intro i j eq
    apply Sum.inl.inj
    apply g.injective
    rw [hf,hf,eq]
  have matching (j : J) : f j = f' j := by
    have h : pairedRelation off (g (.inl j)) (g (.inr j)) ↔ pairedRelation off (.inl j) (.inr j) := g.map_rel_iff
    rw [hf,hf'] at h
    cases off <;> simpa [pairedRelation] using h
  refine ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩
  intro t i
  cases t with
  | false => exact hf i
  | true =>
    change g (.inr i) = .inr (f i)
    rw [hf',matching]

theorem paired_full (off : Bool) (e : J ≃ J) :
    ∃ g : @pairedRelation J off ≃r pairedRelation off, ∀ t i, g (crownRole t i) = crownRole t (e i) := by
  let g : @pairedRelation J off ≃r pairedRelation off :=
    { toEquiv := Equiv.sumCongr e e
      map_rel_iff' := @fun x y => by cases x <;> cases y <;> cases off <;> simp [pairedRelation] }
  exact ⟨g,fun t i => by cases t <;> rfl⟩

#print axioms paired_free
#print axioms paired_action
#print axioms paired_full

end DeckLocal.RigidCore
