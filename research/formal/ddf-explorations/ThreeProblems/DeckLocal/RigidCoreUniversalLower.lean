import DeckLocal.RigidCoreOutside
import DeckLocal.RigidCorePairedRelation

/-! Adjoining a lower twin class comparable to every upper vertex
preserves the 3p-card bound for arbitrary weighted matchings and crowns.
With three blocks the quotient has seven classes but the deck has nine cards. -/

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {J : Type*}

def universalLower (off : Bool) : Option (J ⊕ J) → Option (J ⊕ J) → Prop
  | none, some (.inr _) => True
  | some x, some y => pairedRelation off x y
  | _, _ => False

private theorem present_and_absent [Nontrivial J] (off : Bool) (i : J) :
    (∃ j, pairedRelation off (.inl j) (.inr i)) ∧
      (∃ j, ¬ pairedRelation off (.inl i) (.inr j)) := by
  obtain ⟨z,ne⟩ := exists_ne i
  cases off with
  | false => exact ⟨⟨i,rfl⟩,⟨z,ne.symm⟩⟩
  | true => exact ⟨⟨z,ne⟩,⟨i,fun h => h rfl⟩⟩

private theorem normalized_lower_anchor [Nontrivial J] (off : Bool) :
    InternalAnchor (@pairedRelation J off) (universalLower off) oldClass := by
  constructor
  · exact fun _ _ => Iff.rfl
  · intro f u
    have atUpper (i : J) : ∃ j, f.val (.inr i) = some (.inr j) := by
      obtain ⟨x,edge⟩ := (present_and_absent off i).1
      have actual := (f.property (.inl x) (.inr i)).mpr edge
      cases h : f.val (.inr i) with
      | none =>
        rw [h] at actual
        exact False.elim (by cases z : f.val (.inl x) <;> simp [z,universalLower] at actual)
      | some t =>
        cases t with
        | inr j => exact ⟨j,rfl⟩
        | inl j =>
          rw [h] at actual
          cases z : f.val (.inl x) with
          | none => exact False.elim (by simp [z,universalLower] at actual)
          | some y =>
            cases y <;> exact False.elim (by simp [z,universalLower,pairedRelation] at actual)
    cases u with
    | inr i =>
      obtain ⟨j,hj⟩ := atUpper i
      exact ⟨.inr j,hj⟩
    | inl i =>
      cases h : f.val (.inl i) with
      | some v => exact ⟨v,rfl⟩
      | none =>
        obtain ⟨j,no⟩ := (present_and_absent off i).2
        obtain ⟨t,ht⟩ := atUpper j
        apply False.elim
        apply no
        apply (f.property (.inl i) (.inr j)).mp
        rw [h,ht]
        trivial
  · intro z i h
    cases z with
    | some j =>
      exact congrArg some ((paired_free off) (funext h))
    | none =>
      cases i with
      | inl x =>
        obtain ⟨j,no⟩ := (present_and_absent off x).2
        have e := Iff.of_eq (congrArg Prod.fst (h (.inr j)))
        exact False.elim (no (e.mp trivial))
      | inr x =>
        have e := Iff.of_eq (congrArg Prod.fst (h (.inr x)))
        exact False.elim (e.mp trivial)

private theorem normalized_lower_free [Nontrivial J] (off : Bool) : TwinFree (@universalLower J off) := by
  intro x y eq
  have anc := normalized_lower_anchor (J := J) off
  cases y with
  | some i =>
    apply anc.profiles x i
    exact fun j => congrFun eq (some j)
  | none =>
    cases x with
    | none => rfl
    | some i =>
      have h := anc.profiles none i (fun j => (congrFun eq (some j)).symm)
      exact h.symm

private theorem extends_lower [Fintype J] [Nontrivial J] (off : Bool) (g : @pairedRelation J off ≃r @pairedRelation J off) :
    ∃ f : @universalLower J off ≃r @universalLower J off, f none = none ∧ ∀ i, f (some i) = some (g i) := by
  obtain ⟨e,he⟩ := paired_action off g
  let f : @universalLower J off ≃r @universalLower J off :=
    { toEquiv := g.toEquiv.optionCongr
      map_rel_iff' := @fun x y => by
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some u =>
            cases u with
            | inl i =>
              change universalLower off none (some (g (.inl i))) ↔ False
              rw [show g (.inl i) = .inl (e i) from he false i]
              rfl
            | inr i =>
              change universalLower off none (some (g (.inr i))) ↔ True
              rw [show g (.inr i) = .inr (e i) from he true i]
              rfl
        | some u =>
          cases y with
          | none => rfl
          | some v => exact g.map_rel_iff }
  exact ⟨f,rfl,fun _ => rfl⟩

theorem universal_lower_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    [Fintype J] [Nontrivial J] (deck : SameDeck r s k) (hkn : k ≤ n) (off : Bool)
    (cr : Fin n → Option (J ⊕ J)) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ universalLower off (cr x) (cr y)) (budget : 3 * Fintype.card J ≤ k) : Nonempty (r ≃r s) := by
  have two : 1 < Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  apply one_outside_reconstruct deck hkn (paired_free off) (normalized_lower_free off)
    (normalized_lower_anchor off) (extends_lower off) cr onto pr (b := Fintype.card J)
  · simp only [Fintype.card_option,Fintype.card_sum]
    omega
  · simp only [Fintype.card_sum]
    omega
  · intro w v h
    apply block_action_alignment (fun g : @pairedRelation J off ≃r @pairedRelation J off => g.toEquiv)
      (RelIso.refl _) crownRole _ (paired_action off) (paired_full off) w v h
    intro i
    cases i with
    | inl j => exact ⟨false,j,rfl⟩
    | inr j => exact ⟨true,j,rfl⟩

theorem universal_lower_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (off : Bool)
    (cr : Fin n → Option (Fin 3 ⊕ Fin 3)) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ universalLower off (cr x) (cr y)) : Nonempty (r ≃r s) :=
  universal_lower_reconstruct deck large off cr onto pr (by decide)

#print axioms universal_lower_reconstruct
#print axioms universal_lower_nine

end DeckLocal.RigidCore

