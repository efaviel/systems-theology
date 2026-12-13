import DeckLocal.RigidCoreRegularAnchor
import DeckLocal.RigidCorePairedRelation

/-! A matching or a crown retains its block-reconstruction bound when an
extra twin class has a constant relation to each of its two sides. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {J : Type*} [Fintype J] [Nontrivial J]

def SideUniform (K : Option (J ⊕ J) → Option (J ⊕ J) → Prop) : Prop :=
  ∀ t i j, profile K none (some (crownRole t i)) = profile K none (some (crownRole t j))

omit [Nontrivial J] in
private theorem paired_regular (off : Bool) (x y : J ⊕ J) :
    (∑ z, adjScore (pairedRelation off) x z) = ∑ z, adjScore (pairedRelation off) y z := by
  classical
  have negdegree (i : J) : (∑ z : J, if z = i then 0 else 1) = Fintype.card J - 1 := by
    calc
      _ = ∑ z : J, if z ≠ i then 1 else 0 := by simp only [ite_not]
      _ = _ := by rw [Finset.sum_boole,Finset.filter_ne']; simp
  have degree (u : J ⊕ J) : (∑ z, adjScore (pairedRelation off) u z) = if off then Fintype.card J-1 else 1 := by
    rw [Fintype.sum_sum_type]
    cases u with
    | inl i =>
      cases off <;> simp [adjScore,pairedRelation]
      calc
        _ = ∑ z : J, if z = i then 0 else 1 := by
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : i = z
          · subst z
            rfl
          · rw [ite_eq_right hz,ite_eq_right (Ne.symm hz)]
        _ = _ := negdegree i
    | inr i =>
      cases off <;> simp [adjScore,pairedRelation]
      exact negdegree i
  exact (degree x).trans (degree y).symm

private theorem uniform_anchor (off : Bool) (K : Option (J ⊕ J) → Option (J ⊕ J) → Prop)
    (old : ∀ x y, K (some x) (some y) ↔ pairedRelation off x y) (uniform : SideUniform K) :
    InternalAnchor (pairedRelation off) K oldClass := by
  apply regular_extension_anchor (paired_free off) old (paired_regular off)
  intro t
  have same (a : Bool) (i j : J) : adjScore K (some (crownRole a i)) none = adjScore K (some (crownRole a j)) none :=
    (score_symm ..).trans ((score_profile (uniform a i j)).trans (score_symm ..))
  cases t with
  | inl i =>
    obtain ⟨j,ne⟩ := exists_ne i
    refine ⟨.inr i,.inr j,by simp,by simp,same true i j,?_⟩
    cases off <;> simp [adjScore,pairedRelation,ne.symm]
  | inr i =>
    obtain ⟨j,ne⟩ := exists_ne i
    refine ⟨.inl i,.inl j,by simp,by simp,same false i j,?_⟩
    cases off <;> simp [adjScore,pairedRelation,ne]

private theorem uniform_free (off : Bool) (K : Option (J ⊕ J) → Option (J ⊕ J) → Prop)
    (old : ∀ x y, K (some x) (some y) ↔ pairedRelation off x y) (uniform : SideUniform K) : TwinFree K := by
  intro x y eq
  have anchor := uniform_anchor off K old uniform
  cases y with
  | some i =>
    apply anchor.profiles x i
    exact fun j => (congrFun eq (some j)).trans (profile_of_copy some old i j)
  | none =>
    cases x with
    | none => rfl
    | some i =>
      have h := anchor.profiles none i (fun j => (congrFun eq (some j)).symm.trans (profile_of_copy some old i j))
      exact h.symm

private theorem extends_uniform (off : Bool) (K : Option (J ⊕ J) → Option (J ⊕ J) → Prop)
    (old : ∀ x y, K (some x) (some y) ↔ pairedRelation off x y) (uniform : SideUniform K)
    (g : @pairedRelation J off ≃r @pairedRelation J off) :
    ∃ f : K ≃r K, f none = none ∧ ∀ i, f (some i) = some (g i) := by
  obtain ⟨e,he⟩ := paired_action off g
  have same (x : J ⊕ J) : profile K none (some (g x)) = profile K none (some x) := by
    cases x with
    | inl i =>
      rw [show g (.inl i) = .inl (e i) from he false i]
      exact uniform false _ _
    | inr i =>
      rw [show g (.inr i) = .inr (e i) from he true i]
      exact uniform true _ _
  let f : K ≃r K :=
    { toEquiv := g.toEquiv.optionCongr
      map_rel_iff' := @fun x y => by
        cases x with
        | none =>
          cases y with
          | none => rfl
          | some y => exact Iff.of_eq (congrArg Prod.fst (same y))
        | some x =>
          cases y with
          | none => exact Iff.of_eq (congrArg Prod.snd (same x))
          | some y => exact (old _ _).trans (g.map_rel_iff.trans (old _ _).symm) }
  exact ⟨f,rfl,fun _ => rfl⟩

theorem uniform_point_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) (off : Bool) (K : Option (J ⊕ J) → Option (J ⊕ J) → Prop)
    (old : ∀ x y, K (some x) (some y) ↔ pairedRelation off x y) (uniform : SideUniform K)
    (cr : Fin n → Option (J ⊕ J)) (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ K (cr x) (cr y))
    (budget : 3*Fintype.card J ≤ k) : Nonempty (r ≃r s) := by
  have two : 1 < Fintype.card J := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  apply one_outside_reconstruct deck hkn (paired_free off) (uniform_free off K old uniform)
    (uniform_anchor off K old uniform) (extends_uniform off K old uniform) cr onto pr (b := Fintype.card J)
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

#print axioms uniform_point_reconstruct

end DeckLocal.RigidCore

