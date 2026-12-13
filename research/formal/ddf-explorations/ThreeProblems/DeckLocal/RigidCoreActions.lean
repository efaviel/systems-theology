import DeckLocal.RigidCoreBlocks
import DeckLocal.RigidCoreSymmetry

/-! Recovering an arbitrary same-deck mate of a presented twin blowup
from a moment separator for the automorphisms of its finite quotient. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

noncomputable def quotient_model {H : I → I → Prop} (free : TwinFree H)
    (cr : Fin n → I) (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) :
    quotientRel r ≃r H := by
  let f := fun i => cr (representative r i)
  have copy (i j : Classes r) : H (f i) (f j) ↔ quotientRel r i j := (pr _ _).symm
  have agrees (x : Fin n) : f (classOf r x) = cr x := by
    apply free
    funext j
    obtain ⟨y,rfl⟩ := onto j
    have row := congrFun (congrArg Subtype.val (class_rep r (classOf r x))) y
    exact (profile_of_copy cr (fun a b => (pr a b).symm) _ y).trans
      (row.trans (profile_of_copy cr (fun a b => (pr a b).symm) x y).symm)
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨x,rfl⟩ := onto i
    exact ⟨classOf r x,agrees x⟩
  exact
    { toEquiv := Equiv.ofBijective f ⟨copy_injective (quotient_twinFree r) copy,sur⟩
      map_rel_iff' := @fun i j => copy i j }

theorem model_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) {b : ℕ} (small : Fintype.card I < k)
    (size : Fintype.card I + b ≤ k)
    (separator : ∀ w v : I → ℕ, HasMoments (fun (g : H ≃r H) i => g i) w v b →
      ∃ a : H ≃r H, ∀ i, w i = v (a i)) : Nonempty (r ≃r s) := by
  classical
  let e := quotient_model free cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr e.toEquiv]; exact small)
  let cs := e.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans e.map_rel_iff.symm
  obtain ⟨g,same⟩ := separator _ _ (placement_moments deck hkn free cr cs onto pr ps size)
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  exact (same i).trans eq.symm

/-- Automorphisms may swap each pair in any dependent or independent way.
The degree bound counts the pairs. -/
theorem pair_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (l t : J → I)
    (pair : ∀ (g : H ≃r H) j, (g (l j) = l j ∧ g (t j) = t j) ∨ (g (l j) = t j ∧ g (t j) = l j))
    (rest : ∀ i, (∀ j, i ≠ l j ∧ i ≠ t j) → ∀ g : H ≃r H, g i = i)
    (size : Fintype.card I + max 2 (Fintype.card J) ≤ k) : Nonempty (r ≃r s) :=
  model_reconstruct deck hkn free cr onto pr (by omega) size
    (fun w v h => pair_action_alignment (fun (g : H ≃r H) => g.toEquiv) (RelIso.refl H)
      (fun _ => rfl) l t pair rest w v _ (le_max_left ..) (le_max_right ..) h)

/-- All simultaneous permutations of blocks across the roles
occur. Multiple roles or large class sizes cost no additional card vertices. -/
theorem block_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (role : T → J → I)
    (covered : ∀ i, ∃ t j, role t j = i)
    (preserves : ∀ g : H ≃r H, ∃ e : J ≃ J, ∀ t j, g (role t j) = role t (e j))
    (full : ∀ e : J ≃ J, ∃ g : H ≃r H, ∀ t j, g (role t j) = role t (e j))
    (small : Fintype.card I < k) (size : Fintype.card I + Fintype.card J ≤ k) : Nonempty (r ≃r s) :=
  model_reconstruct deck hkn free cr onto pr small size
    (fun w v h => block_action_alignment (fun (g : H ≃r H) => g.toEquiv) (RelIso.refl H)
      role covered preserves full w v h)

#print axioms quotient_model
#print axioms pair_reconstruct
#print axioms block_reconstruct

end DeckLocal.RigidCore

