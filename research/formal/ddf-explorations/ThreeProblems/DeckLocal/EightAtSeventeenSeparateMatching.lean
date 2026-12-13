import DeckLocal.EightAtSeventeenSeparateBlocks
import DeckLocal.EightAtSeventeenSeparateTransversal
import DeckLocal.RigidCoreMatchingExact

namespace DeckLocal.EightAtSeventeen.Separate

open Finset DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} [Fintype I] {H : I → I → Prop}

private theorem two_ends (irr : ∀ x, ¬H x x) (q : ComponentId H) (size : blockSize q=2) :
    ∃ l u : I, componentId H l=q ∧ componentId H u=q ∧ H l u ∧
      ∀ z, componentId H z=q → z=l ∨ z=u := by
  classical
  obtain ⟨a,b,ab,all⟩ := card_eq_two.mp (show (univ : Finset (block q)).card=2 by
    rw [card_univ]; exact size)
  have cover (z : block q) : z=a ∨ z=b := by
    have mem := mem_univ z
    simpa only [all,mem_insert,mem_singleton] using mem
  have every (z : I) (hz : componentId H z=q) : z=a.val ∨ z=b.val :=
    (cover ⟨z,hz⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)
  obtain ⟨z,h⟩ := has_neighbor (block_conn q) (by change 1<blockSize q; omega) a
  rcases cover z with za|zb
  · rw [za] at h
    exact False.elim ((irr a.val) (h.elim id id))
  · rw [zb] at h
    rcases h with p|p
    · exact ⟨a.val,b.val,a.property,b.property,p,every⟩
    · exact ⟨b.val,a.val,b.property,a.property,p,fun z hz => (every z hz).symm⟩

theorem matching_blocks {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (budget : 9≤n) (c : Fin n → I) (onto : Function.Surjective c)
    (pull : ∀ x y, r x y ↔ H (c x) (c y)) (irr : ∀x, ¬H x x)
    (tr : ∀{x y z}, H x y → H y z → H x z) (p : Fintype.card (ComponentId H)=4)
    (size : ∀q : ComponentId H, blockSize q=2) : Nonempty (r ≃r s) := by
  classical
  let _ : Nontrivial (ComponentId H) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  choose l u lo up edge all using fun q => two_ends irr q (size q)
  have diff (q) : l q ≠ u q := fun e => irr (u q) (e ▸ edge q)
  let f (x : I) : ComponentId H ⊕ ComponentId H :=
    if x=l (componentId H x) then .inl (componentId H x) else .inr (componentId H x)
  have atL (q) : f (l q) = .inl q := by simp [f,lo]
  have atU (q) : f (u q) = .inr q := by simp [f,up,(diff q).symm]
  have sur : Function.Surjective f := by
    rintro (q|q)
    · exact ⟨l q,atL q⟩
    · exact ⟨u q,atU q⟩
  have adj (x y : I) : H x y ↔ pairedRelation false (f x) (f y) := by
    by_cases eq : componentId H x=componentId H y
    · set q := componentId H x
      have hx : componentId H x=q := rfl
      have hy : componentId H y=q := eq.symm
      rcases all q x hx with xl|xu <;> rcases all q y hy with yl|yu
      · rw [xl,yl,atL]
        exact iff_false_intro (irr _)
      · rw [xl,yu,atL,atU]
        exact iff_of_true (edge q) (show q=q from rfl)
      · rw [xu,yl,atU,atL]
        exact iff_false_intro (fun back => irr _ (tr (edge q) back))
      · rw [xu,yu,atU]
        exact iff_false_intro (irr _)
    · apply iff_of_false (fun h => eq (edge_id h))
      unfold f
      split <;> split <;> first | exact eq | exact id
  apply matching_reconstruct deck budget (f ∘ c) (sur.comp onto) (fun x y => (pull x y).trans (adj _ _))
  omega

#print axioms matching_blocks

end DeckLocal.EightAtSeventeen.Separate
