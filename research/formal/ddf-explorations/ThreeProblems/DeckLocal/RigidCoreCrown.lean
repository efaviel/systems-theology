import DeckLocal.RigidCorePairedRelation
import DeckLocal.RigidCoreActions

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
variable {J : Type*}

theorem paired_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    [Fintype J] [Nontrivial J] (deck : SameDeck r s k) (hkn : k ≤ n) (off : Bool)
    (color : Fin n → J ⊕ J) (onto : Function.Surjective color)
    (pull : ∀ x y, r x y ↔ pairedRelation off (color x) (color y)) (size : 3 * Fintype.card J ≤ k) :
    Nonempty (r ≃r s) := by
  have pos := Fintype.card_pos (α := J)
  apply block_reconstruct deck hkn (paired_free off) color onto pull crownRole _ (paired_action off) (paired_full off)
  · simp only [Fintype.card_sum]
    omega
  · simp only [Fintype.card_sum]
    omega
  · intro i
    cases i with
    | inl z => exact ⟨false,z,rfl⟩
    | inr z => exact ⟨true,z,rfl⟩

theorem crown_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n)
    (color : Fin n → Fin 3 ⊕ Fin 3) (onto : Function.Surjective color)
    (pull : ∀ x y, r x y ↔ crown (color x) (color y)) : Nonempty (r ≃r s) :=
  paired_reconstruct deck large true color onto pull (by decide)

#print axioms paired_reconstruct
#print axioms crown_nine

end DeckLocal.RigidCore

