import DeckLocal.RigidCoreActions
import DeckLocal.RigidCoreLevels

/-! Two vertices of the same invariant color may swap. Empty and singleton
colors are free, and the total number of relevant pairs is at most half
the size of the quotient. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {I : Type*} [Fintype I]

theorem pair_level_reconstruct (deck : SameDeck r s k) (hkn : k ≤ n) {H : I → I → Prop}
    (free : TwinFree H) (cr : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (c : I → ℕ)
    (invariant : ∀ (g : H ≃r H) x, c (g x) = c x)
    (binary : ∀ a : ℕ, Fintype.card {x // c x = a} ≤ 2)
    (budget : Fintype.card I + max 2 (Fintype.card I / 2) ≤ k) : Nonempty (r ≃r s) := by
  classical
  let J := ↥((univ.image c).filter fun a => Fintype.card {x // c x = a} = 2)
  have card (j : J) : Fintype.card {x // c x = j.val} = 2 := (mem_filter.mp j.property).2
  let label (j : J) : Fin 2 ≃ {x // c x = j.val} :=
    Fintype.equivOfCardEq (by rw [card,Fintype.card_fin])
  let l := fun j : J => (label j 0).val
  let u := fun j : J => (label j 1).val
  have distinct (j : J) : l j ≠ u j := by
    intro eq
    have fail : (0 : Fin 2) = 1 := (label j).injective (Subtype.ext eq)
    exact (by decide : (0 : Fin 2) ≠ 1) fail
  have member (j : J) (x : I) (hx : c x = j.val) : x = l j ∨ x = u j := by
    let t := (label j).symm ⟨x,hx⟩
    have hit : (label j t).val = x := congrArg Subtype.val ((label j).apply_symm_apply ⟨x,hx⟩)
    have values : t.val = 0 ∨ t.val = 1 := by omega
    have two : t = 0 ∨ t = 1 := values.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases two with h|h
    · exact Or.inl (by simpa only [h,l] using hit.symm)
    · exact Or.inr (by simpa only [h,u] using hit.symm)
  have pair (g : H ≃r H) (j : J) :
      (g (l j) = l j ∧ g (u j) = u j) ∨ (g (l j) = u j ∧ g (u j) = l j) := by
    have low := member j (g (l j)) ((invariant g _).trans (label j 0).property)
    have high := member j (g (u j)) ((invariant g _).trans (label j 1).property)
    have ne := (g.injective.ne (distinct j))
    rcases low with h|h <;> rcases high with d|d <;> simp_all
  have rest (x : I) (away : ∀ j, x ≠ l j ∧ x ≠ u j) (g : H ≃r H) : g x = x := by
    have few : Fintype.card {i // c i = c x} ≤ 1 := by
      by_contra! more
      have eq : Fintype.card {i // c i = c x} = 2 := by have h := binary (c x); omega
      let j : J := ⟨c x,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),eq⟩⟩
      exact (member j x rfl).elim (away j).1 (away j).2
    have sing : Subsingleton {i // c i = c x} := Fintype.card_le_one_iff_subsingleton.mp few
    exact congrArg Subtype.val (@Subsingleton.elim _ sing ⟨g x,invariant g x⟩ ⟨x,rfl⟩)
  let map : J × Fin 2 → I := fun p => (label p.1 p.2).val
  have inject : Function.Injective map := by
    rintro ⟨j,t⟩ ⟨i,v⟩ eq
    have ji : j = i := Subtype.ext ((label j t).property.symm.trans ((congrArg c eq).trans (label i v).property))
    subst i
    have tv : t = v := (label j).injective (Subtype.ext eq)
    subst v
    rfl
  have count := Fintype.card_le_of_injective map inject
  simp only [Fintype.card_prod,Fintype.card_fin] at count
  apply pair_reconstruct deck hkn free cr onto pr l u pair rest
  omega

theorem pair_level_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (d : Fintype.card (Classes r) ≤ 6)
    (thin : ∀ z : ℕ, Fintype.card {i // predNumber (quotientRel r) i = z} ≤ 2) :
    Nonempty (r ≃r s) := by
  apply pair_level_reconstruct deck large (quotient_twinFree r) (classOf r) (class_onto r)
    (fun x y => (quotient_pull r x y).symm) (predNumber (quotientRel r)) _ thin (by omega)
  exact pred_invariant (quotientRel r)

#print axioms pair_level_reconstruct
#print axioms pair_level_nine

end DeckLocal.RigidCore

