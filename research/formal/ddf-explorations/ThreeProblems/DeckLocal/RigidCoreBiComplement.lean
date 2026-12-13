import DeckLocal.RigidCoreCrownRaw

/-! An ordinary directed deck transfers all role-restricted rectangles of
nonedges across two height-two relations when the supported outdegree values
fit inside the available one-vertex degree moments. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem rectangleMoment_congr {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (e : X ≃ X') (f : Y ≃ Y') (F : X → Y → ℤ) (G : X' → Y' → ℤ) (eq : ∀ x y, F x y = G (e x) (f y))
    (p q : ℕ) : rectangleMoment F p q = rectangleMoment G p q := by
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin q)) f)
  intro y
  apply congrArg (· ^ p)
  apply Fintype.sum_equiv e
  intro x
  exact prod_congr rfl fun j _ => eq x (y j)

theorem bipartite_deck_nonedges {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n)
    (hr : ∀ {x y z}, r x y → ¬ r y z) (hs : ∀ {x y z}, s x y → ¬ s y z)
    (S : Finset ℕ) (nonzero : 0 ∉ S) (src : ∀ i, outCount r i = 0 ∨ outCount r i ∈ S)
    (dst : ∀ i, outCount s i = 0 ∨ outCount s i ∈ S) (degreeBudget : S.card < k)
    (p q : ℕ) (budget : p+q ≤ k) :
    rectangleMoment (fun (x : {z // 0 < outCount r z}) (y : {z // ¬ 0 < outCount r z}) =>
      nonedgeValue r x.val y.val) p q =
    rectangleMoment (fun (x : {z // 0 < outCount s z}) (y : {z // ¬ 0 < outCount s z}) =>
      nonedgeValue s x.val y.val) p q := by
  classical
  let eqSplit (R : Fin n → Fin n → Prop) [DecidableRel R] := Equiv.sumCompl (fun z => 0 < outCount R z)
  let F (R : Fin n → Fin n → Prop) [DecidableRel R] := fun x y =>
    nonedgeValue R (eqSplit R x) (eqSplit R y)
  have upper (R : Fin n → Fin n → Prop) [DecidableRel R] (u : {z // ¬ 0 < outCount R z}) (y) :
      F R (.inr u) y = 1 := by
    apply nonedge_of_false
    exact fun e => u.property ((outCount_pos_iff R _).mpr ⟨_,e⟩)
  have lower (R : Fin n → Fin n → Prop) [DecidableRel R] (flat : ∀ {x y z}, R x y → ¬ R y z)
      (x) (y : {z // 0 < outCount R z}) : F R x (.inl y) = 1 := by
    apply nonedge_of_false
    obtain ⟨z,h⟩ := (outCount_pos_iff R _).mp y.property
    exact fun e => flat e h
  have c (R : Fin n → Fin n → Prop) [DecidableRel R] :
      Fintype.card {z // ¬ 0 < outCount R z} = Fintype.card {z // outCount R z = 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by omega)
  have up := (c r).trans ((zero_degree_count deck hkn S nonzero src dst degreeBudget).trans (c s).symm)
  have size (R : Fin n → Fin n → Prop) [DecidableRel R] :
      Fintype.card {z // 0 < outCount R z} + Fintype.card {z // ¬ 0 < outCount R z} = n := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using Fintype.card_congr (eqSplit R)
  have lo : Fintype.card {z // 0 < outCount r z} = Fintype.card {z // 0 < outCount s z} := by
    have a := size r
    have b := size s
    omega
  have lift (R : Fin n → Fin n → Prop) [DecidableRel R] (i j : ℕ) :
      rectangleMoment (F R) i j = rectangleMoment (nonedgeValue R) i j :=
    rectangleMoment_congr (eqSplit R) (eqSplit R) _ _ (fun _ _ => rfl) i j
  exact bipartite_complement_rectangles (F r) (F s) (upper r) (upper s) (lower r hr) (lower s hs)
    lo up (fun i j hij => (lift r i j).trans ((raw_complement_rectangle deck hkn i j hij).trans (lift s i j).symm)) p q budget

#print axioms bipartite_deck_nonedges

end DeckLocal.RigidCore

