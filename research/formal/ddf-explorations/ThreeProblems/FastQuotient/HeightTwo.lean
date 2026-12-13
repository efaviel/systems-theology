import FastQuotient.Recognition
import DeckFork.Middle

/-! Recovering an odd-size height-two twin quotient at its exact card budget. -/

namespace FastQuotient
open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

def HeightTwo {U : Type*} (r : U → U → Prop) := ∀ {x y z}, r x y → ¬r y z

private theorem flat_deck {k n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hn : k ≤ n) (room : 3 ≤ k) (flat : HeightTwo r) : HeightTwo s := by
  intro x y z xy yz
  let v : Fin 3 → Fin n := ![x,y,z]
  obtain ⟨f,hf,_⟩ := DeckFork.transferTuple (DeckLocal.sameDeck_symm deck) hn room v
  exact flat ((hf 0 1).mpr xy) ((hf 1 2).mpr yz)

private theorem free_pull {U V : Type*} {r : U → U → Prop} {s : V → V → Prop}
    (e : r ≃r s) (free : TwinFree s) : TwinFree r := by
  intro i j eq
  apply e.injective
  apply free
  funext t
  obtain ⟨z,rfl⟩ := e.surjective t
  have atPoint (v) : profile s (e v) (e z) = profile r v z := profile_of_copy e
    (fun _ _ => e.map_rel_iff) v z
  exact (atPoint _).trans ((congrFun eq z).trans (atPoint _).symm)

private theorem matrix_of_flat {m k : ℕ} (K : Fin m → Fin m → Prop) (flat : HeightTwo K)
    (free : TwinFree K) (size : m = k+1) (room : 3 ≤ k) (odd : Odd k)
    {A : Type} [Fintype A] (H : A → A → Prop) (live : NoIsolate H)
    (uniform : UniformCards K H k) : False := by
  classical
  have edge : ∃ x y, K x y := by
    by_contra! none
    have uniq : Subsingleton (Fin m) := ⟨fun x y => free (by funext z; simp [profile,none])⟩
    have bound := Fintype.card_le_one_iff_subsingleton.mpr uniq
    simp only [Fintype.card_fin] at bound
    omega
  obtain ⟨u,v,edge⟩ := edge
  let pred := fun x => ∃ y, K x y
  let X := {x // pred x}
  let Y := {y // ¬pred y}
  let b (x : X) (y : Y) := decide (K x.val y.val)
  let split : X ⊕ Y ≃ Fin m := Equiv.sumCompl pred
  let e : bip b ≃r K := {
    toEquiv := split
    map_rel_iff' := by
      rintro (x|x) (y|y)
      · change K x.val y.val ↔ False
        obtain ⟨z,yz⟩ := y.property
        exact ⟨fun xy => flat xy yz,False.elim⟩
      · change K x.val y.val ↔ decide (K x.val y.val) = true
        simp only [decide_eq_true_eq]
      · change K x.val y.val ↔ False
        exact ⟨fun xy => x.property ⟨_,xy⟩,False.elim⟩
      · change K x.val y.val ↔ False
        exact ⟨fun xy => x.property ⟨_,xy⟩,False.elim⟩ }
  let _ : Nonempty X := ⟨⟨u,v,edge⟩⟩
  let _ : Nonempty Y := ⟨⟨v,by rintro ⟨z,vz⟩; exact flat edge vz⟩⟩
  have rows : rowsUsed b := by
    intro x
    obtain ⟨y,xy⟩ := x.property
    exact ⟨⟨y,by rintro ⟨z,yz⟩; exact flat xy yz⟩,decide_eq_true xy⟩
  have num : Fintype.card X + Fintype.card Y = k+1 := by
    simpa only [Fintype.card_sum,Fintype.card_fin,size] using Fintype.card_congr split
  have sides := free_sides (free_pull e free)
  exact no_uniform_odd odd b sides.1 sides.2 rows num H live
    (fun I _ T hc hf emb => uniform I T hc hf (emb.trans e.toRelEmbedding))

/-- An exact ordinary k-deck determines the unweighted quotient of every
isolate-free height-two relation with exactly k distinct two-sided
neighborhoods, for odd k at least three. The rival relation is arbitrary. -/
theorem odd_height_two_rank {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hn : k ≤ n) (room : 3 ≤ k) (odd : Odd k)
    (size : Fintype.card (Classes r) = k) (flat : HeightTwo r) (used : NoIsolate r) :
    Fintype.card (Classes s) = k ∧ Nonempty (quotientRel s ≃r quotientRel r) := by
  have lo := (class_threshold deck hn k le_rfl).mp size.ge
  have flatS : HeightTwo s := flat_deck deck hn room flat
  have live : NoIsolate (quotientRel r) := by
    intro c
    obtain ⟨x,rfl⟩ := class_onto r c
    obtain ⟨y,xy⟩ := used x
    exact ⟨classOf r y,xy.imp (quotient_pull r _ _).mpr (quotient_pull r _ _).mpr⟩
  have same : Fintype.card (Classes s) = k := by
    by_contra ne
    obtain ⟨a,free⟩ := free_subcopy (quotientRel s) (quotient_twinFree s) (k+1) (by omega)
    let K := fun i j => quotientRel s (a i) (a j)
    let e : K ↪r s := (show K ↪r quotientRel s from ⟨a,Iff.rfl⟩).trans (representatives s)
    have FK : HeightTwo K := fun h₁ h₂ => flatS (e.map_rel_iff.mpr h₁) (e.map_rel_iff.mpr h₂)
    exact matrix_of_flat K FK free rfl room odd _ live
      (fun I _ T card tf em => fullCardIso deck hn size T card tf (em.trans e))
  exact ⟨same,equalRankIso deck hn size same⟩

#print axioms odd_height_two_rank

end
end FastQuotient

