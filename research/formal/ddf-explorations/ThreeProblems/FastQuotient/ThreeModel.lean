import FastQuotient.ThreeSeparation
import FastQuotient.WeightedMoments

namespace FastQuotient.Three
open Finset DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

/-- Every positive weighting of the three displayed nine-vertex quotients
with total fifteen is reconstructed against an unrestricted ordinary deck mate. -/
theorem reconstruct_of_data {r s : Fin 15 → Fin 15 → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (m : ℕ) (hm : listed m) (cr : Fin 15 → V)
    (onr : Function.Surjective cr) (pr : ∀ x y, r x y ↔ edge m (cr x) (cr y))
    (measure : ∀ cs : Fin 15 → V, (∀ x y, s x y ↔ edge m (cs x) (cs y)) →
      data m (encode (fiberSize cr)) = data m (encode (fiberSize cs))) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨free,flatH,liveH⟩ := shapeFacts hm
  let source := quotient_model free cr onr pr
  have size : Fintype.card (Classes r) = 9 := (Fintype.card_congr source.toEquiv).trans (Fintype.card_fin 9)
  have flatR : HeightTwo r := fun xy yz => flatH ((pr _ _).mp xy) ((pr _ _).mp yz)
  have liveR : NoIsolate r := by
    intro x
    obtain ⟨v,hv⟩ := liveH (cr x)
    obtain ⟨y,rfl⟩ := onr v
    exact ⟨y,hv.imp (pr _ _).mpr (pr _ _).mpr⟩
  obtain ⟨_,⟨same⟩⟩ := odd_height_two_rank deck (by decide) (by decide) (by decide) size flatR liveR
  let e := same.trans source
  let cs := e.toEquiv ∘ classOf s
  have ons : Function.Surjective cs := e.surjective.comp (class_onto s)
  have ps (x y) : s x y ↔ edge m (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.map_rel_iff.symm
  have encoded (c : Fin 15 → V) (on : Function.Surjective c) :
      encode (fiberSize c) ∈ codes 9 6 ∧ weight (encode (fiberSize c)) = fiberSize c := by
    apply encode_valid
    · intro i
      obtain ⟨x,hx⟩ := on i
      exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
    · simpa only [Nat.card_sigma,Nat.card_fin,fiberSize] using Nat.card_congr (Equiv.sigmaFiberEquiv c)
  obtain ⟨lr,ur⟩ := encoded cr onr
  obtain ⟨ls,us⟩ := encoded cs ons
  have equality := measure cs ps
  have code := three_certificates hm lr ls equality
  obtain ⟨a,ha⟩ := auto_to_canonical hm (encode (fiberSize cr))
  obtain ⟨b,hb⟩ := auto_to_canonical hm (encode (fiberSize cs))
  let g := a.symm.trans b
  have aligned (i : V) : fiberSize cr i = fiberSize cs (g i) := by
    have lhs := ha (a.symm i)
    have rhs := hb (a.symm i)
    rw [code,ur,a.apply_symm_apply] at lhs
    rw [us] at rhs
    exact lhs.symm.trans rhs
  let adjusted := g.toEquiv.symm ∘ cs
  have adj (x y) : s x y ↔ edge m (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr adj
  intro i
  have point : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => g.toEquiv.symm_apply_eq)
  exact (aligned i).trans point.symm

#print axioms reconstruct_of_data

end FastQuotient.Three

