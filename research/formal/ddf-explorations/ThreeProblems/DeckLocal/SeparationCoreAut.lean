import DeckLocal.SeparationFiniteOrbit

/-! The multiplicity of the intrinsic core as a named pattern is its
automorphism-group order. -/

namespace DeckLocal.Separation

open Finset DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem coreLabelings_eq_aut {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    coreLabelings r=Nat.card (CoreRel r ≃r CoreRel r) := by
  classical
  let I := ↥(crossCore r)
  let H (i j : I) := decide (r i.1 j.1)
  let X := copies H r
  let into (f : X) : CoreRel r ↪r r :=
    ⟨⟨f.1,(mem_copies.mp f.2).1⟩,fun {i j} => decide_eq_decide.mp ((mem_copies.mp f.2).2 i j)⟩
  choose perm map using fun f : X => core_occurrence_is_aut r (into f)
  let embed (p : CoreRel r ≃r CoreRel r) : X :=
    ⟨fun i => (p i).1,mem_copies.mpr ⟨Subtype.val_injective.comp p.injective,
      fun i j => decide_eq_decide.mpr p.map_rel_iff⟩⟩
  let e : X ≃ (CoreRel r ≃r CoreRel r) := {
    toFun := perm
    invFun := embed
    left_inv := fun f => Subtype.ext (funext fun i => map f i)
    right_inv := fun p => by
      apply DFunLike.ext
      intro i
      exact Subtype.ext (map (embed p) i)
  }
  exact (show X.card=Nat.card X by simp).trans (Nat.card_congr e)

/-- An intrinsic obstruction core with trivial automorphism group
uses one additional event to read its ambient joint degrees. -/
theorem rigid_core_reconstruct {n k : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (s : Fin n → Fin n → Prop) [DecidableRel s] (profile : degreeProfile P.before=degreeProfile s)
    (deck : SameDeck P.before s k) (hkn : k≤n) (room : (crossCore P.before).card+1≤k)
    [Subsingleton (CoreRel P.before ≃r CoreRel P.before)] : Nonempty (P.before ≃r s) := by
  apply orbit_core_reconstruct P s profile deck hkn
  rw [coreLabelings_eq_aut]
  have nz : Nonempty (CoreRel P.before ≃r CoreRel P.before) := ⟨RelIso.refl _⟩
  have small : Nat.card (CoreRel P.before ≃r CoreRel P.before) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,nz⟩
  omega

#print axioms coreLabelings_eq_aut
#print axioms rigid_core_reconstruct

end DeckLocal.Separation

