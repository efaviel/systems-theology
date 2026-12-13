import DeckLocal.RigidCorePlacementMath
import DeckLocal.RigidCoreSymmetry
import DeckLocal.RigidCoreUniform

/-! A twin quotient with d classes needs at most one extra card vertex per
distinct placement of its source multiplicity vector under automorphisms. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type*} [Fintype I]

/-- The number of distinct multiplicity vectors, before forgetting the names
of the quotient classes. -/
noncomputable def placementCount {I : Type*} [Fintype I] (H : I → I → Prop) (w : I → ℕ) : ℕ :=
  (weightOrbit (fun a : H ≃r H => a.toEquiv) w).card

theorem placement_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n)
    (bound : Fintype.card (Classes r) + placementCount (quotientRel r) (fiberSize (classOf r)) ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  let H := quotientRel r
  let w := fiberSize (classOf r)
  let perm := fun a : H ≃r H => a.toEquiv
  let U := weightOrbit perm w
  have size : Fintype.card (Classes r) + U.card ≤ k := bound
  have mem (a : H ≃r H) : (fun i => w (a i)) ∈ U := Finset.mem_image_of_mem _ (mem_univ a)
  have incl : w ∈ U := mem (RelIso.refl H)
  have pos := Finset.card_pos.mpr ⟨w,incl⟩
  have small : Fintype.card (Classes r) < k := by omega
  by_cases h : 2 ≤ U.card
  · obtain ⟨e⟩ := quotient_of_small deck hkn small
    let cs := e.toEquiv.symm ∘ classOf s
    have pr := fun x y => (quotient_pull r x y).symm
    have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
      (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
    have m := placement_moments deck hkn (quotient_twinFree r) (classOf r) cs (class_onto r) pr ps size
    obtain ⟨a,ha⟩ := orbit_placements_identified perm (RelIso.refl H) (fun _ => rfl) w (fiberSize cs) h m
    let adjusted := a.toEquiv ∘ cs
    have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans a.map_rel_iff.symm
    apply isomorphic_of_fibers (classOf r) adjusted pr ps'
    intro i
    have eq : Nat.card {x // adjusted x = i} = fiberSize cs (a.symm i) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => a.toEquiv.eq_symm_apply.symm)
    have paired := ha (a.symm i)
    change w i = Nat.card {x // adjusted x = i}
    have atPort : perm a (a.symm i) = i := a.toEquiv.apply_symm_apply i
    rw [atPort] at paired
    exact paired.trans eq.symm
  · apply orbit_constant_reconstruct deck hkn small
    intro a i
    have same : (fun j => w (a j)) = w :=
      Finset.card_le_one.mp (by omega : U.card ≤ 1) _ (mem a) _ incl
    exact congrFun same i

#print axioms placement_reconstruct

end DeckLocal.RigidCore
