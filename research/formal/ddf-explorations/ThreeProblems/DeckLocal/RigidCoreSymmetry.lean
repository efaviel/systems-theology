import DeckLocal.RigidCoreOrbit
import DeckLocal.RigidCorePolynomials

/-! A finite twin quotient with g automorphisms needs at most g additional
card vertices for the recovery of arbitrary fiber multiplicities. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem placement_moments {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {I : Type*} [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    {b : ℕ} (size : Fintype.card I + b ≤ k) :
    HasMoments (fun (g : H ≃r H) (i : I) => g i) (fiberSize cr) (fiberSize cs) b := by
  classical
  intro d deg
  let J := (i : I) × Fin (d i)
  let mark : J → I := fun z => z.1
  have card : Fintype.card J = ∑ i, d i := by simp [J,Fintype.card_sigma]
  have bound : Fintype.card I + Fintype.card J ≤ k := by omega
  have m := orbit_moment deck hkn free cr cs onto pr ps mark bound
  have prodForm (f : I → ℕ) (g : H ≃r H) :
      (∏ z : J, f (g (mark z))) = ∏ i, f (g i) ^ d i := by
    change (∏ z : (i : I) × Fin (d i), f (g z.1)) = _
    rw [Fintype.prod_sigma]
    simp
  simpa only [prodForm] using m

theorem aligned_by_orbit {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) {I : Type*} [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (size : Fintype.card I + Fintype.card (H ≃r H) ≤ k) :
    ∃ a : H ≃r H, ∀ i, fiberSize cs (a i) = fiberSize cr i := by
  classical
  let move := fun (g : H ≃r H) (i : I) => g i
  have moments := placement_moments deck hkn free cr cs onto pr ps size
  have permute (z : H ≃r H) :
      ∃ e : (H ≃r H) ≃ (H ≃r H), ∀ g i, move (e g) i = move z (move g i) := by
    exact ⟨{ toFun := fun g => g.trans z
             invFun := fun g => g.trans z.symm
             left_inv := fun g => by ext i; simp
             right_inv := fun g => by ext i; simp },fun _ _ => rfl⟩
  exact orbit_identified move (RelIso.refl H) (fun _ => rfl) permute _ _ moments

theorem symmetry_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n)
    (size : Fintype.card (Classes r) + Nat.card (quotientRel r ≃r quotientRel r) ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  let H := quotientRel r
  have cardinal : Nat.card (H ≃r H) = Fintype.card (H ≃r H) := Nat.card_eq_fintype_card
  have pos : 0 < Fintype.card (H ≃r H) := Fintype.card_pos_iff.mpr ⟨RelIso.refl H⟩
  change Fintype.card (Classes r) + Nat.card (H ≃r H) ≤ k at size
  rw [cardinal] at size
  obtain ⟨e⟩ := quotient_of_small deck hkn (by omega)
  let cs := e.toEquiv.symm ∘ classOf s
  have pr := fun x y => (quotient_pull r x y).symm
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    (quotient_pull s x y).symm.trans e.symm.map_rel_iff.symm
  obtain ⟨a,ha⟩ := aligned_by_orbit deck hkn (quotient_twinFree r)
    (classOf r) cs (class_onto r) pr ps size
  let adjusted := a.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) :=
    (ps x y).trans a.symm.map_rel_iff.symm
  apply isomorphic_of_fibers (classOf r) adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (a i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => a.toEquiv.symm_apply_eq)
  exact (ha i).symm.trans eq.symm

#print axioms aligned_by_orbit
#print axioms symmetry_reconstruct

end DeckLocal.RigidCore
