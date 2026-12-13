import DeckLocal.RigidCoreOrbitSeven
import DeckLocal.RigidCoreOrbitLevels
import DeckLocal.RigidCoreUniformPoint
import DeckLocal.RigidCoreSix
import DeckLocal.RigidCoreSymmetry

/-! Nine cards reconstruct arbitrary multiplicities on every strict poset
with at most seven two-sided twin classes. -/

namespace DeckLocal.RigidCore

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem seven_class_nine {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (large : 9 ≤ n) (irr : ∀ x, ¬ r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (few : Fintype.card (Classes r) ≤ 7) :
    Nonempty (r ≃r s) := by
  classical
  by_cases small : Fintype.card (Classes r) ≤ 6
  · exact six_class_nine deck large irr tr small
  have seven : Fintype.card (Classes r) = 7 := by omega
  let H := quotientRel r
  have hirr (x : Classes r) : ¬ H x x := irr (representative r x)
  have htr : ∀ {x y z}, H x y → H y z → H x z := fun a b => tr a b
  rcases seven_orbit_options H (quotient_twinFree r) hirr htr few with autos|⟨x,y,dis,cx,cy⟩
  · exact symmetry_reconstruct deck large ((Nat.add_le_add_left autos _).trans (by omega))
  obtain ⟨q,a,b,ab,free,ca,cb,both,uniform⟩ :=
    triple_orbit_levels H (quotient_twinFree r) hirr htr seven dis cx cy
  let C := {z : Classes r // z ≠ q}
  let P := deletedRel H q
  let L := {i : C // predNumber P i = a}
  let : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card {i // predNumber (deletedRel H q) i = a}; omega)
  obtain ⟨off,⟨f⟩⟩ := two_triples_shape P free (fun x => hirr x.val) (fun e d => htr e d) ab ca cb both
  let E : Option (L ⊕ L) ≃ Classes r := f.toEquiv.optionCongr.trans (Equiv.optionSubtypeNe q)
  let K : Option (L ⊕ L) → Option (L ⊕ L) → Prop := fun u v => H (E u) (E v)
  have old (u v : L ⊕ L) : K (some u) (some v) ↔ pairedRelation off u v := f.map_rel_iff
  have side : SideUniform K := by
    intro t i j
    obtain ⟨g,hg⟩ := paired_full off (Equiv.swap i j)
    have hit : g (crownRole t i) = crownRole t j := by simpa only [Equiv.swap_apply_left] using hg t i
    let h := f.symm.trans (g.trans f)
    have image : h (f (crownRole t i)) = f (crownRole t j) := by
      change f (g (f.symm (f _))) = f _
      rw [f.symm_apply_apply,hit]
    apply uniform
    exact (pred_invariant P h _).symm.trans (congrArg (predNumber P) image)
  let color := E.symm ∘ classOf r
  apply uniform_point_reconstruct deck large off K old side color (E.symm.surjective.comp (class_onto r))
  · intro u v
    change r u v ↔ H (E (E.symm _)) (E (E.symm _))
    rw [E.apply_symm_apply,E.apply_symm_apply]
    exact (quotient_pull r _ _).symm
  · change 3 * Fintype.card {i // predNumber (deletedRel H q) i = a} ≤ 9
    rw [ca]

#print axioms seven_class_nine

end DeckLocal.RigidCore

