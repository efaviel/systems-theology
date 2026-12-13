import DeckFour.Coverage
import DeckLocal.ComponentsConnected
import DeckLocal.RigidCoreWeights

/-! Every connected twin-free strict order on at most four vertices is rigid.
The finite check ranges over the already verified small linear-extension cover. -/

namespace DeckLocal.EightAtSeventeen.Separate

open DeckLocal.RigidCore DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

theorem constant_connected {A T : Type} {H : A → A → Prop} (conn : Connected H)
    (f : A → T) (edges : ∀ i j, H i j → f i = f j) (i j : A) : f i = f j := by
  have path := conn.2 i j
  induction path with
  | rel x y h => exact edges x y h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ lh rh => exact lh.trans rh

private instance {n a : ℕ} : DecidableRel (DeckFour.rel n a) := fun i j =>
  inferInstanceAs (Decidable (DeckFour.edge a i.val j.val = true))

private def rigidRow (n z : ℕ) : Bool :=
  let R := DeckFour.rel n (DeckFour.code z)
  decide ((∀ x y : Fin n, (∀ j, (R x j ↔ R y j) ∧ (R j x ↔ R j y)) → x = y) →
    (∀ c : Fin n → Bool, (∀ x y, R x y → c x = c y) → ∀ x y, c x = c y) →
    ∀ f : Fin n → Fin n, (∀ x y, R (f x) (f y) ↔ R x y) → ∀ x, f x = x)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_rows {n : ℕ} (bound : n ≤ 4) :
    ∃ t : DeckFour.Table, DeckFour.Covers n t ∧ t.flatten.all (rigidRow n) = true := by
  interval_cases n
  · exact ⟨_,DeckFour.cover0,by decide +kernel⟩
  · exact ⟨_,DeckFour.cover1,by decide +kernel⟩
  · exact ⟨_,DeckFour.cover2,by decide +kernel⟩
  · exact ⟨_,DeckFour.cover3,by decide +kernel⟩
  · exact ⟨_,DeckFour.cover4,by decide +kernel⟩

private theorem free_image {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s)
    (free : TwinFree r) : TwinFree s := by
  intro x y obs
  apply e.symm.injective
  apply free
  funext z
  have atPoint (v : B) : profile r (e.symm v) z = profile s v (e z) := by
    simpa only [e.apply_symm_apply] using (profile_of_copy e (fun _ _ => e.map_rel_iff) (e.symm v) z).symm
  exact (atPoint x).trans ((congrFun obs _).trans (atPoint y).symm)

theorem rigid_of_four {A : Type} [Fintype A] {H : A → A → Prop}
    (irr : ∀ x, ¬H x x) (trans : ∀ {x y z}, H x y → H y z → H x z)
    (conn : Connected H) (free : TwinFree H) (bound : Fintype.card A ≤ 4) : Rigid H := by
  classical
  let P : CausalSet A := ⟨H,irr,@fun _ _ _ => trans,fun _ _ => Set.toFinite _⟩
  obtain ⟨q,up,tr,⟨order⟩⟩ := exists_upperTriangular_iso (rfl : Fintype.card A = Fintype.card A) P
  obtain ⟨t,cover,rows⟩ := small_rows bound
  obtain ⟨z,hz,⟨rep⟩⟩ := cover q up tr
  let R := DeckFour.rel (Fintype.card A) (DeckFour.code z)
  let e : H ≃r R := order.trans rep
  have fre := free_image e free
  have con := connected_iso e conn
  have valid := List.all_eq_true.mp rows z hz
  unfold rigidRow at valid
  rw [decide_eq_true_eq] at valid
  have fixed := valid (fun x y tests => fre (funext fun i =>
    Prod.ext (propext (tests i).1) (propext (tests i).2))) (fun c => constant_connected con c)
  intro g x
  let h : R ≃r R := (e.symm.trans g).trans e
  have eq := fixed h (fun _ _ => h.map_rel_iff) (e x)
  change e (g (e.symm (e x))) = e x at eq
  rw [e.symm_apply_apply] at eq
  exact e.injective eq

#print axioms rigid_of_four

end DeckLocal.EightAtSeventeen.Separate
