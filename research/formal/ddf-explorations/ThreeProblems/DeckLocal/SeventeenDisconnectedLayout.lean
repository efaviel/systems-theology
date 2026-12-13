import DeckLocal.SeventeenDisconnectedObstruction

/-! The two attachments can be recognized using six named events, with
arbitrary labels on the remaining nine. -/

namespace DeckLocal.Seventeen.Switch

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

structure Layout (P : CausalSet (Fin 15)) (sw : Bool) where
  v : Fin 6 ↪ Fin 15
  inside : ∀ i j,P.before (v i) (v j) ↔ boundary sw i j
  below : ∀ x,x∉Set.range v → ∀ i,P.before x (v i) ↔ i∉free
  above : ∀ i x,x∉Set.range v → ¬P.before (v i) x

theorem Layout.chart {P : CausalSet (Fin 15)} {sw : Bool} (L : Layout P sw) :
    ∃ R : CausalSet (Fin 9),Nonempty (joined R.before sw ≃r P.before) := by
  classical
  let V := Set.range L.v
  have count : Fintype.card V=6 := (Fintype.card_congr (Equiv.ofInjective L.v L.v.injective)).symm.trans (Fintype.card_fin _)
  have rest : Fintype.card (Vᶜ : Set (Fin 15))=9 := by
    have t := V.ncard_add_ncard_compl
    rw [Nat.card_fin,←Set.fintypeCard_eq_ncard,←Set.fintypeCard_eq_ncard] at t
    omega
  let e : Fin 9 ≃ (Vᶜ : Set (Fin 15)) := (Fintype.equivFinOfCardEq rest).symm
  let R : CausalSet (Fin 9) := ⟨fun i j => P.before (e i).val (e j).val,fun i => P.irrefl _,fun a b => P.trans a b,fun _ _ => Set.toFinite _⟩
  let v : Fin 6 ≃ V := Equiv.ofInjective L.v L.v.injective
  let f : Fin 9 ⊕ Fin 6 ≃ Fin 15 := (e.sumCongr v).trans ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl V))
  refine ⟨R,⟨⟨f,?_⟩⟩⟩
  intro i j
  cases i with
  | inl a =>
    cases j with
    | inl b => rfl
    | inr b => exact L.below _ (e a).2 b
  | inr a =>
    cases j with
    | inl b => exact iff_false_intro (L.above a _ (e b).2)
    | inr b => exact L.inside a b

theorem incompatible_layouts {P Q : CausalSet (Fin 15)} [DecidableRel P.before] [DecidableRel Q.before]
    (left : Layout P false) (right : Layout Q true) :
    ∃ j,antichainHistogram P.before j≠antichainHistogram Q.before j := by
  classical
  obtain ⟨R,⟨e⟩⟩ := left.chart
  obtain ⟨S,⟨f⟩⟩ := right.chart
  obtain ⟨j,different⟩ := different_histograms R S
  exact ⟨j,fun same => different ((antichainHistogram_congr e j).trans (same.trans (antichainHistogram_congr f j).symm))⟩

#print axioms Layout.chart
#print axioms incompatible_layouts

end DeckLocal.Seventeen.Switch
