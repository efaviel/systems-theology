import DeckLocal.DeletionHomogeneous
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise

/-! Homogeneous embedding counts give both complete production histograms. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private abbrev ascending (j : ℕ) := fun i l : Fin j => i<l
private abbrev discrete (j : ℕ) := fun _ _ : Fin j => False

private abbrev allApart {α : Type} (r : α → α → Prop) (S : Finset α) : Prop :=
  DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain r S

private def wordMap (P : CausalSet A) [DecidableRel P.before] (j : ℕ) (f : ascending j ↪r P.before) :
    ↥(chainWords P.before j) := by
  let : Trans P.before P.before P.before := ⟨fun h h' => P.trans h h'⟩
  exact ⟨List.ofFn f,(mem_chainWords P.before j _).mpr ⟨List.length_ofFn,_root_.List.isChain_iff_pairwise.mpr
    (List.pairwise_ofFn.mpr (fun {_ _} h => f.map_rel_iff.mpr h))⟩⟩

private theorem wordMap_bijective (P : CausalSet A) [DecidableRel P.before] (j : ℕ) :
    Function.Bijective (wordMap P j) := by
  let : Trans P.before P.before P.before := ⟨fun h h' => P.trans h h'⟩
  constructor
  · intro f g h
    exact RelEmbedding.ext (congrFun (List.ofFn_injective (congrArg Subtype.val h)))
  · rintro ⟨w,hw⟩
    obtain ⟨size,chain⟩ := (mem_chainWords P.before j w).mp hw
    subst j
    have pair := List.isChain_iff_pairwise.mp chain
    let f : ascending w.length ↪r P.before := {
      toFun := w.get
      inj' := by
        intro i l eq
        rcases lt_trichotomy i l with low|same|high
        · exact (P.irrefl _ (eq ▸ pair.rel_get_of_lt low)).elim
        · exact same
        · exact (P.irrefl _ (eq ▸ pair.rel_get_of_lt high)).elim
      map_rel_iff' := by
        intro i l
        constructor
        · intro h
          rcases lt_trichotomy i l with low|same|high
          · exact low
          · exact (P.irrefl _ (same ▸ h)).elim
          · exact (P.asymm h (pair.rel_get_of_lt high)).elim
        · exact fun low => pair.rel_get_of_lt low }
    exact ⟨f,Subtype.ext (List.ofFn_get w)⟩

theorem chainHistogram_embeddings (P : CausalSet A) [DecidableRel P.before] (j : ℕ) :
    chainHistogram P.before j = Nat.card (ascending j ↪r P.before) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (wordMap_bijective P j)),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

omit [Fintype A] [DecidableEq A] in
private theorem antichain_iff_shape (r : A → A → Prop) {S : Finset A} {j : ℕ} (c : S.card=j) :
    allApart r S ↔ shape (discrete j) = shape (restrict r S) := by
  constructor
  · intro h
    let f : Fin j ≃ S := Fintype.equivOfCardEq (by simp [c])
    exact shape_eq_iff.mpr ⟨⟨f,fun {x y} => iff_false_intro
      (h (f x).val (f x).property (f y).val (f y).property)⟩⟩
  · intro eq x hx y hy e
    obtain ⟨f⟩ := shape_eq_iff.mp eq
    obtain ⟨u,hu⟩ := f.surjective ⟨x,hx⟩
    obtain ⟨v,hv⟩ := f.surjective ⟨y,hy⟩
    exact f.map_rel_iff.mp (show restrict r S (f u) (f v) by rwa [hu,hv])

theorem antichainHistogram_shapes (r : A → A → Prop) [DecidableRel r] (j : ℕ) :
    antichainHistogram r j=(induced r univ j).count (shape (discrete j)) := by
  classical
  rw [antichainHistogram,induced,Multiset.count_map]
  change ((univ : Finset A).powersetCard j |>.filter (allApart r)).card =
    (((univ : Finset A).powersetCard j).filter (fun S => shape (discrete j)=shape (restrict r S))).card
  congr 1
  apply Finset.filter_congr
  intro S hs
  exact antichain_iff_shape r (mem_powersetCard.mp hs).2

theorem homogeneous_histograms (P : CausalSet A) (Q : CausalSet B)
    [DecidableRel P.before] [DecidableRel Q.before] (h : HomogeneousCounts P.before Q.before) (j : ℕ) :
    chainHistogram P.before j=chainHistogram Q.before j ∧
      antichainHistogram P.before j=antichainHistogram Q.before j := by
  constructor
  · rw [chainHistogram_embeddings,chainHistogram_embeddings]
    exact h _ _ (.inl fun _ _ ne => lt_or_gt_of_ne ne)
  · rw [antichainHistogram_shapes,antichainHistogram_shapes]
    let p := discrete j
    have cnt := h (Fin j) p (.inr fun _ _ => id)
    rw [Components.embeddings_eq_multiplicity,Components.embeddings_eq_multiplicity,Fintype.card_fin] at cnt
    let : Finite (p ≃r p) := Finite.of_injective (fun f : p ≃r p => (f : Fin j → Fin j))
      (fun f g eq => RelIso.ext (congrFun eq))
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos_iff.mpr ⟨⟨RelIso.refl p⟩,inferInstance⟩) cnt

#print axioms homogeneous_histograms

end DeckLocal.Deletion
