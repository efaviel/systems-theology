import DeckLocal.ComponentsMargins
import DeckLocal.ComponentsDeck
import DeckLocal.DeletionHomogeneousIff

/-! Removing a shared parallel factor preserves full histogram and interval data. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

theorem degree_parallel (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b] :
    degreeProfile (join False False a b)=degreeProfile a+degreeProfile b := by
  classical
  unfold degreeProfile
  rw [←univ_disjSum_univ,val_disjSum,Multiset.map_disjSum]
  simp [out_left,in_left,out_right,in_right]

private theorem points_ll (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b]
    (x y : A) : (intervalPoints (join False False a b) (.inl x) (.inl y)).card=(intervalPoints a x y).card := by
  classical
  unfold intervalPoints
  rw [filter_sum_card]
  simp [join]
  exact filter_card_irrel _ _ _ _

private theorem points_rr (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b]
    (x y : B) : (intervalPoints (join False False a b) (.inr x) (.inr y)).card=(intervalPoints b x y).card := by
  classical
  unfold intervalPoints
  rw [filter_sum_card]
  simp [join]
  exact filter_card_irrel _ _ _ _

theorem bins_parallel (a : A → A → Prop) (b : B → B → Prop) [DecidableRel a] [DecidableRel b] (t : ℕ) :
    intervalAbundance (join False False a b) t=intervalAbundance a t+intervalAbundance b t := by
  classical
  let L : A×A ↪ (A⊕B)×(A⊕B) := ⟨fun z => (.inl z.1,.inl z.2),fun _ _ h => Prod.ext
    (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))⟩
  let R : B×B ↪ (A⊕B)×(A⊕B) := ⟨fun z => (.inr z.1,.inr z.2),fun _ _ h => Prod.ext
    (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))⟩
  let F := univ.filter fun z : A×A => a z.1 z.2 ∧ (intervalPoints a z.1 z.2).card=t
  let G := univ.filter fun z : B×B => b z.1 z.2 ∧ (intervalPoints b z.1 z.2).card=t
  let p := join False False a b
  let U := univ.filter fun z : (A⊕B)×(A⊕B) => p z.1 z.2 ∧ (intervalPoints p z.1 z.2).card=t
  have la (z : A×A) : L z=(.inl z.1,.inl z.2) := rfl
  have ra (z : B×B) : R z=(.inr z.1,.inr z.2) := rfl
  have partition : U=F.map L ∪ G.map R := by
    ext z
    rcases z with ⟨u|i,v|j⟩ <;>
      simp only [U,p,F,G,mem_union,mem_map,mem_filter,mem_univ,true_and,la,ra,points_ll,points_rr] <;>
      simp [join,Prod.exists]
  have dis : Disjoint (F.map L) (G.map R) := by
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨w,_,hw⟩ := mem_map.mp hb
    rw [ra,la] at hw
    exact Sum.inr_ne_inl (Prod.mk.inj hw).1
  change U.card=F.card+G.card
  rw [partition,card_union_of_disjoint dis,card_map,card_map]

/-- Once a common parallel factor has been identified, every chain and
antichain count, ordered degree, open interval bin and induced pattern count
through the same budget survives on its two complements. -/
theorem parallel_remainders {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] {S : Set A} {T : Set B} {k : ℕ}
    (hs : matchesCut False False r S) (ht : matchesCut False False s T)
    (shared : restrict r S ≃r restrict s T) (hom : Deletion.HomogeneousCounts r s)
    (degs : degreeProfile r=degreeProfile s) (bins : ∀ j,intervalAbundance r j=intervalAbundance s j)
    (decks : CountsThrough k r s) :
    Deletion.HomogeneousCounts (restrict r Sᶜ) (restrict s Tᶜ) ∧
      degreeProfile (restrict r Sᶜ)=degreeProfile (restrict s Tᶜ) ∧
      (∀ j,intervalAbundance (restrict r Sᶜ) j=intervalAbundance (restrict s Tᶜ) j) ∧
      CountsThrough k (restrict r Sᶜ) (restrict s Tᶜ) := by
  classical
  let e := cutIso hs
  let f := (joinCongr False False shared (RelIso.refl (restrict s Tᶜ))).trans (cutIso ht)
  have h := Deletion.homogeneous_congr e.symm f.symm hom
  have d := (degreeProfile_congr e).trans (degs.trans (degreeProfile_congr f).symm)
  rw [degree_parallel,degree_parallel] at d
  refine ⟨(Deletion.homogeneous_join_iff _ False False).mp h,add_left_cancel d,?_,strip_common hs ht shared decks⟩
  intro j
  have z := (intervalAbundance_congr e j).trans ((bins j).trans (intervalAbundance_congr f j).symm)
  rw [bins_parallel,bins_parallel] at z
  exact Nat.add_left_cancel z

#print axioms parallel_remainders

end DeckLocal.Components
