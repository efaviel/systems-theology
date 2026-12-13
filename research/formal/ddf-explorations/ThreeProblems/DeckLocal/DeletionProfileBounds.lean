import DeckLocal.DeletionEndpoint
import DeckLocal.DeletionHomogeneousIff

/-! Full ordinary data are equivalent before and after adjoining both distinguished endpoints. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

private theorem impossible_bin {m t : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before] (high : m ≤ t) :
    intervalAbundance P.before t=0 := by
  classical
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  rintro ⟨x,y⟩ _ ⟨_,size⟩
  have sub : intervalPoints P.before x y ⊆ univ.erase x := by
    intro z hz
    exact mem_erase.mpr ⟨fun eq => P.irrefl x (eq ▸ (mem_filter.mp hz).2.1),mem_univ _⟩
  have count := card_le_card sub
  rw [size,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at count
  have full := x.isLt
  omega

theorem intervals_capped_iff {m : ℕ} (P Q : CausalSet (Fin m)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) :
    (∀ t,intervalAbundance (addBoundsRel P.before) t=intervalAbundance (addBoundsRel Q.before) t) ↔
    ∀ t,intervalAbundance P.before t=intervalAbundance Q.before t := by
  classical
  refine ⟨?_,intervals_capped P Q profile⟩
  intro h t
  by_cases small : t < m
  · have z := h t
    rw [intervalAbundance_addBounds_lt _ small,intervalAbundance_addBounds_lt _ small] at z
    have out := congrArg (Multiset.countP (fun d : ℕ × ℕ => d.1=t)) profile
    have ins := congrArg (Multiset.countP (fun d : ℕ × ℕ => d.2=t)) profile
    simp only [degreeProfile,Multiset.countP_map,←Finset.filter_val,Finset.card_val] at out ins
    rw [out,ins] at z
    omega
  · rw [impossible_bin P (by omega),impossible_bin Q (by omega)]

theorem full_data_capped_iff {m k : ℕ} (hk : 3 ≤ k) (P Q : CausalSet (Fin m))
    [DecidableRel P.before] [DecidableRel Q.before] :
    (SameFiveInvariants (capped P) (capped Q) ∧ ∀ j ≤ k,SameDeck (capped P).before (capped Q).before j) ↔
      HomogeneousCounts P.before Q.before ∧ degreeProfile P.before=degreeProfile Q.before ∧
        (∀ t,intervalAbundance P.before t=intervalAbundance Q.before t) ∧ ∀ j ≤ k,SameDeck P.before Q.before j := by
  constructor
  · rintro ⟨five,decks⟩
    have h := homogeneous_of_histograms (capped P).toCausalSet (capped Q).toCausalSet five.1 five.2.2.1
    have degree := degree_capped_iff.mp five.2.2.2.1
    exact ⟨homogeneous_capped_iff.mp h,degree,(intervals_capped_iff P Q degree).mp five.2.1,
      (sameDeck_addBounds_iff _ _ _).mp decks⟩
  · rintro ⟨hom,deg,bins,decks⟩
    exact capped_full_data hk P Q decks hom deg bins

#print axioms full_data_capped_iff

end DeckLocal.Deletion
