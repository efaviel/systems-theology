import DeckLocal.SeventeenDisconnectedThree

/-! A minimum pair at the half-size deck budget contains no small totally
ordered parallel factor in either actual interior. -/

namespace DeckLocal.Seventeen

open DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

theorem raw_chain_transfer {n m k t : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (fit : k ≤ m) (half : m/2+2≤k) (pos : 0<t) (room : t+2≤k)
    (deck : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before)
    {S} (cut : matchesCut False False (inner A) S) (e : ChainRel t ≃r restrict (inner A) S) :
    ∃ T,matchesCut False False (inner B) T ∧ Nonempty (ChainRel t ≃r restrict (inner B) T) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  obtain ⟨T,c,⟨j⟩⟩ := chain_factor P Q pos deg (ds k (le_refl _)) fit half room (chart_cut f cut)
    (e.trans (imageChart f S))
  exact ⟨_,chart_cut g.symm c,⟨j.trans (imageChart g.symm T)⟩⟩

theorem no_chain_at_minimum {n m k t : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (hk : 3≤k) (fit : k ≤ m) (half : m/2+2≤k) (pos : 0<t) (room : t+2≤k)
    (minimum : n=sInf (CollisionSizes k)) (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k)
    (apart : ¬IsoOrDual A.before B.before) {S} (cut : matchesCut False False (inner A) S) :
    ¬Nonempty (ChainRel t ≃r restrict (inner A) S) := by
  rintro ⟨e⟩
  obtain ⟨T,d,⟨g⟩⟩ := raw_chain_transfer A B size fit half pos room deck five.2.2.2.1 cut e
  exact no_common_parallel_at_minimum hk A B minimum five (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
    apart ⟨(e 0).val,(e 0).2⟩ cut d ⟨e.symm.trans g⟩

#print axioms raw_chain_transfer
#print axioms no_chain_at_minimum

end DeckLocal.Seventeen
