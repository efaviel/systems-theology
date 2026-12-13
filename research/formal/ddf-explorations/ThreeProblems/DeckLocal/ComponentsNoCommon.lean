import DeckLocal.ComponentsMinimum
import DeckLocal.DeletionCone

/-! No pair attaining the unrestricted minimum shares a nonempty parallel factor. -/

namespace DeckLocal.Components

open Relation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A B : Type}

private theorem coned_connected {n : ℕ} (P : CausalSet (Fin n)) : InteriorConnected (Deletion.capped (Deletion.lower P)) := by
  apply interiorConnected_of_inner
  apply connected_iso (innerIso _ (RelIso.refl (Deletion.capped (Deletion.lower P)).before)).symm
  apply connected_iso (Deletion.lowerIso P).symm
  let low : Unit ⊕ Fin n := .inl ()
  have star (z) : EqvGen (Deletion.lowerRaw P.before) low z := by
    rcases z with u|i
    · exact .refl _
    · exact .rel _ _ trivial
  exact ⟨⟨low⟩,fun z w => .trans _ _ _ (.symm _ _ (star z)) (star w)⟩

/-- Equal full data on a pair of distinct remainders gives a bounded
collision immediately or after adjoining one common interior minimum. -/
theorem collision_from_distinct_data {m k : ℕ} (hk : 3 ≤ k) (X Y : CausalSet (Fin m))
    [DecidableRel X.before] [DecidableRel Y.before] (counts : CountsThrough k X.before Y.before)
    (homog : Deletion.HomogeneousCounts X.before Y.before) (degree : degreeProfile X.before=degreeProfile Y.before)
    (intervals : ∀ j,intervalAbundance X.before j=intervalAbundance Y.before j)
    (no : ¬Nonempty (X.before ≃r Y.before)) : m+2∈CollisionSizes k ∨ m+3∈ConnectedCollisionSizes k := by
  classical
  by_cases amb : IsoOrDual X.before Y.before
  · right
    obtain ⟨dual⟩ := amb.resolve_left no
    have cap : k ≤ m := by
      by_contra! small
      exact no (reconstruct_full counts (by simpa using small.le) rfl)
    have ds := Deletion.lower_decks (raw_deck_of_counts counts (le_refl _)) cap
    obtain ⟨five,decks'⟩ := Deletion.capped_full_data hk (Deletion.lower X) (Deletion.lower Y) ds
      (Deletion.lower_homogeneous homog) (Deletion.lower_degree degree) (Deletion.lower_intervals degree intervals)
    have different' := Deletion.breaks_dual (by omega) X Y counts no dual
    exact ⟨Deletion.capped (Deletion.lower X),Deletion.capped (Deletion.lower Y),inferInstance,inferInstance,
      five,fun j => decks' j (by omega),fun h => different' (Deletion.isoOrDual_addBounds_iff.mp h),
      coned_connected X,coned_connected Y⟩
  · left
    obtain ⟨five,decks'⟩ := Deletion.capped_full_data hk X Y (fun _ hj => raw_deck_of_counts counts hj) homog degree intervals
    exact ⟨Deletion.capped X,Deletion.capped Y,inferInstance,inferInstance,five,fun j => decks' j (by omega),
      fun h => amb (Deletion.isoOrDual_addBounds_iff.mp h)⟩

theorem collision_after_matched_remainders [Fintype A] [Fintype B] {k : ℕ} (hk : 3 ≤ k)
    (P : CausalSet A) (Q : CausalSet B) [DecidableRel P.before] [DecidableRel Q.before]
    (size : Nat.card A=Nat.card B) (different : ¬IsoOrDual P.before Q.before)
    {S : Set A} {T : Set B} {lr rl : Prop} (hs : matchesCut lr rl P.before S) (ht : matchesCut lr rl Q.before T)
    (shared : restrict P.before S ≃r restrict Q.before T)
    (hh : Deletion.HomogeneousCounts (restrict P.before Sᶜ) (restrict Q.before Tᶜ))
    (dd : degreeProfile (restrict P.before Sᶜ)=degreeProfile (restrict Q.before Tᶜ))
    (ii : ∀ j,intervalAbundance (restrict P.before Sᶜ) j=intervalAbundance (restrict Q.before Tᶜ) j)
    (cc : CountsThrough k (restrict P.before Sᶜ) (restrict Q.before Tᶜ)) :
    Sᶜ.ncard+2∈CollisionSizes k ∨ Sᶜ.ncard+3∈ConnectedCollisionSizes k := by
  classical
  have eq : S.ncard=T.ncard := Nat.card_congr shared.toEquiv
  have balance : Sᶜ.ncard=Tᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,eq,size]
  let e : Fin Sᶜ.ncard ≃ ↥(Sᶜ : Set A) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard])
  let f : Fin Sᶜ.ncard ≃ ↥(Tᶜ : Set B) := Fintype.equivOfCardEq (by rwa [Fintype.card_fin,Set.fintypeCard_eq_ncard])
  let X := reindexRestriction P e
  let Y := reindexRestriction Q f
  let a : X.before ≃r restrict P.before Sᶜ := ⟨e,Iff.rfl⟩
  let b : Y.before ≃r restrict Q.before Tᶜ := ⟨f,Iff.rfl⟩
  have counts := counts_congr a.symm b.symm cc
  have homog := Deletion.homogeneous_congr a.symm b.symm hh
  have degree := (degreeProfile_congr a).trans (dd.trans (degreeProfile_congr b).symm)
  have intervals (j : ℕ) := (intervalAbundance_congr a j).trans ((ii j).trans (intervalAbundance_congr b j).symm)
  have no : ¬Nonempty (X.before ≃r Y.before) := fun ⟨iso⟩ =>
    different (.inl (glue_iso hs ht shared (a.symm.trans (iso.trans b))))
  exact collision_from_distinct_data hk X Y counts homog degree intervals no

/-- A shared parallel factor can be deleted, with a one-event allowance
when its two remainders are nonisomorphic duals. -/
theorem collision_after_parallel_factor [Fintype A] [Fintype B] {k : ℕ} (hk : 3 ≤ k)
    (P : CausalSet A) (Q : CausalSet B) [DecidableRel P.before] [DecidableRel Q.before]
    (size : Nat.card A=Nat.card B) (hom : Deletion.HomogeneousCounts P.before Q.before)
    (degs : degreeProfile P.before=degreeProfile Q.before)
    (bins : ∀ j,intervalAbundance P.before j=intervalAbundance Q.before j)
    (decks : CountsThrough k P.before Q.before) (different : ¬IsoOrDual P.before Q.before)
    {S : Set A} {T : Set B} (hs : matchesCut False False P.before S) (ht : matchesCut False False Q.before T)
    (shared : restrict P.before S ≃r restrict Q.before T) :
    Sᶜ.ncard+2∈CollisionSizes k ∨ Sᶜ.ncard+3∈ConnectedCollisionSizes k := by
  obtain ⟨hh,dd,ii,cc⟩ := parallel_remainders hs ht shared hom degs bins decks
  exact collision_after_matched_remainders hk P Q size different hs ht shared hh dd ii cc

/-- A minimum unrestricted collision has no isomorphic nonempty parallel
factors in its actual two interiors, even when the factor is not self-dual. -/
theorem no_common_parallel_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} {T : Set {x | IsInterior B x}} (nonempty : S.Nonempty)
    (hs : matchesCut False False (inner A) S) (ht : matchesCut False False (inner B) T) :
    ¬Nonempty (restrict (inner A) S ≃r restrict (inner B) T) := by
  classical
  rintro ⟨shared⟩
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨hom,deg,bins,counts,ne,sa,sb⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  have pos : 0<S.ncard := Nat.card_pos_iff.mpr ⟨⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩,inferInstance⟩
  by_cases one : S.ncard=1
  · have tiny : T.ncard=1 := (show T.ncard=S.ncard from (Nat.card_congr shared.toEquiv).symm).trans one
    obtain ⟨x,only⟩ := Set.ncard_eq_one.mp tiny
    have unique (z) (hz : z∈T) : z=x := by rwa [only,Set.mem_singleton_iff] at hz
    have same (i j : T) : i=j := Subtype.ext ((unique _ i.property).trans (unique _ j.property).symm)
    apply no_shared_selfdual_at_minimum hk A B minimum five decks different nonempty hs ht shared
    refine ⟨⟨Equiv.refl _,?_⟩⟩
    intro i j
    obtain rfl := same i j
    rfl
  · have small := collision_after_parallel_factor hk (onInterior A) (onInterior B) (sa.trans sb.symm)
      hom deg bins counts ne hs ht shared
    have total := S.ncard_add_ncard_compl
    rcases small with un|con
    · have le := Nat.sInf_le un
      omega
    · have le := (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1.trans (Nat.sInf_le con)
      omega

#print axioms collision_after_parallel_factor
#print axioms no_common_parallel_at_minimum

end DeckLocal.Components
