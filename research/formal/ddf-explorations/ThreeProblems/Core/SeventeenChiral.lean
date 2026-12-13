import Core.SeventeenOrdinalMinimum
import Core.SeventeenReduction
import DeckDegrees.JointDegrees

/-! A directed order with a reversal-invariant nine-deck can supply
an actual bounded collision. At a minimum, removing one common
extremal interior point is the converse construction. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private def reversed {V : Type} [Finite V] (P : CausalSet V) : CausalSet V :=
  ⟨flipRel P.before,P.irrefl,fun h g => P.trans g h,fun _ _ => Set.toFinite _⟩

private instance {V : Type} [Finite V] (P : CausalSet V) [d : DecidableRel P.before] :
    DecidableRel (reversed P).before := fun x y => d y x

/-- Only two conditions are required in a search for a chiral interior.
The directed nine-deck already determines its joint degree profile. -/
def ChiralNine (m : ℕ) : Prop := ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before),
  SameDeck P.before (flipRel P.before) 9 ∧ ¬Nonempty (P.before ≃r flipRel P.before)

theorem chiral_nine_gives_connected {m : ℕ} (room : 9 ≤ m) (limit : m ≤ 15) (witness : ChiralNine m) :
    m+3∈ConnectedCollisionSizes 9 := by
  classical
  obtain ⟨P,decP,deck,ne⟩ := witness
  let Q := reversed P
  have raw : SameDeck P.before Q.before 9 := deck
  have deg := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P Q raw room limit
  have hom := Deletion.homogeneous_of_histograms P Q (fun j => (chainHistogram_flip P.before j).symm)
    (fun j => (antichainHistogram_flip P.before j).symm)
  have bins (j) : intervalAbundance P.before j=intervalAbundance Q.before j := (intervalAbundance_flip P.before j).symm
  rcases collision_from_distinct_data (by decide : 3≤9) P Q (counts_of_raw_deck raw room) hom deg bins ne with small|there
  · exact CollisionExtension.successor_connected (by decide) small
  · exact there

private theorem match_singleton {V W : Type} [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}
    [DecidableRel r] [DecidableRel s] (irr : ∀ x,¬r x x) (irs : ∀ x,¬s x x)
    (degree : degreeProfile r=degreeProfile s) {S : Set V} (one : S.ncard=1)
    (endCut : matchesCut True False r S ∨ matchesCut False True r S) :
    ∃ T : Set W, ((matchesCut True False r S ∧ matchesCut True False s T) ∨
      (matchesCut False True r S ∧ matchesCut False True s T)) ∧ Nonempty (restrict r S ≃r restrict s T) := by
  classical
  have fit {T : Set W} (same : S.ncard=T.ncard) : Nonempty (restrict r S ≃r restrict s T) := by
    let e : S ≃ T := Fintype.equivOfCardEq (by simpa only [Set.fintypeCard_eq_ncard] using same)
    let _ : Subsingleton S := Fintype.card_le_one_iff_subsingleton.mp (by rw [Set.fintypeCard_eq_ncard,one])
    refine ⟨⟨e,fun {x y} => ?_⟩⟩
    obtain rfl := Subsingleton.elim x y
    exact iff_of_false (irs (e x).1) (irr x.1)
  rcases endCut with h|h
  · obtain ⟨T,g,same,_⟩ := match_ordinal_profile degree h
    exact ⟨T,.inl ⟨h,g⟩,fit same⟩
  · have d := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degree).trans (degreeProfile_flip s).symm)
    have rev : matchesCut True False (flipRel r) S := fun x hx y hy => ⟨(h x hx y hy).2,(h x hx y hy).1⟩
    obtain ⟨T,g,same,_⟩ := match_ordinal_profile d rev
    have finalCut : matchesCut False True s T := fun x hx y hy => ⟨(g x hx y hy).2,(g x hx y hy).1⟩
    exact ⟨T,.inr ⟨h,finalCut⟩,fit same⟩

/-- If removing one common extreme point from a minimum collision
leaves two directed orders, those orders must be nonisomorphic duals. -/
theorem chiral_of_singleton_end {n m : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+3) (room : 9 ≤ m)
    (minimum : n=sInf (CollisionSizes 9)) (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) {S : Set {x | IsInterior A x}} (one : S.ncard=1)
    (endCut : matchesCut True False (inner A) S ∨ matchesCut False True (inner A) S) : ChiralNine m := by
  classical
  have decks (j : ℕ) (hj : j ≤ 9) := sameDeck_down deck (by omega) hj
  obtain ⟨hom,deg,bins,counts,ne,sa,sb⟩ := actual_interior_full (m:=m+1) A B (by omega) (by omega) five decks apart
  obtain ⟨T,cuts,⟨common⟩⟩ := match_singleton (fun x => A.irrefl x.1) (fun x => B.irrefl x.1) deg one endCut
  have matched := sa.trans sb.symm
  have oneT : T.ncard=1 := (Nat.card_congr common.toEquiv).symm.trans one
  have cs : Sᶜ.ncard=m := by have sum := S.ncard_add_ncard_compl; omega
  have ct : Tᶜ.ncard=m := by have sum := T.ncard_add_ncard_compl; omega
  let e : Fin m ≃ ↥(Sᶜ : Set _) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard,cs])
  let f : Fin m ≃ ↥(Tᶜ : Set _) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard,ct])
  let P := reindexRestriction (onInterior A) e
  let Q := reindexRestriction (onInterior B) f
  let a : P.before ≃r restrict (inner A) Sᶜ := ⟨e,Iff.rfl⟩
  let b : Q.before ≃r restrict (inner B) Tᶜ := ⟨f,Iff.rfl⟩
  have data : Deletion.HomogeneousCounts (restrict (inner A) Sᶜ) (restrict (inner B) Tᶜ) ∧
      degreeProfile (restrict (inner A) Sᶜ)=degreeProfile (restrict (inner B) Tᶜ) ∧
      (∀ j,intervalAbundance (restrict (inner A) Sᶜ) j=intervalAbundance (restrict (inner B) Tᶜ) j) ∧
      CountsThrough 9 (restrict (inner A) Sᶜ) (restrict (inner B) Tᶜ) := by
    rcases cuts with ⟨l,r⟩|⟨l,r⟩
    · exact ordinal_remainders matched l r common hom deg bins counts
    · exact final_ordinal_remainders matched l r common hom deg bins counts
  have ds := counts_congr a.symm b.symm data.2.2.2
  have direct : ¬Nonempty (P.before ≃r Q.before) := by
    rintro ⟨g⟩
    let z := a.symm.trans (g.trans b)
    rcases cuts with ⟨l,r⟩|⟨l,r⟩ <;> exact ne (.inl (glue_iso l r common z))
  have dual : Nonempty (P.before ≃r flipRel Q.before) := by
    by_contra missing
    have hh := Deletion.homogeneous_congr a.symm b.symm data.1
    have dd := (degreeProfile_congr a).trans (data.2.1.trans (degreeProfile_congr b).symm)
    have ii (j) := (intervalAbundance_congr a j).trans ((data.2.2.1 j).trans (intervalAbundance_congr b j).symm)
    obtain ⟨eq,allDecks⟩ := Deletion.capped_full_data (k:=9) (by decide) P Q
      (fun _ hj => raw_deck_of_counts ds hj) hh dd ii
    have h : m+2∈CollisionSizes 9 := ⟨_,_,inferInstance,inferInstance,eq,fun j => allDecks j (by omega),
      fun either => (Deletion.isoOrDual_addBounds_iff.mp either).elim direct missing⟩
    have bound := Nat.sInf_le h
    omega
  let q := relIsoFlip dual.some.symm
  exact ⟨P,inferInstance,raw_deck_of_counts (counts_congr (RelIso.refl _) q ds) le_rfl,
    fun ⟨g⟩ => direct ⟨g.trans q.symm⟩⟩

#print axioms chiral_nine_gives_connected
#print axioms chiral_of_singleton_end

end
end ThreeProblems.Core.OrdinalBlocks
