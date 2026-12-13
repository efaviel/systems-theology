import DeckLocal.ComponentsOrdinalData
import DeckLocal.ComponentsNoCommon

/-! Minimum causal collisions have no common ordinal end of size two or greater. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A B : Type}

/-- This applies to a shared initial or a shared final factor of arbitrary
shape. Only a single point may remain shared at the edge of a minimum. -/
theorem shared_ordinal_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} {T : Set {x | IsInterior B x}}
    (cuts : (matchesCut True False (inner A) S ∧ matchesCut True False (inner B) T) ∨
      (matchesCut False True (inner A) S ∧ matchesCut False True (inner B) T))
    (shared : restrict (inner A) S ≃r restrict (inner B) T) : S.ncard ≤ 1 := by
  classical
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨hom,deg,bins,counts,ne,sa,sb⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  have result : Sᶜ.ncard+2∈CollisionSizes k ∨ Sᶜ.ncard+3∈ConnectedCollisionSizes k := by
    rcases cuts with ⟨l,r⟩|⟨l,r⟩
    · obtain ⟨hh,dd,ii,cc⟩ := ordinal_remainders (sa.trans sb.symm) l r shared hom deg bins counts
      exact collision_after_matched_remainders hk (onInterior A) (onInterior B) (sa.trans sb.symm) ne l r shared hh dd ii cc
    · obtain ⟨hh,dd,ii,cc⟩ := final_ordinal_remainders (sa.trans sb.symm) l r shared hom deg bins counts
      exact collision_after_matched_remainders hk (onInterior A) (onInterior B) (sa.trans sb.symm) ne l r shared hh dd ii cc
  have total := S.ncard_add_ncard_compl
  rcases result with h|h
  · have le := Nat.sInf_le h
    omega
  · have le := (connected_five_invariant_causal_deck_linear_bounds.1 k).2.1.trans (Nat.sInf_le h)
    omega

private theorem left_degrees [Fintype A] {r : A → A → Prop} [DecidableRel r] {S : Set A}
    (cut : matchesCut True False r S) (x : S) :
    outDeg r x.val=outDeg (restrict r S) x+Sᶜ.ncard ∧ inDeg r x.val=inDeg (restrict r S) x := by
  classical
  have h := (outDeg_congr (cutIso cut) (.inl x)).symm
  have g := (inDeg_congr (cutIso cut) (.inl x)).symm
  refine ⟨h.trans ?_,g.trans ?_⟩
  · simp only [out_left,↓reduceIte,Set.fintypeCard_eq_ncard]
  · simp [in_left]

theorem match_rigid_lower [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] (degree : degreeProfile r=degreeProfile s)
    {S : Set A} (cut : matchesCut True False r S) (rigid : ∀ (t : S → S → Prop) [DecidableRel t],
      (∀ x,outDeg t x=outDeg (restrict r S) x ∧ inDeg t x=inDeg (restrict r S) x) → Nonempty (restrict r S ≃r t)) :
    ∃ T : Set B,matchesCut True False s T ∧ Nonempty (restrict r S ≃r restrict s T) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degree
  let t x y := s (e x) (e y)
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have out (x) := (outDeg_congr iso x).trans (labels x).1
  have inn (x) := (inDeg_congr iso x).trans (labels x).2
  have matched := ordinal_cut_forced cut out inn
  obtain ⟨f⟩ := rigid (restrict t S) (fun x =>
    ⟨Nat.add_right_cancel ((left_degrees matched x).1.symm.trans ((out x.val).trans (left_degrees cut x).1)),
      (left_degrees matched x).2.symm.trans ((inn x.val).trans (left_degrees cut x).2)⟩)
  let T := {y : B | e.symm y∈S}
  have atT (x : A) : e x∈T ↔ x∈S := by simp [T]
  let a : restrict t S ≃r restrict s T := ⟨e.subtypeEquiv (fun x => (atT x).symm),Iff.rfl⟩
  refine ⟨T,?_,⟨f.trans a⟩⟩
  intro x hx y hy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  exact matched x ((atT x).mp hx) y (fun h => hy ((atT y).mpr h))

private theorem match_ferrers [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] (degree : degreeProfile r=degreeProfile s)
    {S : Set A} (cut : matchesCut True False r S) (nested : ∀ y : S,Separation.ComparablePast (restrict r S) y) :
    ∃ T : Set B,matchesCut True False s T ∧ Nonempty (restrict r S ≃r restrict s T) := by
  apply match_rigid_lower degree cut
  intro t dt align
  exact ⟨⟨Equiv.refl _,fun {x y} => Separation.entry_fixed (Equiv.refl S) align x y (Or.inr (nested y))⟩⟩

/-- A nontrivial Ferrers ordinal end in either direction prevents minimality
at every ratio of the card and host sizes. -/
theorem ferrers_end_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} (endData : (matchesCut True False (inner A) S ∧
      ∀ y : S,Separation.ComparablePast (restrict (inner A) S) y) ∨
      (matchesCut False True (inner A) S ∧ ∀ y : S,Separation.ComparableFuture (restrict (inner A) S) y)) :
    S.ncard ≤ 1 := by
  classical
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨_,deg,_,_,_,_,_⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  rcases endData with ⟨cut,nested⟩|⟨cut,nested⟩
  · obtain ⟨T,other,⟨f⟩⟩ := match_ferrers deg cut nested
    exact shared_ordinal_at_minimum hk A B minimum five decks different (Or.inl ⟨cut,other⟩) f
  · have rev : matchesCut True False (flipRel (inner A)) S := fun x hx y hy => ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
    have dp := (degreeProfile_flip (inner A)).trans ((congrArg dualDegreeProfile deg).trans (degreeProfile_flip (inner B)).symm)
    obtain ⟨T,other,⟨f⟩⟩ := match_ferrers dp rev nested
    have right : matchesCut False True (inner B) T := fun x hx y hy => ⟨(other x hx y hy).2,(other x hx y hy).1⟩
    exact shared_ordinal_at_minimum hk A B minimum five decks different (Or.inr ⟨cut,right⟩) (relIsoFlip f)

#print axioms shared_ordinal_at_minimum
#print axioms ferrers_end_at_minimum

end DeckLocal.Components
