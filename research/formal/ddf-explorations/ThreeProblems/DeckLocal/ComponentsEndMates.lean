import DeckLocal.ComponentsOrdinalMinimum

/-! An ordinal end of a minimum collision yields smaller joint-degree reconstruction mates. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

private theorem end_margins {r : A → A → Prop} [DecidableRel r] {S : Set A} (cut : matchesCut True False r S) (x : S) :
    outDeg r x.val=outDeg (restrict r S) x+Sᶜ.ncard ∧ inDeg r x.val=inDeg (restrict r S) x := by
  classical
  refine ⟨((outDeg_congr (cutIso cut) (.inl x)).symm).trans ?_,((inDeg_congr (cutIso cut) (.inl x)).symm).trans ?_⟩
  · simp only [out_left,↓reduceIte,Set.fintypeCard_eq_ncard]
  · simp [in_left]

theorem match_ordinal_profile {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (degree : degreeProfile r=degreeProfile s) {S : Set A} (cut : matchesCut True False r S) :
    ∃ T : Set B,matchesCut True False s T ∧ S.ncard=T.ncard ∧ degreeProfile (restrict r S)=degreeProfile (restrict s T) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degree
  let t x y := s (e x) (e y)
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have out (x) := (outDeg_congr iso x).trans (labels x).1
  have inn (x) := (inDeg_congr iso x).trans (labels x).2
  have matched := ordinal_cut_forced cut out inn
  let T := {y : B | e.symm y∈S}
  have atT (x : A) : e x∈T ↔ x∈S := by simp [T]
  let a : restrict t S ≃r restrict s T := ⟨e.subtypeEquiv (fun x => (atT x).symm),Iff.rfl⟩
  refine ⟨T,?_,Nat.card_congr a.toEquiv,?_⟩
  · intro x hx y hy
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    exact matched x ((atT x).mp hx) y (fun h => hy ((atT y).mpr h))
  · apply Eq.trans _ (degreeProfile_congr a)
    apply Multiset.map_congr rfl
    intro x _
    exact Prod.ext (Nat.add_right_cancel ((end_margins cut x).1.symm.trans ((out x.val).symm.trans (end_margins matched x).1)))
      ((end_margins cut x).2.symm.trans ((inn x.val).symm.trans (end_margins matched x).2))

/-- A nontrivial initial or final factor in either minimum witness must
itself have a different strict order of the same size and joint degrees.
The competing factor is found in the other actual interior. -/
theorem ordinal_end_degree_mates {n k : ℕ} (hk : 3 ≤ k) (C D : BoundedCausalSet (Fin n))
    [DecidableRel C.before] [DecidableRel D.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants C D) (decks : ∀ j ≤ k,SameDeck C.before D.before j) (different : ¬IsoOrDual C.before D.before)
    {S : Set {x | IsInterior C x}} (nontrivial : 2 ≤ S.ncard)
    (cut : matchesCut True False (inner C) S ∨ matchesCut False True (inner C) S) :
    ∃ T : Set {x | IsInterior D x},
      ((matchesCut True False (inner C) S ∧ matchesCut True False (inner D) T) ∨
        (matchesCut False True (inner C) S ∧ matchesCut False True (inner D) T)) ∧
      S.ncard=T.ncard ∧ degreeProfile (restrict (inner C) S)=degreeProfile (restrict (inner D) T) ∧
      ¬Nonempty (restrict (inner C) S ≃r restrict (inner D) T) := by
  classical
  have lb := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨_,deg,_,_,_,_,_⟩ := actual_interior_full (m:=n-2) C D (by omega) (by omega) five decks different
  rcases cut with lo|hi
  · obtain ⟨T,tid,eq,d⟩ := match_ordinal_profile deg lo
    refine ⟨T,Or.inl ⟨lo,tid⟩,eq,d,?_⟩
    rintro ⟨f⟩
    have bad := shared_ordinal_at_minimum hk C D minimum five decks different (Or.inl ⟨lo,tid⟩) f
    omega
  · have rev : matchesCut True False (flipRel (inner C)) S := fun x hx y hy => ⟨(hi x hx y hy).2,(hi x hx y hy).1⟩
    have dp := (degreeProfile_flip (inner C)).trans ((congrArg dualDegreeProfile deg).trans (degreeProfile_flip (inner D)).symm)
    obtain ⟨T,tid,eq,d⟩ := match_ordinal_profile dp rev
    have dir : matchesCut False True (inner D) T := fun x hx y hy => ⟨(tid x hx y hy).2,(tid x hx y hy).1⟩
    have back := (degreeProfile_flip (restrict (flipRel (inner C)) S)).trans
      ((congrArg dualDegreeProfile d).trans (degreeProfile_flip (restrict (flipRel (inner D)) T)).symm)
    refine ⟨T,Or.inr ⟨hi,dir⟩,eq,back,?_⟩
    rintro ⟨f⟩
    have bad := shared_ordinal_at_minimum hk C D minimum five decks different (Or.inr ⟨hi,dir⟩) f
    omega

#print axioms ordinal_end_degree_mates

end DeckLocal.Components
