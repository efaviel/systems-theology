import Core.SeventeenChiral

/-! An exact test for the existence of a seventeen-event collision.
The test uses ordinary directed reconstruction of an order versus its
reverse, and five-invariant pairs with ordinally indecomposable interiors. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem singleton_side {V : Type} [Fintype V] (P : CausalSet V) {S : Set V}
    (connected : IsComponent (incomparable P.before) S) (one : Sᶜ.ncard=1) :
    matchesCut True False P.before Sᶜ ∨ matchesCut False True P.before Sᶜ := by
  obtain ⟨z,only⟩ := Set.ncard_eq_one.mp one
  have outside : z∉S := show z∈Sᶜ from only ▸ Set.mem_singleton z
  have compare (x : S) : P.before z x.1 ∨ P.before x.1 z := by
    by_contra! no
    exact (connected.2 _ x.2 _ outside).2.mp no
  have constant (x y : S) : P.before z x.1 ↔ P.before z y.1 :=
    walk_keeps (fun v : S => P.before z v.1)
      (fun a b inc => ⟨fun before => (compare b).resolve_right (fun bz => inc.2 (P.trans bz before)),
        fun before => (compare a).resolve_right (fun az => inc.1 (P.trans az before))⟩) (connected.1.2 x y)
  obtain ⟨x⟩ := connected.1.1
  rcases compare x with first|last
  · left
    intro w hw y hy
    have same : w=z := Set.mem_singleton_iff.mp (only ▸ hw)
    subst w
    have h := (constant x ⟨y,by simpa using hy⟩).mp first
    exact ⟨iff_true_intro h,iff_false_intro (P.asymm h)⟩
  · right
    intro w hw y hy
    have same : w=z := Set.mem_singleton_iff.mp (only ▸ hw)
    subst w
    let v : S := ⟨y,by simpa using hy⟩
    have h := (compare v).resolve_left (fun q => (P.asymm last) ((constant v x).mp q))
    exact ⟨iff_false_intro (P.asymm h),iff_true_intro h⟩

/-- This predicate imposes ordinary incomparability connectivity only
on the first interior. All five original invariants and the raw deck
are still tested. -/
def IndecomposablePair (n : ℕ) : Prop :=
  ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧ SameDeck A.before B.before 9 ∧ ¬IsoOrDual A.before B.before ∧
      Connected (incomparable (inner A))

theorem minimum_cases {n : ℕ} (sm : n ≤ 17) (minimum : n=sInf (CollisionSizes 9)) (pair : n∈CollisionSizes 9) :
    IndecomposablePair n ∨ ChiralNine (n-3) := by
  classical
  have lb := collisionSizes_ge_k_add_three 9 n pair
  obtain ⟨A,B,da,db,five,decks,apart⟩ := pair
  have deck := decks (⟨9,by decide⟩ : Fin (9+1))
  by_cases full : Connected (incomparable (inner A))
  · exact .inl ⟨A,B,da,db,five,deck,apart,full⟩
  right
  obtain ⟨S,conn,_,outside⟩ := minimum_block (m:=n-2) A B (by omega) (by decide) (by omega)
    (by omega) (by omega) minimum five deck apart
  have proper : S≠Set.univ := by
    rintro rfl
    exact full (connected_iso (show restrict (incomparable (inner A)) Set.univ ≃r incomparable (inner A)
      from ⟨Equiv.Set.univ _,Iff.rfl⟩) conn.1)
  have nonempty := Set.nonempty_compl.mpr proper
  have one : Sᶜ.ncard=1 := le_antisymm outside ((Set.ncard_pos (Set.toFinite _)).mpr nonempty)
  exact chiral_of_singleton_end A B (by omega) (by omega) minimum five deck apart one
    (singleton_side (onInterior A) conn one)

private theorem gives_collision {n : ℕ} (h : IndecomposablePair n) (kn : 9 ≤ n) : n∈CollisionSizes 9 := by
  obtain ⟨A,B,da,db,five,deck,apart,_⟩ := h
  exact ⟨A,B,da,db,five,fun j => sameDeck_down deck kn (Nat.le_of_lt_succ j.isLt),apart⟩

/-- This equivalence uses no census at any smaller order. -/
theorem seventeen_iff :
    17∈CollisionSizes 9 ↔
    (∃ n,12 ≤ n ∧ n ≤ 17 ∧ IndecomposablePair n) ∨ (∃ m,9 ≤ m ∧ m ≤ 14 ∧ ChiralNine m) := by
  constructor
  · intro h
    let n := sInf (CollisionSizes 9)
    have atMin : n∈CollisionSizes 9 := Nat.sInf_mem ⟨17,h⟩
    have lo := collisionSizes_ge_k_add_three 9 n atMin
    have hi : n ≤ 17 := Nat.sInf_le h
    rcases minimum_cases hi rfl atMin with raw|chiral
    · exact .inl ⟨n,by omega,hi,raw⟩
    · exact .inr ⟨n-3,by omega,by omega,chiral⟩
  · rintro (⟨n,lo,hi,raw⟩|⟨m,lo,hi,chiral⟩)
    · exact CollisionExtension.extend_to (by decide) (gives_collision raw (by omega)) hi
    · obtain ⟨A,B,d,e,h,j,a,_,_⟩ := chiral_nine_gives_connected lo (by omega) chiral
      exact CollisionExtension.extend_to (n:=m+3) (by decide) ⟨A,B,d,e,h,j,a⟩ (by omega)

/-- If sixteen has been excluded independently, exactly two alternatives
remain at seventeen. -/
theorem seventeen_or_sixteen :
    17∈CollisionSizes 9 ↔ 16∈CollisionSizes 9 ∨ IndecomposablePair 17 ∨ ChiralNine 14 := by
  constructor
  · intro h
    by_cases prev : 16∈CollisionSizes 9
    · exact .inl prev
    have top : sInf (CollisionSizes 9) ≤ 17 := Nat.sInf_le h
    have least := Nat.sInf_mem (show (CollisionSizes 9).Nonempty from ⟨17,h⟩)
    have above : 16<sInf (CollisionSizes 9) := by
      by_contra! le
      exact prev (CollisionExtension.extend_to (by decide) least le)
    exact .inr (minimum_cases (by decide) (by omega) h)
  · rintro (prev|raw|chiral)
    · exact CollisionExtension.extend_to (by decide) prev (by decide)
    · exact gives_collision raw (by decide)
    · exact seventeen_iff.mpr (.inr ⟨14,by decide,by decide,chiral⟩)

#print axioms seventeen_iff
#print axioms seventeen_or_sixteen

end
end ThreeProblems.Core.OrdinalBlocks
