import DeckLocal.ComponentsOrdinalMinimum

/-! A strict order on at most four points is determined by its joint degrees. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A B : Type}

private def doublePair (x y : Bool×Bool) : Prop := x.1=y.1 ∧ x.2=false ∧ y.2=true

private theorem four_cross [Fintype A] (P : CausalSet A) (le : Fintype.card A ≤ 4) (cross : Separation.HasTwoPlusTwo P.before) :
    Nonempty (doublePair ≃r P.before) := by
  classical
  obtain ⟨a,b,c,d,ab,cd,⟨ac,nac,nca⟩,⟨ad,nad,nda⟩,⟨bc,nbc,ncb⟩,⟨bd,nbd,ndb⟩⟩ := cross
  have ab' : a≠b := fun eq => P.irrefl a (eq ▸ ab)
  have cd' : c≠d := fun eq => P.irrefl c (eq ▸ cd)
  let f : Bool×Bool → A
    | (false,false) => a
    | (false,true) => b
    | (true,false) => c
    | (true,true) => d
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ eq
    cases i <;> cases j <;> cases u <;> cases v <;> simp_all [f]
  have lower := Fintype.card_le_of_injective f inj
  have size : Fintype.card (Bool×Bool)=Fintype.card A := Nat.le_antisymm lower (by simpa using le)
  refine ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),?_⟩⟩
  have ba := P.asymm ab
  have dc := P.asymm cd
  change ∀ {i j},P.before (f i) (f j) ↔ doublePair i j
  rintro ⟨i,j⟩ ⟨u,v⟩
  cases i <;> cases j <;> cases u <;> cases v <;> simp_all [f,doublePair,P.irrefl]

/-- If two equal-degree strict orders differ, both contain an induced
two-plus-two. On at most four vertices those witnesses exhaust each order. -/
theorem four_by_degrees [Fintype A] [Fintype B] (P : CausalSet A) (Q : CausalSet B)
    [DecidableRel P.before] [DecidableRel Q.before] (profile : degreeProfile P.before=degreeProfile Q.before)
    (small : Fintype.card A ≤ 4) : Nonempty (P.before ≃r Q.before) := by
  classical
  by_contra no
  obtain ⟨t,u⟩ := Separation.collision_has_twoPlusTwo P Q profile no
  obtain ⟨e,_⟩ := Separation.degree_alignment P.before Q.before profile
  obtain ⟨a⟩ := four_cross P small t
  obtain ⟨b⟩ := four_cross Q ((Fintype.card_congr e).symm.trans_le small) u
  exact no ⟨a.symm.trans b⟩

private def cutOrder [Finite A] (P : CausalSet A) (S : Set A) : CausalSet S where
  before := restrict P.before S
  irrefl _ := P.irrefl _
  trans h j := P.trans h j
  finiteDiamond _ _ := Set.toFinite _

private instance [Finite A] (P : CausalSet A) [d : DecidableRel P.before] (S : Set A) : DecidableRel (cutOrder P S).before :=
  fun x y => d x.val y.val

private def pull [Finite A] (Q : CausalSet B) (e : A ≃ B) : CausalSet A where
  before x y := Q.before (e x) (e y)
  irrefl _ := Q.irrefl _
  trans h j := Q.trans h j
  finiteDiamond _ _ := Set.toFinite _

private instance [Finite A] (Q : CausalSet B) [d : DecidableRel Q.before] (e : A ≃ B) :
    DecidableRel (pull Q e).before := fun x y => d (e x) (e y)

private def reverseOrder [Finite A] (P : CausalSet A) : CausalSet A where
  before := flipRel P.before
  irrefl := P.irrefl
  trans h j := P.trans j h
  finiteDiamond _ _ := Set.toFinite _

private instance [Finite A] (P : CausalSet A) [d : DecidableRel P.before] : DecidableRel (reverseOrder P).before :=
  fun x y => d y x

private theorem internal_degrees [Fintype A] {r : A → A → Prop} [DecidableRel r] {S : Set A}
    (cut : matchesCut True False r S) (x : S) :
    outDeg r x.val=outDeg (restrict r S) x+Sᶜ.ncard ∧ inDeg r x.val=inDeg (restrict r S) x := by
  classical
  refine ⟨((outDeg_congr (cutIso cut) (.inl x)).symm).trans ?_,((inDeg_congr (cutIso cut) (.inl x)).symm).trans ?_⟩
  · simp only [out_left,↓reduceIte,Set.fintypeCard_eq_ncard]
  · simp [in_left]

theorem match_four_lower [Fintype A] [Fintype B] (P : CausalSet A) (Q : CausalSet B)
    [DecidableRel P.before] [DecidableRel Q.before] (degree : degreeProfile P.before=degreeProfile Q.before)
    {S : Set A} (cut : matchesCut True False P.before S) (small : S.ncard ≤ 4) :
    ∃ T : Set B,matchesCut True False Q.before T ∧ Nonempty (restrict P.before S ≃r restrict Q.before T) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment P.before Q.before degree
  let R := pull Q e
  let iso : R.before ≃r Q.before := ⟨e,Iff.rfl⟩
  have out (x) := (outDeg_congr iso x).trans (labels x).1
  have inn (x) := (inDeg_congr iso x).trans (labels x).2
  have matched := ordinal_cut_forced cut out inn
  have localDeg : degreeProfile (cutOrder P S).before=degreeProfile (cutOrder R S).before := by
    apply Multiset.map_congr rfl
    intro x _
    exact Prod.ext (Nat.add_right_cancel ((internal_degrees cut x).1.symm.trans
      ((out x.val).symm.trans (internal_degrees matched x).1)))
      ((internal_degrees cut x).2.symm.trans ((inn x.val).symm.trans (internal_degrees matched x).2))
  obtain ⟨f⟩ := four_by_degrees (cutOrder P S) (cutOrder R S) localDeg (by rwa [Set.fintypeCard_eq_ncard])
  let T := {y : B | e.symm y∈S}
  have atT (x : A) : e x∈T ↔ x∈S := by simp [T]
  let a : (cutOrder R S).before ≃r restrict Q.before T := ⟨e.subtypeEquiv (fun x => (atT x).symm),Iff.rfl⟩
  refine ⟨T,?_,⟨f.trans a⟩⟩
  intro x hx y hy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  exact matched x ((atT x).mp hx) y (fun h => hy ((atT y).mpr h))

/-- A minimum witness cannot have an initial or final ordinal cut with two,
three, or four points. Only the actual decomposition of the source is used. -/
theorem no_two_to_four_ordinal_end {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} (cut : matchesCut True False (inner A) S ∨ matchesCut False True (inner A) S)
    (small : S.ncard ≤ 4) : S.ncard ≤ 1 := by
  classical
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨_,deg,_,_,_,_,_⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  rcases cut with cut|cut
  · obtain ⟨T,other,⟨f⟩⟩ := match_four_lower (onInterior A) (onInterior B) deg cut small
    exact shared_ordinal_at_minimum hk A B minimum five decks different (Or.inl ⟨cut,other⟩) f
  · have rev : matchesCut True False (flipRel (inner A)) S := fun x hx y hy => ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
    have dp := (degreeProfile_flip (inner A)).trans ((congrArg dualDegreeProfile deg).trans (degreeProfile_flip (inner B)).symm)
    obtain ⟨T,other,⟨f⟩⟩ := match_four_lower (reverseOrder (onInterior A)) (reverseOrder (onInterior B)) dp rev small
    have right : matchesCut False True (inner B) T := fun x hx y hy => ⟨(other x hx y hy).2,(other x hx y hy).1⟩
    exact shared_ordinal_at_minimum hk A B minimum five decks different (Or.inr ⟨cut,right⟩) (relIsoFlip f)

#print axioms four_by_degrees
#print axioms no_two_to_four_ordinal_end

end DeckLocal.Components
