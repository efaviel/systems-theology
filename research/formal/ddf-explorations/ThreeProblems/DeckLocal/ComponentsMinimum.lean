import DeckLocal.DeletionProfileBounds
import DeckLocal.ComponentsParallelData

/-! A minimum bounded causal collision has no shared nonempty self-dual parallel factor. -/

namespace DeckLocal.Components

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

variable {A B : Type}

def reindexRestriction {n : ℕ} (R : CausalSet A) {S : Set A} (e : Fin n ≃ S) : CausalSet (Fin n) where
  before i j := R.before (e i).val (e j).val
  irrefl _ := R.irrefl _
  trans h g := R.trans h g
  finiteDiamond _ _ := Set.toFinite _

def onInterior {n : ℕ} (R : BoundedCausalSet (Fin n)) : CausalSet {x | IsInterior R x} where
  before := inner R
  irrefl _ := R.irrefl _
  trans h g := R.trans h g
  finiteDiamond _ _ := Set.toFinite _

instance {n : ℕ} (R : BoundedCausalSet (Fin n)) [d : DecidableRel R.before] :
    DecidableRel (onInterior R).before := fun x y => d x.val y.val

/-- The arbitrary interior remainders need not have size close to k. Any
common self-dual parallel factor cancels with all five data and the budget. -/
theorem collision_without_shared [Fintype A] [Fintype B] {k : ℕ} (hk : 3 ≤ k)
    (P : CausalSet A) (Q : CausalSet B) [DecidableRel P.before] [DecidableRel Q.before]
    (size : Nat.card A=Nat.card B) (hom : Deletion.HomogeneousCounts P.before Q.before)
    (degs : degreeProfile P.before=degreeProfile Q.before)
    (bins : ∀ j,intervalAbundance P.before j=intervalAbundance Q.before j)
    (decks : CountsThrough k P.before Q.before) (different : ¬IsoOrDual P.before Q.before)
    {S : Set A} {T : Set B} (hs : matchesCut False False P.before S) (ht : matchesCut False False Q.before T)
    (shared : restrict P.before S ≃r restrict Q.before T)
    (selfDual : Nonempty (restrict Q.before T ≃r flipRel (restrict Q.before T))) : Sᶜ.ncard+2∈CollisionSizes k := by
  classical
  have eq : S.ncard=T.ncard := Nat.card_congr shared.toEquiv
  have balance : Sᶜ.ncard=Tᶜ.ncard := by rw [Set.ncard_compl,Set.ncard_compl,eq,size]
  let e : Fin Sᶜ.ncard ≃ ↥(Sᶜ : Set A) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Set.fintypeCard_eq_ncard])
  let f : Fin Sᶜ.ncard ≃ ↥(Tᶜ : Set B) := Fintype.equivOfCardEq (by rwa [Fintype.card_fin,Set.fintypeCard_eq_ncard])
  let X := reindexRestriction P e
  let Y := reindexRestriction Q f
  let a : X.before ≃r restrict P.before Sᶜ := ⟨e,Iff.rfl⟩
  let b : Y.before ≃r restrict Q.before Tᶜ := ⟨f,Iff.rfl⟩
  obtain ⟨hh,dd,ii,cc⟩ := parallel_remainders hs ht shared hom degs bins decks
  obtain ⟨data,ds⟩ := Deletion.capped_full_data hk X Y
    (fun _ hj => raw_deck_of_counts (counts_congr a.symm b.symm cc) hj)
    (Deletion.homogeneous_congr a.symm b.symm hh)
    ((degreeProfile_congr a).trans (dd.trans (degreeProfile_congr b).symm))
    (fun j => (intervalAbundance_congr a j).trans ((ii j).trans (intervalAbundance_congr b j).symm))
  refine ⟨Deletion.capped X,Deletion.capped Y,inferInstance,inferInstance,data,fun j => ds j (by omega),?_⟩
  intro global
  rcases Deletion.isoOrDual_addBounds_iff.mp global with h|h
  · obtain ⟨u⟩ := h
    exact different (.inl (glue_iso hs ht shared (a.symm.trans (u.trans b))))
  · obtain ⟨u⟩ := h
    have flipCut : matchesCut False False (flipRel Q.before) T := fun i hi j hj => ⟨(ht i hi j hj).2,(ht i hi j hj).1⟩
    exact different (.inr (glue_iso hs flipCut (shared.trans selfDual.some) (a.symm.trans (u.trans (relIsoFlip b)))))

/-- Removing the two canonical bounds recovers all the data used in
component cancellation on the actual, unnumbered interior carriers. -/
theorem actual_interior_full {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (cap : k ≤ m)
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j)
    (different : ¬IsoOrDual A.before B.before) :
    Deletion.HomogeneousCounts (inner A) (inner B) ∧ degreeProfile (inner A)=degreeProfile (inner B) ∧
    (∀ j,intervalAbundance (inner A) j=intervalAbundance (inner B) j) ∧ CountsThrough k (inner A) (inner B) ∧
    ¬IsoOrDual (inner A) (inner B) ∧ Nat.card {x | IsInterior A x}=m ∧ Nat.card {x | IsInterior B x}=m := by
  classical
  obtain ⟨P,Q,dP,dQ,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B size decks
  let f := innerIso A a
  let g := innerIso B b
  have hc := Deletion.homogeneous_of_histograms A.toCausalSet B.toCausalSet five.1 five.2.2.1
  have hom := Deletion.homogeneous_capped_iff.mp (Deletion.homogeneous_congr a b hc)
  have dp := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (five.2.2.2.1.trans (degreeProfile_congr b)))
  have iv := (Deletion.intervals_capped_iff P Q dp).mp (fun j => (intervalAbundance_congr a j).symm.trans
    ((five.2.1 j).trans (intervalAbundance_congr b j)))
  refine ⟨Deletion.homogeneous_congr f.symm g.symm hom,(degreeProfile_congr f).trans (dp.trans (degreeProfile_congr g).symm),
    fun j => (intervalAbundance_congr f j).trans ((iv j).trans (intervalAbundance_congr g j).symm),
    counts_congr f.symm g.symm (counts_of_raw_deck (ds k (le_refl _)) cap),?_,
    (Nat.card_congr f.toEquiv).trans (Nat.card_fin m),(Nat.card_congr g.toEquiv).trans (Nat.card_fin m)⟩
  intro innerEq
  have core := IsoOrDual.trans (IsoOrDual.trans (.inl ⟨f.symm⟩) innerEq) (.inl ⟨g⟩)
  exact different (IsoOrDual.trans (IsoOrDual.trans (.inl ⟨a⟩) (addBoundsRel_isoOrDual core)) (.inl ⟨b.symm⟩))

theorem no_shared_selfdual_at_minimum {n k : ℕ} (hk : 3 ≤ k) (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (decks : ∀ j ≤ k,SameDeck A.before B.before j) (different : ¬IsoOrDual A.before B.before)
    {S : Set {x | IsInterior A x}} {T : Set {x | IsInterior B x}} (nonempty : S.Nonempty)
    (hs : matchesCut False False (inner A) S) (ht : matchesCut False False (inner B) T)
    (shared : restrict (inner A) S ≃r restrict (inner B) T) :
    ¬Nonempty (restrict (inner B) T ≃r flipRel (restrict (inner B) T)) := by
  intro dual
  have low := (le_max_right 8 (k+3)).trans (connected_five_invariant_causal_deck_linear_bounds.1 k).1
  obtain ⟨hom,deg,bins,counts,ne,sa,sb⟩ := actual_interior_full (m:=n-2) A B (by omega) (by omega) five decks different
  have smaller := collision_without_shared hk (onInterior A) (onInterior B) (sa.trans sb.symm) hom deg bins counts ne hs ht shared dual
  have le := Nat.sInf_le smaller
  have pos : 0<S.ncard := Nat.card_pos_iff.mpr ⟨⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩,inferInstance⟩
  have total := S.ncard_add_ncard_compl
  omega

#print axioms actual_interior_full
#print axioms no_shared_selfdual_at_minimum

end DeckLocal.Components
