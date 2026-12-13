import DeckLocal.SeventeenCoverageHalfProfile
import DeckLocal.SeventeenCoverageFullBase

/-! High-comparability middle events leave every sufficiently large antichain
unchanged. The two-middle reduction therefore transfers all five invariants. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Components DeckLocal.Deletion
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype A] in
theorem after_no_middle (r : A → A → Prop) (x : {y // ¬BetweenSides r y}) : ¬BetweenSides (baseAll r) x := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact x.property ⟨⟨a.val,ha⟩,⟨b.val,hb⟩⟩

private def allFlatEquiv {r : A → A → Prop} {p : I → I → Prop} (flat : Flat p)
    (large : ∀ m,BetweenSides r m → (neutral r m).card+1<Fintype.card I) : (p ↪r r) ≃ (p ↪r baseAll r) where
  toFun f := ⟨⟨fun i => ⟨f i,fun h => flat_avoids (f i) flat (large _ h) f i rfl⟩,
    fun _ _ h => f.injective (congrArg Subtype.val h)⟩,f.map_rel_iff⟩
  invFun f := ⟨⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩,f.map_rel_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- This part allows any number of deleted middle events. Large flat
patterns already avoid all of them under the individual neutral-set bounds. -/
theorem homogeneous_after_all {r : A → A → Prop} {s : B → B → Prop} {k : ℕ} (two : 2≤k)
    (hom : HomogeneousCounts r s) (counts : CountsThrough k (baseAll r) (baseAll s))
    (rCap : ∀ m,BetweenSides r m → (neutral r m).card+1≤k)
    (sCap : ∀ m,BetweenSides s m → (neutral s m).card+1≤k) : HomogeneousCounts (baseAll r) (baseAll s) := by
  intro J inst p hp
  by_cases fit : Fintype.card J≤k
  · exact counts J p fit
  rcases hp with dense|flat
  · have vacant (X : Type) (v : X → X → Prop) (none : ∀ x,¬BetweenSides v x) : IsEmpty (p ↪r v) :=
      ⟨fun e => (Nat.not_le_of_gt (by omega : 2<Fintype.card J)) (dense_small none dense e)⟩
    let : IsEmpty (p ↪r baseAll r) := vacant _ _ (after_no_middle r)
    let : IsEmpty (p ↪r baseAll s) := vacant _ _ (after_no_middle s)
    simp
  · exact (Nat.card_congr (allFlatEquiv flat (fun x hx => Nat.lt_of_le_of_lt (rCap x hx) (by omega)))).symm.trans
      ((hom J p (Or.inr flat)).trans (Nat.card_congr (allFlatEquiv flat (fun x hx => Nat.lt_of_le_of_lt (sCap x hx) (by omega)))))

def afterAll {n : ℕ} (P : CausalSet A) (e : Fin n ≃ {v // ¬BetweenSides P.before v}) : CausalSet (Fin n) where
  before i j := P.before (e i).val (e j).val
  irrefl i := P.irrefl (e i)
  trans xy yz := P.trans xy yz
  finiteDiamond _ _ := Set.toFinite _

omit [Fintype A] in
private theorem reducedNone {n : ℕ} {P : CausalSet A} (e : Fin n ≃ {v // ¬BetweenSides P.before v}) :
    ∀ x,¬BetweenSides (afterAll P e).before x := by
  intro x ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact (e x).property ⟨⟨(e a).val,ha⟩,⟨(e b).val,hb⟩⟩

/-- When each deleted middle event has at most k incomparable neighbors,
the original homogeneous invariants and the reduced k-deck give all five
invariants and all directed decks through k after restoring the two bounds. -/
theorem capped_after_all {n k : ℕ} (P : CausalSet A) (Q : CausalSet B)
    [DecidableRel P.before] [DecidableRel Q.before] (room : 3≤k+1) (fit : k+1≤n)
    (size : n≤2*k ∨ Even k ∧ n≤2*k+1) (hom : HomogeneousCounts P.before Q.before)
    (counts : CountsThrough (k+1) (baseAll P.before) (baseAll Q.before))
    (rCap : ∀ m,BetweenSides P.before m → (neutral P.before m).card+1≤k+1)
    (sCap : ∀ m,BetweenSides Q.before m → (neutral Q.before m).card+1≤k+1)
    (e : Fin n ≃ {v // ¬BetweenSides P.before v}) (f : Fin n ≃ {v // ¬BetweenSides Q.before v}) :
    SameFiveInvariants (capped (afterAll P e)) (capped (afterAll Q f)) ∧
      ∀ j≤k+1,SameDeck (capped (afterAll P e)).before (capped (afterAll Q f)).before j := by
  classical
  let U := afterAll P e
  let V := afterAll Q f
  let u : U.before ≃r baseAll P.before := ⟨e,Iff.rfl⟩
  let v : V.before ≃r baseAll Q.before := ⟨f,Iff.rfl⟩
  have cs := counts_congr u.symm v.symm counts
  have hs := homogeneous_congr u.symm v.symm (homogeneous_after_all (by omega) hom counts rCap sCap)
  have deck : SameDeck U.before V.before (k+1) := raw_deck_of_counts cs (le_refl _)
  have dg := HalfDegree.profile deck (by omega) fit size (reducedNone e)
  apply capped_full_data room U V (fun j hj => raw_deck_of_counts cs hj) hs dg
  intro j
  have first := bare_intervals U.before (reducedNone e) j
  have second := bare_intervals V.before (reducedNone f) j
  have power := Spectrum.power deck fit 1 (by omega)
  simp only [pow_one] at power
  have massEq : (∑ x,(outDeg U.before x:ℤ))=∑ x,(outDeg V.before x:ℤ) := by exact_mod_cast power
  exact_mod_cast first.trans ((congrArg (fun z : ℤ => if j=0 then z else 0) massEq).trans second.symm)

private theorem good_neutral (q : A → A → Prop) [DecidableRel q] (asym : ∀ x y,q x y → ¬q y x)
    (size : Fintype.card A=15) {d : Bool → ℕ} (uniform : Uniform q d) (high : 8≤d true+d false)
    (x : A) (middle : BetweenSides q x) : (neutral q x).card+1≤7 := by
  have hi := uniform.2 x middle true
  have ho := uniform.2 x middle false
  have ai : mass true q x=inDeg q x := by apply congrArg Finset.card; ext z; simp [side]
  have ao : mass false q x=outDeg q x := by apply congrArg Finset.card; ext z; simp [side]
  have total := neutral_degree q x asym
  omega

private theorem remCard (r : A → A → Prop) (size : Fintype.card A=15) (two : (middles r).card=2) :
    Fintype.card {x // ¬BetweenSides r x}=13 := by
  rw [Fintype.card_subtype_compl,Fintype.card_subtype]
  change Fintype.card A-(middles r).card=13
  rw [size,two]

/-- If each of the two uniform middle events is comparable to at least
eight of the other interior events, removing both from a seventeen-event
candidate leaves fifteen-event bounded orders sharing every DDF invariant
and all directed decks through seven. Both numberings actually exist. -/
theorem seventeen_two_high (P Q : BoundedCausalSet (Fin 17)) [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    {d : Bool → ℕ} (same : Uniform (inner P) d) (two : (middles (inner P)).card=2) (high : 8≤d true+d false) :
    ∃ (e : Fin 13 ≃ {v // ¬BetweenSides (inner P) v}) (f : Fin 13 ≃ {v // ¬BetweenSides (inner Q) v}),
      SameFiveInvariants (capped (afterAll (onInterior P) e)) (capped (afterAll (onInterior Q) f)) ∧
      ∀ j≤7,SameDeck (capped (afterAll (onInterior P) e)).before (capped (afterAll (onInterior Q) f)).before j := by
  classical
  obtain ⟨uq,eq,cs⟩ := bounded_two_middle (t:=15) (k:=7) P Q rfl (by decide) five deck same two.le
  obtain ⟨R,S,dr,ds,⟨a⟩,⟨b⟩,_⟩ := remove_bounds (m:=15) (k:=9) P Q rfl
    (fun j hj => DeckLocal.sameDeck_down deck (by decide) hj)
  let u := innerIso P a
  let v := innerIso Q b
  have hc := homogeneous_of_histograms P.toCausalSet Q.toCausalSet five.1 five.2.2.1
  have hom := homogeneous_congr u.symm v.symm (homogeneous_capped_iff.mp (homogeneous_congr a b hc))
  have sc := (Fintype.card_congr u.toEquiv).trans (Fintype.card_fin 15)
  have tc := (Fintype.card_congr v.toEquiv).trans (Fintype.card_fin 15)
  let e := Fintype.equivOfCardEq ((Fintype.card_fin 13).trans (remCard (inner P) sc two).symm)
  let f := Fintype.equivOfCardEq ((Fintype.card_fin 13).trans (remCard (inner Q) tc (eq ▸ two)).symm)
  exact ⟨e,f,capped_after_all (k:=6) (onInterior P) (onInterior Q) (by decide) (by decide)
    (Or.inr ⟨by decide,by decide⟩) hom cs (good_neutral _ (fun _ _ edge => P.asymm edge) sc same high)
    (good_neutral _ (fun _ _ edge => Q.asymm edge) tc uq high) e f⟩

#print axioms homogeneous_after_all
#print axioms capped_after_all
#print axioms seventeen_two_high
end
end DeckLocal.SeventeenCoverage.Middle

