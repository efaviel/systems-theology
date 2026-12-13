import DeckLocal.SeventeenCoverageAntichains

/-! The high-comparability case preserves every DDF invariant on the two
bounded orders obtained by deleting the unique middle from the interiors. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Components DeckLocal.Deletion
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

def after (P : CausalSet A) (m : A) (e : Fin 14 ≃ {v : A // v≠m}) : CausalSet (Fin 14) where
  before := baseRel P.before m e
  irrefl i := P.irrefl (e i)
  trans xy yz := P.trans xy yz
  finiteDiamond _ _ := Set.toFinite _

theorem bare_intervals {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (none : ∀ x,¬BetweenSides r x) (j : ℕ) :
    (intervalAbundance r j:ℤ)=if j=0 then ∑ x : Fin n,(outDeg r x:ℤ) else 0 := by
  classical
  have empty (x y : Fin n) : intervalPoints r x y=∅ :=
    filter_eq_empty_iff.mpr (fun z _ hz => none z ⟨⟨x,hz.1⟩,⟨y,hz.2⟩⟩)
  by_cases zero : j=0
  · subst j
    simp only [intervalAbundance,empty,card_empty,and_true,ite_true]
    calc
      _ = ∑ z : Fin n × Fin n,if r z.1 z.2 then (1:ℤ) else 0 := by rw [sum_boole]
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [outDeg,sum_boole]
  · simp [intervalAbundance,empty,Ne.symm zero,zero]

theorem full_projected (P : CausalSet A) (Q : CausalSet B) [DecidableRel P.before] [DecidableRel Q.before]
    {m : A} {h : B} (mr : Sole P.before m) (ms : Sole Q.before h)
    (counts : CountsThrough 8 (drop P.before m) (drop Q.before h)) (hom : HomogeneousCounts P.before Q.before)
    (neutralP : (neutral P.before m).card≤7) (neutralQ : (neutral Q.before h).card≤7)
    (e : Fin 14 ≃ {v : A // v≠m}) (f : Fin 14 ≃ {v : B // v≠h}) :
    SameFiveInvariants (capped (after P m e)) (capped (after Q h f)) ∧
      ∀ j≤8,SameDeck (capped (after P m e)).before (capped (after Q h f)).before j := by
  classical
  let U := after P m e
  let V := after Q h f
  let u : U.before ≃r drop P.before m := ⟨e,Iff.rfl⟩
  let v : V.before ≃r drop Q.before h := ⟨f,Iff.rfl⟩
  have cs := counts_congr u.symm v.symm counts
  have hs := homogeneous_congr u.symm v.symm (homogeneous_base hom mr ms (by decide : 2≤8) counts
    (by omega) (by omega))
  have deck : SameDeck U.before V.before 8 := raw_deck_of_counts cs (le_refl _)
  have pureU (i : Fin 14) : ¬BetweenSides U.before i := no_middle mr e i
  have pureV (i : Fin 14) : ¬BetweenSides V.before i := no_middle ms f i
  have dg := Spectrum.height_two_profile deck U.irrefl V.irrefl
    (fun x => pure_degree _ x (pureU x)) (fun x => pure_degree _ x (pureV x))
  apply capped_full_data (by decide : 3≤8) U V (fun j hj => raw_deck_of_counts cs hj) hs dg
  intro j
  have wu := bare_intervals U.before pureU j
  have wv := bare_intervals V.before pureV j
  have same := Spectrum.out_marginal deck U.irrefl V.irrefl (fun a => (a:ℤ))
  exact_mod_cast wu.trans ((congrArg (fun total : ℤ => if j=0 then total else 0) same).trans wv.symm)

private theorem target_neutral {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (ar : ∀ x y,r x y → ¬r y x) (as' : ∀ x y,s x y → ¬s y x) {m : A} {h : B}
    (mr : Sole r m) (ms : Sole s h) (deg : degreeProfile r=degreeProfile s) (sz : Fintype.card A=Fintype.card B) :
    (neutral r m).card=(neutral s h).card := by
  obtain ⟨b,hb,massEq⟩ := matching_middle deg mr
  have eq := ms.2 b hb.1
  subst b
  have lhs := neutral_degree r m ar
  have rhs := neutral_degree s h as'
  have sameIn : inDeg r m=inDeg s h := by
    calc
      _ = mass true r m := by apply congrArg Finset.card; ext z; simp [side]
      _ = _ := massEq true
      _ = _ := by apply congrArg Finset.card; ext z; simp [side]
  have sameOut : outDeg r m=outDeg s h := by
    calc
      _ = mass false r m := by apply congrArg Finset.card; ext z; simp [side]
      _ = _ := massEq false
      _ = _ := by apply congrArg Finset.card; ext z; simp [side]
  omega

/-- If at least seven other interior events are comparable to the unique
middle, the fourteen-point bases with their two bounds have all five DDF
invariants and all ordinary directed decks through eight in common. -/
theorem seventeen_high (P Q : BoundedCausalSet (Fin 17)) [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    {m : {x | IsInterior P x}} (marked : Sole (inner P) m)
    (high : 7 ≤ outDeg (inner P) m+inDeg (inner P) m) :
    ∃ h : {x | IsInterior Q x},Sole (inner Q) h ∧
      ∀ (e : Fin 14 ≃ {v // v≠m}) (f : Fin 14 ≃ {v // v≠h}),
      SameFiveInvariants (capped (after (onInterior P) m e)) (capped (after (onInterior Q) h f)) ∧
      ∀ j≤8,SameDeck (capped (after (onInterior P) m e)).before (capped (after (onInterior Q) h f)).before j := by
  classical
  obtain ⟨h,hs,counts⟩ := bounded_unique_middle (t:=15) (k:=8) P Q rfl (by decide) five deck marked
  obtain ⟨R,S,dr,ds,⟨a⟩,⟨b⟩,_⟩ := remove_bounds (m:=15) (k:=9) P Q rfl
    (fun j hj => DeckLocal.sameDeck_down deck (by decide) hj)
  let u := innerIso P a
  let v := innerIso Q b
  have hc := homogeneous_of_histograms P.toCausalSet Q.toCausalSet five.1 five.2.2.1
  have hom := homogeneous_congr u.symm v.symm (homogeneous_capped_iff.mp (homogeneous_congr a b hc))
  have dp := degree_capped_iff.mp ((degreeProfile_congr a).symm.trans
    (five.2.2.2.1.trans (degreeProfile_congr b)))
  have di := (degreeProfile_congr u).trans (dp.trans (degreeProfile_congr v).symm)
  have sizeU := (Fintype.card_congr u.toEquiv).trans (Fintype.card_fin 15)
  have sizeV := (Fintype.card_congr v.toEquiv).trans (Fintype.card_fin 15)
  have nr := neutral_degree (inner P) m (fun _ _ edge => P.asymm edge)
  have nc := target_neutral (r:=inner P) (s:=inner Q) (fun _ _ edge => P.asymm edge)
    (fun _ _ edge => Q.asymm edge) marked hs di (sizeU.trans sizeV.symm)
  exact ⟨h,hs,fun e f => full_projected (onInterior P) (onInterior Q) marked hs counts hom
    (by change (neutral (inner P) m).card≤7; omega)
    (by change (neutral (inner Q) h).card≤7; omega) e f⟩

#print axioms seventeen_high

end
end DeckLocal.SeventeenCoverage.Middle

