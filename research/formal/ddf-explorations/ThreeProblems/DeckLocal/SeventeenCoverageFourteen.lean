import DeckLocal.SeventeenCoverageHeightProfile

/-! An actual seventeen-event candidate with one middle event leaves two
fourteen-point height-two bases with the same ordinary eight-deck and joint degrees. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {A B : Type}

abbrev baseRel (r : A → A → Prop) (m : A) {n : ℕ} (e : Fin n ≃ {v : A // v≠m}) (u v : Fin n) :=
  r (e u).val (e v).val

theorem no_middle {r : A → A → Prop} {m : A} (only : Sole r m) {n : ℕ}
    (e : Fin n ≃ {v : A // v≠m}) (i : Fin n) : ¬BetweenSides (baseRel r m e) i := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact (e i).property (only.2 (e i).val ⟨⟨(e a).val,ha⟩,⟨(e b).val,hb⟩⟩)

theorem pure_degree {A : Type} [Fintype A] (r : A → A → Prop) [DecidableRel r] (x : A)
    (none : ¬BetweenSides r x) : outDeg r x=0 ∨ inDeg r x=0 := by
  by_cases hi : ∃ y,r y x
  · left
    apply Finset.card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun y _ hy => none ⟨hi,⟨y,hy⟩⟩)
  · right
    apply Finset.card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr (fun y _ hy => hi ⟨y,hy⟩)

theorem projected_degrees {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (ir : ∀ x,¬r x x) (is' : ∀ x,¬s x x) {m : A} {h : B} (mr : Sole r m) (ms : Sole s h)
    (counts : CountsThrough 8 (drop r m) (drop s h))
    (e : Fin 14 ≃ {v : A // v≠m}) (f : Fin 14 ≃ {v : B // v≠h}) :
    SameDeck (baseRel r m e) (baseRel s h f) 8 ∧ degreeProfile (baseRel r m e)=degreeProfile (baseRel s h f) := by
  let u : baseRel r m e ≃r drop r m := ⟨e,Iff.rfl⟩
  let v : baseRel s h f ≃r drop s h := ⟨f,Iff.rfl⟩
  have decks : SameDeck (baseRel r m e) (baseRel s h f) 8 :=
    raw_deck_of_counts (counts_congr u.symm v.symm counts) (le_refl _)
  exact ⟨decks,Spectrum.height_two_profile decks (fun x => ir (e x)) (fun x => is' (f x))
    (fun x => pure_degree _ x (no_middle mr e x)) (fun x => pure_degree _ x (no_middle ms f x))⟩

/-- The base labels are arbitrary. The theorem covers every bounded source with
a unique genuine middle event, including cases in which some base events are isolated. -/
theorem seventeen (P Q : BoundedCausalSet (Fin 17)) [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    {m : {x | IsInterior P x}} (marked : Sole (inner P) m) :
    ∃ h : {x | IsInterior Q x},Sole (inner Q) h ∧
      ∀ (e : Fin 14 ≃ {v // v≠m}) (f : Fin 14 ≃ {v // v≠h}),
      SameDeck (baseRel (inner P) m e) (baseRel (inner Q) h f) 8 ∧
      degreeProfile (baseRel (inner P) m e)=degreeProfile (baseRel (inner Q) h f) := by
  classical
  obtain ⟨h,hs,counts⟩ := bounded_unique_middle (t:=15) (k:=8) P Q rfl (by decide) five deck marked
  exact ⟨h,hs,fun e f => projected_degrees (fun x => P.irrefl x.val) (fun x => Q.irrefl x.val)
    marked hs counts e f⟩

#print axioms seventeen

end
end DeckLocal.SeventeenCoverage.Middle

