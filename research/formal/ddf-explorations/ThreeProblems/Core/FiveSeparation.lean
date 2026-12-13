import Core.FiveTests
import DeckGraphs.FivePair

/-! Separation of two DDF bounded orders from a checked ordering of
their possible representatives. The fourth-power column is already
recoverable from a single directed five-deck. -/

namespace ThreeProblems.FiveOrder

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckParity.FiveDegrees
open ThreeProblems.FiveLookup

/-- Power sum of the joint degree score used by the first census column. -/
def degreeScore (power : ℕ) {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  ((degreeProfile r).map (fun p => (1+p.1+16*p.2)^power)).sum

private theorem degree_score_iso (power : ℕ) {n : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) : degreeScore power r = degreeScore power s := by
  rw [degreeScore,degreeScore,degreeProfile_congr e]

/-- The four integer columns together determine the directed order.
No other information from the profiles or the decks is used. -/
theorem classify_four {power m size : ℕ} (hm : m ≤ 9) {source sorted rank record : ℕ → ℕ}
    (checkedRows : Span (fun i =>
      ThreeProblems.FivePrefix.rowOK size source sorted rank record
        (fastDegree power m) (fastE m) (DeckGraphs.fastP m) (fastW m) i = true) 0 size)
    {r s : Fin (m+2) → Fin (m+2) → Prop} [DecidableRel r] [DecidableRel s]
    (left : ∃ i : Fin size, Nonempty (r ≃r relBound m (source i.val)))
    (right : ∃ j : Fin size, Nonempty (s ≃r relBound m (source j.val)))
    (hd : degreeScore power r = degreeScore power s)
    (he : DeckGraphs.edgeMoment r = DeckGraphs.edgeMoment s)
    (hp : DeckGraphs.pairMoment r = DeckGraphs.pairMoment s)
    (hw : DeckPaths.FiveProjection.fiveScore r = DeckPaths.FiveProjection.fiveScore s) :
    Nonempty (r ≃r s) := by
  obtain ⟨i,⟨e⟩⟩ := left
  obtain ⟨j,⟨f⟩⟩ := right
  have hD := (degree_score_iso power e).symm.trans (hd.trans (degree_score_iso power f))
  have hE := (DeckGraphs.edgeMoment_of_iso e).symm.trans
    (he.trans (DeckGraphs.edgeMoment_of_iso f))
  have hP := (DeckGraphs.pairMoment_of_iso e).symm.trans
    (hp.trans (DeckGraphs.pairMoment_of_iso f))
  have hW := (DeckPaths.FiveProjection.fiveScore_eq_of_iso e).symm.trans
    (hw.trans
      (DeckPaths.FiveProjection.fiveScore_eq_of_iso f))
  have eqCode : source i.val = source j.val := by
    apply ThreeProblems.FivePrefix.separates checkedRows i.isLt j.isLt
    · rw [fastDegree_eq power _ _ hm,fastDegree_eq power _ _ hm]
      exact hD
    · rw [fastE_eq _ _ hm,fastE_eq _ _ hm,hE]
    · rw [DeckGraphs.fastP_eq _ _ hm,DeckGraphs.fastP_eq _ _ hm,hP]
    · rw [fastW_eq,fastW_eq]
      exact hW
  have ef : r ≃r relBound m (source j.val) := by simpa only [eqCode] using e
  exact ⟨ef.trans f.symm⟩

theorem classify_scalar {power m size : ℕ} (hm : m ≤ 9) {source sorted rank record : ℕ → ℕ}
    (checkedRows : Span (fun i =>
      ThreeProblems.FivePrefix.rowOK size source sorted rank record
        (fastDegree power m) (fastE m) (DeckGraphs.fastP m) (fastW m) i = true) 0 size)
    {r s : Fin (m+2) → Fin (m+2) → Prop} [DecidableRel r] [DecidableRel s]
    (left : ∃ i : Fin size, Nonempty (r ≃r relBound m (source i.val)))
    (right : ∃ j : Fin size, Nonempty (s ≃r relBound m (source j.val)))
    (hd : degreeScore power r = degreeScore power s)
    (h : ∀ j, j ≤ 5 → SameDeck r s j) : Nonempty (r ≃r s) :=
  classify_four hm checkedRows left right hd (DeckGraphs.edgeMoment_of_sameDeck h)
    (DeckGraphs.pairMoment_of_sameDeck h)
    (DeckPaths.FiveProjection.fiveScore_eq_of_sameDeck (h 5 le_rfl))

theorem classify {m size : ℕ} (hm : m ≤ 9) {source sorted rank record : ℕ → ℕ}
    (checkedRows : Span (fun i =>
      ThreeProblems.FivePrefix.rowOK size source sorted rank record
        (fastD m) (fastE m) (DeckGraphs.fastP m) (fastW m) i = true) 0 size)
    {r s : Fin (m+2) → Fin (m+2) → Prop} [DecidableRel r] [DecidableRel s]
    (left : ∃ i : Fin size, Nonempty (r ≃r relBound m (source i.val)))
    (right : ∃ j : Fin size, Nonempty (s ≃r relBound m (source j.val)))
    (hd : degreeProfile r = degreeProfile s)
    (h : ∀ j, j ≤ 5 → SameDeck r s j) : Nonempty (r ≃r s) :=
  classify_scalar (power := 5) hm checkedRows left right (by rw [degreeScore,degreeScore,hd]) h

#print axioms classify_four
#print axioms classify_scalar
#print axioms classify

end ThreeProblems.FiveOrder
