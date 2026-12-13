import DeckLocal.SeventeenDisconnectedConeFactor
import DeckLocal.SeventeenDisconnectedImbalance

/-! Finite-order factor transfers expressed using the absence of a greatest
point. At most fifteen ambient vertices and four factor vertices suffice
for the exact nine-card application. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem past_lt_of_no_greatest {I : Type} [Fintype I] (H : CausalSet I) [DecidableRel H.before]
    (no : ¬∃ y,∀ j,j≠y → H.before j y) (x : I) : inDeg H.before x<Fintype.card I-1 := by
  classical
  by_contra! huge
  have sub : univ.filter (fun j => H.before j x)⊆univ.erase x := by
    intro j hj
    exact mem_erase.mpr ⟨fun same => H.irrefl x (same ▸ (mem_filter.mp hj).2),mem_univ _⟩
  have all := eq_of_subset_of_card_le sub (by
    rw [card_erase_of_mem (mem_univ x),card_univ]
    exact huge.trans (filter_card_irrel ..).le)
  apply no
  refine ⟨x,fun j hj => ?_⟩
  have mem : j∈univ.erase x := mem_erase.mpr ⟨hj,mem_univ _⟩
  rw [←all] at mem
  exact (mem_filter.mp mem).2

theorem symmetric_minimum_factor {I : Type} [Fintype I] {n k : ℕ} (H : CausalSet I) [DecidableRel H.before]
    {i : I} (least : Least H i) (no : ¬∃ y,∀ j,j≠y → H.before j y)
    (non : 0<Fintype.card I-1) (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n) (profile : degreeProfile P.before=degreeProfile Q.before)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    (budget : Fintype.card I+((n-(Fintype.card I-1)-2)+1)/2≤k)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (e : H.before ≃r restrict P.before S) :
    ∃ T,matchesCut False False Q.before T ∧ Nonempty (H.before ≃r restrict Q.before T) := by
  have gap := inactive_in_cone H least non (past_lt_of_no_greatest H no) P sym cut e
  exact symmetric_cone_factor H least P Q hd fit profile non sym (by omega) cut e

theorem mirrored_four {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (hd : SameDeck P.before (reversePoset P).before 9) (fit : 9≤n) (small : n≤15)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (size : S.ncard=4)
    (x : S) (least : ∀ y : S,y≠x → P.before x.val y.val)
    (no : ¬∃ y : S,∀ j : S,j≠y → P.before j.val y.val) :
    ∃ T,matchesCut False False (reversePoset P).before T ∧
      Nonempty (restrict P.before S ≃r restrict (reversePoset P).before T) := by
  classical
  have card : Fintype.card S=4 := (Set.fintypeCard_eq_ncard S).trans size
  exact symmetric_minimum_factor (portion P S) (i:=x) least no (by omega) P (reversePoset P) hd fit sym sym
    (by omega) cut (RelIso.refl _)

#print axioms mirrored_four
#print axioms symmetric_minimum_factor

end DeckLocal.Seventeen
