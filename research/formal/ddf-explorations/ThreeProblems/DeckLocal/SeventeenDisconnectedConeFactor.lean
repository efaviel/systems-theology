import DeckLocal.SeventeenDisconnectedConeWeight

/-! Comparing the total indegree of a rooted copy to its intrinsic value
detects a complete parallel factor. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I : Type} [Fintype I] {n k : ℕ}

theorem cone_closed (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    (P : CausalSet (Fin n)) [DecidableRel P.before] {a : I → Fin n} (ha : a∈coneMarks H i P.before)
    (mass : coneScore P.before (a i)=∑ j,inDeg H.before j) :
    matchesCut False False P.before (Set.range a) := by
  classical
  have ok := mem_copies.mp (mem_filter.mp ha).1
  let e := copyEmbedding ok
  have inc (j : I) : inDeg H.before j ≤ inDeg P.before (a j) := (eligible_of_embedding e j).2
  have exactDeg (j : I) : inDeg H.before j=inDeg P.before (a j) :=
    ((sum_eq_sum_iff_of_le fun j _ => inc j).mp ((cone_sums H least P.before ha).trans mass).symm) j (mem_univ _)
  have upper (w : Fin n) (rel : P.before (a i) w) : w∈Set.range a := (cone_range H least ha).symm ▸ Or.inr rel
  rintro _ ⟨j,rfl⟩ w absent
  constructor
  · apply iff_false_intro
    intro more
    by_cases same : j=i
    · exact absent (upper _ (same ▸ more))
    · exact absent (upper _ (P.trans (e.map_rel_iff.mpr (least j same)) more))
  · apply iff_false_intro
    intro more
    let V := (univ.filter (fun z => H.before z j)).map e.toEmbedding
    have sub : V⊆univ.filter (fun z => P.before z (a j)) := by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (mem_filter.mp hw).2⟩
    have all := eq_of_subset_of_card_le sub (by
      dsimp only [V]
      rw [card_map]
      apply le_of_eq
      exact (filter_card_irrel ..).trans ((exactDeg j).symm.trans (filter_card_irrel ..)))
    have hw : w∈univ.filter (fun z => P.before z (a j)) := mem_filter.mpr ⟨mem_univ _,more⟩
    rw [←all] at hw
    obtain ⟨z,_,eq⟩ := mem_map.mp hw
    exact absent ⟨z,eq⟩

theorem symmetric_cone_factor (H : CausalSet I) [DecidableRel H.before] {i : I} (least : Least H i)
    (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n) (profile : degreeProfile P.before=degreeProfile Q.before)
    (non : 0<Fintype.card I-1) (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    (budget : Fintype.card I+((activePoints (color P.before) (Fintype.card I-1)).card+1)/2≤k)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (e : H.before ≃r restrict P.before S) :
    ∃ T,matchesCut False False Q.before T ∧ Nonempty (H.before ≃r restrict Q.before T) := by
  classical
  let a (j : I) := (e j).val
  have colorEq (j) : color P.before (a j)=color H.before j :=
    (cut_color P cut (e j)).trans ((color_irrel (e j)).trans (chart_color e j))
  have am : a∈coneMarks H i P.before := mem_filter.mpr ⟨mem_copies.mpr
    ⟨Subtype.val_injective.comp e.injective,fun _ _ => decide_eq_decide.mpr e.map_rel_iff⟩,(colorEq i).trans (least_color H least)⟩
  have mass := (cone_sums H least P.before am).symm.trans (sum_congr rfl (fun j _ => congrArg Prod.snd (colorEq j)))
  have hr : (∑ j,inDeg H.before j)∈(coneRoots H i P.before).val.map (coneScore P.before) :=
    Multiset.mem_map.mpr ⟨a i,(show a i∈coneRoots H i P.before from mem_image_of_mem (fun v => v i) am),mass⟩
  rw [cone_histogram H least P Q hd fit profile non sym budget] at hr
  obtain ⟨x,hx,score⟩ := Multiset.mem_map.mp hr
  obtain ⟨b,bm,rfl⟩ := mem_image.mp hx
  exact ⟨Set.range b,cone_closed H least Q bm score,⟨imageIso (copyEmbedding (mem_copies.mp (mem_filter.mp bm).1))⟩⟩

#print axioms symmetric_cone_factor

end DeckLocal.Seventeen
