import DeckLocal.SeventeenDisconnectedOppositeBudget
import DeckLocal.SeventeenDisconnectedForkTips

/-! Oppositely oriented three-point fork components cannot prevent a
common parallel factor when two orders of size at most fifteen agree on
their nine-card decks and directed degree multisets. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private theorem from_plan {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (nine : SameDeck P.before Q.before 9) (prof : degreeProfile P.before=degreeProfile Q.before)
    {D : Finset Color} (pd : activeColors (colors P.before) 2=D)
    (plan : ForkPlan D (frequency (color P.before) (2,0))) (hit : ForkHit P) : ForkHit Q := by
  classical
  have qd := (congrArg (fun C => activeColors C 2) (colors_congr prof).symm).trans pd
  have clear (z) (hz : z∈colors P.before) (ge : 2≤z.1) (ne : z≠(2,0)) : value plan.lines z=0 :=
    plan.clear z (pd ▸ mem_filter.mpr ⟨hz,Or.inl ge⟩) (by omega) ne
  have cost := plan.size
  by_cases small : 3+plan.lines.length+frequency (color P.before) (2,0)≤9
  · have e := fork_deck_score P Q nine fit prof plan.lines plan.live clear small
    have tells (R : CausalSet (Fin n)) [DecidableRel R.before] :
        ForkHit R ↔ 2∈(forkReps R.before).val.map (forkScore R.before) := Multiset.mem_map.symm
    exact (tells Q).mpr (e ▸ (tells P).mp hit)
  let U := insert 2 ((otherAt 2 (transposeColors D)).image Prod.fst)
  have one : 1∉U := by
    intro h
    rcases mem_insert.mp h with bad|ext
    · omega
    obtain ⟨z,hz,eq⟩ := mem_image.mp ext
    obtain ⟨td,p,zero,_⟩ := mem_filter.mp hz
    have inc := mem_transpose.mp td
    rw [←pd] at inc
    obtain ⟨_,a|b⟩ := mem_filter.mp inc
    · change 2≤z.2 at a
      omega
    · change 2≤z.1 at b
      omega
  have maxdeg (R : CausalSet (Fin n)) [DecidableRel R.before] (rd : activeColors (colors R.before) 2=D)
      (a) (am : a∈forkMarks R.before) (i : Fin 3) (ne : i≠0) (no : inDeg R.before (a i)≠1) :
      inDeg R.before (a i)∈U := by
    obtain ⟨zero,pos⟩ := fork_tip_maximal R am ne
    have bound : 2 ≤ inDeg R.before (a i) := by omega
    by_cases eq : inDeg R.before (a i)=2
    · exact mem_insert.mpr (.inl eq)
    · refine mem_insert.mpr (.inr (mem_image.mpr ⟨(color R.before (a i)).swap,
        mem_filter.mpr ⟨mem_transpose.mpr ?_,pos,zero,eq⟩,rfl⟩))
      rw [←rd,Prod.swap_swap]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,Or.inr bound⟩
  have sep (R : CausalSet (Fin n)) [DecidableRel R.before] (rs : colors R.before=colors P.before)
      (a) (ha : a∈copies forkShape R.before) (ne : color R.before (a 0)≠(2,0)) : value plan.lines (color R.before (a 0))=0 := by
    apply clear _ _ ((show 2≤(color ForkRel 0).1 by decide).trans (eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) 0).1) ne
    rw [←rs]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have u := card_insert_le 2 ((otherAt 2 (transposeColors D)).image Prod.fst)
  have v := card_image_le (s:=otherAt 2 (transposeColors D)) (f:=Prod.fst)
  exact fork_tips_test P Q nine fit plan.lines plan.live (sep P rfl) (sep Q (colors_congr prof).symm)
    U one (maxdeg P pd) (maxdeg Q qd) (by dsimp [U]; omega) hit

theorem opposite_forks {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (small : n≤15) (nine : SameDeck P.before Q.before 9)
    (prof : degreeProfile P.before=degreeProfile Q.before) (left : ForkHit P) (right : ForkHit (reversePoset Q)) :
    ForkHit Q ∨ ForkHit (reversePoset P) := by
  let D := activeColors (colors P.before) 2
  have low := fork_leaf_count P left
  have high := fork_leaf_count (reversePoset Q) right
  have eq1 := (frequency_congr prof (1,0)).trans (frequency_swap Q (0,1)).symm
  have root (R : CausalSet (Fin n)) [DecidableRel R.before] (hit : ForkHit R) : 0<frequency (color R.before) (2,0) := by
    obtain ⟨a,h,_⟩ := hit
    exact card_pos.mpr ⟨a 0,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp h).1).2⟩⟩
  have hr := root (reversePoset Q) right
  have ueq : frequency (color (reversePoset Q).before) (2,0)=frequency (color P.before) (0,2) :=
    (frequency_swap Q (2,0)).trans (frequency_congr prof (0,2)).symm
  have all := active_allocation (color P.before) 2 (by decide)
  have sz := leaves_inactive (color P.before) (t:=2) (by decide)
  have base (z) (hz : z∈internal D) : z.1+z.2≠2 := by
    obtain ⟨inc,p,q⟩ := mem_filter.mp hz
    obtain ⟨_,a|b⟩ := mem_filter.mp inc <;> omega
  have total : (otherAt 2 D).card+(otherAt 2 (transposeColors D)).card+(internal D).card+
      frequency (color P.before) (2,0)+frequency (color P.before) (0,2)≤11 := by
    change (otherAt 2 D).card+(otherAt 2 (transposeColors D)).card+(internal D).card+_+_≤_ at all
    omega
  rcases opposite_plan D base (root P left) (ueq ▸ hr) total with a|b
  · exact Or.inl (from_plan P Q fit nine prof rfl (Classical.choice a) left)
  · have rd : activeColors (colors (reversePoset Q).before) 2=transposeColors D :=
      ((congrArg (fun C => activeColors C 2) (colors_swap_image (color Q.before)).symm).trans (active_swap ..)).trans
        (congrArg (fun C => transposeColors (activeColors C 2)) (colors_congr prof).symm)
    have back : degreeProfile (reversePoset Q).before=degreeProfile (reversePoset P).before := by
      change degreeProfile (flipRel Q.before)=degreeProfile (flipRel P.before)
      rw [degreeProfile_flip,degreeProfile_flip,prof]
    rw [←ueq] at b
    exact Or.inr (from_plan (reversePoset Q) (reversePoset P) fit (Separation.sameDeck_flip (DeckLocal.sameDeck_symm nine))
      back rd (Classical.choice b) right)

#print axioms opposite_forks

end DeckLocal.Seventeen
