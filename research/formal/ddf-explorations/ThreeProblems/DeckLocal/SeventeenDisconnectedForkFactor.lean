import DeckLocal.SeventeenDisconnectedFork
import DeckLocal.SeventeenDisconnectedRaw

/-! A degree-two fork is a parallel factor exactly when the indegrees of
its two incomparable tips sum to two. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]

theorem fork_tip_colors {a : Fin 3 → Fin n} (h : a∈forkMarks P.before) (two : forkScore P.before a=2) :
    ∀ i : Fin 3,i≠0 → color P.before (a i)=(0,1) := by
  classical
  have ok := mem_copies.mp (mem_filter.mp h).1
  let e := copyEmbedding ok
  have rel (i : Fin 3) (ni : i≠0) : P.before (a 0) (a i) := e.map_rel_iff.mpr ⟨rfl,ni⟩
  have a1 : 0 < inDeg P.before (a 1) := degree_in_pos (rel 1 (by decide))
  have a2 : 0 < inDeg P.before (a 2) := degree_in_pos (rel 2 (by decide))
  change inDeg P.before (a 1)+inDeg P.before (a 2)=2 at two
  intro i ni
  have inc : inDeg P.before (a i)=1 := by
    fin_cases i
    · exact False.elim (ni rfl)
    · change inDeg P.before (a 1)=1
      omega
    · change inDeg P.before (a 2)=1
      omega
  refine Prod.ext ?_ inc
  change outDeg P.before (a i)=0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have iw := (mem_filter.mp hw).2
  have mem : w∈univ.filter (P.before (a 0)) := mem_filter.mpr ⟨mem_univ _,P.trans (rel i ni) iw⟩
  rw [fork_tips h] at mem
  obtain rfl|rfl : w=a 1 ∨ w=a 2 := by simpa using mem
  · exact ni (e.map_rel_iff.mp iw).1
  · exact ni (e.map_rel_iff.mp iw).1

theorem fork_leaf_count (hit : ForkHit P) : 2≤frequency (color P.before) (0,1) := by
  obtain ⟨a,ar,score⟩ := hit
  obtain ⟨am,lt⟩ := mem_filter.mp ar
  have tip := fork_tip_colors P am score
  have sub : ({a 1,a 2}:Finset _)⊆univ.filter (fun x => color P.before x=(0,1)) := by
    intro w hw
    have d : w=a 1 ∨ w=a 2 := by simpa using hw
    rcases d with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,tip 1 (by decide)⟩
    · exact mem_filter.mpr ⟨mem_univ _,tip 2 (by decide)⟩
  simpa [frequency,lt.ne] using card_le_card sub

theorem factor_of_fork_hit (hit : ForkHit P) : ∃ S,matchesCut False False P.before S ∧
    Nonempty (ForkRel ≃r restrict P.before S) := by
  obtain ⟨a,ar,score⟩ := hit
  have am := (mem_filter.mp ar).1
  obtain ⟨cp,root⟩ := mem_filter.mp am
  have ok := mem_copies.mp cp
  let e := copyEmbedding ok
  have tip := fork_tip_colors P am score
  have tup (w) (rw' : P.before (a 0) w) : w∈Set.range a := by
    have m : w∈univ.filter (P.before (a 0)) := mem_filter.mpr ⟨mem_univ _,rw'⟩
    rw [fork_tips am] at m
    rcases (show w=a 1 ∨ w=a 2 by simpa using m) with eq|eq
    · exact ⟨1,eq.symm⟩
    · exact ⟨2,eq.symm⟩
  refine ⟨Set.range a,?_,⟨imageIso e⟩⟩
  rintro _ ⟨i,rfl⟩ w absent
  by_cases zero : i=0
  · subst i
    exact ⟨iff_false_intro fun hw => absent (tup _ hw),iff_false_intro fun hw => by
      have pos := degree_in_pos hw
      rw [root] at pos
      exact Nat.lt_irrefl _ pos⟩
  have ri : P.before (a 0) (a i) := e.map_rel_iff.mpr ⟨rfl,zero⟩
  refine ⟨iff_false_intro (fun hw => absent (tup _ (P.trans ri hw))),iff_false_intro fun hw => ?_⟩
  have count : outDeg (reversePoset P).before (a i)=1 := congrArg Prod.snd (tip i zero)
  have eq := unique_above (r:=(reversePoset P).before) (x:=a i) (y:=a 0) (z:=w) ri hw count
  exact absent ⟨0,eq⟩

theorem fork_hit_of_factor {S : Set (Fin n)} (cut : matchesCut False False P.before S)
    (e : ForkRel ≃r restrict P.before S) : ForkHit P := by
  classical
  let a (i : Fin 3) := (e i).val
  have intrinsic (i : Fin 3) : color P.before (a i)=color ForkRel i :=
    (cut_color P cut (e i)).trans ((color_irrel (e i)).trans (chart_color e i))
  have color0 : color ForkRel 0=(2,0) := by decide
  have color1 : color ForkRel 1=(0,1) := by decide
  have color2 : color ForkRel 2=(0,1) := by decide
  have am : a∈forkMarks P.before := mem_filter.mpr ⟨mem_copies.mpr
    ⟨Subtype.val_injective.comp e.injective,fun _ _ => decide_eq_decide.mpr e.map_rel_iff⟩,(intrinsic 0).trans color0⟩
  have sc : forkScore P.before a=2 := by
    change inDeg P.before (a 1)+inDeg P.before (a 2)=2
    rw [show inDeg P.before (a 1)=1 from congrArg Prod.snd ((intrinsic 1).trans color1),
      show inDeg P.before (a 2)=1 from congrArg Prod.snd ((intrinsic 2).trans color2)]
  have diff : a 1≠a 2 := fun h => (by decide : (1:Fin 3)≠2) ((mem_copies.mp (mem_filter.mp am).1).1 h)
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact ⟨a,mem_filter.mpr ⟨am,lt⟩,sc⟩
  · refine ⟨swapped a,mem_filter.mpr ⟨swapped_mark am,by simpa [swapped] using gt⟩,?_⟩
    simpa [forkScore,swapped,add_comm] using sc

#print axioms fork_leaf_count
#print axioms fork_hit_of_factor
#print axioms factor_of_fork_hit

end DeckLocal.Seventeen
