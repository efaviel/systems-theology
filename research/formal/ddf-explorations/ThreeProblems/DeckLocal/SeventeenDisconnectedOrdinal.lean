import DeckLocal.SeventeenDisconnectedRawChain
import DeckLocal.SeventeenDisconnectedFringe

/-! The degree-two center of a surviving triple component must also
occur in the large component. This fixes the short side of every
nontrivial ordinal split of that large component. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open ThreeProblems.Core.CollisionExtension
open scoped Classical

theorem twelve_duplicate (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) {S} (sm : IsComponent (inner A) Sᶜ) (three : Sᶜ.ncard=3) :
    (∃ z : S,color (inner A) z.val=(2,0)) ∨ (∃ z : S,color (inner A) z.val=(0,2)) := by
  classical
  let P := onInterior A
  have ds (j : ℕ) (hj : j≤9) := DeckLocal.sameDeck_down nine (by decide) hj
  have pair : 17∈CollisionSizes 9 := ⟨A,B,inferInstance,inferInstance,five,fun j => ds j (by omega),apart⟩
  have min := (minimal_after_connected_exclusion noConnected pair).symm
  have sz : Fintype.card (Sᶜ : Set _)=3 := (Set.fintypeCard_eq_ncard _).trans three
  have duplicate (z : ↥(Sᶜ : Set _)) (o : Color) (colorz : color (inner A) z.val=o)
      (all : ∀ y : ↥(Sᶜ : Set _),y≠z → inner A z.val y.val ∨ inner A y.val z.val)
      (only : ∀ y : ↥(Sᶜ : Set _),color (inner A) y.val=o → y=z) : ∃ y : S,color (inner A) y.val=o := by
    obtain ⟨y,ne,eq⟩ := repeated_universal_at_minimum A B (m:=15) rfl (by decide) (by decide) (by decide) min five nine apart sm.2 (by omega) z all
    by_cases yes : y∈S
    · exact ⟨⟨y,yes⟩,eq.trans colorz⟩
    · exact False.elim (ne (congrArg Subtype.val (only ⟨y,yes⟩ (eq.trans colorz))))
  rcases three_shapes (portion P Sᶜ) sz with ⟨w,iso⟩|chain|fork|rev
  · exact False.elim (connected_no_lone sm.1 (by omega) w iso)
  · exact False.elim (no_chain_at_minimum A B (m:=15) (t:=2) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      min five nine apart sm.2 chain)
  · obtain ⟨f⟩ := fork
    have col : color (inner A) (f 0).val=(2,0) := (cut_color P sm.2 (f 0)).trans
      ((color_irrel (f 0)).trans ((chart_color f 0).trans (by decide)))
    have lower (y : ↥(Sᶜ : Set _)) (ne : y≠f 0) : inner A (f 0).val y.val := by
      obtain ⟨i,rfl⟩ := f.surjective y
      exact f.map_rel_iff.mpr ⟨rfl,fun eq => ne (congrArg f eq)⟩
    refine .inl (duplicate (f 0) _ col (fun y h => Or.inl (lower y h)) ?_)
    intro y eq
    by_contra ne
    have pos := degree_in_pos (lower y ne)
    rw [eq] at pos
    exact Nat.lt_irrefl _ pos
  · obtain ⟨g⟩ := rev
    have col : color (inner A) (g 0).val=(0,2) := by
      have eq : color (reversePoset P).before (g 0).val=(2,0) := (cut_color (reversePoset P) (cut_flip sm.2) (g 0)).trans
        ((color_irrel (g 0)).trans ((chart_color g 0).trans (by decide)))
      exact congrArg Prod.swap eq
    have upper (y : ↥(Sᶜ : Set _)) (ne : y≠g 0) : inner A y.val (g 0).val := by
      obtain ⟨i,rfl⟩ := g.surjective y
      exact g.map_rel_iff.mpr ⟨rfl,fun eq => ne (congrArg g eq)⟩
    refine .inr (duplicate (g 0) _ col (fun y h => Or.inr (upper y h)) ?_)
    intro y eq
    by_contra ne
    have pos := degree_out_pos (upper y ne)
    rw [eq] at pos
    exact Nat.lt_irrefl _ pos

theorem ordinal_upper_cap {I : Type} [Fintype I] (r : I → I → Prop) [DecidableRel r] {x : I} (hx : color r x=(2,0))
    (T : Set I) (cut : matchesCut True False r T) (lo : T.Nonempty) : Tᶜ.ncard≤2 := by
  classical
  have inside : x∈T := by
    by_contra h
    obtain ⟨y,hy⟩ := lo
    have pos := degree_in_pos ((cut y hy x h).1.mpr trivial)
    rw [hx] at pos
    exact Nat.lt_irrefl _ pos
  have sub : Tᶜ.toFinset⊆univ.filter (r x) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(cut x inside y (Set.mem_toFinset.mp hy)).1.mpr trivial⟩
  have bound := card_le_card sub
  rw [Set.toFinset_card,Set.fintypeCard_eq_ncard] at bound
  exact bound.trans ((filter_card_irrel ..).le.trans (show outDeg r x≤2 from (congrArg Prod.fst hx).le))

theorem twelve_ordinal_direction (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9) (apart : ¬IsoOrDual A.before B.before)
    {S} (cut : matchesCut False False (inner A) S) (sm : IsComponent (inner A) Sᶜ) (three : Sᶜ.ncard=3) :
    (∀ T : Set S,matchesCut True False (restrict (inner A) S) T → T.Nonempty → Tᶜ.ncard≤2) ∨
    (∀ T : Set S,matchesCut True False (restrict (inner A) S) T → Tᶜ.Nonempty → T.ncard≤2) := by
  classical
  let P := onInterior A
  rcases twelve_duplicate noConnected A B five nine apart sm three with ⟨z,eq⟩|⟨z,eq⟩
  · refine .inl (fun T ct ne => ordinal_upper_cap _ (x:=z) ?_ T ct ne)
    exact (cut_color P cut z).symm.trans eq
  · refine .inr (fun T ct ne => ?_)
    have c : color (flipRel (restrict (inner A) S)) z=(2,0) := by
      have v : color (restrict (inner A) S) z=(0,2) := (cut_color P cut z).symm.trans eq
      exact congrArg Prod.swap v
    have rev : matchesCut True False (flipRel (restrict (inner A) S)) Tᶜ := by
      intro x hx y hy
      have yes : y∈T := Classical.byContradiction hy
      exact ct y yes x hx
    simpa using ordinal_upper_cap _ c Tᶜ rev ne

#print axioms twelve_duplicate
#print axioms twelve_ordinal_direction

end DeckLocal.Seventeen
