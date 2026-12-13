import Core.SeventeenChiralLayers
import FastQuotient.HeightTwo

/-! The height-two fourteen-point reversal search reduces to a square
incidence matrix with seven rows and seven columns. -/

namespace ThreeProblems.Core.SevenBySeven

open Finset DeckLocal DeckLocal.Components FastQuotient
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

theorem seven_each (P : CausalSet (Fin 14)) [DecidableRel P.before]
    (deck : SameDeck P.before (flipRel P.before) 9) (flat : HeightTwo P.before)
    (ord : Connected (incomparable P.before)) (comp : Connected P.before) :
    (OrdinalBlocks.minima P.before).ncard=7 ∧ (OrdinalBlocks.maxima P.before).ncard=7 := by
  have empty : OrdinalBlocks.middlePoints P.before=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hx.1
    obtain ⟨b,hb⟩ := Finset.card_pos.mp hx.2
    exact flat (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  obtain ⟨_,eq,total⟩ := OrdinalBlocks.layer_counts P (by decide) (by decide) deck ord comp
  rw [empty,Set.ncard_empty] at total
  omega

theorem matrix (P : CausalSet (Fin 14)) [DecidableRel P.before]
    (deck : SameDeck P.before (flipRel P.before) 9) (flat : HeightTwo P.before)
    (ord : Connected (incomparable P.before)) (comp : Connected P.before) :
    ∃ b : Fin 7 → Fin 7 → Bool,Nonempty (P.before ≃r bip b) := by
  classical
  let S : Set (Fin 14) := {x | ∃ y,P.before x y}
  have pos (x : Fin 14) : x∈S ↔ 0<outDeg P.before x := by
    change (∃ y,P.before x y) ↔ 0<(univ.filter (P.before x)).card
    simp [Finset.card_pos,Finset.Nonempty]
  have other : Sᶜ=OrdinalBlocks.maxima P.before := by
    ext x
    change (¬x∈S) ↔ outDeg P.before x=0
    rw [pos]
    omega
  have seven := (seven_each P deck flat ord comp).2
  have rest : Sᶜ.ncard=7 := (congrArg Set.ncard other).trans seven
  have size := S.ncard_add_ncard_compl
  rw [rest,Nat.card_fin] at size
  let l : Fin 7 ≃ S := (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard]; omega)).symm
  let h : Fin 7 ≃ ↥(Sᶜ) := (Fintype.equivFinOfCardEq (by rw [Set.fintypeCard_eq_ncard,rest])).symm
  let b (i j : Fin 7) := decide (P.before (l i).val (h j).val)
  let e : Fin 7 ⊕ Fin 7 ≃ Fin 14 := (l.sumCongr h).trans (Equiv.Set.sumCompl S)
  have agrees (x y : Fin 7 ⊕ Fin 7) : P.before (e x) (e y) ↔ bip b x y := by
    rcases x with i|i <;> rcases y with j|j
    · obtain ⟨z,lz⟩ := (l j).property
      exact iff_false_intro (fun edge => flat edge lz)
    · change P.before (l i).val (h j).val ↔ decide (P.before (l i).val (h j).val)=true
      simp only [decide_eq_true_eq]
    · exact iff_false_intro (fun edge => (h i).property ⟨_,edge⟩)
    · exact iff_false_intro (fun edge => (h i).property ⟨_,edge⟩)
  let iso : bip b ≃r P.before := ⟨e,fun {_ _} => agrees _ _⟩
  exact ⟨b,⟨iso.symm⟩⟩

theorem transpose_test (b : Fin 7 → Fin 7 → Bool) (p q : Equiv.Perm (Fin 7))
    (swap : ∀ i j,b i j=b (q j) (p i)) : Nonempty (bip b ≃r flipRel (bip b)) := by
  let e := (p.sumCongr q).trans (Equiv.sumComm (Fin 7) (Fin 7))
  refine ⟨⟨e,?_⟩⟩
  rintro (i|i) (j|j) <;> try rfl
  change b (q j) (p i)=true ↔ b i j=true
  rw [←swap i j]

#print axioms seven_each
#print axioms matrix
#print axioms transpose_test

end
end ThreeProblems.Core.SevenBySeven
