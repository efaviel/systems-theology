import Core.OrdinalBlockBudget
import DeckLocal.ComponentsInteriorProfiles

/-! The position and internal order of every small ordinal factor are
recoverable from the ordinary directed deck and joint degree profile. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset DeckLocal.Components DeckLocal.Separation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {J : Type} [Fintype J] [LinearOrder J]
variable {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {c : Fin n → J}

/-- Recover one block from the marked deck after all strictly larger
blocks have been identified. Markers eliminate every other block of
the same size, even when their unmarked types can be exchanged. -/
theorem step (deck : SameDeck r s k) (kn : k ≤ n) (a : Ordered r c) (b : Ordered s c)
    (i : J) (u : Cell c i) (conn : Connected (incomparable (localRel r c i)))
    (larger : ∀ j,blockSize c i < blockSize c j → Nonempty (localRel r c j ≃r localRel s c j))
    (budget : blockSize c i + (others c i).card ≤ k) :
    Nonempty (localRel r c i ≃r localRel s c i) := by
  classical
  let p := localRel r c i
  let z (j : J) := shifted c j (inDeg p u) (outDeg p u)
  let F := ↥(others c i)
  let cut (j : F) := z j.1
  have seen := marked p deck kn u cut (by simpa only [F,Fintype.card_coe] using budget)
  rw [by_parts p a conn,by_parts p b conn] at seen
  have live : weight cut (z i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro j _
    have different := (mem_erase.mp j.2).1
    have size := (mem_filter.mp (mem_erase.mp j.2).2).2
    obtain ⟨v⟩ : Nonempty (Cell c j.1) := Fintype.card_pos_iff.mp (show 0 < blockSize c j.1 from size.symm ▸ (show 0 < blockSize c i from Fintype.card_pos_iff.mpr ⟨u⟩))
    exact sub_ne_zero.mpr (separate_positions c different.symm u v size.symm _ _)
  have other (j : J) (diff : j ≠ i) : part p r c j u cut = part p s c j u cut := by
    rcases lt_trichotomy (blockSize c j) (blockSize c i) with small|same|big
    · rw [part_empty p small,part_empty p small]
    · have inside : j∈others c i := mem_erase.mpr ⟨diff,mem_filter.mpr ⟨mem_univ _,same⟩⟩
      have zero : weight cut (z j) = 0 :=
        prod_eq_zero (mem_univ (⟨j,inside⟩ : F)) (sub_self _)
      rw [part_full p a same.symm,part_full p b same.symm]
      change _ * weight cut (z j) = _ * weight cut (z j)
      rw [zero,mul_zero,mul_zero]
    · obtain ⟨g⟩ := larger j big
      exact part_congr p a b g u cut
  have pieces : (∑ j ∈ univ.erase i,part p r c j u cut) =
      ∑ j ∈ univ.erase i,part p s c j u cut :=
    sum_congr rfl (fun j hj => other j (mem_erase.mp hj).1)
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add _ (fun j => part p s c j u cut) (mem_univ i),
    pieces,add_right_inj] at seen
  rw [part_full p a rfl,part_full p b rfl] at seen
  have cardEq := mul_right_cancel₀ live seen
  have pos := Nat.card_pos_iff.mpr (show Nonempty (p ↪r localRel r c i) ∧ Finite _ from
    ⟨⟨RelEmbedding.refl p⟩,inferInstance⟩)
  have eqNat : Nat.card (p ↪r localRel r c i) = Nat.card (p ↪r localRel s c i) := by exact_mod_cast cardEq
  obtain ⟨e⟩ := (Nat.card_pos_iff.mp (eqNat ▸ pos)).1
  exact ⟨RelIso.ofSurjective e (Finite.injective_iff_bijective.mp e.injective).2⟩

/-- Only the source needs a decomposition. The degree profile transfers
every ordinal cut to the competitor. -/
theorem reconstruct (deck : SameDeck r s k) (kn : k ≤ n) (profile : degreeProfile r=degreeProfile s)
    (irr : ∀ x,¬r x x) (irs : ∀ x,¬s x x) (a : Ordered r c)
    (blocks : ∀ i,2 ≤ blockSize c i → Connected (incomparable (localRel r c i)))
    (budget : ∀ i,2 ≤ blockSize c i → blockSize c i+(others c i).card ≤ k) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨e,d⟩ := degree_alignment r s profile
  let t x y := s (e x) (e y)
  let g : t ≃r s := ⟨e,Iff.rfl⟩
  have b := ordered_pull (s:=t) a (fun x => (outDeg_congr g x).trans (d x).1)
    (fun x => (inDeg_congr g x).trans (d x).2)
  have raw : SameDeck r t k := raw_deck_of_counts
    (counts_congr (RelIso.refl _) g.symm (counts_of_raw_deck deck kn)) le_rfl
  let good (i : J) := Nonempty (localRel r c i ≃r localRel t c i)
  suffices all : ∀ i,good i by
    obtain ⟨f⟩ := assemble a b fun i => (all i).some
    exact ⟨f.trans g⟩
  by_contra! missing
  let bad := univ.filter (fun i => ¬good i)
  have someBad : bad.Nonempty := by
    obtain ⟨i,h⟩ := missing
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨i,hi,maximal⟩ := bad.exists_max_image (blockSize c) someBad
  apply (mem_filter.mp hi).2
  by_cases two : 2 ≤ blockSize c i
  · obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < blockSize c i by omega)
    apply step raw kn a b i u (blocks i two) _ (budget i two)
    intro j gt
    by_contra no
    exact (not_le_of_gt gt) (maximal j (mem_filter.mpr ⟨mem_univ _,no⟩))
  · have few : blockSize c i ≤ 1 := by omega
    let _ := Fintype.card_le_one_iff_subsingleton.mp few
    refine ⟨⟨Equiv.refl _,fun {x y} => ?_⟩⟩
    obtain rfl := Subsingleton.elim x y
    exact iff_of_false (irs (e x.1)) (irr x.1)

/-- A fourteen- or fifteen-point interior need only exhibit an ordinal
partition into indecomposable blocks of size at most nine. -/
theorem nine (deck : SameDeck r s 9) (kn : 9 ≤ n) (small : n ≤ 15)
    (profile : degreeProfile r=degreeProfile s) (irr : ∀ x,¬r x x) (irs : ∀ x,¬s x x)
    (a : Ordered r c) (blocks : ∀ i,2 ≤ blockSize c i → Connected (incomparable (localRel r c i)))
    (cap : ∀ i,blockSize c i ≤ 9) : Nonempty (r ≃r s) :=
  reconstruct deck kn profile irr irs a blocks (fun i two => nine_budget c small i two (cap i))

#print axioms step
#print axioms reconstruct
#print axioms nine

end
end ThreeProblems.Core.OrdinalBlocks
