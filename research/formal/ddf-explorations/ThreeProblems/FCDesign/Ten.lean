import FCDesign.Composition
import FCStructure.Bounds

/-!
# A ceiling for mixed prefix constructions at ten points

The four-set thresholds at orders seven through nine and the triple bound
through order nine remain explicit hypotheses. The latter is the finite
portion of the theorem of Pulaj, Characterizing 3-sets in Union-Closed
Families (https://arxiv.org/abs/1903.02317). This result concerns a
restricted construction only. It does not impose a ceiling on other
ten-point families.
-/

namespace FCDesign

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCStructure (cutTest cut_stable fcFour_five fcFour_six)

/-- Only the finite orders needed by the split calculation. -/
def SmallTripleBound : Prop :=
  ∀ k < 10, ∀ A : Family (Fin k), (∀ s ∈ A, s.card = 3) → PoonenNonFC A → A.card ≤ k / 2

private def caps (k : ℕ) : ℕ := ([1,1,1,1,2,5,7,10,12,16] : List ℕ)[k]?.getD 0

private theorem small_caps (h7 : fcFour 7 ≤ 10) (h8 : fcFour 8 ≤ 12) (h9 : fcFour 9 ≤ 16)
    (k : ℕ) (hk : k < 10) : fcFour k ≤ caps k := by
  by_cases h : k < 4
  · rw [fcFour_of_lt_four h]
    interval_cases k <;> decide
  · have _lower : 4 ≤ k := Nat.le_of_not_lt h
    interval_cases k
    · exact fcFour_four.le
    · exact fcFour_five.le
    · exact fcFour_six.le
    · exact h7
    · exact h8
    · exact h9

private theorem restrict {k : ℕ} {A G : Family (Fin k)} (sub : A ⊆ G)
    (h : PoonenNonFC G) : PoonenNonFC A := by
  rintro ⟨w,hw,hp,ok⟩
  exact h ⟨w,hw,hp,fun B hb => ok B ⟨hb.1,fun u hu g hg => hb.2 _ hu _ (sub hg)⟩⟩

private theorem four_lt {k : ℕ} {Q : Family (Fin k)}
    (hq : FourUniform Q) (hn : PoonenNonFC Q) : Q.card < fcFour k := by
  by_contra! b
  apply (fc_four_forcing_threshold _ _).mp b Q hq le_rfl
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  exact hn

/-- All block counts attained by nontrivial two-factor mixed constructions. -/
def splitSizes : Set ℕ := {m | ∃ k n : ℕ, 0 < k ∧ 0 < n ∧ k+n = 10 ∧
  ∃ (A Q : Family (Fin k)) (T : Family (Fin n)), (∀ s ∈ A, s.card = 3) ∧
    FourUniform Q ∧ FourUniform T ∧ PoonenNonFC (A ∪ Q) ∧ PoonenNonFC T ∧
    m = (fourBlocks A Q T).card}

set_option maxHeartbeats 4000000 in
theorem split_nineteen : 19 ∈ splitSizes := by
  let A : Family (Fin 4) := {{0,1,2},{0,1,3}}
  let Q : Family (Fin 4) := {{0,1,2,3}}
  let T : Family (Fin 6) :=
    {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,1,2,5},{0,1,3,5},{0,2,4,5}}
  have ha : ∀ s ∈ A, s.card = 3 := by decide +kernel
  have hq : FourUniform Q := by unfold FourUniform; decide +kernel
  refine ⟨4,6,by decide,by decide,rfl,A,Q,T,ha,hq,by unfold FourUniform; decide +kernel,?_,?_,?_⟩
  · apply strict_multiplier_excludes_poonen_weight _ (cutTest _) ![5,5,2,2] (cut_stable _)
    decide +kernel
  · apply strict_multiplier_excludes_poonen_weight _ (cutTest _)
      ![752,545,395,267,256,256] (cut_stable _)
    decide +kernel
  · rw [fourBlocks_card T ha hq]
    decide +kernel

/-- Given the named small-order inputs, even the best choice of two
non-FC factors cannot supply a twentieth block by this construction. -/
theorem split_ceiling (h3 : SmallTripleBound) (h7 : fcFour 7 ≤ 10)
    (h8 : fcFour 8 ≤ 12) (h9 : fcFour 9 ≤ 16) : IsGreatest splitSizes 19 := by
  refine ⟨split_nineteen,?_⟩
  intro m hm
  obtain ⟨k,n,hk,hn,hkn,A,Q,T,ha,hq,ht,hp,hs,rfl⟩ := hm
  rw [fourBlocks_card T ha hq,Fintype.card_fin]
  have ck := small_caps h7 h8 h9 k (by omega)
  have cn := small_caps h7 h8 h9 n (by omega)
  have ct := four_lt ht hs
  have cq := four_lt hq (restrict Finset.subset_union_right hp)
  have ca := Nat.mul_le_mul_right n (h3 k (by omega) A ha (restrict Finset.subset_union_left hp))
  have table : ∀ i : Fin 10, 0 < i.val →
      i.val / 2 * (10-i.val) + caps i.val + caps (10-i.val) ≤ 21 := by decide +kernel
  have entry := table ⟨k,by omega⟩ hk
  change k / 2 * (10-k) + caps k + caps (10-k) ≤ 21 at entry
  rw [show 10-k = n by omega] at entry
  omega

end FCDesign
