import FCExact.Catalogue

/-! Numerical lower bounds from Liu's seven- and eight-point stable tests. -/

namespace ThreeProblems.FCExact

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def basisTest {n : Nat} (i : Fin n) (C : Family (Fin n)) : Family (Fin n) :=
  Finset.univ.filter fun s => i ∉ s ∨ ∃ c ∈ C, c ⊆ s

private theorem basis_stable {n : Nat} (G : Family (Fin n)) (i : Fin n) (C : Family (Fin n))
    (cov : ∀ g ∈ G, i ∈ g → ∃ c ∈ C, c ⊆ g) : StableTest G (basisTest i C) := by
  have join (s t : Finset (Fin n)) (hs : i ∉ s ∨ ∃ c ∈ C, c ⊆ s)
      (ht : i ∉ t ∨ ∃ c ∈ C, c ⊆ t) : s ∪ t ∈ basisTest i C := by
    simp only [basisTest, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, not_or]
    rcases hs with h | ⟨c, hc, h⟩
    · rcases ht with j | ⟨c, hc, j⟩
      · exact Or.inl ⟨h,j⟩
      · exact Or.inr ⟨c,hc,j.trans Finset.subset_union_right⟩
    · exact Or.inr ⟨c,hc,h.trans Finset.subset_union_left⟩
  refine ⟨fun s hs t ht => join s t (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2, ?_⟩
  intro s hs g hg
  apply join _ _ (Finset.mem_filter.mp hs).2
  by_cases hi : i ∈ g
  · exact Or.inr (cov g hg hi)
  · exact Or.inl hi

theorem deficient_of_basis {n : Nat} (G : Family (Fin n))
    (C : Fin n → Family (Fin n)) (w : Fin n → Nat)
    (cov : ∀ i, ∀ g ∈ G, i ∈ g → ∃ c ∈ C i, c ⊆ g)
    (negative : ∀ x, ∑ i, (w i : Int) * frequencyRow (basisTest i (C i)) x < 0) :
    HasDeficientExtension G :=
  strict_multiplier_gives_deficient_extension G _ w
    (fun i => basis_stable G i _ (cov i)) negative

private theorem bound {n m : Nat} (G : Family (Fin n))
    (C : Fin n → Family (Fin n)) (w : Fin n → Nat)
    (cards : G.card = m) (uniform : FourUniform G)
    (cov : ∀ i, ∀ g ∈ G, i ∈ g → ∃ c ∈ C i, c ⊆ g)
    (negative : ∀ x, ∑ i, (w i : Int) * frequencyRow (basisTest i (C i)) x < 0) :
    m+1 ≤ fcFour n := by
  have bad := deficient_of_basis G C w cov negative
  by_contra h
  exact (fc_four_forcing_threshold n m).mp (by omega) G uniform cards.ge bad

theorem seven_lower : 10 ≤ fcFour 7 := by
  let G := maskFamily 7 [101,102,105,106,108,113,114,116,120]
  apply bound G (fun i => G.filter (i ∈ ·))
    (fun i => ([104,104,174,174,174,771,771] : List Nat)[i.val]?.getD 0)
  · decide +kernel
  · unfold FourUniform; decide +kernel
  · decide +kernel
  · decide +kernel

private def eightBasis (i : Fin 8) : Family (Fin 8) :=
  maskFamily 8 <| match i.val with
  | 0 => [201,209,225]
  | 1 => [202,210,226]
  | 2 => [204,212,228]
  | 3 => [201,202,204,232]
  | 4 => [209,210,212,240]
  | 5 => [224]
  | 6 => [192]
  | _ => [200,208,224]

theorem eight_lower : 12 ≤ fcFour 8 := by
  let G := maskFamily 8 [201,202,204,209,210,212,225,226,228,232,240]
  apply bound G eightBasis
    (fun i => ([24,24,24,592,592,629,7212,7212] : List Nat)[i.val]?.getD 0)
  · decide +kernel
  · unfold FourUniform; decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms seven_lower
#print axioms eight_lower

end ThreeProblems.FCExact
