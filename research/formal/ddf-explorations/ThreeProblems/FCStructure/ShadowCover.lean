import FCAsym.Fractional
import FCStructure.Equality

/-!
# Pair-shadow inequalities assembled from local families

The pieces in a fractional cover may overlap. Sum their local inequalities
once against the weights and interchange the finite incidence sums. An
additional nonnegative allowance measures overlap in the covered pairs.
-/

namespace ThreeProblems.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open FCAsym (pairShadow)

variable {n : ℕ}

def coverMass {ι : Type*} [Fintype ι] (P : ι → Family (Fin n)) (w : ι → ℝ)
    (g : Finset (Fin n)) := ∑ i, if g ∈ P i then w i else 0

theorem mass_sum {ι : Type*} [Fintype ι] (P : ι → Family (Fin n)) (w : ι → ℝ)
    (U : Family (Fin n)) (h : ∀ i, P i ⊆ U) :
    (∑ g ∈ U, coverMass P w g) = ∑ i, w i * ((P i).card : ℝ) := by
  unfold coverMass
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have eq : U.filter (· ∈ P i) = P i := by
    ext g
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hg => ⟨h i hg,hg⟩⟩
  rw [eq]
  simp [mul_comm]

/-- Omit already allocated pairs on a piece whenever its local shadow has
enough surplus. The remaining pair families may themselves overlap. -/
theorem fractional_reserved_shadow_cover {ι : Type*} [Fintype ι] {G : Family (Fin n)}
    (P R : ι → Family (Fin n)) (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (sub : ∀ i, P i ⊆ G) (blocks : ∀ g ∈ G, 1 ≤ coverMass P w g)
    (subR : ∀ i, R i ⊆ pairShadow G) (piece : ∀ i, 2 * (P i).card ≤ (R i).card)
    {error : ℝ} (pairs : (∑ p ∈ pairShadow G, coverMass R w p)
      ≤ (pairShadow G).card + error) :
    2 * (G.card : ℝ) ≤ (pairShadow G).card + error := by
  rw [mass_sum _ _ _ subR] at pairs
  have lower := Finset.sum_le_sum blocks
  rw [mass_sum _ _ _ sub] at lower
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left
      (show (2:ℝ) * (P i).card ≤ (R i).card by exact_mod_cast piece i)
      (nonneg i))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at lower
  have eq : (∑ i, w i * (2 * ((P i).card : ℝ))) = 2 * ∑ i, w i * ((P i).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq] at upper
  linarith

/-- A pair-shadow bound on each small piece implies a bound on the whole
family through any fractional block cover. Pair overlap enters additively. -/
theorem fractional_shadow_cover {ι : Type*} [Fintype ι] {G : Family (Fin n)}
    (P : ι → Family (Fin n)) (w : ι → ℝ) (nonneg : ∀ i, 0 ≤ w i)
    (sub : ∀ i, P i ⊆ G) (blocks : ∀ g ∈ G, 1 ≤ coverMass P w g)
    (piece : ∀ i, 2 * (P i).card ≤ (pairShadow (P i)).card) {error : ℝ}
    (pairs : (∑ p ∈ pairShadow G, coverMass (fun i => pairShadow (P i)) w p)
      ≤ (pairShadow G).card + error) :
    2 * (G.card : ℝ) ≤ (pairShadow G).card + error := by
  have sub' : ∀ i, pairShadow (P i) ⊆ pairShadow G := by
    intro i p hp
    obtain ⟨g,hg,h⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨g,sub i hg,h⟩
  exact fractional_reserved_shadow_cover P (fun i => pairShadow (P i)) w nonneg sub blocks
    sub' piece pairs

/-- A piece with two spare pairs can give up any two of them. -/
theorem two_spare_pairs {D R : Family (Fin n)} {m : ℕ}
    (surplus : 2*m + 2 ≤ D.card) (lost : (D \ R).card ≤ 2) :
    2*m ≤ R.card := by
  have union : D ⊆ (D \ R) ∪ R := by
    intro x hx
    by_cases h : x ∈ R
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have h := (Finset.card_le_card union).trans (Finset.card_union_le _ _)
  omega

/-- One eligible piece can have arbitrarily many active vertices provided its
triples have multiplicity at most one. Other pieces need only their local
pair-shadow bounds. -/
theorem sparse_shadow_piece {G H : Family (Fin n)} (sub : H ⊆ G)
    (hu : FourUniform G) (sep : HasStrictSeparator G)
    (triple : ∀ t : Finset (Fin n), t.card = 3 → (H.filter (t ⊆ ·)).card ≤ 1) :
    2 * H.card ≤ (pairShadow H).card := by
  rcases H.eq_empty_or_nonempty with rfl | h
  · simp
  · have hsep := subfamily_and_vertex_deletion_preserve_nonFC.1 sub sep
    have p := FCAsym.nonfc_bounded_triples (fun g hg => hu g (sub hg)) h
      ((poonen_nonFC_iff_strict_separator _).mpr hsep) (by decide : 0 < 1) triple
    simpa using p.le

end ThreeProblems.FCStructure
