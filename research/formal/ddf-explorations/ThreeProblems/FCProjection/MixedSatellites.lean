import FCProjection.MixedArea

/-!
# Satellite counts for disjoint triple systems of degrees three and two
-/

namespace FCProjection

open Finset
open FCDesign.SatelliteOrder
open FCAsym (deg degree_sum)

variable {n : ℕ}

private theorem localized {H : Blocks n} {X : Finset (Fin n)}
    (supported : ∀ T ∈ H, T ⊆ X) (S : Finset (Fin n)) :
    active H S = active H (S ∩ X) := by
  ext T
  simp only [active, mem_filter]
  apply and_congr_right
  intro hT
  have eq : T ∩ (S ∩ X) = T ∩ S := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,supported T hT h.1⟩⟩
  rw [eq]

private theorem prefix_disjoint {X Y : Finset (Fin n)} (apart : Disjoint X Y)
    (S : Finset (Fin n)) : (S ∩ X).card + (S ∩ Y).card ≤ S.card := by
  have d : Disjoint (S ∩ X) (S ∩ Y) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp apart (mem_inter.mp h).2 (mem_inter.mp k).2
  rw [← card_union_of_disjoint d]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/-- An isolated three-triple star on at least five points satisfies the
first support hypothesis after summing over its components. -/
theorem mixed_rank_sum {A B : Blocks n} {X Y : Finset (Fin n)}
    (apart : Disjoint X Y) (suppA : ∀ T ∈ A, T ⊆ X) (suppB : ∀ T ∈ B, T ⊆ Y)
    (starSize : 5*A.card ≤ 3*X.card) (degA : ∀ x, deg A x ≤ 3)
    (triplesB : ∀ T ∈ B, T.card = 3) (degB : ∀ x, deg B x ≤ 2)
    (S : ℕ → Finset (Fin n)) (size : ∀ p < n, (S p).card ≤ p) :
    68*(∑ p ∈ range n, ((active A (S p)).card+(active B (S p)).card)) ≤ 33*n^2 := by
  have d : 3*B.card ≤ 2*Y.card := by
    have z : (∑ x ∈ Y, deg B x) ≤ ∑ _x ∈ Y, 2 := sum_le_sum fun x _ => degB x
    rw [degree_sum triplesB suppB] at z
    simpa [mul_comm] using z
  have xy : X.card+Y.card ≤ n := by
    rw [← card_union_of_disjoint apart]
    simpa using (X ∪ Y).card_le_univ
  apply mixed_area_parts (B := A.card) (D := B.card)
      (fun p => (active A (S p)).card) (fun p => (active B (S p)).card)
      (fun p => ((S p) ∩ X).card) (fun p => ((S p) ∩ Y).card)
  · exact fun p hp => (prefix_disjoint apart (S p)).trans (size p hp)
  · intro p _
    rw [localized suppA (S p)]
    exact prefix_bound degA _
  · intro p _
    rw [localized suppB (S p)]
    have := prefix_bound degB ((S p) ∩ Y)
    omega
  · exact fun _ _ => card_le_card (filter_subset _ _)
  · exact fun _ _ => card_le_card (filter_subset _ _)
  · omega

private theorem completion_card (A : Blocks n) (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n) :
    (completions A S v).card ≤ ∑ p ∈ range n, (active A (S p)).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

/-- Each exceptional block costs one. A regular block can be covered by a
triple in either of the two supported systems. -/
theorem mixed_satellite_bound {G A B E : Blocks n} {X Y : Finset (Fin n)}
    (apart : Disjoint X Y) (suppA : ∀ T ∈ A, T ⊆ X) (suppB : ∀ T ∈ B, T ⊆ Y)
    (starSize : 5*A.card ≤ 3*X.card) (degA : ∀ x, deg A x ≤ 3)
    (triplesB : ∀ T ∈ B, T.card = 3) (degB : ∀ x, deg B x ≤ 2)
    (S : ℕ → Finset (Fin n)) (v : ℕ → Fin n) (size : ∀ p < n, (S p).card ≤ p)
    (cover : G ⊆ E ∪ (completions A S v ∪ completions B S v)) :
    68*G.card ≤ 33*n^2+68*E.card := by
  have a := mixed_rank_sum apart suppA suppB starSize degA triplesB degB S size
  have b := completion_card A S v
  have c := completion_card B S v
  have e := (card_le_card cover).trans (card_union_le _ _)
  have h := card_union_le (completions A S v) (completions B S v)
  rw [sum_add_distrib] at a
  omega

#print axioms mixed_rank_sum
#print axioms mixed_satellite_bound

end FCProjection
