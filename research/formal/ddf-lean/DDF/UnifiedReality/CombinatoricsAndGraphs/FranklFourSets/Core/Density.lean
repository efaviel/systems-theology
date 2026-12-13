import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.TripleConcentration

/-! # Heavy triples and quantitative bounds for blocks

These finite counts apply to a four-family with the indicated bound on
the number of heavy triples. Counting only the blocks missed by those
triples permits a separate estimate for the light part.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}

def heavy (G : Family (Fin n)) (L : ℕ) : Family (Fin n) :=
  (univ.powersetCard 3).filter fun t => L < (fiber G t).card

theorem mem_heavy {G : Family (Fin n)} {L : ℕ} {t : Finset (Fin n)} :
    t ∈ heavy G L ↔ t.card = 3 ∧ L < (fiber G t).card := by
  simp [heavy]

theorem outside_heavy (G : Family (Fin n)) (L : ℕ) :
    outside G (heavy G L) = light G L := by
  ext g
  rw [mem_outside, mem_light]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨hg, fun t ht => ?_⟩
    obtain ⟨sub,size⟩ := mem_powersetCard.mp ht
    by_contra! hlarge
    exact h t (mem_heavy.mpr ⟨size,hlarge⟩) sub
  · rintro ⟨hg,h⟩
    exact ⟨hg, fun t ht sub => (not_lt_of_ge (h t (mem_powersetCard.mpr
      ⟨sub,(mem_heavy.mp ht).1⟩))) (mem_heavy.mp ht).2⟩

theorem count_from_heavy (G : Family (Fin n)) (L B D e : ℕ)
    (centers : (heavy G L).card ≤ B)
    (mult : ∀ t ∈ heavy G L, (fiber G t).card ≤ D)
    (err : (light G L).card ≤ e) : G.card ≤ B*D+e :=
  (cover_with_error mult ((outside_heavy G L) ▸ err)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right D centers) e)

theorem large_triple {G : Family (Fin n)} {L B d e : ℕ}
    (centers : (heavy G L).card ≤ B) (err : (light G L).card ≤ e)
    (dense : B*d+e < G.card) :
    ∃ t ∈ heavy G L, d < (fiber G t).card := by
  by_contra! h
  exact (Nat.not_lt_of_ge (count_from_heavy G L B d e centers h err)) dense

/-- If the full family is dense, many different heavy triples have high
multiplicity. The bound keeps the actual population of heavy centers. -/
theorem many_large_triples (G : Family (Fin n)) (L d D : ℕ)
    (cap : ∀ t ∈ heavy G L, (fiber G t).card ≤ D) (hd : d ≤ D) :
    G.card ≤ (light G L).card + (heavy G L).card*d +
      ((heavy G L).filter fun t => d < (fiber G t).card).card*(D-d) := by
  classical
  let H := heavy G L
  let A := H.filter fun t => d < (fiber G t).card
  let B := H.filter fun t => ¬ d < (fiber G t).card
  let U := H.biUnion (fiber G)
  have sub : G ⊆ U ∪ light G L := by
    intro g hg
    by_cases marked : ∃ t ∈ H, t ⊆ g
    · obtain ⟨t,ht,hsub⟩ := marked
      exact mem_union_left _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hg,hsub⟩⟩)
    · apply mem_union_right
      rw [← outside_heavy]
      exact mem_outside.mpr ⟨hg, fun t ht hsub => marked ⟨t,ht,hsub⟩⟩
  have uni : H = A ∪ B := by
    ext t
    simp only [A,B,mem_union,mem_filter]
    by_cases h : d < (fiber G t).card <;> simp [h]
  have dj : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have sa : (∑ t ∈ A, (fiber G t).card) ≤ A.card*D := by
    calc
      _ ≤ ∑ _ ∈ A, D := sum_le_sum fun t ht => cap t (mem_filter.mp ht).1
      _ = _ := by simp
  have sb : (∑ t ∈ B, (fiber G t).card) ≤ B.card*d := by
    calc
      _ ≤ ∑ _ ∈ B, d := sum_le_sum fun t ht => le_of_not_gt (mem_filter.mp ht).2
      _ = _ := by simp
  have total : U.card ≤ A.card*D+B.card*d := calc
    _ ≤ ∑ t ∈ H, (fiber G t).card := card_biUnion_le
    _ = _ + _ := by rw [uni,sum_union dj]
    _ ≤ _ := Nat.add_le_add sa sb
  have cnt : H.card = A.card+B.card := by rw [uni,card_union_of_disjoint dj]
  have mul : A.card * D = A.card * d + A.card * (D-d) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd]
  change G.card ≤ (light G L).card + H.card*d + A.card*(D-d)
  rw [cnt,Nat.add_mul]
  have both := (card_le_card sub).trans (card_union_le U (light G L))
  omega

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
