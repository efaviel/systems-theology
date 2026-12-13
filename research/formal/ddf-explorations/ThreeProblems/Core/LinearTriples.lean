import Core.LightPeeling
import FCHeavyAudit.HeavyTriples

/-! # Linear triple multiplicity from the original non-FC hypothesis

The heavy-star estimate uses the original generator family and its
genuine Poonen obstruction. The integer inequalities are valid at
every finite order for every indicated choice of the threshold r.
-/

namespace ThreeProblems.TripleConcentration

open Finset FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n r : ℕ} {G : Family (Fin n)}

theorem fiber_leaf_count (hu : FourUniform G) (T : Finset (Fin n)) (hT : T.card = 3) :
    (fiber G T).card = (leafSet G T).card := by
  unfold fiber
  have cover : G.filter (T ⊆ ·) = (leafSet G T).image (fun x => insert x T) := by
    ext g
    constructor
    · intro hg
      obtain ⟨hG,htg⟩ := mem_filter.mp hg
      obtain ⟨x,hx⟩ := card_eq_one.mp
        (show (g \ T).card = 1 by rw [card_sdiff_of_subset htg,hu g hG,hT])
      have hxn : x ∈ g \ T := hx ▸ mem_singleton_self x
      have eq : insert x T = g := by
        rw [← singleton_union,← hx,sdiff_union_of_subset htg]
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hxn).2,eq ▸ hG⟩,eq⟩
    · intro hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2.2,subset_insert _ _⟩
  rw [cover,card_image_of_injOn]
  intro x hx y hy h
  change insert x T = insert y T at h
  have hxy : x ∈ insert y T := by rw [← h]; exact mem_insert_self _ _
  exact (mem_insert.mp hxy).resolve_right (mem_filter.mp hx).2.1

theorem heavy_1029 (hu : FourUniform G) (nonfc : PoonenNonFC G) :
    (heavy G 1028).card ≤ 4*n := by
  have tri : ∀ t ∈ heavy G 1028, t.card = 3 := fun _ ht => (mem_heavy.mp ht).1
  have leaves (t) (ht : t ∈ heavy G 1028) : 1029 ≤ (leafSet G t).card := by
    rw [← fiber_leaf_count hu t (tri t ht)]
    exact (mem_heavy.mp ht).2
  simpa using FCHeavyAudit.linear_heavy nonfc tri leaves

theorem forced_linear_triple (hu : FourUniform G) (nonfc : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) (d : ℕ)
    (many : 4*n*d+24768*r*n < G.card) :
    ∃ t : Finset (Fin n), t.card = 3 ∧ d < (fiber G t).card := by
  obtain ⟨t,ht,high⟩ := concentrated hu nonfc size (heavy_1029 hu nonfc) many
  exact ⟨t,(mem_heavy.mp ht).1,high⟩

theorem abundant_triple_count (hu : FourUniform G) (nonfc : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) (d : ℕ) (hd : d ≤ n) :
    G.card ≤ 24768*r*n + 4*n*d +
      ((heavy G 1028).filter fun t => d < (fiber G t).card).card*(n-d) := by
  have cap (t) (ht : t ∈ heavy G 1028) : (fiber G t).card ≤ n := by
    rw [fiber_leaf_count hu t (mem_heavy.mp ht).1]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  exact (many_large_triples G 1028 d n cap hd).trans
    (Nat.add_le_add_right (Nat.add_le_add (light_bound hu nonfc size 1028)
      (Nat.mul_le_mul_right d (heavy_1029 hu nonfc))) _)

#print axioms heavy_1029
#print axioms forced_linear_triple
#print axioms abundant_triple_count

end ThreeProblems.TripleConcentration
