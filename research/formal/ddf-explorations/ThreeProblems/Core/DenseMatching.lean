import Core.LinearTriples
import FCStructure.MatchingDegree

/-! # Finding disjoint triples of high multiplicity

Greedy removal costs at most 3D−2 triples per selected member when
the maximum point degree of the triple family is D.
-/

namespace ThreeProblems.TripleConcentration

open Finset FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}

theorem disjoint_triples (L : Family (Fin n)) (D : ℕ)
    (three : ∀ t ∈ L, t.card = 3) (degree : ∀ x, deg L x ≤ D) :
    ∃ M ⊆ L, Apart M ∧ L.card+2*M.card ≤ 3*M.card*D := by
  classical
  let packs := L.powerset.filter FCAsym.Apart
  have empty : (∅ : Family (Fin n)) ∈ packs := by
    simp [packs, FCAsym.Apart]
  obtain ⟨M,hM,maximal⟩ := exists_max_image packs Finset.card ⟨∅,empty⟩
  obtain ⟨hML,dis⟩ := mem_filter.mp hM
  have sub : M ⊆ L := mem_powerset.mp hML
  have hit (t) (ht : t ∈ L) : ∃ p ∈ M, (t ∩ p).Nonempty := by
    by_contra miss
    have separate (p) (hp : p ∈ M) : Disjoint t p := by
      apply disjoint_left.mpr
      intro y hy hpy
      exact miss ⟨p,hp,y,mem_inter.mpr ⟨hy,hpy⟩⟩
    have tne : t.Nonempty := card_pos.mp (by rw [three _ ht]; decide)
    have tnot : t ∉ M := by
      intro hm
      obtain ⟨y,hy⟩ := tne
      exact disjoint_left.mp (separate t hm) hy hy
    have larger : insert t M ∈ packs := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset ht sub),?_⟩
      intro p hp q hq ne
      by_cases pt : p = t
      · subst p
        exact separate q ((mem_insert.mp hq).resolve_left ne.symm)
      · have pM := (mem_insert.mp hp).resolve_left pt
        by_cases qt : q = t
        · subst q
          exact (separate p pM).symm
        · exact dis p pM q ((mem_insert.mp hq).resolve_left qt) ne
    have bad := maximal (insert t M) larger
    rw [card_insert_of_notMem tnot] at bad
    omega
  exact ⟨M,sub,dis,FCStructure.LinkAudit.matching_degree_bound L M D sub
    (fun t ht => three t (sub ht)) dis hit degree⟩

theorem disjoint_large_triples (G : Family (Fin n)) (L d D : ℕ)
    (bounded : ∀ x, deg (heavy G L) x ≤ D) :
    ∃ M ⊆ heavy G L, Apart M ∧ (∀ t ∈ M, d < (fiber G t).card) ∧
      ((heavy G L).filter fun t => d < (fiber G t).card).card +
        2*M.card ≤ 3*M.card*D := by
  let S := (heavy G L).filter fun t => d < (fiber G t).card
  have sub : S ⊆ heavy G L := filter_subset _ _
  have cap (x : Fin n) : deg S x ≤ D :=
    (card_le_card (filter_subset_filter _ sub)).trans (bounded x)
  obtain ⟨M,hM,apart,hcard⟩ := disjoint_triples S D (fun _ ht => (mem_heavy.mp (sub ht)).1) cap
  exact ⟨M,hM.trans sub,apart,fun t ht => (mem_filter.mp (hM ht)).2,hcard⟩

theorem forced_disjoint_triples {G : Family (Fin n)} {r d : ℕ}
    (hu : FourUniform G) (nonfc : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) (hd : d ≤ n) :
    ∃ M ⊆ heavy G 1028, Apart M ∧ (∀ t ∈ M, d < (fiber G t).card) ∧
      G.card ≤ 24768*r*n + 4*n*d + 34*M.card*(n-d) := by
  have tri : ∀ t ∈ heavy G 1028, t.card = 3 := fun _ ht => (mem_heavy.mp ht).1
  have rich (t) (ht : t ∈ heavy G 1028) : 1029 ≤ (leafSet G t).card := by
    rw [← fiber_leaf_count hu t (tri t ht)]
    exact (mem_heavy.mp ht).2
  obtain ⟨M,sub,apart,high,hcard⟩ := disjoint_large_triples G 1028 d 12
    (FCHeavyAudit.heavy_degree_twelve nonfc tri rich)
  refine ⟨M,sub,apart,high,(abundant_triple_count hu nonfc size d hd).trans ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  omega

#print axioms forced_disjoint_triples
#print axioms disjoint_large_triples

end ThreeProblems.TripleConcentration
