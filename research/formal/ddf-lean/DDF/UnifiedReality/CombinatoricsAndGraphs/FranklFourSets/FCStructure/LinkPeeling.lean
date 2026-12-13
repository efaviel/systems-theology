import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkMatching
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.MatchingDegree
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-! Hereditary deletion when each pair belongs to at most D blocks. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open FCAsym (link mem_link)

private theorem link_degrees {n D : ℕ} (G : Family (Fin n)) (x : Fin n)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D) (y : Fin n) :
    ((link G x).filter fun t => y ∈ t).card ≤ D := by
  by_cases h : x = y
  · subst y
    have e : (link G x).filter (x ∈ ·) = ∅ :=
      filter_eq_empty_iff.mpr (fun p hp => (mem_link.mp hp).1)
    simp [e]
  · let H := G.filter fun g => x ∈ g ∧ y ∈ g
    have sub : (link G x).filter (y ∈ ·) ⊆ H.image (fun g => g.erase x) := by
      intro p hp
      obtain ⟨hpL,hyp⟩ := mem_filter.mp hp
      obtain ⟨hxp,block⟩ := mem_link.mp hpL
      exact mem_image.mpr ⟨insert x p,mem_filter.mpr
        ⟨block,mem_insert_self _ _,mem_insert_of_mem hyp⟩,erase_insert hxp⟩
    exact (card_le_card sub).trans (card_image_le.trans (cap x y h))

theorem exists_degree_small {n r D : ℕ} (G : Family (Fin n)) (hn : 0 < n) (hu : FourUniform G)
    (nonfc : PoonenNonFC G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (threshold : 4*n*7^r ≤ 8^r) : ∃ x, vertexDegree G x ≤ 3*D*r := by
  classical
  obtain ⟨x,small⟩ := exists_matching_small hn nonfc threshold
  let L := link G x
  let packs := L.powerset.filter FCAsym.Apart
  have empty : (∅ : Family (Fin n)) ∈ packs := by
    simp [packs, FCAsym.Apart]
  obtain ⟨M,hM,maximal⟩ := exists_max_image packs Finset.card ⟨∅,empty⟩
  obtain ⟨hML,dis⟩ := mem_filter.mp hM
  have sub : M ⊆ L := mem_powerset.mp hML
  have three : ∀ t ∈ L, t.card = 3 := FCAsym.uniform_link (d := 3) hu x
  have packed : LinkPacking G x M :=
    ⟨fun t ht => ⟨three t (sub ht),mem_link.mp (sub ht)⟩,dis⟩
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
  have b := matching_degree_bound L M D sub (fun t ht => three t (sub ht)) dis hit (link_degrees G x cap)
  have m := small M packed
  refine ⟨x,?_⟩
  change FCAsym.deg G x ≤ _
  rw [← FCAsym.card_link]
  calc
    _ ≤ 3*M.card*D := by change L.card ≤ _; omega
    _ ≤ 3*r*D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m.le)
    _ = _ := by ring

private theorem delete_pair_degrees {n D : ℕ} (G : Family (Fin (n+1))) (v : Fin (n+1))
    (cap : ∀ x y : Fin (n+1), x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (x y : Fin n) (xy : x ≠ y) :
    ((deleteVertexFamily v G).filter (fun g => x ∈ g ∧ y ∈ g)).card ≤ D := by
  let H := G.filter fun g => v.succAbove x ∈ g ∧ v.succAbove y ∈ g
  have sub : (deleteVertexFamily v G).filter (fun g => x ∈ g ∧ y ∈ g) ⊆ H.image (pullbackSet v) := by
    intro s hs
    obtain ⟨hd,hx,hy⟩ := mem_filter.mp hs
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨g,mem_filter.mpr
      ⟨(mem_filter.mp hg).1,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩,rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans
    (cap _ _ (fun e => xy (v.succAbove_right_injective e))))

theorem bounded_pair_peeling {n r D : ℕ} (G : Family (Fin n)) (hu : FourUniform G)
    (nonfc : PoonenNonFC G)
    (cap : ∀ x y : Fin n, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D)
    (threshold : 4*n*7^r ≤ 8^r) : G.card ≤ 3*D*r*n := by
  induction n with
  | zero =>
    have empty : G = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro g hg
      have gt := hu g hg
      have le : g.card ≤ 0 := g.card_le_univ.trans_eq (by decide)
      omega)
    simp [empty]
  | succ n ih =>
    obtain ⟨v,degree⟩ := exists_degree_small G (Nat.succ_pos _) hu nonfc cap threshold
    obtain ⟨size,uniform,hered⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v G
    have subNonFC := (poonen_nonFC_iff_strict_separator _).mpr (hered
      ((poonen_nonFC_iff_strict_separator _).mp nonfc))
    have th := (Nat.mul_le_mul_right (7^r) (Nat.mul_le_mul_left 4 (Nat.le_succ n))).trans threshold
    have bound := ih (deleteVertexFamily v G) (uniform hu) subNonFC (delete_pair_degrees G v cap) th
    rw [size] at bound
    rw [Nat.mul_succ]
    omega

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

