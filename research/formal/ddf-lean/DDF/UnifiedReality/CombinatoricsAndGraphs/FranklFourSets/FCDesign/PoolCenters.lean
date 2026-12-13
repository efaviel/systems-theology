import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic

/-!
# Covering pair links by triples

In a simple graph of matching number at most k, the degree capture bound
yields k vertices meeting all but at most k + choose(k,2) edges. Applied
to the link of every pair in a non-FC four-uniform family, this gives at
most eight triple centers with at most thirty-six exceptional four-sets.
-/

namespace FCDesign.Centers

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open FCAsym (Bounded degree_capture deg link mem_link)

variable {α : Type} [DecidableEq α]

private theorem balance (q S : Finset α) (hq : q.card = 2) :
    (∑ x ∈ S, if x ∈ q then 1 else 0) + (if Disjoint q S then 1 else 0) =
      1 + (if q ⊆ S then 1 else 0) := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hq
  have halves : (∑ x ∈ S, if x ∈ ({a,b} : Finset α) then 1 else 0) =
      (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
    calc
      _ = ∑ x ∈ S, ((if x = a then 1 else 0) + (if x = b then 1 else 0)) := by
        apply sum_congr rfl
        intro x _
        by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all
      _ = _ := by simp [sum_add_distrib]
  rw [halves]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb,disjoint_insert_left,insert_subset_iff]

/-- The uncovered edges are bounded by the matching cap plus the number
of internal edges spanned by the chosen centers. -/
theorem graph_centers_precise {E : Family α} {k : ℕ} (pairs : ∀ q ∈ E, q.card = 2)
    (bd : Bounded E k) : ∃ S : Finset α, S.card ≤ k ∧
      (E.filter fun q => Disjoint q S).card ≤ k + (E.filter fun q => q ⊆ S).card := by
  classical
  obtain ⟨S,sc,b⟩ := degree_capture pairs bd
  let I := E.filter fun q => q ⊆ S
  have bil : (∑ x ∈ S, deg E x) + (E.filter fun q => Disjoint q S).card =
      E.card + I.card := by
    calc
      _ = (∑ q ∈ E, ∑ x ∈ S, if x ∈ q then 1 else 0) +
          ∑ q ∈ E, if Disjoint q S then 1 else 0 := by
        congr 1
        · rw [sum_comm]
          apply sum_congr rfl
          intro x _
          simp [deg]
        · simp
      _ = ∑ q ∈ E, (1 + (if q ⊆ S then 1 else 0)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun q hq => balance q S (pairs q hq)
      _ = _ := by simp [sum_add_distrib,I]
  exact ⟨S,sc,show _ ≤ k + I.card by omega⟩

/-- A bounded-matching graph has a small set of vertices meeting almost all edges. -/
theorem graph_centers {E : Family α} {k : ℕ} (pairs : ∀ q ∈ E, q.card = 2)
    (bd : Bounded E k) : ∃ S : Finset α, S.card ≤ k ∧
      (E.filter fun q => Disjoint q S).card ≤ k + k.choose 2 := by
  classical
  obtain ⟨S,sc,b⟩ := graph_centers_precise pairs bd
  let I := E.filter fun q => q ⊆ S
  have sub : I ⊆ S.powersetCard 2 := by
    intro q hq
    obtain ⟨he,hs⟩ := mem_filter.mp hq
    exact mem_powersetCard.mpr ⟨hs,pairs q he⟩
  have ic : I.card ≤ k.choose 2 := by
    apply (card_le_card sub).trans
    rw [card_powersetCard]
    exact Nat.choose_le_choose 2 sc
  exact ⟨S,sc,b.trans (Nat.add_le_add_left ic _)⟩

/-- The additive error k + choose(k,2) is attained by the complete graph on
2k+1 points. Its largest matching has k edges, and deleting k vertices leaves
a complete graph on k+1 vertices. -/
theorem graph_centers_sharp (k : ℕ) :
    let E := (univ : Finset (Fin (2*k+1))).powersetCard 2
    Bounded E k ∧ ∀ S : Finset (Fin (2*k+1)), S.card ≤ k →
      (k+1).choose 2 ≤ (E.filter fun q => Disjoint q S).card := by
  dsimp only
  constructor
  · intro M sub apart
    have card : (M.biUnion id).card = M.card*2 := by
      rw [card_biUnion (show (↑M : Set (Finset (Fin (2*k+1)))).PairwiseDisjoint id from
        fun p hp q hq ne => apart p hp q hq ne)]
      exact sum_const_nat (m := 2) (fun p hp => (mem_powersetCard.mp (sub hp)).2)
    have cap := card_le_univ (M.biUnion id)
    rw [Fintype.card_fin,card] at cap
    omega
  · intro S sc
    have sub : (univ \ S).powersetCard 2 ⊆
        ((univ : Finset (Fin (2*k+1))).powersetCard 2).filter fun q => Disjoint q S := by
      intro q hq
      obtain ⟨qs,siz⟩ := mem_powersetCard.mp hq
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,siz⟩,
        disjoint_left.mpr fun x hx => (mem_sdiff.mp (qs hx)).2⟩
    apply le_trans _ (card_le_card sub)
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]
    exact Nat.choose_le_choose 2 (by omega)


variable {n : ℕ} {G : Family (Fin n)}

theorem double_link_centers (hu : FourUniform G) (hn : PoonenNonFC G) (x y : Fin n) :
    ∃ S : Finset (Fin n), S.card ≤ 8 ∧
      ((link (link G x) y).filter fun q => Disjoint q S).card ≤ 36 := by
  exact graph_centers (FCAsym.uniform_link (d := 2) (FCAsym.uniform_link (d := 3) hu x) y)
    (FCAsym.link_matching_bound hu hn x y)

def assigned (G : Family (Fin n)) (P : Finset (Fin n × Fin n)) : Family (Fin n) :=
  P.biUnion fun p => (link (link G p.1) p.2).image (fun q => insert p.1 (insert p.2 q))

/-- Assemble the individual pair covers. Repeated centers are counted once. -/
theorem pool_cover_of {d : ℕ} (center : ∀ x y : Fin n, ∃ S : Finset (Fin n), S.card ≤ 8 ∧
    ((link (link G x) y).filter fun q => Disjoint q S).card ≤ d) (P : Finset (Fin n × Fin n)) :
    ∃ T : Family (Fin n), (∀ t ∈ T, t.card = 3) ∧ T.card ≤ 8*P.card ∧
      ((assigned G P).filter fun e => ∀ t ∈ T, ¬ t ⊆ e).card ≤ d*P.card := by
  classical
  choose S size cap using center
  let triples (p : Fin n × Fin n) := (S p.1 p.2).image fun z => ({p.1,p.2,z} : Finset (Fin n))
  let T := (P.biUnion triples).filter fun t => t.card = 3
  let misses (p : Fin n × Fin n) := ((link (link G p.1) p.2).filter
    fun q => Disjoint q (S p.1 p.2)).image fun q => insert p.1 (insert p.2 q)
  have tcap : T.card ≤ 8 * P.card := by
    apply (card_le_card (filter_subset _ _)).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ P, 8 := sum_le_sum fun p _ => card_image_le.trans (size p.1 p.2)
      _ = _ := by simp [mul_comm]
  refine ⟨T,fun _ ht => (mem_filter.mp ht).2,tcap,?_⟩
  have cover : (assigned G P).filter (fun e => ∀ t ∈ T, ¬ t ⊆ e) ⊆ P.biUnion misses := by
    intro e he
    obtain ⟨he,off⟩ := mem_filter.mp he
    obtain ⟨p,hp,hp'⟩ := mem_biUnion.mp he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
    refine mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,rfl⟩⟩
    apply disjoint_left.mpr
    intro z hz hs
    obtain ⟨hy,hx'⟩ := mem_link.mp hq
    obtain ⟨hx,_⟩ := mem_link.mp hx'
    have xy : p.1 ≠ p.2 := fun hh => hx (mem_insert.mpr (Or.inl hh))
    have xz : p.1 ≠ z := fun hh => hx (mem_insert_of_mem (hh ▸ hz))
    have yz : p.2 ≠ z := fun hh => hy (hh ▸ hz)
    have ht : {p.1,p.2,z} ∈ T := mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨z,hs,rfl⟩⟩,by simp [xy,xz,yz]⟩
    exact off _ ht (insert_subset_insert _ (insert_subset_insert _ (singleton_subset_iff.mpr hz)))
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ P, d := sum_le_sum fun p _ => card_image_le.trans (cap p.1 p.2)
    _ = _ := by simp [mul_comm]

/-- Blocks containing a pair in P admit at most 8|P| triple centers. At most
36|P| of those blocks contain none of the chosen centers. The pairs may overlap. -/
theorem pool_cover (hu : FourUniform G) (hn : PoonenNonFC G) (P : Finset (Fin n × Fin n)) :
    ∃ T : Family (Fin n), (∀ t ∈ T, t.card = 3) ∧ T.card ≤ 8*P.card ∧
      ((assigned G P).filter fun e => ∀ t ∈ T, ¬ t ⊆ e).card ≤ 36*P.card := by
  exact pool_cover_of (double_link_centers hu hn) P

end FCDesign.Centers
