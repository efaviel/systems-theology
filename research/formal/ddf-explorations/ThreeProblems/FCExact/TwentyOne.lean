import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-!
# A three-vertex reduction for twenty-one four-sets

A 21-block obstruction on ten points either has a minimum-degree deletion of
size 14 or 15, or has three distinct degree-eight vertices x, y, z. In the
second case each of their deletions has size 13, and deleting x first leaves y
of degree at most five and z of degree at most six. Thus two lists of possible
extensions from eight points can be matched on their common restriction.
The bounds on eight and nine points occur explicitly as hypotheses.

The accompanying finite search is external. This file proves the combinatorial
reduction without treating its numerical replay as a Lean proof.
-/

namespace ThreeProblems.FCExact

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 1200000

abbrev Ground := Fin 10
abbrev Blocks := Family Ground

def low (H : Blocks) : Finset Ground := Finset.univ.filter fun x => vertexDegree H x = 8

def common (H : Blocks) (x y : Ground) : ℕ :=
  (H.filter fun g => x ∈ g ∧ y ∈ g).card

private theorem low_degree {H : Blocks} {x : Ground} (hx : x ∈ low H) :
    vertexDegree H x = 8 := (Finset.mem_filter.mp hx).2

theorem low_card (H : Blocks) (hu : FourUniform H) (hm : H.card = 21)
    (hd : ∀ x, 8 ≤ vertexDegree H x) : 6 ≤ (low H).card := by
  have he : (∑ _x : Ground, 9 : ℕ) ≤
      ∑ x : Ground, (vertexDegree H x + if vertexDegree H x = 8 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro x _
    have := hd x
    split <;> omega
  rw [Finset.sum_add_distrib, (fourUniform_degree_sum_and_min_degree H hu).1, hm,
    ← Finset.card_filter] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Ground] at he
  have h : 90 ≤ 84 + (low H).card := by simpa [low, Ground] using he
  omega

private def hits (L : Finset Ground) (g : Finset Ground) := (L.filter (· ∈ g)).card

private theorem first_moment (H : Blocks) :
    ∑ g ∈ H, hits (low H) g = (low H).card * 8 := by
  simp only [hits, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x ∈ low H, 8 := by
      apply Finset.sum_congr rfl
      intro x hx
      simpa only [vertexDegree, Finset.card_filter] using low_degree hx
    _ = _ := by simp

private theorem second_moment (H : Blocks) (L : Finset Ground) :
    (∑ x ∈ L, ∑ y ∈ L, common H x y) = ∑ g ∈ H, hits L g * hits L g := by
  simp only [common, hits, Finset.card_filter]
  simp_rw [Finset.sum_comm (s := L) (t := H)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

/-- If no ordered pair of distinct neighbours of x meets the two codegree
thresholds, the whole row (including the diagonal) is bounded. -/
private theorem small_row (H : Blocks) (x : Ground) (hx : x ∈ low H)
    (h6 : 6 ≤ (low H).card)
    (cap : ∀ y ∈ low H, x ≠ y → common H x y ≤ 6)
    (no : ∀ y ∈ low H, x ≠ y → 3 ≤ common H x y →
      ∀ z ∈ low H, x ≠ z → y ≠ z → common H x z < 2) :
    ∑ y ∈ low H, common H x y ≤ 2 * (low H).card + 6 := by
  have diag : common H x x = 8 := by simpa [common, vertexDegree] using low_degree hx
  rw [← Finset.add_sum_erase _ _ hx, diag]
  by_cases h : ∃ y ∈ low H, x ≠ y ∧ 3 ≤ common H x y
  · obtain ⟨y, hy, hxy, h3⟩ := h
    have hey := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    rw [← Finset.add_sum_erase _ _ hey]
    have hsum : (∑ z ∈ ((low H).erase x).erase y, common H x z) ≤
        ∑ _z ∈ ((low H).erase x).erase y, 1 := by
      refine Finset.sum_le_sum fun z hz => ?_
      obtain ⟨hzy, hz⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz
      exact Nat.le_of_lt_succ (no y hy hxy h3 z hz hzx.symm hzy.symm)
    simp only [Finset.sum_const, Finset.card_erase_of_mem hey,
      Finset.card_erase_of_mem hx, smul_eq_mul] at hsum
    have := cap y hy hxy
    omega
  · have hsum : (∑ y ∈ (low H).erase x, common H x y) ≤
        ∑ _y ∈ (low H).erase x, 2 := by
      apply Finset.sum_le_sum
      intro y hy
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
      exact Nat.le_of_not_gt fun h3 => h ⟨y, hy, hyx.symm, h3⟩
    simp only [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul] at hsum
    omega

/-- The ordered codegree matrix has too much mass for every row to be small.
The integer inequality t² + 6 ≥ 5t is tight at t = 2 and t = 3. -/
theorem low_triple (H : Blocks) (hu : FourUniform H) (hm : H.card = 21)
    (hd : ∀ x, 8 ≤ vertexDegree H x)
    (cap : ∀ x ∈ low H, ∀ y ∈ low H, x ≠ y → common H x y ≤ 6) :
    ∃ x ∈ low H, ∃ y ∈ low H, ∃ z ∈ low H,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ 3 ≤ common H x y ∧ 2 ≤ common H x z := by
  have h6 := low_card H hu hm hd
  have h10 : (low H).card ≤ 10 := by simpa [Ground] using (low H).card_le_univ
  by_contra no
  have upper : (∑ x ∈ low H, ∑ y ∈ low H, common H x y) ≤
      ∑ _x ∈ low H, (2 * (low H).card + 6) := by
    refine Finset.sum_le_sum fun x hx => small_row H x hx h6 (cap x hx) ?_
    intro y hy hxy h3 z hz hxz hyz
    exact Nat.lt_of_not_ge fun h2 => no ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h3,h2⟩
  rw [second_moment, Finset.sum_const, smul_eq_mul] at upper
  have lower : (∑ g ∈ H, 5 * hits (low H) g) ≤
      ∑ g ∈ H, (hits (low H) g * hits (low H) g + 6) := by
    apply Finset.sum_le_sum
    intro g hg
    have hs : hits (low H) g ≤ 10 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans h10
    generalize hits (low H) g = t at *
    interval_cases t <;> decide
  rw [← Finset.mul_sum, first_moment, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, hm] at lower
  nlinarith [Nat.mul_le_mul_left (low H).card h10]

/-- Deleting x removes precisely the shared blocks from the degree of y. -/
theorem degree_after (H : Blocks) (x : Ground) (j : Fin 9) :
    vertexDegree (deleteVertexFamily x H) j + common H x (x.succAbove j) =
      vertexDegree H (x.succAbove j) := by
  let A := H.filter (x ∉ ·)
  let y := x.succAbove j
  have hi : Set.InjOn (pullbackSet x) (A : Set (Finset Ground)) := by
    apply Finset.injOn_of_card_image_eq
    have he := (subfamily_and_vertex_deletion_preserve_nonFC.2 x H).1
    change (A.image (pullbackSet x)).card = _ at he
    have hcard : vertexDegree H x + A.card = H.card :=
      Finset.card_filter_add_card_filter_not (s := H) (x ∈ ·)
    omega
  have h : vertexDegree (deleteVertexFamily x H) j =
      ((H.filter (y ∈ ·)).filter (x ∉ ·)).card := by
    change ((A.image (pullbackSet x)).filter (j ∈ ·)).card = _
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hi.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    congr 1
    ext g
    simp [A, y, pullbackSet, and_left_comm, and_comm]
  rw [h, add_comm]
  have hxy : common H x y = ((H.filter (y ∈ ·)).filter (x ∈ ·)).card := by
    simp [common, Finset.filter_filter, and_comm]
  change common H x y + _ = _
  rw [hxy]
  exact Finset.card_filter_add_card_filter_not (s := H.filter (y ∈ ·)) (x ∈ ·)

/-- The two later deletions have different labels on the nine-point support.
Their eight-point cores contain at least eight and seven blocks respectively. -/
structure JoinData (H : Blocks) (x : Ground) (j k : Fin 9) : Prop where
  distinct : j ≠ k
  minimum : ∀ u, 8 ≤ vertexDegree H u
  marked : x ∈ low H ∧ x.succAbove j ∈ low H ∧ x.succAbove k ∈ low H
  sizes : (deleteVertexFamily x H).card = 13 ∧
    (deleteVertexFamily (x.succAbove j) H).card = 13 ∧
    (deleteVertexFamily (x.succAbove k) H).card = 13
  degrees : vertexDegree (deleteVertexFamily x H) j ≤ 5 ∧
    vertexDegree (deleteVertexFamily x H) k ≤ 6
  cores : 8 ≤ (deleteVertexFamily j (deleteVertexFamily x H)).card ∧
    7 ≤ (deleteVertexFamily k (deleteVertexFamily x H)).card

/-- The purely combinatorial reduction needs only local cardinality bounds. -/
theorem split_twenty_one (H : Blocks) (hu : FourUniform H) (hm : H.card = 21)
    (h9 : ∀ x, (deleteVertexFamily x H).card ≤ 15)
    (h8 : ∀ x j, (deleteVertexFamily j (deleteVertexFamily x H)).card ≤ 11) :
    (∃ x, (∀ u, vertexDegree H x ≤ vertexDegree H u) ∧
      ((deleteVertexFamily x H).card = 14 ∨ (deleteVertexFamily x H).card = 15)) ∨
      ∃ x j k, JoinData H x j k := by
  have del (x : Ground) : (deleteVertexFamily x H).card = 21 - vertexDegree H x := by
    rw [(subfamily_and_vertex_deletion_preserve_nonFC.2 x H).1, hm]
  obtain ⟨w, hw, _⟩ := (fourUniform_degree_sum_and_min_degree H hu).2 (by decide)
  by_cases h : vertexDegree H w < 8
  · exact Or.inl ⟨w, hw, by have := h9 w; rw [del] at this ⊢; omega⟩
  have hd : ∀ x, 8 ≤ vertexDegree H x := fun x => (Nat.le_of_not_gt h).trans (hw x)
  have d13 : ∀ x ∈ low H, (deleteVertexFamily x H).card = 13 := by
    intro x hx
    rw [del, low_degree hx]
  have cap : ∀ x ∈ low H, ∀ y ∈ low H, x ≠ y → common H x y ≤ 6 := by
    intro x hx y hy hxy
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hxy.symm
    have hdeg := degree_after H x j
    rw [low_degree hy] at hdeg
    have hcore := h8 x j
    rw [(subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)).1,
      d13 x hx] at hcore
    omega
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,h3,h2⟩ := low_triple H hu hm hd cap
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hxy.symm
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hxz.symm
  have hj := degree_after H x j
  have hk := degree_after H x k
  rw [low_degree hy] at hj
  rw [low_degree hz] at hk
  refine Or.inr ⟨x,j,k,fun he => hyz (congrArg _ he),hd,⟨hx,hy,hz⟩,
    ⟨d13 _ hx,d13 _ hy,d13 _ hz⟩,⟨by omega,by omega⟩,?_⟩
  rw [(subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)).1,
    (subfamily_and_vertex_deletion_preserve_nonFC.2 k (deleteVertexFamily x H)).1,
    d13 x hx]
  omega

private theorem local_bound {n k : ℕ} (G : Family (Fin n))
    (hu : FourUniform G) (hs : HasStrictSeparator G) (limit : fcFour n ≤ k) : G.card < k := by
  exact Nat.lt_of_not_ge fun hm => (fc_four_forcing_threshold n k).mp limit G hu hm
    ((deficient_extension_iff_strict_separator G).mpr hs)

/-- Every potential obstruction is covered by one of the two enumeration
methods once the smaller thresholds are supplied. -/
theorem obstruction_split (h8 : fcFour 8 ≤ 12) (h9 : fcFour 9 ≤ 16)
    (H : Blocks) (hu : FourUniform H) (hm : H.card = 21) (hs : HasStrictSeparator H) :
    (∃ x, (∀ u, vertexDegree H x ≤ vertexDegree H u) ∧
      ((deleteVertexFamily x H).card = 14 ∨ (deleteVertexFamily x H).card = 15)) ∨
      ∃ x j k, JoinData H x j k := by
  refine split_twenty_one H hu hm ?_ ?_
  · intro x
    obtain ⟨_,u,s⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    exact Nat.le_of_lt_succ (local_bound _ (u hu) (s hs) h9)
  · intro x j
    obtain ⟨_,u,s⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
    obtain ⟨_,u',s'⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 j (deleteVertexFamily x H)
    exact Nat.le_of_lt_succ (local_bound _ (u' (u hu)) (s' (s hs)) h8)

#print axioms low_triple
#print axioms split_twenty_one
#print axioms obstruction_split
end ThreeProblems.FCExact

