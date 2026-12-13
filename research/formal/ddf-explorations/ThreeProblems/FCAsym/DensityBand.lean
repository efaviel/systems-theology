import FCAsym.SingletonOrdering

/-!
# Subsets of comparable singleton weights

A maximum-weight point with many incident blocks forces many other points
within a factor seven of its weight when pair multiplicity is bounded.
One of fifty intervals then has positive relative size and supports at
most seven completions of any triple in the interval.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α : Type} [Fintype α] [DecidableEq α] {G : Family α} {l : α → ℕ}

theorem block_neighbour (h : ∀ T : Finset α, T.card = 3 →
    3 * (∑ j ∈ leafSet G T, l j) < 7 * ∑ i ∈ T, l i)
    {g : Finset α} (hg : g ∈ G) (hg4 : g.card = 4) {x : α} (hx : x ∈ g) :
    ∃ y ∈ g.erase x, l x < 7 * l y := by
  by_contra! small
  have hc : (g.erase x).card = 3 := by rw [card_erase_of_mem hx,hg4]
  have leaf : x ∈ leafSet G (g.erase x) :=
    mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,by rwa [insert_erase hx]⟩
  have one := single_le_sum (f := l) (fun _ _ => Nat.zero_le _) leaf
  have hlow := h (g.erase x) hc
  have hhi := sum_le_sum (g := fun _ => l x) small
  rw [← mul_sum,sum_const,nsmul_eq_mul,hc] at hhi
  omega

theorem band_codegree (h : ∀ T : Finset α, T.card = 3 →
    3 * (∑ j ∈ leafSet G T, l j) < 7 * ∑ i ∈ T, l i)
    {W : Finset α} (comparable : ∀ x ∈ W, ∀ y ∈ W, 7 * l x ≤ 8 * l y)
    (T : Finset α) (hT : T.card = 3) (hTW : T ⊆ W) :
    ((leafSet G T) ∩ W).card ≤ 7 := by
  by_contra! big
  let U := (leafSet G T) ∩ W
  change 8 ≤ U.card at big
  obtain ⟨a,ha,mn⟩ := exists_min_image U l (card_pos.mp (by omega : 0 < U.card))
  have hu : U.card * l a ≤ ∑ j ∈ leafSet G T, l j := by
    calc
      _ = ∑ _j ∈ U, l a := by simp
      _ ≤ ∑ j ∈ U, l j := sum_le_sum mn
      _ ≤ _ := sum_le_sum_of_subset inter_subset_left
  have hub : 8 * l a ≤ U.card * l a := Nat.mul_le_mul_right _ big
  have hhi := sum_le_sum (s := T) (g := fun _ => 8 * l a)
    (fun i hi => comparable _ (hTW hi) _ (mem_inter.mp ha).2)
  rw [← mul_sum,sum_const,nsmul_eq_mul,hT] at hhi
  have hlow := h T hT
  omega

omit [Fintype α] [DecidableEq α] in
theorem find_band {S : Finset α} {M : ℕ} (hM : 0 < M)
    (rangeW : ∀ x ∈ S, M < 7*l x ∧ l x ≤ M) :
    ∃ W ⊆ S, S.card ≤ 50 * W.card ∧ ∀ x ∈ W, ∀ y ∈ W, 7*l x ≤ 8*l y := by
  let bucket (x : α) := 49 * l x / M
  let count (i : ℕ) := (S.filter fun x => bucket x = i).card
  have clips (x : α) (hx : x ∈ S) : bucket x ∈ range 50 := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hM).mpr
    have := (rangeW x hx).2
    omega
  obtain ⟨i,hi,largest⟩ := exists_max_image (range 50) count (by simp)
  let W := S.filter fun x => bucket x = i
  refine ⟨W,filter_subset _ _,?_,?_⟩
  · have hc := card_eq_sum_card_fiberwise clips
    have mx := sum_le_sum (g := fun _ => count i) largest
    rw [sum_const,nsmul_eq_mul,card_range] at mx
    exact hc.trans_le mx
  · intro x hx y hy
    obtain ⟨hxs,hxi⟩ := mem_filter.mp hx
    obtain ⟨hys,hyi⟩ := mem_filter.mp hy
    have rx := (rangeW x hxs).1
    have ry := (rangeW y hys).1
    have xupper : 49*l x < (i+1)*M := (Nat.div_lt_iff_lt_mul hM).mp
      (show bucket x < i+1 by omega)
    have ylower : i*M ≤ 49*l y := (Nat.le_div_iff_mul_le hM).mp (le_of_eq hyi.symm)
    rw [Nat.add_mul,Nat.one_mul] at xupper
    omega

/-- Any non-FC family with minimum point degree d and maximum pair degree D
contains a subset of at least d/(50D) vertices with maximum internal triple
degree seven. The integer formulation includes small orders. -/
theorem induced_low_triple_band {n : ℕ} {G : Family (Fin n)}
    (hu : FourUniform G) (hn : PoonenNonFC G) (npos : 0 < n) {d D : ℕ}
    (hmin : ∀ x, d ≤ (G.filter fun g => x ∈ g).card)
    (hpair : ∀ x y, x ≠ y → (G.filter fun g => x ∈ g ∧ y ∈ g).card ≤ D) :
    ∃ W : Finset (Fin n), d ≤ 50 * D * W.card ∧
      ∀ T : Finset (Fin n), T.card = 3 → T ⊆ W → ((leafSet G T) ∩ W).card ≤ 7 := by
  classical
  obtain ⟨l,lp,h⟩ := singleton_ordering hn
  have he : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,npos⟩,mem_univ _⟩
  obtain ⟨x,_,hmax⟩ := exists_max_image univ l he
  let S := univ.filter fun y => y ≠ x ∧ l x < 7*l y
  let E (y : Fin n) := G.filter fun g => x ∈ g ∧ y ∈ g
  have cover : (G.filter fun g => x ∈ g) ⊆ S.biUnion E := by
    intro g hg
    obtain ⟨hG,hx⟩ := mem_filter.mp hg
    obtain ⟨y,hy,large⟩ := block_neighbour h hG (hu g hG) hx
    obtain ⟨hyx,hyg⟩ := mem_erase.mp hy
    exact mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hyx,large⟩,
      mem_filter.mpr ⟨hG,hx,hyg⟩⟩
  have budget : d ≤ S.card * D := by
    calc
      _ ≤ _ := (hmin x).trans (card_le_card cover)
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _y ∈ S, D := sum_le_sum fun y hy => hpair x y (mem_filter.mp hy).2.1.symm
      _ = _ := by simp
  obtain ⟨W,_,size,comparable⟩ := find_band (S := S) (lp x) fun y hy =>
    ⟨(mem_filter.mp hy).2.2,hmax y (mem_univ _)⟩
  refine ⟨W,?_,band_codegree h comparable⟩
  have scaled := Nat.mul_le_mul_right D size
  exact budget.trans (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled)

#print axioms induced_low_triple_band

end FCAsym
