import DeckDegrees.Stars
import DeckDegrees.Points
import DeckDegrees.Separation

/-! Each joint degree distribution is the pushforward of the vertex count
to the triangular lattice. Equal binomial moments put its signed
difference in the kernel of the finite moment table. -/

namespace ThreeProblems.DeckDegrees

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

set_option maxHeartbeats 1000000

variable {n : ℕ}

/-- The number of vertices with specified predecessor and successor counts. -/
def jointCount (r : Fin n → Fin n → Prop) [DecidableRel r] (i j : ℕ) : ℕ :=
  (univ.filter (fun x => inDeg r x = i ∧ outDeg r x = j)).card

private abbrev FitsTriangle (r : Fin n → Fin n → Prop) [DecidableRel r] :=
  ∀ x, inDeg r x + outDeg r x ≤ 14

private def counts (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin 120) : ℤ :=
  jointCount r (cell z).1 (cell z).2

private noncomputable def vertexCell (r : Fin n → Fin n → Prop) [DecidableRel r]
    (h : FitsTriangle r) (x : Fin n) : Fin 120 :=
  Classical.choose (cell_exists _ _ (h x))

private theorem vertexCell_spec (r : Fin n → Fin n → Prop) [DecidableRel r]
    (h : FitsTriangle r) (x : Fin n) :
    cell (vertexCell r h x) = (inDeg r x,outDeg r x) :=
  Classical.choose_spec (cell_exists _ _ (h x))

private theorem cell_sum (r : Fin n → Fin n → Prop) [DecidableRel r]
    (h : FitsTriangle r) (w : Fin 120 → ℤ) :
    ∑ z, counts r z * w z = ∑ x, w (vertexCell r h x) := by
  classical
  have ids (x : Fin n) (z : Fin 120) :
      (inDeg r x = (cell z).1 ∧ outDeg r x = (cell z).2) ↔ vertexCell r h x = z := by
    rw [← cell_injective.eq_iff,vertexCell_spec,Prod.ext_iff]
  calc
    _ = ∑ z, ∑ x, if vertexCell r h x = z then w z else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      simp only [counts,jointCount,ids]
    _ = _ := by rw [Finset.sum_comm]; simp

private theorem counts_total (r : Fin n → Fin n → Prop) [DecidableRel r] (h : FitsTriangle r) :
    ∑ z, counts r z = (n : ℤ) := by
  simpa using cell_sum r h (fun _ => 1)

private theorem counts_pairing (r : Fin n → Fin n → Prop) [DecidableRel r] (h : FitsTriangle r)
    (a b : ℕ) : pairing (counts r) (binomialRow a b) = (starMoment r a b : ℤ) := by
  rw [pairing,cell_sum r h]
  simp [binomialRow,vertexCell_spec,starMoment]

private theorem counts_mass {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hr : FitsTriangle r) (hs : FitsTriangle s) (hn : n ≤ 15) :
    mass (fun z => counts r z - counts s z) ≤ 30 := by
  calc
    _ ≤ ∑ z : Fin 120, (counts r z + counts s z) := by
      apply Finset.sum_le_sum
      intro z _
      exact (abs_sub _ _).trans_eq (by simp [counts])
    _ = (n : ℤ) + n := by rw [Finset.sum_add_distrib,counts_total r hr,counts_total s hs]
    _ ≤ 30 := by omega

private theorem outside (r : Fin n → Fin n → Prop) [DecidableRel r] (h : FitsTriangle r)
    {i j : ℕ} (out : ¬i+j ≤ 14) : jointCount r i j = 0 := by
  unfold jointCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro x _ matchDeg
  exact out (by simpa [← matchDeg.1,← matchDeg.2] using h x)

/-- Reduction from the ordinary nine-deck to separation of small signed arrays. -/
theorem jointCount_of_separating_moments {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (hd : SameDeck r s 9) (h9 : 9 ≤ n) (h15 : n ≤ 15)
    (hr : ∀ x, inDeg r x + outDeg r x ≤ 14) (hs : ∀ x, inDeg s x + outDeg s x ≤ 14)
    (separate : ∀ c : Fin 120 → ℤ, mass c ≤ 30 →
      (∀ a b : ℕ, a+b ≤ 8 → pairing c (binomialRow a b) = 0) → ∀ z, c z = 0)
    (i j : ℕ) : jointCount r i j = jointCount s i j := by
  let c := fun z => counts r z - counts s z
  have zero := separate c (counts_mass hr hs h15) (fun a b hab => by
    have e := starMoment_of_sameDeck hd h9 (a:=a) (b:=b) (by omega)
    have split : pairing c (binomialRow a b) =
        pairing (counts r) (binomialRow a b) - pairing (counts s) (binomialRow a b) := by
      simp [c,pairing,sub_mul,Finset.sum_sub_distrib]
    rw [split,counts_pairing r hr,counts_pairing s hs,e,sub_self])
  by_cases small : i+j ≤ 14
  · obtain ⟨z,hz⟩ := cell_exists i j small
    have eq := sub_eq_zero.mp (zero z)
    simpa [counts,hz] using eq
  · rw [outside r hr small,outside s hs small]

/-- In a strict order the predecessor and successor sets are disjoint
subsets of the carrier with the marked vertex removed. -/
theorem degrees_fit_triangle (P : CausalSet (Fin n)) [DecidableRel P.before]
    (hn : n ≤ 15) (x : Fin n) : inDeg P.before x + outDeg P.before x ≤ 14 := by
  let below := (univ : Finset (Fin n)).filter (fun y => P.before y x)
  let above := (univ : Finset (Fin n)).filter (fun y => P.before x y)
  have dis : Disjoint below above := Finset.disjoint_left.mpr (fun y hy hz =>
    P.irrefl x (P.trans (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hy).2))
  have sub : below ∪ above ⊆ (univ : Finset (Fin n)).erase x := by
    intro y hy
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro eq
    subst y
    rcases Finset.mem_union.mp hy with h | h <;> exact P.irrefl x (Finset.mem_filter.mp h).2
  have le := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ,Fintype.card_fin] at le
  change below.card + above.card ≤ 14
  omega

end ThreeProblems.DeckDegrees
