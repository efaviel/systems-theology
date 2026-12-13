import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Recovering indexed rows from their overlaps

A point with incidence degree at most two belongs to at most a pair of rows.
The row sizes and pairwise intersections determine the number of points with
each nonempty support. Matching points within each support embeds the entire
source and maps each row onto the corresponding target row.
-/

namespace FCProjection.RowRealization

open Finset

variable {ι α β : Type*} [Fintype ι] [DecidableEq α]

/-- The row indices containing a point. -/
def support (R : ι → Finset α) (x : α) : Finset ι :=
  univ.filter fun i => x ∈ R i

@[simp] theorem mem_support (R : ι → Finset α) (x : α) (i : ι) :
    i ∈ support R x ↔ x ∈ R i := by simp [support]

variable [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]

private def common (R : ι → Finset α) (s : Finset ι) : Finset α :=
  univ.filter fun x => s ⊆ support R x

private def fiber (R : ι → Finset α) (s : Finset ι) : Finset α :=
  univ.filter fun x => support R x = s

private def supers (s : Finset ι) : Finset (Finset ι) :=
  univ.filter fun t => s ⊆ t

private theorem common_single (R : ι → Finset α) (i : ι) :
    common R {i} = R i := by
  ext x
  simp [common]

private theorem common_pair (R : ι → Finset α) (i j : ι) :
    common R {i,j} = R i ∩ R j := by
  ext x
  simp [common, insert_subset_iff]

private theorem common_large (R : ι → Finset α) (degree : ∀ x, (support R x).card ≤ 2)
    (s : Finset ι) (hs : 2 < s.card) : common R s = ∅ := by
  apply filter_eq_empty_iff.mpr
  intro x _ hx
  exact (not_le_of_gt hs) ((card_le_card hx).trans (degree x))

private theorem partition (R : ι → Finset α) (s : Finset ι) :
    (∑ t ∈ supers s, (fiber R t).card) = (common R s).card := by
  simpa [fiber, supers, common] using
    sum_card_fiberwise_eq_card_filter (univ : Finset α) (supers s) (support R)

/-- Subtract all strict supersets from the intersection count to recover each exact support. -/
private theorem fiber_eq (A : ι → Finset α) (B : ι → Finset β)
    (counts : ∀ s : Finset ι, s.Nonempty → (common A s).card = (common B s).card)
    (s : Finset ι) : s.Nonempty → (fiber A s).card = (fiber B s).card := by
  refine s.strongDownwardInductionOn (n := Fintype.card ι) (p := fun t =>
    t.Nonempty → (fiber A t).card = (fiber B t).card) ?_ s.card_le_univ
  intro t ih _ ht
  have self : t ∈ supers t := by simp [supers]
  have tail : (∑ u ∈ (supers t).erase t, (fiber A u).card) =
      ∑ u ∈ (supers t).erase t, (fiber B u).card := by
    apply sum_congr rfl
    intro u hu
    obtain ⟨hne, hu⟩ := mem_erase.mp hu
    have htu := (mem_filter.mp hu).2
    exact ih u.card_le_univ (lt_of_le_of_ne htu hne.symm) (ht.mono htu)
  have ha := sum_erase_add (supers t) (fun u => (fiber A u).card) self
  have hb := sum_erase_add (supers t) (fun u => (fiber B u).card) self
  have total := (partition A t).trans ((counts t ht).trans (partition B t).symm)
  omega

/-- Equal row sizes and equal off-diagonal overlaps realize the indexed rows
by a single injection whenever all source points occur and every incidence
degree in both systems is at most two. -/
theorem exists_embedding (A : ι → Finset α) (B : ι → Finset β)
    (sized : ∀ i, (A i).card = (B i).card)
    (degreeA : ∀ x, (support A x).card ≤ 2)
    (degreeB : ∀ x, (support B x).card ≤ 2)
    (cover : ∀ x, ∃ i, x ∈ A i)
    (overlap : ∀ i j, i ≠ j → (A i ∩ A j).card = (B i ∩ B j).card) :
    ∃ e : α ↪ β, ∀ i, (A i).map e = B i := by
  classical
  have counts (s : Finset ι) (hs : s.Nonempty) : (common A s).card = (common B s).card := by
    by_cases h : 2 < s.card
    · simp only [common_large A degreeA s h, common_large B degreeB s h, card_empty]
    have positive := hs.card_pos
    have small : s.card = 1 ∨ s.card = 2 := by omega
    obtain h | h := small
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      simpa only [common_single] using sized i
    · obtain ⟨i, j, hj, rfl⟩ := card_eq_two.mp h
      simpa only [common_pair] using overlap i j hj
  have le (s : Finset ι) : (fiber A s).card ≤ (fiber B s).card := by
    by_cases h : s.Nonempty
    · exact (fiber_eq A B counts s h).le
    have void : fiber A s = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x _ hx
      obtain ⟨i,hi⟩ := cover x
      apply h
      refine ⟨i, ?_⟩
      rw [← hx]
      exact (mem_support A x i).mpr hi
    simp [void]
  have each (s : Finset ι) : Nonempty ({x // support A x = s} ↪ {y // support B y = s}) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_subtype, fiber] using le s
  let piece (s : Finset ι) := (each s).some
  let bundle : (Σ s, {x // support A x = s}) ↪ Σ s, {y // support B y = s} :=
    Function.Embedding.sigmaMap (Function.Embedding.refl _) piece
  let e : α ↪ β := (Equiv.sigmaFiberEquiv (support A)).symm.toEmbedding.trans
    (bundle.trans (Equiv.sigmaFiberEquiv (support B)).toEmbedding)
  have preserved (x : α) : support B (e x) = support A x :=
    (piece (support A x) ⟨x,rfl⟩).property
  refine ⟨e, fun i => eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    apply (mem_support B (e x) i).mp
    rw [preserved]
    exact (mem_support A x i).mpr hx
  · rw [card_map, sized]

#print axioms exists_embedding

end FCProjection.RowRealization

