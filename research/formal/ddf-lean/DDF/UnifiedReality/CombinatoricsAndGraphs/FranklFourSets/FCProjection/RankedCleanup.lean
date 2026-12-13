import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.PrefixHalf
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.ExceptionalCounts
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.OrderedCover

/-! Global cleanup removes one root triple for every occurrence of a
common-satellite obstruction. A radius-two bound pays for all distinct
source shapes. Strictly larger weights supply the prefix for each leaf. -/

namespace FCProjection

open Finset
open FCAsym (deg leafSet)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def CommonCap {n : ℕ} (G : Family (Fin n)) (B : ℕ) : Prop :=
  ∀ M ∈ exceptionalModels, ∀ e : Fin M.width ↪ Fin n,
    ((univ : Finset (Fin n)).filter fun x => ∀ T ∈ M.family, x ∈ leafSet G (T.map e)).card ≤ B

private theorem residual_or_exceptional {M : SourceModel} (hM : M ∈ sourceModels) :
    M ∈ sourceModels.take 10 ∨ M ∈ exceptionalModels := by
  have cut : sourceModels = sourceModels.take 10 ++ [⟨9,[7,25,98,388]⟩,⟨7,[7,28,35,88]⟩] := rfl
  rw [cut] at hM
  rcases List.mem_append.mp hM with left | right
  · exact Or.inl left
  · right
    simpa only [exceptionalModels,List.mem_cons,List.mem_nil_iff,or_false] using
      (show M = ⟨5,[7,11,19]⟩ ∨ M = ⟨7,[7,25,97]⟩ ∨ M ∈ [⟨9,[7,25,98,388]⟩,⟨7,[7,28,35,88]⟩] from
        Or.inr (Or.inr right))

/-- Twice the number of unordered pairs tied by the separator weights. -/
def tiedPairs {n : ℕ} (l : Fin n → ℕ) : ℕ :=
  n^2 - (n + 2*∑ x, (earlier l x).card)

/-- Number of unused places in the half-prefix estimate at x. -/
def deficit {n : ℕ} (l : Fin n → ℕ) (C : Fin n → Family (Fin n)) (x : Fin n) : ℕ :=
  (earlier l x).card - 2*(C x).card

theorem quarter_of_ordered_cover {n B : ℕ} (G H E : Family (Fin n)) (l : Fin n → ℕ)
    (tri : ∀ T ∈ H, T.card = 3) (degree : ∀ x, deg H x ≤ 3)
    (rooted : ∀ A ⊆ H, ∀ x, 2 < deg A x → ∃ M ∈ exceptionalModels, M.Occurs A)
    (residual : ∀ M ∈ sourceModels.take 10, ¬M.Occurs H)
    (satellites : CommonCap G B)
    (cover : G ⊆ E ∪ univ.biUnion fun x => (orderedFiber G H l x).image (insert x)) :
    ∃ C : Fin n → Family (Fin n),
      (∀ x, C x ⊆ orderedFiber G H l x) ∧
      (∀ x, 2*(C x).card ≤ (earlier l x).card) ∧
      4*G.card+n+tiedPairs l+2*(∑ x, deficit l C x) ≤
        n^2+4*E.card+4*(H.card*432)*B := by
  classical
  let F := orderedFiber G H l
  let P := exceptionShapes H
  let root := fun K : Family (Fin n) => if h : K.Nonempty then h.choose else ∅
  have chosen (K : Family (Fin n)) (hK : K ∈ P) : root K ∈ K := by
    have ne := exception_nonempty hK
    simpa only [root,dite_eq_left ne] using ne.choose_spec
  have caps (K : Family (Fin n)) (hK : K ∈ P) : (univ.filter fun x => K ⊆ F x).card ≤ B := by
    obtain ⟨_,M,hM,e,rfl⟩ := mem_exceptionShapes.mp hK
    refine (card_le_card ?_).trans (satellites M hM e)
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ x,?_⟩
    intro T hT
    have inc := (mem_filter.mp hx).2 (mem_image_of_mem (Finset.map e) hT)
    exact (mem_filter.mp inc).2.1
  obtain ⟨C,sub,off,budget⟩ := clean_occurrences univ P F id root (fun _ => B) chosen caps
  have old (x : Fin n) : C x ⊆ H := fun T ht => (mem_filter.mp (sub x (mem_univ _) ht)).1
  have earlierSet (x : Fin n) : ∀ T ∈ C x, T ⊆ earlier l x :=
    fun T ht => (mem_filter.mp (sub x (mem_univ _) ht)).2.2
  have clean (x : Fin n) (M : SourceModel) (hm : M ∈ exceptionalModels) : ¬M.Occurs (C x) := by
    intro occ
    obtain ⟨e,inc⟩ := (M.occurs_iff_realized _).mp occ
    have hP : M.realized e ∈ P :=
      mem_exceptionShapes.mpr ⟨inc.trans (old x),M,hm,e,rfl⟩
    exact off x (mem_univ _) _ hP inc
  have half (x : Fin n) : 2*(C x).card ≤ (earlier l x).card := by
    apply half_of_no_sources (fun T ht => tri T (old x ht)) (earlierSet x)
    · intro y
      by_contra! many
      obtain ⟨M,hm,occ⟩ := rooted _ (old x) y many
      exact clean x M hm occ
    · intro M hm occ
      rcases residual_or_exceptional hm with bad | exc
      · exact residual M bad (M.occurs_mono (old x) occ)
      · exact clean x M exc occ
  have cleanSum : 2*(∑ x, (C x).card) ≤ ∑ x, (earlier l x).card := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => half x
  have split : (∑ x, (F x \ C x).card)+(∑ x, (C x).card) = ∑ x, (F x).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => card_sdiff_add_card_eq_card (sub x hx)
  have covered : G.card ≤ E.card+∑ x, (F x).card :=
    (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _))
  have cost : (∑ x, (F x \ C x).card) ≤ (H.card*432)*B := by
    have count := Nat.mul_le_mul_right B (exceptionShapes_card H tri degree)
    simpa only [P,sum_const,nsmul_eq_mul] using budget.trans (by simpa [P] using count)
  refine ⟨C,fun x => sub x (mem_univ x),half,?_⟩
  have total : (∑ x, deficit l C x) + 2*(∑ x, (C x).card) =
      ∑ x, (earlier l x).card := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (half x)
  have unordered := earlier_sum l
  unfold tiedPairs
  rw [Nat.mul_assoc 4 (H.card*432) B]
  omega


end FCProjection
