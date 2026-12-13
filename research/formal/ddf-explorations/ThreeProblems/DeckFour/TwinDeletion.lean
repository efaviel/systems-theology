import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

/-! A twin-free finite order has a twin-free one-point deletion. -/

namespace DeckFour

/-- A set of at most n rational words of length n has a redundant coordinate. -/
theorem redundant_coordinate {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (p : α → β → ℚ) (hn : Fintype.card α ≤ Fintype.card β) :
    ∃ j : β, ∀ x y : α, (∀ i, i ≠ j → p x i = p y i) → p x j = p y j := by
  classical
  by_contra h
  push Not at h
  let V := vectorSpan ℚ (Set.range p)
  have hsingle (j : β) (v : ℚ) : Pi.single j v ∈ V := by
    obtain ⟨x,y,hxy,hne⟩ := h j
    have hdiff : p x - p y ∈ V := vsub_mem_vectorSpan ℚ ⟨x,rfl⟩ ⟨y,rfl⟩
    have heq : (v / (p x j - p y j)) • (p x - p y) = Pi.single j v := by
      ext i
      by_cases hij : i = j
      · subst i
        simp [Pi.smul_apply, smul_eq_mul, sub_ne_zero.mpr hne]
      · simp [Pi.single_eq_of_ne hij, hxy i hij]
    exact heq ▸ V.smul_mem (v / (p x j - p y j)) hdiff
  have htop : V = ⊤ := by
    apply top_unique
    intro f _
    rw [← Finset.univ_sum_single f]
    exact Submodule.sum_mem V (fun i _ => hsingle i (f i))
  have hdim : Module.finrank ℚ V + 1 ≤ Fintype.card α :=
    finrank_vectorSpan_range_add_one_le ℚ p
  rw [htop] at hdim
  simp at hdim
  omega

/-- Incoming and outgoing comparisons give a four-valued coordinate. -/
def vertexProfile {α : Type*} (r : α → α → Prop) [DecidableRel r] (x y : α) : ℚ :=
  (if r x y then 1 else 0) + (if r y x then 2 else 0)

/-- On a strict order, equal profiles mean equal strict pasts and equal strict futures. -/
def TwinFree {α : Type*} (r : α → α → Prop) [DecidableRel r] : Prop :=
  Function.Injective (vertexProfile r)

/-- Removing a suitable vertex preserves the distinction between all remaining
profiles. The statement also applies to arbitrary directed relations. -/
theorem twinFree_deletion {α : Type*} [Fintype α] [Nonempty α]
    (r : α → α → Prop) [DecidableRel r] (hf : TwinFree r) :
    ∃ j : α, TwinFree (fun x y : {i : α // i ≠ j} => r x.val y.val) := by
  obtain ⟨j,hj⟩ := redundant_coordinate (vertexProfile r) le_rfl
  refine ⟨j, ?_⟩
  intro x y h
  have hab (i : α) (hi : i ≠ j) : vertexProfile r x.val i = vertexProfile r y.val i :=
    congrFun h ⟨i,hi⟩
  apply Subtype.ext
  apply hf
  funext i
  by_cases hi : i = j
  · exact hi ▸ hj x.val y.val hab
  · exact hab i hi

end DeckFour

#print axioms DeckFour.twinFree_deletion
