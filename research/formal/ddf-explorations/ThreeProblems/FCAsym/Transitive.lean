import FCAsym.SingletonOrdering
import FCAsym.Fractional
import Mathlib.Algebra.Group.Action.Pretransitive

/-!
# Transitive four-families

Averaging the singleton ordering over a transitive action makes every point
weight equal. A triple can then have at most six leaves. Combining this with
fractional packing bounds the number of blocks in terms of the pair shadow.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {G : Family (Fin n)}

private theorem mapped_order (l : Fin n → ℕ)
    (h : ∀ t : Finset (Fin n), t.card = 3 →
      3 * (∑ x ∈ leafSet G t, l x) < 7 * ∑ x ∈ t, l x)
    (e : Fin n ≃ Fin n) (pres : ∀ g ∈ G, g.map e.toEmbedding ∈ G)
    (T : Finset (Fin n)) (hT : T.card = 3) :
    3 * (∑ x ∈ leafSet G T, l (e x)) < 7 * ∑ x ∈ T, l (e x) := by
  have sub : (leafSet G T).map e.toEmbedding ⊆ leafSet G (T.map e.toEmbedding) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨hxt,hg⟩ := (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · simpa using hxt
    · simpa using pres _ hg
  have total := sum_le_sum_of_subset (f := l) sub
  have measured := h (T.map e.toEmbedding) (by simpa using hT)
  rw [sum_map] at total measured
  exact (Nat.mul_le_mul_left 3 total).trans_lt measured

/-- Six is a uniform codegree bound on triples in a non-FC family with
a transitive finite group of point automorphisms. -/
theorem transitive_leaf_bound (Γ : Type) [Fintype Γ] [Group Γ] [MulAction Γ (Fin n)]
    [MulAction.IsPretransitive Γ (Fin n)] (hn : PoonenNonFC G)
    (pres : ∀ a : Γ, ∀ g ∈ G, g.map (MulAction.toPerm a).toEmbedding ∈ G)
    (T : Finset (Fin n)) (hT : T.card = 3) : (leafSet G T).card ≤ 6 := by
  classical
  obtain ⟨l,lp,h⟩ := singleton_ordering hn
  let W (x : Fin n) := ∑ a : Γ, l (a • x)
  have same (x y : Fin n) : W x = W y := by
    obtain ⟨b, rfl⟩ := MulAction.exists_smul_eq Γ x y
    unfold W
    simp_rw [← mul_smul]
    exact (Equiv.sum_comp (Equiv.mulRight b) (fun a : Γ => l (a • x))).symm
  have point (a : Γ) := mapped_order l h (MulAction.toPerm a) (pres a) T hT
  have tot := Finset.sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset Γ).Nonempty)
    (fun a _ => point a)
  change (∑ a : Γ, 3 * (∑ x ∈ leafSet G T, l (a • x))) <
    ∑ a : Γ, 7 * (∑ x ∈ T, l (a • x)) at tot
  rw [← mul_sum,← mul_sum,sum_comm (t := leafSet G T),sum_comm (t := T)] at tot
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  change 3 * (∑ x ∈ leafSet G T, W x) < 7 * ∑ x ∈ T, W x at tot
  simp_rw [fun y => same y x] at tot
  simp only [sum_const,nsmul_eq_mul,hT] at tot
  by_contra! bigger
  have : 7 * W x ≤ (leafSet G T).card * W x := Nat.mul_le_mul_right _ bigger
  exact tot.not_ge ((show 7 * (3 * W x) = 3 * (7 * W x) by omega) ▸ Nat.mul_le_mul_left 3 this)

private theorem leaf_count (hu : FourUniform G) (T : Finset (Fin n)) (hT : T.card = 3) :
    (G.filter (T ⊆ ·)).card = (leafSet G T).card := by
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

/-- The bound retains the actual pair shadow, even when some pairs occur in
no block. In particular a vertex-transitive non-FC family has at most a
three-halves leading quadratic coefficient. -/
theorem transitive_four_bound (Γ : Type) [Fintype Γ] [Group Γ] [MulAction Γ (Fin n)]
    [MulAction.IsPretransitive Γ (Fin n)] (hu : FourUniform G) (hne : G.Nonempty)
    (hn : PoonenNonFC G)
    (pres : ∀ a : Γ, ∀ g ∈ G, g.map (MulAction.toPerm a).toEmbedding ∈ G) :
    G.card < 3 * (pairShadow G).card := by
  have h := nonfc_bounded_triples hu hne hn (d := 6) (by decide) fun T hT => by
    rw [leaf_count hu T hT]
    exact transitive_leaf_bound Γ hn pres T hT
  omega

#print axioms singleton_ordering
#print axioms transitive_four_bound

end FCAsym
