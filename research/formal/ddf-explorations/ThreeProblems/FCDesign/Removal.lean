import FCDesign.Composition

/-!
# Four-point deletion under mixed-prefix composition

Keep the four vertices chosen in the tail. Every prefix triple adds at
most four more incident blocks, regardless of the number of prefix
four-sets. This preserves the proposed deletion bound whenever twice
the number of prefix triples is at most the prefix size.
-/

namespace FCDesign.Removal

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def hit (H : Family α) (X : Finset α) : Family α :=
  H.filter fun g => ¬ Disjoint g X

def tailSet (X : Finset β) : Finset (α ⊕ β) := (∅ : Finset α).disjSum X

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private theorem touches {p : Finset α} {q X : Finset β} :
    Disjoint (p.disjSum q) (tailSet (α := α) X) ↔ Disjoint q X := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h b hb hx
    exact h (inr_mem_disjSum.mpr hb) (inr_mem_disjSum.mpr hx)
  · intro h x hg hx
    cases x with
    | inl a => exact (notMem_empty _ (inl_mem_disjSum.mp hx)).elim
    | inr b => exact h (inr_mem_disjSum.mp hg) (inr_mem_disjSum.mp hx)

omit [Fintype α] in
/-- This bound applies to every subfamily of the proposed products. -/
theorem same_cut {A Q : Family α} {T : Family β} {H : Family (α ⊕ β)}
    (sub : H ⊆ fourBlocks A Q T) (X : Finset β) :
    (hit H (tailSet X)).card ≤ (hit T X).card + A.card * X.card := by
  let B := (hit T X).image (tailSet (α := α))
  let C := A.biUnion fun p => X.image fun x => p.disjSum {x}
  have included : hit H (tailSet X) ⊆ B ∪ C := by
    intro s hs
    obtain ⟨hh,hmeet⟩ := mem_filter.mp hs
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_map.mp (sub hh)
    change ¬ Disjoint (p.disjSum q) (tailSet X) at hmeet
    change p.disjSum q ∈ B ∪ C
    have non : ¬ Disjoint q X := fun h => hmeet (touches.mpr h)
    simp only [mem_union,mem_product,mem_powersetCard,subset_univ,true_and,mem_singleton] at hpq
    rcases hpq with (⟨rfl,ht⟩|⟨ha,hr⟩)|⟨_,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨q,mem_filter.mpr ⟨ht,non⟩,rfl⟩)
    · obtain ⟨y,rfl⟩ := card_eq_one.mp hr
      have hy : y ∈ X := by simpa using non
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,ha,mem_image.mpr ⟨y,hy,rfl⟩⟩)
    · exact (non (by simp)).elim
  have b : B.card ≤ (hit T X).card := card_image_le
  have c : C.card ≤ A.card*X.card := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ A, X.card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  exact (card_le_card included).trans ((card_union_le _ _).trans (Nat.add_le_add b c))

/-- A tail witness to the four-deletion bound remains a witness after any
mixed lift with at most half as many prefix triples as prefix vertices. -/
theorem preserve_four {k n c : ℕ} {A Q : Family (Fin k)} {T : Family (Fin n)}
    {H : Family (Fin k ⊕ Fin n)} (sub : H ⊆ fourBlocks A Q T)
    (density : 2*A.card ≤ k) (tail : ∃ X : Finset (Fin n), X.card = 4 ∧
      (hit T X).card + c ≤ 2*n) :
    ∃ X : Finset (Fin k ⊕ Fin n), X.card = 4 ∧ (hit H X).card + c ≤ 2*(n+k) := by
  obtain ⟨R,hs,hh⟩ := tail
  have b := same_cut sub R
  rw [hs] at b
  refine ⟨tailSet R,?_,by omega⟩
  simp [tailSet,hs]

def frontSet (X : Finset α) : Finset (α ⊕ β) := X.disjSum (∅ : Finset β)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private theorem front_touches {p X : Finset α} {q : Finset β} :
    Disjoint (p.disjSum q) (frontSet (β := β) X) ↔ Disjoint p X := by
  simp only [Finset.disjoint_left]
  constructor
  · intro h a ha hx
    exact h (inl_mem_disjSum.mpr ha) (inl_mem_disjSum.mpr hx)
  · intro h x hg hx
    cases x with
    | inl a => exact h (inl_mem_disjSum.mp hg) (inl_mem_disjSum.mp hx)
    | inr b => exact (notMem_empty _ (inr_mem_disjSum.mp hx)).elim

omit [Fintype α] in
/-- A deletion wholly inside the prefix is independent of the tail family. -/
theorem prefix_cut {A Q : Family α} {T : Family β} {H : Family (α ⊕ β)}
    (sub : H ⊆ fourBlocks A Q T) (X : Finset α) :
    (hit H (frontSet X)).card ≤ (hit A X).card * Fintype.card β + (hit Q X).card := by
  let B := (hit Q X).image (frontSet (β := β))
  let C := (hit A X).biUnion fun p => (univ : Finset β).image fun x => p.disjSum {x}
  have included : hit H (frontSet X) ⊆ C ∪ B := by
    intro s hs
    obtain ⟨hh,hmeet⟩ := mem_filter.mp hs
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_map.mp (sub hh)
    change ¬ Disjoint (p.disjSum q) (frontSet X) at hmeet
    change p.disjSum q ∈ C ∪ B
    have non : ¬ Disjoint p X := fun h => hmeet (front_touches.mpr h)
    simp only [mem_union,mem_product,mem_powersetCard,subset_univ,true_and,mem_singleton] at hpq
    rcases hpq with (⟨rfl,_⟩|⟨ha,hr⟩)|⟨hq,rfl⟩
    · exact (non (by simp)).elim
    · obtain ⟨y,rfl⟩ := card_eq_one.mp hr
      exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨ha,non⟩,
        mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨p,mem_filter.mpr ⟨hq,non⟩,rfl⟩)
  have b : B.card ≤ (hit Q X).card := card_image_le
  have c : C.card ≤ (hit A X).card * Fintype.card β := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _p ∈ hit A X, (univ : Finset β).card := sum_le_sum fun _ _ => card_image_le
      _ = _ := by simp
  exact (card_le_card included).trans ((card_union_le _ _).trans (Nat.add_le_add c b))

/-- Any four prefix vertices hitting at most two triples and at most 2k-c
internal four-sets start the four-point deletion recurrence from any tail. -/
theorem start_four {k n c : ℕ} {A Q : Family (Fin k)} {T : Family (Fin n)}
    {H : Family (Fin k ⊕ Fin n)} (sub : H ⊆ fourBlocks A Q T)
    (front : ∃ X : Finset (Fin k), X.card = 4 ∧ (hit A X).card ≤ 2 ∧
      (hit Q X).card + c ≤ 2*k) :
    ∃ X : Finset (Fin k ⊕ Fin n), X.card = 4 ∧ (hit H X).card + c ≤ 2*(n+k) := by
  obtain ⟨R,hr,ha,hq⟩ := front
  have b := prefix_cut sub R
  rw [Fintype.card_fin] at b
  refine ⟨frontSet R,by simp [frontSet,hr],?_⟩
  have hmul := Nat.mul_le_mul_right n ha
  omega

end FCDesign.Removal
