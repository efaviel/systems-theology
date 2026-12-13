import FCHeavyAudit.HeavyTriples

/-! Complementary pairs on opposite weight scales. -/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open FCHeavyAudit Sunflower Finset

variable {α : Type} [DecidableEq α]

/-- A missing singleton addition charges one of two pair defects or a pair deletion. -/
theorem intersecting_pair_charge {B : Family α} (uc : FCHeavyAudit.UC B) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) :
    (low B {a}).card ≤ (defect B {a,b}).card + (defect B {b,c}).card +
      2 * (high B {b,c}).card := by
  classical
  let ab : Finset α := {a,b}
  let bc : Finset α := {b,c}
  let mid (u : Finset α) := u ∪ ab
  let top (u : Finset α) := mid u ∪ bc
  let L := low B {a}
  let R := L.filter fun u => mid u ∈ B
  have facts (u : Finset α) (hu : u ∈ L) :
      u ∈ B ∧ a ∉ u ∧ u ∪ {a} ∉ B := by
    obtain ⟨h,hm⟩ := mem_filter.mp hu
    obtain ⟨hub,ha⟩ := mem_filter.mp h
    exact ⟨hub,by simpa using ha,hm⟩
  have nob (u : Finset α) (hu : u ∈ R) : b ∉ u := by
    obtain ⟨hl,hm⟩ := mem_filter.mp hu
    intro hb
    have eq : mid u = u ∪ {a} := by
      ext x
      simp only [mid,ab,mem_union,mem_insert,mem_singleton]
      grind
    exact (facts u hl).2.2 (eq ▸ hm)
  have dis (u : Finset α) (hu : u ∈ R) : Disjoint u ab := by
    have ha := (facts u (mem_filter.mp hu).1).2.1
    have hb := nob u hu
    simpa [ab] using And.intro ha hb
  have first : (L.filter fun u => mid u ∉ B).card ≤ (defect B ab).card := by
    apply card_le_card
    intro u hu
    obtain ⟨hl,hm⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(facts u hl).1,hm⟩
  have second : (R.filter fun u => top u ∉ B).card ≤ (defect B bc).card := by
    apply card_le_card_of_injOn mid
    · intro u hu
      obtain ⟨hr,ht⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨(mem_filter.mp hr).2,ht⟩
    · intro u hu v hv eq
      exact (union_left_inj (dis u (mem_filter.mp hu).1).symm
        (dis v (mem_filter.mp hv).1).symm).mp eq
  have third : (R.filter fun u => top u ∈ B).card ≤
      (high B bc ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun u => (top u,decide (c ∈ u)))
    · intro u hu
      obtain ⟨hr,ht⟩ := mem_filter.mp hu
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ht,subset_union_right⟩,?_⟩,mem_univ _⟩
      intro hh
      have union_eq : u ∪ (top u \ bc) = u ∪ {a} := by
        ext x
        simp only [top,mid,ab,bc,mem_union,mem_sdiff,mem_insert,mem_singleton]
        grind
      have hl := facts u (mem_filter.mp hr).1
      exact hl.2.2 (union_eq ▸ uc u hl.1 _ hh)
    · intro u hu v hv eq
      obtain ⟨et,ec⟩ := Prod.mk.inj eq
      have hr := (mem_filter.mp hu).1
      have hs := (mem_filter.mp hv).1
      have hua := (facts u (mem_filter.mp hr).1).2.1
      have hva := (facts v (mem_filter.mp hs).1).2.1
      have hub := nob u hr
      have hvb := nob v hs
      have iff_c : c ∈ u ↔ c ∈ v := by simpa using ec
      ext x
      have ex := Finset.ext_iff.mp et x
      simp only [top,mid,ab,bc,mem_union,mem_insert,mem_singleton] at ex
      grind
  have split₁ := L.card_filter_add_card_filter_not (fun u => mid u ∈ B)
  have split₂ := R.card_filter_add_card_filter_not (fun u => top u ∈ B)
  change R.card + _ = L.card at split₁
  simp only [card_product,card_univ,Fintype.card_bool] at third
  change L.card ≤ (defect B ab).card + (defect B bc).card + 2 * (high B bc).card
  omega

end FCAsym
