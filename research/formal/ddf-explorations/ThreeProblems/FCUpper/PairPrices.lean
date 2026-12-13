import FCUpper.NinePetal

/-!
# Pair prices from a strict Poonen separator

At a missing union, one point is absent from every smaller member of the
test family. Charging a high endpoint and a proper trace to that point
simultaneously covers every complementary pair sending a low endpoint there.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.Sunflower

open scoped BigOperators

variable {α : Type} [DecidableEq α] {G B : Family α}

/-- Each absent set above a member has a point missing from all members below it. -/
private theorem missing_point (st : StableTest G B) {v : Finset α} (hv : v ∉ B)
    (he : ∃ u ∈ B, u ⊆ v) : ∃ x ∈ v, ∀ u ∈ B, u ⊆ v → x ∉ u := by
  let D := B.filter (· ⊆ v)
  obtain ⟨u, hu, huv⟩ := he
  have hD : D.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image D Finset.card hD
  obtain ⟨hmB, hmv⟩ := Finset.mem_filter.mp hm
  have hnot : ¬v ⊆ m := fun h => hv (Finset.Subset.antisymm h hmv ▸ hmB)
  obtain ⟨x, hxv, hxm⟩ := Finset.not_subset.mp hnot
  refine ⟨x, hxv, fun a ha hav hxa => hxm ?_⟩
  have hma : m ∪ a ∈ D :=
    Finset.mem_filter.mpr ⟨st.1 _ hmB _ ha, Finset.union_subset hmv hav⟩
  have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hmax _ hma)
  exact (show m ∪ a = m from heq.symm) ▸ Finset.mem_union_right m hxa

private theorem local_prices [Fintype α] (st : StableTest G B) (c : Finset α) :
    ∃ z : α → ℕ, c.card = 2 →
      (∑ x, z x) = (high B c).card * 3 ∧
      (∀ q, Disjoint q c → c ∪ q ∈ G → (low B q).card ≤ ∑ x ∈ q, z x) := by
  by_cases hc : c.card = 2
  · obtain ⟨a, _⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
    have select (v : Finset α) : ∃ x, v ∉ B → (∃ u ∈ B, u ⊆ v) →
        x ∈ v ∧ ∀ u ∈ B, u ⊆ v → x ∉ u := by
      by_cases h : v ∉ B ∧ ∃ u ∈ B, u ⊆ v
      · obtain ⟨x, hx, hmiss⟩ := missing_point st h.1 h.2
        exact ⟨x, fun _ _ => ⟨hx, hmiss⟩⟩
      exact ⟨a, fun hn he => (h ⟨hn, he⟩).elim⟩
    choose root hr using select
    let D := high B c ×ˢ c.powerset.erase c
    let r (s : Finset α × Finset α) := root ((s.1 \ c) ∪ s.2)
    let z (x : α) := ∑ s ∈ D, if r s = x then 1 else 0
    refine ⟨z, fun _ => ⟨?_, ?_⟩⟩
    · unfold z
      rw [Finset.sum_comm]
      simp [D, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.refl c)),
        Finset.card_powerset, hc]
    · intro q hd hg
      let f (u : Finset α) := (u ∪ (c ∪ q), u ∩ c)
      have bound : (low B q).card ≤ (D.filter fun s => r s ∈ q).card := by
        apply Finset.card_le_card_of_injOn f
        · intro u hu
          obtain ⟨⟨hub, _⟩, hn⟩ := Finset.mem_filter.mp hu |>.imp_left Finset.mem_filter.mp
          have hf := st.2 u hub _ hg
          apply Finset.mem_filter.mpr
          refine ⟨?_, ?_⟩
          · simp only [D, f, Finset.mem_product, high, Finset.mem_filter, Finset.mem_erase,
              Finset.mem_powerset]
            refine ⟨⟨⟨hf, Finset.subset_union_left.trans Finset.subset_union_right⟩, ?_⟩,
              ?_, Finset.inter_subset_right⟩
            · intro h
              have e : u ∪ ((u ∪ (c ∪ q)) \ c) = u ∪ q := by
                ext x
                have hx : x ∈ q → x ∉ c := fun h => Finset.disjoint_left.mp hd h
                simp only [Finset.mem_union, Finset.mem_sdiff]
                tauto
              apply hn
              rw [← e]
              exact st.1 _ hub _ h
            · intro h
              rw [← Finset.union_assoc, Finset.union_eq_left.mpr (Finset.inter_eq_right.mp h)] at hf
              exact hn hf
          · simp only [r, f, restore u hd]
            have h := hr (u ∪ q) hn ⟨u, hub, Finset.subset_union_left⟩
            exact (Finset.mem_union.mp h.1).resolve_left (h.2 _ hub Finset.subset_union_left)
        · intro u hu v hv he
          have du := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have dv := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
          simp only [f, Prod.mk.injEq] at he
          apply (Finset.union_left_inj du.symm dv.symm).mp
          rw [← restore u hd, ← restore v hd, he.1, he.2]
      unfold z
      rw [Finset.sum_comm]
      simpa only [Finset.card_filter, Finset.sum_ite_eq, Finset.sum_ite_eq'] using bound
  exact ⟨fun _ => 0, fun h => (hc h).elim⟩

/-- The strict separator yields one system of positive demands and a
simultaneous fractional vertex cover on each pair link. -/
theorem nonfc_prices {n : ℕ} {G : Family (Fin n)} (hn : PoonenNonFC G) :
    ∃ L : Finset (Fin n) → ℝ, ∃ price : Finset (Fin n) → Fin n → ℝ,
      (∀ c, c.card = 2 → 0 < L c) ∧
      (∀ c, c.card = 2 → ∀ x, 0 ≤ price c x) ∧
      (∀ c, c.card = 2 → (∑ x, price c x) < 3) ∧
      (∀ g ∈ G, ∀ c ⊆ g, c.card = 2 → L (g \ c) / L c ≤ ∑ x ∈ g \ c, price c x) := by
  obtain ⟨t, B, m, st, neg⟩ := (poonen_nonFC_iff_strict_separator G).mp hn
  let L (c : Finset (Fin n)) := ∑ i, m i * (low (B i) c).card
  let H (c : Finset (Fin n)) := ∑ i, m i * (high (B i) c).card
  have gap (c : Finset (Fin n)) (hc : c.card = 2) : H c < L c := by
    have h : (∑ x ∈ c, ∑ i, (m i : ℤ) * frequencyRow (B i) x) < 0 :=
      Finset.sum_neg (fun x _ => neg x) (Finset.card_pos.mp (by omega))
    rw [Finset.sum_comm] at h
    have eq : (∑ i, ∑ x ∈ c, (m i : ℤ) * frequencyRow (B i) x) =
        2 * ((H c : ℤ) - L c) := by
      unfold H L
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, pair_total (B i) hc]
      ring
    omega
  choose z hz using fun (i : Fin t) (c : Finset (Fin n)) => local_prices (st i) c
  let C (c : Finset (Fin n)) (x : Fin n) := ∑ i, m i * z i c x
  have pos (c) (hc : c.card = 2) : (0:ℝ) < L c := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le (H c)) (gap c hc))
  refine ⟨fun c => L c, fun c x => (C c x : ℝ) / L c, pos, ?_, ?_, ?_⟩
  · intro c _ x
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro c hc
    have e : (∑ x, C c x) = 3 * H c := by
      unfold C H
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, (hz i c hc).1]
      ring
    rw [← Finset.sum_div, div_lt_iff₀ (pos _ hc), ← Nat.cast_sum]
    exact_mod_cast (show ∑ x, C c x < 3 * L c by rw [e]; have := gap c hc; omega)
  · intro g hg c hcg hc
    have bound : L (g \ c) ≤ ∑ x ∈ g \ c, C c x := by
      unfold C L
      rw [Finset.sum_comm (s := g \ c)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      apply Nat.mul_le_mul_left
      exact (hz i c hc).2 _ Finset.sdiff_disjoint (by rwa [Finset.union_sdiff_of_subset hcg])
    rw [← Finset.sum_div, ← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (Nat.cast_nonneg _)

end DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.Sunflower
