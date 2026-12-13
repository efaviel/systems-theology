import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# A two-point core with nine disjoint pair petals

This formalizes the charging argument of Mingchang Liu, *Frankl-complete
sunflowers and extremal families of four-sets*, version 1, Lemma 3.1 and
Proposition 3.2 (https://zenodo.org/records/22702735). We keep each test set
on the whole ambient ground set, so coordinates outside the sunflower pass
unchanged through the counting maps. A single injection handles both bounds.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

open scoped BigOperators

namespace Sunflower

variable {α : Type} [DecidableEq α]

/-- The unmatched high endpoints in the direction of a pair. -/
def high (B : Family α) (p : Finset α) : Family α :=
  (B.filter fun u => p ⊆ u).filter fun u => u \ p ∉ B

/-- The unmatched low endpoints in the direction of a pair. -/
def low (B : Family α) (p : Finset α) : Family α :=
  (B.filter fun u => Disjoint u p).filter fun u => u ∪ p ∉ B

private theorem cancel_matched (B : Family α) (p : Finset α) :
    ((B.filter fun u => p ⊆ u).card : ℤ) - (B.filter fun u => Disjoint u p).card =
      ((high B p).card : ℤ) - (low B p).card := by
  have e : ((B.filter fun u => Disjoint u p).filter fun u => u ∪ p ∈ B).card =
      ((B.filter fun v => p ⊆ v).filter fun v => v \ p ∈ B).card := by
    apply Finset.card_bij' (fun u _ => u ∪ p) (fun v _ => v \ p)
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨⟨hu.2, Finset.subset_union_right⟩, by rw [Finset.union_sdiff_cancel_right hu.1.2]; exact hu.1.1⟩
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨⟨hv.2, Finset.sdiff_disjoint⟩, by rw [Finset.sdiff_union_of_subset hv.1.2]; exact hv.1.1⟩
    · intro u hu
      exact Finset.union_sdiff_cancel_right (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    · intro v hv
      exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have l := (B.filter fun u => Disjoint u p).card_filter_add_card_filter_not (fun u => u ∪ p ∈ B)
  have h := (B.filter fun v => p ⊆ v).card_filter_add_card_filter_not (fun v => v \ p ∈ B)
  unfold high low
  omega

/-- Partial traces contribute zero, and matched full and empty traces cancel. -/
theorem pair_total (B : Family α) {p : Finset α} (hp : p.card = 2) :
    (∑ x ∈ p, frequencyRow B x) =
      2 * (((high B p).card : ℤ) - (low B p).card) := by
  rw [← cancel_matched]
  change (∑ x ∈ p, ∑ u ∈ B, if x ∈ u then (1 : ℤ) else -1) = _
  rw [Finset.sum_comm, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp
  by_cases hx : x ∈ u <;> by_cases hy : y ∈ u <;>
    norm_num [hxy, hx, hy, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem restore (u : Finset α) {p c : Finset α} (hd : Disjoint p c) :
    ((u ∪ (c ∪ p)) \ c) ∪ (u ∩ c) = u ∪ p := by
  ext x
  have hx : x ∈ p → x ∉ c := fun h => Finset.disjoint_left.mp hd h
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

private theorem reunite {u v p q : Finset α} (he : u ∪ p = v ∪ q) (hd : Disjoint p q) :
    u ∪ v = u ∪ p := by
  ext x
  have hx : x ∈ p → x ∉ q := fun h => Finset.disjoint_left.mp hd h
  have hm := Finset.ext_iff.mp he x
  simp only [Finset.mem_union] at hm ⊢
  tauto

/-- Charge a missing petal extension to a missing core deletion, remembering
the original core trace. Distinct petals in a collision would produce the
missing extension by union closure. There are three proper core traces. -/
private theorem charge_bound {G B P : Family α} {c : Finset α} (hc : c.card = 2)
    (st : StableTest G B) (hs : ∀ p ∈ P, Disjoint p c ∧ c ∪ p ∈ G)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    ∑ p ∈ P, (low B p).card ≤ (high B c).card * 3 := by
  let f : (Σ _ : Finset α, Finset α) → Finset α × Finset α :=
    fun z => (z.2 ∪ (c ∪ z.1), z.2 ∩ c)
  have bound : (P.sigma (low B)).card ≤
      (high B c ×ˢ c.powerset.erase c).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨p, u⟩ hu
      simp only [Finset.mem_coe, Finset.mem_sigma, low, Finset.mem_filter] at hu
      obtain ⟨hp, ⟨hu, _⟩, hmissing⟩ := hu
      obtain ⟨hpc, hg⟩ := hs p hp
      have hf := st.2 u hu _ hg
      simp only [Finset.mem_coe, f, Finset.mem_product, high, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_powerset]
      refine ⟨⟨⟨hf, ?_⟩, ?_⟩, ?_, Finset.inter_subset_right⟩
      · exact Finset.subset_union_left.trans Finset.subset_union_right
      · intro h
        have e : u ∪ ((u ∪ (c ∪ p)) \ c) = u ∪ p := by
          ext x
          have hx : x ∈ p → x ∉ c := fun h => Finset.disjoint_left.mp hpc h
          simp only [Finset.mem_union, Finset.mem_sdiff]
          tauto
        apply hmissing
        rw [← e]
        exact st.1 u hu _ h
      · intro h
        have hcu := Finset.inter_eq_right.mp h
        rw [← Finset.union_assoc, Finset.union_eq_left.mpr hcu] at hf
        exact hmissing hf
    · rintro ⟨p, u⟩ hu ⟨q, v⟩ hv he
      simp only [Finset.mem_coe, Finset.mem_sigma, low, Finset.mem_filter] at hu hv
      obtain ⟨hp, ⟨hu, hup⟩, hmissing⟩ := hu
      obtain ⟨hq, ⟨hv, hvq⟩, _⟩ := hv
      simp only [f, Prod.mk.injEq] at he
      have heq : u ∪ p = v ∪ q := by
        rw [← restore u (hs p hp).1, ← restore v (hs q hq).1, he.1, he.2]
      have hpq : p = q := by
        by_contra hn
        apply hmissing
        rw [← reunite heq (hd p hp q hq hn)]
        exact st.1 _ hu _ hv
      subst q
      have huv := (Finset.union_left_inj hup.symm hvq.symm).mp heq
      rw [huv]
  rw [Finset.card_sigma, Finset.card_product, Finset.card_erase_of_mem
    (Finset.mem_powerset.mpr (Finset.Subset.refl c)), Finset.card_powerset, hc] at bound
  exact bound

/-- Nine directions supply at least three high endpoints per missed core
extension. In each direction this is the previous bound with roles reversed. -/
private theorem total_nonneg {G B P : Family α} {c : Finset α} (hc : c.card = 2)
    (hp : P.card = 9) (st : StableTest G B)
    (hs : ∀ p ∈ P, p.card = 2 ∧ Disjoint p c ∧ c ∪ p ∈ G)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    0 ≤ 3 * (∑ x ∈ c, frequencyRow B x) + ∑ p ∈ P, ∑ x ∈ p, frequencyRow B x := by
  have neg := charge_bound hc st (fun p h => (hs p h).2) hd
  have pos : (∑ _p ∈ P, (low B c).card) ≤ ∑ p ∈ P, (high B p).card * 3 := by
    refine Finset.sum_le_sum fun p h => ?_
    obtain ⟨hcard, hpc, hg⟩ := hs p h
    have hsingle : ∀ q ∈ ({c} : Family α), Disjoint q p ∧ p ∪ q ∈ G := by
      intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨hpc.symm, by rwa [Finset.union_comm]⟩
    have hdis : ∀ q ∈ ({c} : Family α), ∀ r ∈ ({c} : Family α), q ≠ r → Disjoint q r := by
      simp
    simpa only [Finset.sum_singleton] using charge_bound hcard st hsingle hdis
  rw [Finset.sum_const, hp, smul_eq_mul, ← Finset.sum_mul] at pos
  rw [pair_total B hc, Finset.sum_congr rfl (fun p h => pair_total B (hs p h).1),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  omega

private theorem indicator_dot [Fintype α] (p : Finset α) (r : α → ℝ) :
    (∑ x, (if x ∈ p then (1 : ℝ) else 0) * r x) = ∑ x ∈ p, r x := by
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  simp

private theorem stable_weight [Fintype α] {G P : Family α} {c : Finset α}
    (hc : c.card = 2) (hp : P.card = 9)
    (hs : ∀ p ∈ P, p.card = 2 ∧ Disjoint p c ∧ c ∪ p ∈ G)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    TestsNonnegative G (fun x => 3 * (if x ∈ c then 1 else 0) +
      ∑ p ∈ P, if x ∈ p then 1 else 0) := by
  intro B st
  simp only [add_mul, mul_assoc, Finset.sum_mul, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, indicator_dot, Finset.sum_comm (s := Finset.univ) (t := P)]
  simp_rw [indicator_dot]
  exact_mod_cast total_nonneg hc hp st hs hd

end Sunflower

/-- A two-point core with nine pairwise disjoint two-point petals forces
Frankl completeness. The stable test may also use points outside these blocks. -/
theorem ninePetalFC {n : ℕ} {G : Family (Fin n)} {c : Finset (Fin n)} {P : Family (Fin n)}
    (hc : c.card = 2) (hp : P.card = 9)
    (hs : ∀ p ∈ P, p.card = 2 ∧ Disjoint p c ∧ c ∪ p ∈ G)
    (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) :
    ¬ PoonenNonFC G := by
  intro h
  apply h
  refine ⟨_, ?_, ?_, Sunflower.stable_weight hc hp hs hd⟩
  · intro x
    exact add_nonneg (mul_nonneg (by norm_num) (by split <;> norm_num))
      (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < c.card by omega)
    exact ⟨x, add_pos_of_pos_of_nonneg (by norm_num [hx])
      (Finset.sum_nonneg fun _ _ => by split <;> norm_num)⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
