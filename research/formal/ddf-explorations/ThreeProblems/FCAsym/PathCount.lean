import FCAsym.Quadratic

/-!
# Counting priced paths through four-sets

Each ordered quadruple of distinct points belongs to a unique possible
four-set. We relax the last two index restrictions after summing over the
family. A price budget of three on each pair then leaves a budget of nine
for each ordered starting pair.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {n : ℕ} {G : Family (Fin n)}

def pathsOn (p : Finset (Fin n) → Fin n → ℝ) (g : Finset (Fin n)) : ℝ :=
  ∑ i ∈ g, ∑ j ∈ g.erase i, ∑ k ∈ (g.erase i).erase j,
    ∑ l ∈ ((g.erase i).erase j).erase k, p {i,j} k * p {i,k} l

private def route (p : Finset (Fin n) → Fin n → ℝ) (g : Finset (Fin n))
    (i j k l : Fin n) : ℝ :=
  if ({i,j,k,l} : Finset (Fin n)) = g then p {i,j} k * p {i,k} l else 0

private theorem ordered_block {g : Finset (Fin n)} (hg : g.card = 4)
    {i j k l : Fin n} (hi : i ∈ g) (hj : j ∈ g.erase i)
    (hk : k ∈ (g.erase i).erase j) (hl : l ∈ ((g.erase i).erase j).erase k) :
    ({i,j,k,l} : Finset (Fin n)) = g := by
  obtain ⟨hji,hj⟩ := mem_erase.mp hj
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  obtain ⟨hki,hk⟩ := mem_erase.mp hk'
  obtain ⟨hlk,hl'⟩ := mem_erase.mp hl
  obtain ⟨hlj,hl''⟩ := mem_erase.mp hl'
  obtain ⟨hli,hl⟩ := mem_erase.mp hl''
  apply eq_of_subset_of_card_le (insert_subset hi (insert_subset hj
    (insert_subset hk (singleton_subset_iff.mpr hl))))
  have e : ({i,j,k,l} : Finset (Fin n)).card = 4 :=
    card_eq_four.mpr ⟨i,j,k,l,hji.symm,hki.symm,hli.symm,hkj.symm,hlj.symm,hlk.symm,rfl⟩
  rw [hg,e]

private theorem embed_sum {α : Type} {s t : Finset α} {f g : α → ℝ} (st : s ⊆ t)
    (le : ∀ a ∈ s, f a ≤ g a) (nn : ∀ a ∈ t, 0 ≤ g a) :
    (∑ a ∈ s, f a) ≤ ∑ a ∈ t, g a :=
  (sum_le_sum le).trans (sum_le_sum_of_subset_of_nonneg st fun a ha _ => nn a ha)

private theorem pair_card {i j : Fin n} (hj : j ∈ (univ : Finset (Fin n)).erase i) :
    ({i,j} : Finset (Fin n)).card = 2 :=
  card_eq_two.mpr ⟨i,j,(mem_erase.mp hj).1.symm,rfl⟩

private theorem extend_paths (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    {g : Finset (Fin n)} (hg : g.card = 4) :
    pathsOn p g ≤ ∑ i, ∑ j ∈ univ.erase i, ∑ k ∈ univ.erase i, ∑ l, route p g i j k l := by
  have nn (i j k l : Fin n) (hj : j ∈ univ.erase i) (hk : k ∈ univ.erase i) :
      0 ≤ route p g i j k l := by
    unfold route
    split
    · exact mul_nonneg (hp _ (pair_card hj) k) (hp _ (pair_card hk) l)
    · exact le_rfl
  have ge (i : Fin n) : g.erase i ⊆ univ.erase i :=
    fun a h => mem_erase.mpr ⟨(mem_erase.mp h).1,mem_univ a⟩
  apply embed_sum (subset_univ g)
  · intro i hi
    apply embed_sum (ge i)
    · intro j hj
      apply embed_sum ((erase_subset j (g.erase i)).trans (ge i))
      · intro k hk
        apply embed_sum (subset_univ _)
        · intro l hl
          rw [route,ite_eq_left (ordered_block hg hi hj hk hl)]
        · exact fun l _ => nn i j k l (ge i hj) (ge i (mem_erase.mp hk).2)
      · exact fun k hk => sum_nonneg fun l _ => nn i j k l (ge i hj) hk
    · exact fun j hj => sum_nonneg fun k hk => sum_nonneg fun l _ => nn i j k l hj hk
  · exact fun i _ => sum_nonneg fun j hj => sum_nonneg fun k hk =>
      sum_nonneg fun l _ => nn i j k l hj hk

private theorem one_start (G : Family (Fin n)) (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    (i j : Fin n) (hj : j ∈ univ.erase i) :
    (∑ g ∈ G, ∑ k ∈ univ.erase i, ∑ l, route p g i j k l) < 9 := by
  have pij := hp _ (pair_card hj)
  rw [sum_comm]
  calc
    _ ≤ ∑ k ∈ univ.erase i, p {i,j} k * 3 := by
      apply sum_le_sum
      intro k hk
      rw [sum_comm]
      calc
        _ ≤ ∑ l, p {i,j} k * p {i,k} l := by
          apply sum_le_sum
          intro l _
          rw [show (∑ g ∈ G, route p g i j k l) =
              if ({i,j,k,l} : Finset (Fin n)) ∈ G then p {i,j} k * p {i,k} l else 0
              by unfold route; rw [sum_ite_eq]]
          split
          · exact le_rfl
          · exact mul_nonneg (pij k) (hp _ (pair_card hk) l)
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hs _ (pair_card hk)).le (pij k)
    _ ≤ (∑ k, p {i,j} k) * 3 := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => pij k
    _ < 9 := by linarith [hs _ (pair_card hj)]

/-- The finite global count is independent of how the local lower bound
was established. -/
theorem path_budget (hu : FourUniform G) (hne : G.Nonempty)
    (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3) {r : ℝ}
    (hl : ∀ g ∈ G, r ≤ pathsOn p g) :
    (G.card : ℝ) * r < (n : ℝ) * ((↑(n-1 : ℕ) : ℝ) * 9) := by
  obtain ⟨g,hg⟩ := hne
  have h4 : 4 ≤ n := by
    have h := g.card_le_univ
    simpa only [hu g hg,Fintype.card_fin] using h
  have hall : (univ : Finset (Fin n)).Nonempty :=
    card_pos.mp (by rw [card_univ,Fintype.card_fin]; omega)
  have her (i : Fin n) : (univ.erase i).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  have bound := sum_le_sum (s := G) (fun a ha => (hl a ha).trans (extend_paths p hp (hu a ha)))
  rw [sum_const,nsmul_eq_mul,sum_comm] at bound
  apply lt_of_le_of_lt bound
  calc
    _ < ∑ i : Fin n, ∑ _j ∈ univ.erase i, (9 : ℝ) := by
      apply sum_lt_sum_of_nonempty hall
      intro i _
      rw [sum_comm]
      exact sum_lt_sum_of_nonempty (her i) (one_start G p hp hs i)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin]

theorem path_budget_eight_thirds (hu : FourUniform G) (hne : G.Nonempty)
    (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    (hl : ∀ g ∈ G, (8 : ℝ) / 3 ≤ pathsOn p g) :
    8 * G.card < 27 * n * (n-1) := by
  have he : (8 : ℝ) * G.card < 27 * n * (↑(n-1 : ℕ) : ℝ) := by
    linarith [path_budget hu hne p hp hs hl]
  exact_mod_cast he

end FCAsym

