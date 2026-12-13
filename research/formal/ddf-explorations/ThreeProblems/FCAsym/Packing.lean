import FCAsym.Quadratic

/-!
# A fractional packing bound for four-families

The local pair prices need only their sums on opposite petals. Each four-set
costs at least six, while a capacity of one per triple limits the total cost
through a given pair to less than three. The resulting bound involves the
actual pair shadow and allows weights on the four-sets.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type} [DecidableEq α]

def pairShadow (G : Family α) : Family α := G.biUnion (fun g => g.powersetCard 2)

def TriplePacking (G : Family α) (w : Finset α → ℝ) : Prop :=
  (∀ g ∈ G, 0 ≤ w g) ∧
  (∀ t : Finset α, t.card = 3 → (∑ g ∈ G with t ⊆ g, w g) ≤ 1)

private def priceOn (p : Finset α → α → ℝ) (g c : Finset α) :=
  ∑ x ∈ g \ c, p c x

private theorem shadow_pair {G : Family α} {c : Finset α} (hc : c ∈ pairShadow G) :
    c.card = 2 := by
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hc
  exact (mem_powersetCard.mp h).2

private theorem shadow_nonempty {G : Family α} (hu : FourUniform G) (hne : G.Nonempty) :
    (pairShadow G).Nonempty := by
  obtain ⟨g,hg⟩ := hne
  obtain ⟨c,hc,hcard⟩ := exists_subset_card_eq (show 2 ≤ g.card by rw [hu g hg]; decide)
  exact ⟨c,mem_biUnion.mpr ⟨g,hg,mem_powersetCard.mpr ⟨hc,hcard⟩⟩⟩

theorem pairShadow_le [Fintype α] (G : Family α) :
    (pairShadow G).card ≤ (Fintype.card α).choose 2 := by
  have sub : pairShadow G ⊆ (univ : Finset α).powersetCard 2 :=
    fun _ hc => mem_powersetCard.mpr ⟨subset_univ _,shadow_pair hc⟩
  simpa only [card_powersetCard,card_univ] using card_le_card sub

private theorem priceOn_lower (L : Finset α → ℝ) (p : Finset α → α → ℝ)
    (hL : ∀ c, c.card = 2 → 0 < L c) {g : Finset α} (hg : g.card = 4)
    (hc : ∀ c ⊆ g, c.card = 2 → L (g \ c) / L c ≤ ∑ x ∈ g \ c, p c x) :
    (6 : ℝ) ≤ ∑ c ∈ g.powersetCard 2, priceOn p g c := by
  have flip (c : Finset α) (h : c ∈ g.powersetCard 2) : g \ c ∈ g.powersetCard 2 := by
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs,hg,he]⟩
  have inv (c : Finset α) (h : c ∈ g.powersetCard 2) : g \ (g \ c) = c :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  have same : (∑ c ∈ g.powersetCard 2, priceOn p g (g \ c)) =
      ∑ c ∈ g.powersetCard 2, priceOn p g c :=
    sum_bij' (fun c _ => g \ c) (fun c _ => g \ c) flip flip inv inv (fun _ _ => rfl)
  have opposite (c : Finset α) (h : c ∈ g.powersetCard 2) :
      (2 : ℝ) ≤ priceOn p g c + priceOn p g (g \ c) := by
    obtain ⟨hs,he⟩ := mem_powersetCard.mp h
    obtain ⟨hs',he'⟩ := mem_powersetCard.mp (flip c h)
    have a := hc c hs he
    have b := hc (g \ c) hs' he'
    change L (g \ (g \ c)) / L (g \ c) ≤ priceOn p g (g \ c) at b
    rw [inv c h] at b
    apply le_trans _ (add_le_add a b)
    have lp := hL c he
    have lq := hL (g \ c) he'
    field_simp
    nlinarith [sq_nonneg (L c - L (g \ c))]
  have total := sum_le_sum opposite
  rw [sum_add_distrib,same,sum_const,card_powersetCard,hg] at total
  norm_num [Nat.choose] at total
  linarith

variable [Fintype α] {G : Family α} {w : Finset α → ℝ}

private theorem priceOn_upper (p : Finset α → α → ℝ) (hw : TriplePacking G w)
    {c : Finset α} (hcard : c.card = 2) (hp : ∀ x, 0 ≤ p c x) :
    (∑ g ∈ G, if c ∈ g.powersetCard 2 then w g * priceOn p g c else 0) ≤
      ∑ x, p c x := by
  let S (x : α) := G.filter fun g => x ∉ c ∧ insert x c ⊆ g
  have mass (x : α) : (∑ g ∈ S x, w g) ≤ 1 := by
    by_cases hx : x ∈ c
    · simp [S,hx]
    · simpa [S,hx] using hw.2 (insert x c) (by rw [card_insert_of_notMem hx,hcard])
  calc
    _ = ∑ x, (∑ g ∈ S x, w g) * p c x := by
      simp only [S,sum_filter,sum_mul,ite_mul,zero_mul]
      rw [sum_comm (s := univ) (t := G)]
      apply sum_congr rfl
      intro g _
      rw [priceOn, ← univ_inter (g \ c), ← sum_ite_mem, mul_sum]
      by_cases hcg : c ⊆ g
      · simp only [mem_powersetCard,hcard,hcg,and_self,ite_true,insert_subset_iff,and_true,
          mem_sdiff,mul_ite,mul_zero]
        apply sum_congr rfl
        intro x _
        simp only [and_comm]
      · simp [mem_powersetCard,hcg,insert_subset_iff]
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      simpa using mul_le_mul_of_nonneg_right (mass x) (hp x)

/-- Pair-price constraints imply a strict fractional packing inequality. -/
theorem packing_from_prices (hu : FourUniform G) (hne : G.Nonempty)
    (hw : TriplePacking G w) (L : Finset α → ℝ) (p : Finset α → α → ℝ)
    (hL : ∀ c, c.card = 2 → 0 < L c) (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    (hc : ∀ g ∈ G, ∀ c ⊆ g, c.card = 2 → L (g \ c) / L c ≤ ∑ x ∈ g \ c, p c x) :
    2 * (∑ g ∈ G, w g) < (pairShadow G).card := by
  have each (g : Finset α) (hg : g ∈ G) :
      w g * 6 ≤ ∑ c ∈ pairShadow G, if c ∈ g.powersetCard 2 then w g * priceOn p g c else 0 := by
    have sub : g.powersetCard 2 ⊆ pairShadow G :=
      fun _ h => mem_biUnion.mpr ⟨g,hg,h⟩
    rw [sum_ite_mem, inter_eq_right.mpr sub, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (priceOn_lower L p hL (hu g hg) (hc g hg)) (hw.1 g hg)
  have lower := sum_le_sum each
  rw [← sum_mul, sum_comm] at lower
  have upper := sum_lt_sum_of_nonempty (shadow_nonempty hu hne) (fun c h =>
    (priceOn_upper p hw (shadow_pair h) (hp c (shadow_pair h))).trans_lt (hs c (shadow_pair h)))
  rw [sum_const,nsmul_eq_mul] at upper
  linarith

omit [Fintype α] in
theorem unit_packing_iff :
    TriplePacking G (fun _ => 1) ↔
      ∀ t : Finset α, t.card = 3 → (G.filter (t ⊆ ·)).card ≤ 1 := by
  simp [TriplePacking]

end FCAsym

