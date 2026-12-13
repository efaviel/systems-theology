import FCAsym.PathCount

/-!
# From a four-point inequality to a family-wide bound

Opposite pair prices have product at least one by reciprocity of the low
trace ratios. An ordered enumeration of each four-set supplies the twelve
variables for the local inequality.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {n : ℕ}

def FourPriceInequality : Prop :=
  ∀ a b c d e f g h i j k l : ℝ,
    0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ f →
    0 ≤ g → 0 ≤ h → 0 ≤ i → 0 ≤ j → 0 ≤ k → 0 ≤ l →
    a + b ≤ 3 → c + d ≤ 3 → e + f ≤ 3 → g + h ≤ 3 → i + j ≤ 3 → k + l ≤ 3 →
    1 ≤ (a+b)*(k+l) → 1 ≤ (c+d)*(i+j) → 1 ≤ (e+f)*(g+h) →
    (8:ℝ)/3 ≤ a*d + b*f + c*b + d*e + e*a + f*c +
      a*h + b*j + g*b + h*i + i*a + j*g +
      c*h + d*l + g*d + h*k + k*c + l*g +
      e*j + f*l + i*f + j*k + k*e + l*i

private theorem pair_positive (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    {u v : Fin n} (huv : u ≠ v) (a : Fin n) :
    0 ≤ p {u,v} a := hp _ (card_eq_two.mpr ⟨u,v,huv,rfl⟩) _

private theorem edge_sum (p : Finset (Fin n) → Fin n → ℝ)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    {u v x y : Fin n} (huv : u ≠ v) (hxy : x ≠ y) :
    p {u,v} x + p {u,v} y ≤ 3 := by
  have hcard : ({u,v} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨u,v,huv,rfl⟩
  have part := sum_le_sum_of_subset_of_nonneg (f := p {u,v})
    (subset_univ ({x,y} : Finset (Fin n))) (fun a _ _ => hp _ hcard a)
  rw [sum_insert (by simp [hxy]),sum_singleton] at part
  exact part.trans (hs _ hcard).le

private theorem opposite (L : Finset (Fin n) → ℝ) (p : Finset (Fin n) → Fin n → ℝ)
    (hL : ∀ c, c.card = 2 → 0 < L c)
    {g : Finset (Fin n)} (hc : ∀ c ⊆ g, c.card = 2 → L (g \ c) / L c ≤ ∑ x ∈ g \ c, p c x)
    {u v x y : Fin n} (huv : u ≠ v) (hxy : x ≠ y)
    (hsub : ({u,v} : Finset (Fin n)) ⊆ g) (hcomp : g \ {u,v} = {x,y}) :
    1 ≤ (p {u,v} x + p {u,v} y) * (p {x,y} u + p {x,y} v) := by
  have h1 : ({u,v} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨u,v,huv,rfl⟩
  have h2 : ({x,y} : Finset (Fin n)).card = 2 := card_eq_two.mpr ⟨x,y,hxy,rfl⟩
  have rev : g \ {x,y} = {u,v} := by rw [← hcomp, Finset.sdiff_sdiff_eq_self hsub]
  have sub' : ({x,y} : Finset (Fin n)) ⊆ g := by rw [← hcomp]; exact sdiff_subset
  have a := hc _ hsub h1
  have b := hc _ sub' h2
  rw [hcomp,sum_insert (by simp [hxy]),sum_singleton] at a
  rw [rev,sum_insert (by simp [huv]),sum_singleton] at b
  have ha := hL _ h1
  have hb := hL _ h2
  have pos := div_pos hb ha
  have pos' := div_pos ha hb
  calc
    (1:ℝ) = (L {x,y} / L {u,v}) * (L {u,v} / L {x,y}) := by field_simp
    _ ≤ _ := mul_le_mul a b pos'.le (pos.le.trans a)

set_option maxHeartbeats 1000000 in
theorem block_path_price (algebra : FourPriceInequality)
    (L : Finset (Fin n) → ℝ) (p : Finset (Fin n) → Fin n → ℝ)
    (hL : ∀ c, c.card = 2 → 0 < L c)
    (hp : ∀ c, c.card = 2 → ∀ x, 0 ≤ p c x)
    (hs : ∀ c, c.card = 2 → (∑ x, p c x) < 3)
    {g : Finset (Fin n)} (hg : g.card = 4)
    (hc : ∀ c ⊆ g, c.card = 2 → L (g \ c) / L c ≤ ∑ x ∈ g \ c, p c x) :
    (8:ℝ)/3 ≤ pathsOn p g := by
  obtain ⟨u,v,x,y,huv,hux,huy,hvx,hvy,hxy,rfl⟩ := card_eq_four.mp hg
  have A := opposite L p hL hc huv hxy (by simp)
    (by clear hL hp hs hc algebra; ext z; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only)
  have B := opposite L p hL hc hux hvy (by simp)
    (by clear hL hp hs hc algebra; ext z; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only)
  have C := opposite L p hL hc huy hvx (by simp)
    (by clear hL hp hs hc algebra; ext z; simp only [mem_sdiff,mem_insert,mem_singleton]; grind only)
  have h := algebra _ _ _ _ _ _ _ _ _ _ _ _
    (pair_positive p hp huv x) (pair_positive p hp huv y)
    (pair_positive p hp hux v) (pair_positive p hp hux y)
    (pair_positive p hp huy v) (pair_positive p hp huy x)
    (pair_positive p hp hvx u) (pair_positive p hp hvx y)
    (pair_positive p hp hvy u) (pair_positive p hp hvy x)
    (pair_positive p hp hxy u) (pair_positive p hp hxy v)
    (edge_sum p hp hs huv hxy) (edge_sum p hp hs hux hvy)
    (edge_sum p hp hs huy hvx) (edge_sum p hp hs hvx huy)
    (edge_sum p hp hs hvy hux) (edge_sum p hp hs hxy huv) A B C
  simp [pathsOn,huv,hux,huy,hvx,hvy,hxy,erase_insert_of_ne,
    pair_comm v u,pair_comm x u,pair_comm y u,pair_comm x v,pair_comm y v,pair_comm y x]
  linarith only [h]

end FCAsym

