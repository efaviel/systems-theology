import FCUpper.PairPrices

/-!
# The local path inequality

Order a four-set's pairs as 01, 02, 03, 12, 13, 23. Each has two prices,
ordered by the remaining point. At fixed pair totals the path sum is
separately affine, so its lower bound reduces to endpoint choices. The 64
choices are relabelings of four patterns, handled by two- and three-term
arithmetic-geometric mean inequalities. The relabelings are checked by
polynomial identities below.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.Sunflower

private def cost (a b c d e f g h i j k l : ℝ) : ℝ :=
  a * (d + h) + b * (f + j) + c * (b + h) + d * (e + l) +
  e * (a + j) + f * (c + l) + g * (b + d) + h * (i + k) +
  i * (a + f) + j * (g + k) + k * (c + e) + l * (g + i)

private structure Opp (x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  leL : x ≤ 3
  leR : y ≤ 3
  prod : 1 ≤ x*y

private theorem Opp.rev {x y : ℝ} (h : Opp x y) : Opp y x :=
  ⟨h.right, h.left, h.leR, h.leL, by rw [mul_comm]; exact h.prod⟩

private theorem two_terms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 1 ≤ x*y) :
    2 ≤ x+y := by
  nlinarith [sq_nonneg (x-y)]

private theorem cross_terms {x y z t : ℝ} (p : Opp x y) (q : Opp z t) :
    2 ≤ x*z + y*t := by
  apply two_terms (mul_nonneg p.left q.left) (mul_nonneg p.right q.right)
  rw [mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le p.prod q.prod

private theorem three_terms {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 1 ≤ x*y*z) : 3 ≤ x+y+z := by
  by_contra! hn
  have up := pow_lt_pow_left₀ hn (by positivity) (show (3:ℕ) ≠ 0 by decide)
  have h1 := mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ x+y+z/4 by positivity)
  have h2 := mul_nonneg hz (sq_nonneg (x-y))
  linarith only [up, h, h1, h2]

variable {A B C D E F : ℝ}

private theorem cycle_terms (p : Opp A F) (q : Opp B E) (r : Opp C D) :
    3 ≤ A*C + E*D + F*B := by
  apply three_terms (mul_nonneg p.left r.left) (mul_nonneg q.right r.right)
    (mul_nonneg p.right q.left)
  rw [show A*C*(E*D)*(F*B) = A*F*(B*E)*(C*D) by ring]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p.prod q.prod) r.prod

/-- Orientation 211000. -/
private theorem typeOne (p : Opp A F) (q : Opp B E) (r : Opp C D) :
    (8:ℝ)/3 ≤ C*A + E*A + F*B + F*C := by
  have hC : (1:ℝ)/3 ≤ C := by
    linarith only [r.prod, mul_le_mul_of_nonneg_left r.leR r.left]
  have h := mul_le_mul_of_nonneg_left (two_terms p.left p.right p.prod) r.left
  linarith only [hC, h, cross_terms p q.rev]

/-- Orientation 211020. -/
private theorem typeTwo (p : Opp A F) (q : Opp B E) (r : Opp C D) :
    (8:ℝ)/3 ≤ C*A + C*E + E*D + E*F + F*B + F*C := by
  linarith only [cycle_terms p q r, mul_nonneg r.left q.right, mul_nonneg q.right p.right,
    mul_nonneg p.right r.left]

/-- Orientation 211300. -/
private theorem typeThree (p : Opp A F) (q : Opp B E) (r : Opp C D) :
    (8:ℝ)/3 ≤ A*D + B*D + C*A + D*E + D*F + E*A + F*B + F*C := by
  linarith only [cross_terms p r, cross_terms p q.rev, mul_nonneg p.left r.right,
    mul_nonneg q.left r.right, mul_nonneg r.right q.right, mul_nonneg p.right r.left]

/-- Orientation 211301. -/
private theorem typeFour (p : Opp A F) (q : Opp B E) (r : Opp C D) :
    (8:ℝ)/3 ≤ A*D + B*D + C*A + D*E + E*A + F*E := by
  linarith only [cycle_terms p q.rev r, mul_nonneg p.left r.right,
    mul_nonneg r.right q.right, mul_nonneg q.right p.left]

private def fstPrice (u : Bool) (x : ℝ) : ℝ := if u then 0 else x
private def sndPrice (u : Bool) (x : ℝ) : ℝ := if u then x else 0

private theorem choose_endpoint (x y u v w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : ℝ → ℝ → ℝ) (eq : ∀ a b, f a b = a*u + b*v + w) :
    ∃ t, f (fstPrice t (x+y)) (sndPrice t (x+y)) ≤ f x y := by
  rcases le_total u v with h | h
  · refine ⟨false, ?_⟩
    simp only [eq, fstPrice, sndPrice, Bool.false_eq_true, ite_false]
    linarith only [mul_le_mul_of_nonneg_left h hy]
  · refine ⟨true, ?_⟩
    simp only [eq, fstPrice, sndPrice, ite_true]
    linarith only [mul_le_mul_of_nonneg_left h hx]

set_option maxHeartbeats 8000000 in
private theorem endpoints (p : Opp A F) (q : Opp B E) (r : Opp C D)
    (s t u v w z : Bool) :
    (8:ℝ)/3 ≤ cost (fstPrice s A) (sndPrice s A) (fstPrice t B) (sndPrice t B)
      (fstPrice u C) (sndPrice u C) (fstPrice v D) (sndPrice v D)
      (fstPrice w E) (sndPrice w E) (fstPrice z F) (sndPrice z F) := by
  cases s <;> cases t <;> cases u <;> cases v <;> cases w <;> cases z <;>
    simp [cost, fstPrice, sndPrice]
  · exact (typeOne p q r).trans_eq (by ring)
  · exact (typeOne p r.rev q.rev).trans_eq (by ring)
  · exact (typeTwo q r.rev p.rev).trans_eq (by ring)
  · exact (typeOne r.rev p q.rev).trans_eq (by ring)
  · exact (typeThree p q r).trans_eq (by ring)
  · exact (typeFour q.rev r p.rev).trans_eq (by ring)
  · exact (typeThree r.rev q.rev p).trans_eq (by ring)
  · exact (typeOne r.rev q.rev p).trans_eq (by ring)
  · exact (typeOne q p r).trans_eq (by ring)
  · exact (typeTwo r.rev q p.rev).trans_eq (by ring)
  · exact (typeOne q r.rev p.rev).trans_eq (by ring)
  · exact (typeOne r.rev q p.rev).trans_eq (by ring)
  · exact (typeThree q p r).trans_eq (by ring)
  · exact (typeThree r.rev p.rev q).trans_eq (by ring)
  · exact (typeFour p.rev r q.rev).trans_eq (by ring)
  · exact (typeOne r.rev p.rev q).trans_eq (by ring)
  · exact (typeFour r q.rev p.rev).trans_eq (by ring)
  · exact (typeThree p r.rev q.rev).trans_eq (by ring)
  · exact (typeThree q p.rev r.rev).trans_eq (by ring)
  · exact (typeThree r.rev p q.rev).trans_eq (by ring)
  · exact (typeThree r q.rev p.rev).trans_eq (by ring)
  · exact (typeThree q.rev r p.rev).trans_eq (by ring)
  · exact (typeThree p.rev q r.rev).trans_eq (by ring)
  · exact (typeTwo q.rev p.rev r).trans_eq (by ring)
  · exact (typeOne q r p).trans_eq (by ring)
  · exact (typeThree q r p).trans_eq (by ring)
  · exact (typeOne q p.rev r.rev).trans_eq (by ring)
  · exact (typeFour p.rev q.rev r).trans_eq (by ring)
  · exact (typeTwo r p.rev q.rev).trans_eq (by ring)
  · exact (typeThree p.rev r.rev q).trans_eq (by ring)
  · exact (typeOne p.rev q r.rev).trans_eq (by ring)
  · exact (typeOne p.rev r.rev q).trans_eq (by ring)
  · exact (typeOne p r q).trans_eq (by ring)
  · exact (typeOne p q.rev r.rev).trans_eq (by ring)
  · exact (typeThree p r q).trans_eq (by ring)
  · exact (typeFour q.rev p.rev r).trans_eq (by ring)
  · exact (typeTwo r q.rev p.rev).trans_eq (by ring)
  · exact (typeOne q.rev p r.rev).trans_eq (by ring)
  · exact (typeThree q.rev r.rev p).trans_eq (by ring)
  · exact (typeOne q.rev r.rev p).trans_eq (by ring)
  · exact (typeFour r p.rev q.rev).trans_eq (by ring)
  · exact (typeThree p q.rev r.rev).trans_eq (by ring)
  · exact (typeThree q r.rev p.rev).trans_eq (by ring)
  · exact (typeThree r.rev q p.rev).trans_eq (by ring)
  · exact (typeThree r p.rev q.rev).trans_eq (by ring)
  · exact (typeThree q.rev p r.rev).trans_eq (by ring)
  · exact (typeThree p.rev r q.rev).trans_eq (by ring)
  · exact (typeTwo p.rev q.rev r).trans_eq (by ring)
  · exact (typeOne r p q).trans_eq (by ring)
  · exact (typeTwo q.rev r p.rev).trans_eq (by ring)
  · exact (typeThree r p q).trans_eq (by ring)
  · exact (typeThree q.rev p.rev r).trans_eq (by ring)
  · exact (typeOne r q.rev p.rev).trans_eq (by ring)
  · exact (typeOne q.rev r p.rev).trans_eq (by ring)
  · exact (typeFour p.rev q r.rev).trans_eq (by ring)
  · exact (typeOne q.rev p.rev r).trans_eq (by ring)
  · exact (typeOne r q p).trans_eq (by ring)
  · exact (typeThree r q p).trans_eq (by ring)
  · exact (typeTwo p.rev r q.rev).trans_eq (by ring)
  · exact (typeThree p.rev q.rev r).trans_eq (by ring)
  · exact (typeOne r p.rev q.rev).trans_eq (by ring)
  · exact (typeFour p.rev r.rev q).trans_eq (by ring)
  · exact (typeOne p.rev r q.rev).trans_eq (by ring)
  · exact (typeOne p.rev q.rev r).trans_eq (by ring)

set_option maxHeartbeats 3000000 in
/-- Each block contributes at least eight thirds to the path sum. -/
theorem block_price_algebra (a b c d e f g h i j k l : ℝ)
    (hn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧
       0 ≤ h ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ l)
    (hs : a+b ≤ 3 ∧ c+d ≤ 3 ∧ e+f ≤ 3 ∧ g+h ≤ 3 ∧ i+j ≤ 3 ∧ k+l ≤ 3)
    (ho : 1 ≤ (a+b)*(k+l) ∧ 1 ≤ (c+d)*(i+j) ∧ 1 ≤ (e+f)*(g+h)) :
    (8:ℝ)/3 ≤ a * (d + h) + b * (f + j) + c * (b + h) + d * (e + l) +
      e * (a + j) + f * (c + l) + g * (b + d) + h * (i + k) +
      i * (a + f) + j * (g + k) + k * (c + e) + l * (g + i) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩ := hn
  obtain ⟨sa,sb,sc,sd,se,sf⟩ := hs
  obtain ⟨oa,ob,oc⟩ := ho
  have p : Opp (a+b) (k+l) := ⟨add_nonneg ha hb, add_nonneg hk hl, sa, sf, oa⟩
  have q : Opp (c+d) (i+j) := ⟨add_nonneg hc hd, add_nonneg hi hj, sb, se, ob⟩
  have r : Opp (e+f) (g+h) := ⟨add_nonneg he hf, add_nonneg hg hh, sc, sd, oc⟩
  obtain ⟨s, hs⟩ := choose_endpoint a b (d + h + e + i) (f + j + c + g)
    (cost 0 0 c d e f g h i j k l) ha hb
    (fun x y => cost x y c d e f g h i j k l) (by intro x y; unfold cost; ring)
  let a₁ := fstPrice s (a + b)
  let b₁ := sndPrice s (a + b)
  obtain ⟨t, ht⟩ := choose_endpoint c d (b₁ + h + f + k) (a₁ + e + l + g)
    (cost a₁ b₁ 0 0 e f g h i j k l) hc hd
    (fun x y => cost a₁ b₁ x y e f g h i j k l) (by intro x y; unfold cost; ring)
  let c₁ := fstPrice t (c + d)
  let d₁ := sndPrice t (c + d)
  obtain ⟨u, hu⟩ := choose_endpoint e f (d₁ + a₁ + j + k) (b₁ + c₁ + l + i)
    (cost a₁ b₁ c₁ d₁ 0 0 g h i j k l) he hf
    (fun x y => cost a₁ b₁ c₁ d₁ x y g h i j k l) (by intro x y; unfold cost; ring)
  let e₁ := fstPrice u (e + f)
  let f₁ := sndPrice u (e + f)
  obtain ⟨v, hv⟩ := choose_endpoint g h (b₁ + d₁ + j + l) (a₁ + c₁ + i + k)
    (cost a₁ b₁ c₁ d₁ e₁ f₁ 0 0 i j k l) hg hh
    (fun x y => cost a₁ b₁ c₁ d₁ e₁ f₁ x y i j k l) (by intro x y; unfold cost; ring)
  let g₁ := fstPrice v (g + h)
  let h₁ := sndPrice v (g + h)
  obtain ⟨w, hw⟩ := choose_endpoint i j (h₁ + a₁ + f₁ + l) (b₁ + e₁ + g₁ + k)
    (cost a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ 0 0 k l) hi hj
    (fun x y => cost a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ x y k l) (by intro x y; unfold cost; ring)
  let i₁ := fstPrice w (i + j)
  let j₁ := sndPrice w (i + j)
  obtain ⟨z, hz⟩ := choose_endpoint k l (h₁ + j₁ + c₁ + e₁) (d₁ + f₁ + g₁ + i₁)
    (cost a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ i₁ j₁ 0 0) hk hl
    (fun x y => cost a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ i₁ j₁ x y) (by intro x y; unfold cost; ring)
  exact (endpoints p q r s t u v w z).trans
    (hz.trans (hw.trans (hv.trans (hu.trans (ht.trans hs)))))

end DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.Sunflower
