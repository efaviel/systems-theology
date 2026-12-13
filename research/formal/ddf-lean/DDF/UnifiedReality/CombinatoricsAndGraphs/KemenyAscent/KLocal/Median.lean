import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.ZeroPositions

/-!
# Quantitative separation of the median deletion and first insertion slopes

For q remaining ones at the first gap, choose the upper median of the q-1
nonterminal ones. The number K remaining at that bit satisfies
2(K-1) ≤ q ≤ 2K-1. The derivative of the paired test in the sum S of all
one positions is at least 1 / (16q(R+1)). All calculations are rational.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Threshold from the first possible insertion with R total ones and q to its right. -/
def firstThreshold (R q S : ℚ) : ℚ :=
  3 / 2 + (R + q + 2 + (S - tri R) * (R - q + 2) / q) / ((R+1)*(R+2))

/-- Threshold from deleting the one at j, with K remaining including this one. -/
def deleteThreshold (R K j P S : ℚ) (gaps : List Gap) : ℚ :=
  ((R + 1) / 2 + zeroTerm (S-j) P (K-1) (j+K-1) +
    (gaps.map (gapCorrection S j)).sum) / j

def pairTest (R q K j P S : ℚ) (gaps : List Gap) : ℚ :=
  deleteThreshold R K j P S gaps - firstThreshold R q S

def pairSlope (R q K j P : ℚ) (gaps : List Gap) : ℚ :=
  (2 * P / ((K-1)*(j+K-1)*(j+K)) + (gaps.map (correctionSlope j)).sum) / j -
    (R - q + 2) / (q*(R+1)*(R+2))

private theorem map_affine (S j d : ℚ) (gaps : List Gap) :
    (gaps.map (gapCorrection (S+d) j)).sum - (gaps.map (gapCorrection S j)).sum =
      d * (gaps.map (correctionSlope j)).sum := by
  induction gaps with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination correction_affine S j d g + ih

theorem pair_affine (R q K j P S d : ℚ) (gaps : List Gap) :
    pairTest R q K j P (S+d) gaps - pairTest R q K j P S gaps =
      d * pairSlope R q K j P gaps := by
  have eq := map_affine S j d gaps

  unfold pairTest pairSlope deleteThreshold firstThreshold zeroTerm
  rw [sub_eq_iff_eq_add.mp eq, sub_add_cancel]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem correction_lower (j q : ℚ) (g : Gap)
    (hj : 0 < j) (hp : 0 ≤ g.p) (hr : 1 < g.r) (hu : g.r ≤ q) (hh : 1 < g.h) :
    2 * j / (q * g.h * (g.h + 1)) ≤ correctionSlope j g := by
  have hr0 : 0 < g.r := by linarith
  have hh0 : 0 < g.h := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hh1 : 0 < g.h-1 := by linarith
  have h : 1 / (g.r * g.h * (g.h + 1)) ≤ 1 / ((g.r-1) * (g.h-1) * g.h) := by
    gcongr <;> linarith
  apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  gcongr

theorem slope_sum_lower (Q q j : ℚ) (gaps : List Gap)
    (hQ : 1 < Q) (hq : 0 < q) (hj : 0 < j)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = Q + n) :
    2 * j * gaps.length / (q * Q * (Q + gaps.length)) ≤
      (gaps.map (correctionSlope j)).sum := by
  induction gaps generalizing Q with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hp,hr,hu,hh⟩ := hg 0 g (by simp)
    simp only [Nat.cast_zero, add_zero] at hh
    have hc := correction_lower j q g hj hp hr hu (by linarith)
    rw [hh] at hc
    have hi := ih (Q+1) (by linarith) (by
      intro n a ha
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hg (n+1) a (by simpa using ha)
      refine ⟨h₁,h₂,h₃,?_⟩
      push_cast at h₄
      linarith)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine le_trans (le_of_eq ?_) (add_le_add hc hi)
    have hQ0 : 0 < Q := by linarith
    rw [show Q + ((gs.length : ℚ) + 1) = Q + 1 + gs.length by ring]
    field_simp
    ring

/-- Nonnegative polynomial certificate for the denominator-cleared slope.
The variables r, c and b are K-2, R-2K+1 and the number of earlier zeros minus one. -/
private theorem coefficient_bound (r c b : ℚ) (hr : 0 ≤ r) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    let t := r + 1 + c
    let R := t + r + 2
    let G := b + 1
    let h := R + 1 + G
    1/16 ≤ 2*G/h + 2*(R+1)*t*(t+1)/(h*(h-1)*(t+1+G)) - (c+3)/(R+2) := by
  dsimp only
  have h₁ : 0 < r + 1 + c + r + 2 + 1 + (b + 1) - 1 := by linarith
  field_simp
  have hpos :
      0 ≤ 2 * (5*c*b - (5*c^2 + 5*c*r + 30*c + 6))^2 +
        b^3 * (75*c + 310*r + 535) +
        b^2 * (15*c^2 + 665*c*r + 1065*c + 910*r^2 + 3515*r + 3220) +
        b * (5*c^3 + 20*c^2*r + 5*c^2 + 500*c*r^2 + 1155*c*r + 5*c +
          560*r^3 + 3250*r^2 + 5675*r + 2745) +
        25*c^4 + 425*c^3*r + 195*c^3 + 1300*c^2*r^2 + 3600*c^2*r +
        665*c^2 + 1500*c*r^3 + 7260*c*r^2 + 9665*c*r + 1725*c +
        600*r^4 + 4080*r^3 + 9230*r^2 + 6990*r + 28 := by positivity
  linear_combination hpos / 5



private theorem slope_core (L R q K j P : ℚ) (gaps : List Gap)
    (hK : 2 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j+K = R+1+gaps.length)
    (hP : tri (R-K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n) :
    L ≤ 2*gaps.length/(j+K) +
      2*(R+1)*(R-K)*(R-K+1)/((j+K)*(j+K-1)*j) - (R-2*K+1+3)/(R+2) →
    L/(q*(R+1)) ≤ pairSlope R q K j P gaps := by
  intro hb
  set G : ℚ := (gaps.length : ℚ)
  have hG : 1 ≤ G := by dsimp only [G]; exact_mod_cast hpos
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  have hk1 : 0 < K - 1 := by linarith
  have hj0 : 0 < j := by linarith
  have ht : 0 < R - K := by linarith
  have hu : 0 < j+K-1 := by linarith
  have hh : 0 < j+K := by linarith
  have hs := slope_sum_lower (R+1) q j gaps (by linarith) hq0 hj0 hg
  change 2*j*G/(q*(R+1)*(R+1+G)) ≤ _ at hs
  rw [← hj] at hs
  have hp :
      2*(R+1)*(R-K)*(R-K+1)/((j+K)*(j+K-1)*j)
        ≤ q*(R+1)*(2*P/((K-1)*(j+K-1)*(j+K)))/j := by
    have hpp : (K-1)*((R-K)*(R-K+1)) ≤ q*P := by
      unfold tri at hP
      have H := mul_le_mul_of_nonneg_left hP hq0.le
      have M := mul_le_mul_of_nonneg_right hq (show 0 ≤ (R-K)*(R-K+1) by positivity)
      linarith
    field_simp
    linarith only [hpp]
  have hsub : (R-q+2)/(R+2) ≤ (R-2*K+1+3)/(R+2) := by
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ q*(R+1)/j by positivity)
  rw [show q*(R+1)/j*(2*j*G/(q*(R+1)*(j+K))) = 2*G/(j+K) by field_simp] at hs'
  apply le_of_mul_le_mul_left _ (show 0 < q*(R+1) by positivity)
  unfold pairSlope
  rw [show q*(R+1)*(L/(q*(R+1))) = L by field_simp]
  rw [mul_sub, show q*(R+1)*((R-q+2)/(q*(R+1)*(R+2))) = (R-q+2)/(R+2) by field_simp]
  linear_combination hb + hp + hsub + hs'

/-- The median rank is characterized by K ≥ 2 and 2(K−1) ≤ q ≤ 2K−1.
Only the lower of the two inequalities is needed. -/
theorem median_slope (R q K j P : ℚ) (gaps : List Gap)
    (hK : 2 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j+K = R+1+gaps.length)
    (hP : tri (R-K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n) :
    1/(16*q*(R+1)) ≤ pairSlope R q K j P gaps := by
  rw [show 1/(16*q*(R+1)) = (1/16)/(q*(R+1)) by simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply slope_core _ _ _ _ _ _ _ hK hq hR hpos hj hP hg
  set G : ℚ := (gaps.length : ℚ)
  have hG : 1 ≤ G := by dsimp only [G]; exact_mod_cast hpos
  have hb := coefficient_bound (K-2) (R-2*K+1) (G-1)
    (by linarith) (by linarith) (by linarith)
  dsimp only at hb
  rw [show K-2+1+(R-2*K+1) = R-K by ring,
      show R-K+(K-2)+2 = R by ring, sub_add_cancel, ← hj,
      show R-K+1+G = j by linarith] at hb
  exact hb

/-- Strict ascent of the paired test under an increase of the suffix sum,
with no hypothesis on how that increase is distributed in the suffix. -/
theorem median_gain (R q K j P S d : ℚ) (gaps : List Gap)
    (hK : 2 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j+K = R+1+gaps.length)
    (hP : tri (R-K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n) (hd : 0 ≤ d) :
    pairTest R q K j P S gaps + d / (16*q*(R+1)) ≤ pairTest R q K j P (S+d) gaps := by
  have he := pair_affine R q K j P S d gaps
  have hm := median_slope R q K j P gaps hK hq hR hpos hj hP hg
  linear_combination mul_le_mul_of_nonneg_left hm hd - he

/-- The numerator after multiplication by the positive denominator in the
quarter bound, in the region c ≤ b. -/
private theorem quarter_case₁ (r c x : ℚ) (hr : 0 ≤ r) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    let t := r + 2 + c
    let R := t + r + 3
    let G := c+x+1
    let h := R+1+G
    1/4 ≤ 2*G/h + 2*(R+1)*t*(t+1)/(h*(h-1)*(t+1+G)) - (c+3)/(R+2) := by
  dsimp only
  have h₁ : 0 < r+2+c+r+3+1+(c+x+1)-1 := by linarith
  field_simp
  have hn :
      0 ≤ 44*c^3*r + 68*c^3 + 96*c^2*r^2 + 430*c^2*r + 368*c^2 +
          76*c*r^3 + 554*c*r^2 + 1164*c*r + 548*c + 24*r^4 + 240*r^3 +
          814*r^2 + 986*r + x^3*(3*c + 14*r + 37) +
          x^2*(10*c^2 + 67*c*r + 169*c + 38*r^2 + 215*r + 293) +
          x*(4*c^3 + 76*c^2*r + 152*c^2 + 80*c*r^2 + 393*c*r + 414*c +
             16*r^3 + 122*r^2 + 263*r + 118) + 168 := by positivity
  linear_combination hn

private theorem quarter_case₂ (r b x : ℚ) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hu : x ≤ 6*r+15) :
    let c := b+x
    let t := r + 2 + c
    let R := t + r + 3
    let G := b+1
    let h := R+1+G
    1/4 ≤ 2*G/h + 2*(R+1)*t*(t+1)/(h*(h-1)*(t+1+G)) - (c+3)/(R+2) := by
  dsimp only
  have h₁ : 0 < r+2+(b+x)+r+3+1+(b+1)-1 := by linarith
  field_simp
  have h₃ : 0 ≤ 44*r - 4*x + 68 := by linarith
  have h₂ : 0 ≤ 56*r - 2*x + 52 := by linarith
  have hn :
      0 ≤ b^3*(44*r - 4*x + 68) +
        b^2*(96*r^2 + (56*r - 2*x + 52)*x + 430*r + 368) +
        b*(76*r^3 + 112*r^2*x + 554*r^2 + 47*r*x^2 + 467*r*x + 1164*r +
          5*x^3 + 69*x^2 + 322*x + 548) + 24*r^4 + 60*r^3*x + 240*r^3 +
        54*r^2*x^2 + 432*r^2*x + 814*r^2 + 21*r*x^3 + 252*r*x^2 +
        901*r*x + 986*r + 3*x^4 + 48*x^3 + 247*x^2 + 430*x + 168 := by positivity
  linear_combination hn

private theorem quarter_bound (r c b : ℚ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hu : c ≤ 6*r+15) :
    let t := r+2+c
    let R := t+r+3
    let G := b+1
    let h := R+1+G
    1/4 ≤ 2*G/h + 2*(R+1)*t*(t+1)/(h*(h-1)*(t+1+G)) - (c+3)/(R+2) := by
  rcases le_total c b with h|h
  · simpa only [show c+(b-c)=b by ring] using quarter_case₁ r c (b-c) hr hc (by linarith)
  · simpa only [show b+(c-b)=c by ring] using quarter_case₂ r b (c-b) hr hb
      (by linarith) (by linarith)

theorem median_slope_quarter (R q K j P : ℚ) (gaps : List Gap)
    (hK : 3 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j+K = R+1+gaps.length)
    (hP : tri (R-K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n) (hqU : q ≤ 2*K-1) (hRu : R ≤ 4*q) :
    1/(4*q*(R+1)) ≤ pairSlope R q K j P gaps := by
  rw [show 1/(4*q*(R+1)) = (1/4)/(q*(R+1)) by simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  apply slope_core _ _ _ _ _ _ _ (by linarith) hq hR hpos hj hP hg
  set G : ℚ := (gaps.length : ℚ)
  have hG : 1 ≤ G := by dsimp only [G]; exact_mod_cast hpos
  have hb := quarter_bound (K-3) (R-2*K+1) (G-1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at hb
  rw [show K-3+2+(R-2*K+1) = R-K by ring,
      show R-K+(K-3)+3 = R by ring, sub_add_cancel, ← hj,
      show R-K+1+G = j by linarith] at hb
  exact hb

theorem median_gain_quarter (R q K j P S d : ℚ) (gaps : List Gap)
    (hK : 3 ≤ K) (hq : 2*(K-1) ≤ q) (hR : q+1 ≤ R)
    (hpos : 1 ≤ gaps.length) (hj : j+K = R+1+gaps.length)
    (hP : tri (R-K) ≤ P)
    (hg : ∀ (n : ℕ) (g : Gap), gaps[n]? = some g →
      0 ≤ g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = R+1+n) (hd : 0 ≤ d)
    (hqU : q ≤ 2*K-1) (hRu : R ≤ 4*q) :
    pairTest R q K j P S gaps + d / (4*q*(R+1)) ≤ pairTest R q K j P (S+d) gaps := by
  have he := pair_affine R q K j P S d gaps
  have hm := median_slope_quarter R q K j P gaps hK hq hR hpos hj hP hg hqU hRu
  linear_combination mul_le_mul_of_nonneg_left hm hd - he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal




