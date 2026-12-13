import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.LongPoly

/-!
# A slope bound that retains the whole initial one-run

Write Q=R+1 and G for the number of earlier zeros. The prefix mass at each
zero is at least tri (R-q). Summing that part of the slope as well as the
constant part gives the bound needed when the initial run is long.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def longSlope (Q q K H G : ℚ) : ℚ :=
  let j := H-K
  (Q-K-1)*(Q-K)/((K-1)*(H-1)*H) + 2*j*G/(q*Q*H) +
    (Q-q-1)*(Q-q)*(G/((q-1)*(Q-1)*(H-1))-G/(q*Q*H)) -
    j*(Q-q+1)/(q*Q*(Q+1))

private def bank (q A j y : ℚ) : ℚ :=
  A * (1 / ((q-1)*(y-1)) - 1 / (q*y)) + 2*j / (q*y)

private def coef (r y : ℚ) : ℚ :=
  1 / (r*(r-1)*(y-1)*y) + 2 / (r*(y-1)*y*(y+1))

private theorem coef_eq (q y : ℚ) (hq : 1 < q) (hy : 1 < y) :
    1 / ((q-1)*(y-1)*y) - 1 / (q*y*(y+1)) = coef q y := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  unfold coef
  field_simp
  ring

private theorem bank_step (q A j y : ℚ) (hq : 1 < q) (hy : 1 < y) :
    bank q A j y - bank q A j (y+1) = A * coef q y + 2*j/(q*y*(y+1)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y-1 := by linarith
  unfold bank
  rw [add_sub_cancel_right, ← coef_eq q y hq hy]
  field_simp
  ring

private theorem step_bound (q A j : ℚ) (g : Gap)
    (hA : 0 ≤ A) (hj : 0 < j) (hp : A ≤ 2*g.p)
    (hr : 1 < g.r) (hu : g.r ≤ q) (hy : 1 < g.h) :
    bank q A j g.h - bank q A j (g.h+1) ≤ correctionSlope j g := by
  have hr0 : 0 < g.r := by linarith
  have hr1 : 0 < g.r-1 := by linarith
  have hy0 : 0 < g.h := by linarith
  have hy1 : 0 < g.h-1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hp0 : 0 ≤ g.p := by linarith
  unfold correctionSlope
  rw [bank_step q A j g.h (by linarith) hy, coef_eq _ _ hr hy]
  unfold coef
  gcongr

private theorem sum_bound (q A j Q : ℚ) (gs : List Gap)
    (hA : 0 ≤ A) (hj : 0 < j) (hQ : 1 < Q)
    (hg : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      A ≤ 2*g.p ∧ 1 < g.r ∧ g.r ≤ q ∧ g.h = Q+n) :
    bank q A j Q - bank q A j (Q+gs.length) ≤
      (gs.map (correctionSlope j)).sum := by
  induction gs generalizing Q with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hp,hr,hu,hh⟩ := hg 0 g (by simp)
    simp only [Nat.cast_zero, add_zero] at hh
    have hc := step_bound q A j g hA hj hp hr hu (by linarith)
    rw [hh] at hc
    have hi := ih (Q+1) (by linarith) (by
      intro n a ha
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hg (n+1) a (by simpa using ha)
      refine ⟨h₁,h₂,h₃,?_⟩
      push_cast at h₄
      linarith)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show Q + ((gs.length : ℚ) + 1) = Q + 1 + gs.length by ring]
    linarith only [hc,hi]

private theorem bank_eq (q A j Q H : ℚ) (hq : 1 < q) (hQ : 1 < Q) (hH : 1 < H) :
    bank q A j Q - bank q A j H =
      2*j*(H-Q)/(q*Q*H) + A*((H-Q)/((q-1)*(Q-1)*(H-1))-(H-Q)/(q*Q*H)) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hH0 : 0 < H := by linarith
  have hH1 : 0 < H-1 := by linarith
  unfold bank
  field_simp
  ring

theorem long_slope_lower (R q K j P S : ℚ) (gs : List Gap)
    (hs : GeneralShape R q K j P S gs) :
    longSlope (R+1) q K (j+K) gs.length ≤ j*pairSlope R q K j P gs := by
  have hK := hs.hK
  have hq := hs.hq
  have hR := hs.hR
  have hj := hs.hj
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hq0 : 1 < q := by linarith
  have hR0 : 1 < R+1 := by linarith
  have hh : 1 < j+K := by linarith
  have hj0 : 0 < j := by linarith
  have ha : 0 < R+1-q-1 := by linarith
  have ha' : 0 < R+1-q := by linarith
  have hA : 0 ≤ (R+1-q-1)*(R+1-q) := by positivity
  have ht := sum_bound q _ j (R+1) gs hA hj0 hR0 (by
    intro n g hg
    have he := hs.earlier n g hg
    refine ⟨?_, by linarith [he.low], he.high, he.height⟩
    have hlo := he.massLow
    have hb : 0 < R+1-g.r-1 := by linarith [he.high]
    have hc : (R+1-q-1)*(R+1-q) ≤ (R+1-g.r-1)*(R+1-g.r) := by
      have := he.high
      gcongr
    unfold tri at hlo
    linarith)
  rw [← hj, bank_eq _ _ _ _ _ hq0 hR0 hh,
    show j+K-(R+1) = (gs.length : ℚ) by linarith] at ht
  have hc : (R+1-K-1)*(R+1-K)/((K-1)*(j+K-1)*(j+K)) ≤
      2*P/((K-1)*(j+K-1)*(j+K)) := by
    have hk1 : 0 < K-1 := by linarith
    have hh1 : 0 < j+K-1 := by linarith
    have hh0 : 0 < j+K := by linarith
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hp := hs.hP
    unfold tri at hp
    linarith
  dsimp only [longSlope, pairSlope]
  rw [add_sub_cancel_right, mul_sub j, mul_div_cancel₀ _ hj0.ne',
    show R+1-q+1 = R-q+2 by ring, show R+1+1 = R+2 by ring]
  linear_combination hc + ht

theorem long_slope_estimate (Q q K G : ℚ)
    (hK : 2 ≤ K) (hk : K ≤ q) (hq : q ≤ 2*K-2) (hQ : 3*q+1 ≤ Q) (hG : 1 ≤ G) :
    Q*(q-K+G+1/2)/(2*q^2*(Q+G)) ≤ longSlope Q q K (Q+G) G := by
  have hn := long_poly_pos (K-2-(q-K)) (q-K) (Q-(3*q+1)) (G-1)
    (by linarith) (by linarith) (by linarith) (by linarith)
  dsimp only at hn
  rw [show K-2-(q-K)+(q-K)+2 = K by ring, show K+(q-K)=q by ring,
    show 3*q+1+(Q-(3*q+1))=Q by ring, sub_add_cancel] at hn
  have hk0 : 0 < K-1 := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hH0 : 0 < Q+G := by linarith
  have hH1 : 0 < Q+G-1 := by linarith
  have he :
      longPoly Q q K G =
      (longSlope Q q K (Q+G) G - Q*(q-K+G+1/2)/(2*q^2*(Q+G))) *
        (4*q^2*(Q+G)*((K-1)*(Q+G-1)*(Q+G)*q*Q*(q-1)*(Q-1)*(Q+1))) := by
    dsimp only [longPoly, longSlope]
    field_simp
    ring
  rw [he] at hn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hn (by positivity))

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
