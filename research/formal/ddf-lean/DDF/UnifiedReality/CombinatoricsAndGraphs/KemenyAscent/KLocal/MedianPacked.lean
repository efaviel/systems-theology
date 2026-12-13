import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianAscent
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianTransfer

/-!
# Keeping the first two zero-position corrections

The packed sum for the median starts with a fixed gap of rank q. Its
second gap has an integer rank r between K and q, which fixes its prefix
mass. Each remaining gap satisfies the four-fifths charge bound.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 6000000

private theorem charge_sum (Q H K C y M : ℚ) (gs : List Gap)
    (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hg : ∀ (n : ℕ) (g : Gap), gs[n]? = some g →
      g.h = y+n ∧ missing g = M + ((gs.take n).map gapPos).sum ∧
      1 < g.h ∧ g.r*(g.h-Q) ≤ excess Q g.h (missing g)) :
    account Q H K C (y+gs.length) (M+(gs.map gapPos).sum) - account Q H K C y M ≤
      (gs.map (charge Q H K C)).sum := by
  induction gs generalizing y M with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hy,hm,h1,he⟩ := hg 0 g (by simp)
    simp only [List.take_zero,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero] at hy hm
    have hs := account_le Q H K C g hC hH h1 he
    rw [hy,hm] at hs
    have ht := ih (y+1) (M+gapPos g) (by
      intro n a ha
      obtain ⟨h₂,h₃,h₄⟩ := hg (n+1) a (by simpa using ha)
      rw [Nat.cast_add,Nat.cast_one] at h₂
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons] at h₃
      exact ⟨by linarith,by linarith,h₄⟩)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [show y+((gs.length : ℚ)+1) = y+1+gs.length by ring, ← add_assoc M]
    linarith only [hs,ht]

private theorem sum_compare (f a : Gap → ℚ) (gs : List Gap)
    (hf : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → a g ≤ f g) :
    (gs.map a).sum ≤ (gs.map f).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    exact add_le_add (hf 0 g (by simp)) (ih (fun n z hz => hf (n+1) z (by simpa using hz)))

private theorem packed_charges (R q K j P S : ℚ) (gs : List Gap)
    (hs : Admissible R q K j P S gs) :
    let Q := R+1
    let H := j+K
    let C := strongRate R q j
    let M := (gs.map gapPos).sum
    let S₀ := tri (H-1)-M
    j*(3/2-K/(H*(H-1))) + C*(S₀-tri R) ≤
      Q/2+zeroTerm (S₀-j) P (K-1) (H-1)+(gs.map (charge Q H K C)).sum := by
  have hK := hs.hK
  have hq : K ≤ q := by rcases hs.hq with h|h <;> linarith
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hR := hs.hR
  have hd := hs.hj
  have hj : 0 < j := by linarith
  have hH : 1 < j+K := by linarith
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  set C := strongRate R q j
  have hC : 0 ≤ C := by dsimp only [C,strongRate]; positivity
  have hl := charge_sum (R+1) (j+K) K C (R+1) 0 gs (by linarith) hC (by
    intro n g hn
    have h := hs.earlier n g hn
    have hy : 1 < g.h := by rw [h.height]; linarith [Nat.cast_nonneg (α := ℚ) n]
    exact ⟨h.height,by simpa using h.prev,hy,h.excessLow⟩)
  rw [← hd, zero_add, show account (R+1) (j+K) K C (R+1) 0 = 0 by simp [account,excess],
    sub_zero] at hl
  have hi := packed_identity (R+1) (j+K) K C ((gs.map gapPos).sum) hH (by linarith)
  dsimp only at hi ⊢
  rw [add_sub_cancel_right,← hs.hpref] at hi
  dsimp only [excess] at hi
  rw [add_sub_cancel_right] at hi
  change _ + C*_ ≤ _
  linarith only [hl,hi]

theorem packed_first_two (R q K j P S U : ℚ) (r : ℕ) (gs : List Gap)
    (hs : Admissible R q K j P S gs) (hu : R ≤ 3*q)
    (hU : tri R+U = tri (j+K-1)-(gs.map gapPos).sum)
    (hvol : q+(r : ℚ)+K*((gs.length : ℚ)-2) ≤ U)
    (hgs : ∃ rest, gs = medFirst R q :: medNext R q r :: rest) :
    medMain R q K gs.length U + max (medSecond R q K gs.length r) 0 ≤
      j*pairTest R q K j P (tri R+U) gs := by
  have hK := hs.hK
  have hq : K ≤ q := by rcases hs.hq with h|h <;> linarith
  have hR := hs.hR
  have hG : (1 : ℚ) ≤ gs.length := by exact_mod_cast hs.hpos
  have hj := hs.hj
  have hj0 : 0 < j := by linarith
  have hq0 : 0 < q := by linarith
  have hR0 : 0 < R := by linarith
  let C := strongRate R q j
  let S₀ := tri R+U
  let corr := gapCorrection S₀ j
  let fee := charge (R+1) (j+K) K C
  have hall : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → fee g ≤ corr g := by
    intro n g hn
    have h := hs.earlier n g hn
    have hy : R+1 ≤ g.h := by rw [h.height]; simp
    apply gap_charge_of_trials trials_verified R q K j _ g hK hs.hq h.low h.high
      hR hu hy h.before h.massLow h.massHigh
    dsimp only [S₀]
    rw [hU]
    exact h.packedLow
  obtain ⟨rest,hgs⟩ := hgs
  have hr := hs.earlier 1 (medNext R q r) (by simp [hgs])
  have hrK : K ≤ (r : ℚ) := hr.low
  have hrq : (r : ℚ) ≤ q := hr.high
  have hrR : 0 < R-(r : ℚ) := by linarith
  have hc := gap_slope_nonneg j (medNext R q r) hj0 (by
    dsimp only [medNext,tri]
    nlinarith [mul_nonneg hrR.le (show 0 ≤ R-(r : ℚ)+1 by linarith)]) (by
    dsimp only [medNext]; linarith) (by dsimp only [medNext]; linarith)
  have hdiff := correction_affine (tri R+q+(r : ℚ)+K*((gs.length : ℚ)-2)) j
    (U-(q+(r : ℚ)+K*((gs.length : ℚ)-2))) (medNext R q r)
  rw [show tri R+q+(r : ℚ)+K*((gs.length : ℚ)-2)+(U-(q+(r : ℚ)+K*((gs.length : ℚ)-2))) =
      tri R+U by ring] at hdiff
  have hnext : max (medSecond R q K gs.length r) 0 ≤
      corr (medNext R q r)-fee (medNext R q r) := by
    apply max_le
    · dsimp only [medSecond]
      rw [← hj,add_sub_cancel_right]
      dsimp only [corr,fee,S₀,C]
      linarith only [hdiff, mul_nonneg (sub_nonneg.mpr hvol) hc]
    · exact sub_nonneg.mpr (hall 1 _ (by simp [hgs]))
  have hsum : (gs.map fee).sum + (corr (medFirst R q)-fee (medFirst R q)) +
      max (medSecond R q K gs.length r) 0 ≤ (gs.map corr).sum := by
    have hrest := sum_compare corr fee rest (by
      intro n g hn
      apply hall (n+2) g
      simpa [hgs] using hn)
    rw [hgs] at hnext ⊢
    simp only [List.map_cons, List.sum_cons]
    linear_combination hnext + hrest
  have hb := packed_charges R q K j P S gs hs
  dsimp only at hb
  rw [← hU] at hb
  change _ ≤ _+(gs.map fee).sum at hb
  have hscale : strongRate R q j*U - j*firstThreshold R q (tri R+U) + 3/2*j =
      medCredit R q K gs.length*U-j*(R+q+2)/((R+1)*(R+2)) := by
    dsimp only [strongRate,firstThreshold,medCredit]
    rw [← hj,add_sub_cancel_right,add_sub_cancel_left]
    field_simp
    ring
  dsimp only [medMain, pairTest, deleteThreshold]
  rw [← hj,add_sub_cancel_right,mul_sub j, mul_div_cancel₀ _ hj0.ne']
  dsimp only [fee,corr,S₀,C] at hsum
  dsimp only [fee,C] at hb
  linear_combination hb + hsum - hscale

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
