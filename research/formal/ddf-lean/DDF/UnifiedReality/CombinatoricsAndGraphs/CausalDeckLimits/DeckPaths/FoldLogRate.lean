import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck
import Mathlib.Data.Nat.Log

/-! The explicit arm sizes give a logarithmic bound on the excess over the deck size. -/

namespace DeckPaths.Fold

open DeckParity

private theorem fourth_power_le_two_pow {n : ℕ} (hn : 32 ≤ n) : (n+1)^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_succ 2 (32+z)]
    calc
      (32+z+1+1)^4 ≤ 2*(32+z+1)^4 := by
        nlinarith only [Nat.zero_le z, Nat.zero_le (z^2), Nat.zero_le (z^3), Nat.zero_le (z^4)]
      _ ≤ _ := by omega

private theorem gap_bound {n t k : ℕ} (ht : 4 ≤ t) (h : n ≤ orderSize t (k/(t-1)+1)) :
    n-k ≤ k/(t-1) + (t+2)^2*2^t := by
  let d := t-1
  let q := k/d
  have hd : t = d+1 := by dsimp [d]; omega
  have hq : d*q ≤ k := Nat.mul_div_le k d
  have he : t*(q+1) = d*q+q+t := by rw [hd]; ring
  have hbin : t*(t-1)/2 ≤ t*t :=
    (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left t (Nat.sub_le t 1))
  have hpoly : t+t*t ≤ (t+t*t)*2^t :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hc : (t+2)*2^t+t+t*(t-1)/2 ≤ (t+2)^2*2^t := by
    nlinarith only [hpoly,hbin,Nat.zero_le (t * 2^t),Nat.zero_le (2^t)]
  change n ≤ (t+2)*2^t+t*(q+1)+t*(t-1)/2-1 at h
  have hh := h.trans (Nat.sub_le _ _)
  rw [he] at hh
  have hs : n ≤ k + (q + (t+2)^2*2^t) := by
    calc
      _ ≤ (t+2)*2^t+(d*q+q+t)+t*(t-1)/2 := hh
      _ = (d*q+q) + ((t+2)*2^t+t+t*(t-1)/2) := by ac_rfl
      _ ≤ (k+q) + (t+2)^2*2^t := Nat.add_le_add (Nat.add_le_add_right hq q) hc
      _ = _ := Nat.add_assoc _ _ _
  exact Nat.sub_le_iff_le_add'.2 hs

/-- For every positive integer precision, the binary logarithm times the relative excess
is eventually at most one plus the reciprocal of that precision. -/
theorem log_rate_of_uniform_sizes (f : ℕ → ℕ)
    (sizes : ∀ t k : ℕ, 4 ≤ t → t-1 ≤ k → f k ≤ orderSize t (k/(t-1)+1))
    (m : ℕ) : ∃ K : ℕ, ∀ k ≥ K, m * Nat.log 2 k * (f k-k) ≤ (m+1)*k := by
  let p := 4*m+4
  let B := 2*m*(p+1)*(p+3)^2
  let Q := 32+p+2*B
  refine ⟨2^((p+1)*Q),?_⟩
  intro k hk
  have hk₀ : k ≠ 0 := Nat.ne_of_gt ((by positivity : 0 < 2^((p+1)*Q)).trans_le hk)
  let u := Nat.log 2 k
  let q := u/(p+1)
  let t := p*q+1
  have hd : t-1 = p*q := by simp [t]
  have log_low : (p+1)*Q ≤ u := Nat.le_log_of_pow_le (by decide : 1 < 2) hk
  have hQ : Q ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos p)).mpr (by
    simpa only [Nat.mul_comm] using log_low)
  have q_large : 32 ≤ q := by dsimp [Q] at hQ; omega
  have p_large : p+1 ≤ q := by dsimp [Q] at hQ; omega
  have B_small : 2*B ≤ q+1 := by dsimp [Q] at hQ; omega
  have u_low : (p+1)*q ≤ u := Nat.mul_div_le u (p+1)
  have u_high : u ≤ (p+1)*(q+1) := by
    calc
      u = (p+1)*q + u%(p+1) := (Nat.div_add_mod u (p+1)).symm
      _ ≤ (p+1)*q + (p+1) := Nat.add_le_add_left (Nat.mod_lt u (Nat.succ_pos p)).le _
      _ = _ := by rw [Nat.mul_add,Nat.mul_one]
  have hplen : p*q ≤ u := by nlinarith only [u_low,Nat.zero_le q]
  have hp : 4 ≤ p := by dsimp [p]; omega
  have hpos : 4 ≤ t := by
    dsimp only [t]
    nlinarith only [Nat.mul_le_mul hp q_large]
  have gap := gap_bound hpos (sizes t k hpos (by
    rw [hd]
    exact hplen.trans (Nat.log_le_self 2 k)))
  rw [hd] at gap
  have m_bound : 2*m*u ≤ (2*m+1)*(p*q) := by
    calc
      2*m*u ≤ 2*m*((p+1)*(q+1)) := Nat.mul_le_mul_left _ u_high
      _ ≤ _ := by
        have hm := Nat.mul_le_mul_left (2*m) p_large
        dsimp only [p] at hm ⊢
        nlinarith only [hm,Nat.zero_le q]
  have arm : 2*m*u*(k/(p*q)) ≤ (2*m+1)*k := by
    calc
      _ ≤ ((2*m+1)*(p*q))*(k/(p*q)) := Nat.mul_le_mul_right _ m_bound
      _ = (2*m+1)*((p*q)*(k/(p*q))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le k _)
  have label : t+2 ≤ (p+3)*(q+1) := by
    dsimp only [t]
    nlinarith only [Nat.zero_le p,Nat.zero_le q]
  have coeff : 2*m*u*(t+2)^2 ≤ B*(q+1)^3 := by
    calc
      _ ≤ 2*m*((p+1)*(q+1))*((p+3)*(q+1))^2 := by gcongr
      _ = B*(q+1)^3 := by dsimp only [B]; ring
  have envelope : 2*(B*(q+1)^3) ≤ 2^q := by
    calc
      _ = (2*B)*(q+1)^3 := by ring
      _ ≤ (q+1)*(q+1)^3 := Nat.mul_le_mul_right _ B_small
      _ = (q+1)^4 := by ring
      _ ≤ _ := fourth_power_le_two_pow q_large
  have core : 2*m*u*((t+2)^2*2^t) ≤ k := by
    calc
      _ = (2*m*u*(t+2)^2)*2^t := by ring
      _ ≤ (B*(q+1)^3)*2^t := Nat.mul_le_mul_right _ coeff
      _ = 2^(p*q)*(2*(B*(q+1)^3)) := by dsimp only [t]; rw [pow_succ]; ring
      _ ≤ 2^(p*q)*2^q := Nat.mul_le_mul_left _ envelope
      _ = 2^(p*q+q) := (pow_add _ _ _).symm
      _ ≤ 2^u := Nat.pow_le_pow_right (by decide) (by nlinarith only [u_low])
      _ ≤ k := Nat.pow_log_le_self 2 hk₀
  change m*u*(f k-k) ≤ (m+1)*k
  nlinarith only [Nat.mul_le_mul_left (2*m*u) gap,arm,core]

end DeckPaths.Fold
