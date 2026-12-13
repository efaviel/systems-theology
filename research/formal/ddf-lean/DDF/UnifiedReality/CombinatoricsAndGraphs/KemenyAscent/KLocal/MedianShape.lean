import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianPacked
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianGeometry

/-! # The scalar median tests apply to integer gap ranks and exact excess -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

set_option maxHeartbeats 4000000

theorem med_cut_le (R d : ℕ) (hd : R^3 < 4*d^2) : medCut R ≤ d := by
  have h := Nat.sqrt_le' (R^3/4)
  have h4 := Nat.div_mul_le_self (R^3) 4
  by_contra! hn
  have hle : d ≤ (R^3/4).sqrt := by unfold medCut at hn; omega
  have hsq := Nat.mul_self_le_mul_self hle
  nlinarith only [h,h4,hsq,hd]

theorem med_shape_positive (single : SingleChecks) (several : SeveralChecks)
    (R q : ℕ) (j P S : ℚ) (gs : List Gap)
    (h10 : 10 ≤ R) (h65 : R ≤ 65) (hu : R ≤ 3*q) (hqR : q < R)
    (hs : Admissible R q (medRank q) j P S gs)
    (hD : (medCut R : ℚ) ≤ S-tri R) (hU : S-tri R < tri R)
    (hf : ∃ rest, gs = medFirst R q :: rest)
    (hranks : ∀ (n : ℕ) (g : Gap), gs[n]? = some g → ∃ r : ℕ, g.r = (r : ℚ)) :
    0 < pairTest R q (medRank q) j P S gs := by
  let K : ℚ := medRank q
  let U := tri (j+K-1)-(gs.map gapPos).sum-tri R
  have hj := hs.hj
  change j+K = (R : ℚ)+1+gs.length at hj
  have hK : 2 ≤ K := hs.hK
  have hk : K ≤ (q : ℚ) := by
    have hh : 2*K-q = 1 ∨ 2*K-q = 2 := hs.hq
    rcases hh with h|h <;> linarith
  have hRu : (R : ℚ) ≤ 3*(q : ℚ) := by exact_mod_cast hu
  have hqR' := hs.hR
  have hj0 : 0 < j := by
    have ht : 0 ≤ (gs.length : ℚ) := Nat.cast_nonneg _
    linarith
  obtain ⟨rest,hf⟩ := hf
  cases rest with
  | nil =>
    have hj' : j = R+1+1-K := by rw [hf] at hj; simp at hj; linarith
    have hp := hs.hpref
    rw [hf] at hp
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,medFirst,
      gapPos] at hp
    have heq : P = tri ((R : ℚ)-K)+q-K := by
      rw [hj'] at hp
      unfold tri at hp ⊢
      linear_combination hp
    have hsingle := single R q h10 h65 hu hqR
    change 0 < pairTest R q K (R+1+1-K) (tri ((R : ℚ)-K)+q-K) (tri R+medCut R)
      [medFirst R q] at hsingle
    rw [← hf, ← hj', ← heq] at hsingle
    have hβ := (med_slopes R q K j P S gs hs).1
    have hd : 0 ≤ S-(tri R+medCut R) := by linarith
    have ha := pair_affine R q K j P (tri R+medCut R) (S-(tri R+medCut R)) gs
    rw [show tri R+medCut R+(S-(tri R+medCut R)) = S by ring] at ha
    exact hsingle.trans_le (sub_nonneg.mp (ha.symm ▸ mul_nonneg hd hβ))
  | cons g rest =>
    have hg : gs[1]? = some g := by simp [hf]
    obtain ⟨r,hr⟩ := hranks 1 g hg
    obtain ⟨hnext,hrK,hrq,hrlo⟩ := second_metadata R q K j P S gs hs r g rest hf hr
    have hg2 : 2 ≤ gs.length := by simp [hf]
    have hlim : K*gs.length ≤ U := by
      change _ ≤ tri (j+K-1)-(gs.map gapPos).sum-tri R
      linarith only [hrlo,hrK,hk]
    have hV : tri R+U = tri (j+K-1)-(gs.map gapPos).sum := by dsimp only [U]; ring
    have hhi : tri R+U ≤ S := hV.trans_le hs.hvol
    have hqK : (q : ℚ) ≤ 2*K := by
      have hh : 2*K-q=1 ∨ 2*K-q=2 := hs.hq
      rcases hh with h|h <;> linarith
    have hG : (gs.length : ℚ) ≤ 3*((R : ℚ)+1) := by
      by_contra! hfalse
      have hcmp := mul_lt_mul_of_pos_left hfalse (show 0 < K by linarith)
      have hcut := mul_le_mul_of_nonneg_right (hRu.trans (mul_le_mul_of_nonneg_left hqK (by norm_num)))
        (show 0 ≤ (R : ℚ)+1 by positivity)
      have hlow : U < tri R := by linarith only [hU,hhi]
      unfold tri at hlow
      linarith only [hlow,hlim,hcmp,hcut]
    have hcheck := several R q gs.length r h10 h65 hu hqR hg2 (by exact_mod_cast hG)
      (by dsimp only [K] at hrK; exact_mod_cast hrK) (by exact_mod_cast hrq)
    have hp := packed_first_two R q K j P S U r gs hs hRu hV hrlo
      ⟨rest, by rw [hf,hnext]⟩
    have hlo : medMin q K gs.length ≤ U := by
      dsimp only [medMin,U]
      linarith only [hrlo,hrK]
    have hb := med_transfer R q K j P S U (medCut R) _ gs hs hRu hlo hhi hD hp
    exact pos_of_mul_pos_right (hcheck.trans_le hb) hj0.le

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
