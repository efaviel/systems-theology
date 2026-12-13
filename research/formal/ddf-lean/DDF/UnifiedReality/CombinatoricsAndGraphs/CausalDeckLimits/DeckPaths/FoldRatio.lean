import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
import Mathlib.Topology.Instances.Real.Lemmas

/-! Long arms for each sufficiently large fixed number of labels force both asymptotic ratios. -/

namespace DeckPaths.Fold

open DeckParity Filter
open scoped Topology
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-- The admissible starting length can depend on the number of labels. -/
def LongArms : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ k < (t-1)*L, orderSize t L ∈ ConnectedCollisionSizes k

theorem scaled_gap_of_longArms (arms : LongArms) (M : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, M * (sInf (ConnectedCollisionSizes k) - k) ≤ k := by
  obtain ⟨T,hT⟩ := arms
  let t := 2*M + T + 4
  let d := t-1
  have hd : 0 < d := by dsimp [t,d]; omega
  have hM : 2*M ≤ d := by dsimp [t,d]; omega
  have htd : t = d+1 := rfl
  obtain ⟨L₀,hL⟩ := hT t (by dsimp [t]; omega)
  let C := (t+2)*2^t + t + t*(t-1)/2
  refine ⟨L₀*d + 2*M*C + 1,?_⟩
  intro k hk
  let q := k/d
  have hlen : L₀ ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hq : d*q ≤ k := Nat.mul_div_le k d
  have hcut : k < (t-1)*(q+1) := by
    change k < d * (k/d+1)
    rw [Nat.mul_add, Nat.mul_one]
    have hr := Nat.mod_lt k hd
    have he := Nat.div_add_mod k d
    omega
  have hsize := Nat.sInf_le (hL (q+1) (by omega) k hcut)
  have hcast : t*(q+1) = d*q + q + t := by rw [htd]; ring
  have bound : sInf (ConnectedCollisionSizes k) - k ≤ q+C := by
    unfold orderSize at hsize
    dsimp only [C]
    omega
  have hbudget : 2*M*q ≤ k := (Nat.mul_le_mul_right q hM).trans hq
  have hfixed : 2*M*C ≤ k := by omega
  calc
    M * (sInf (ConnectedCollisionSizes k) - k) ≤ M*(q+C) := Nat.mul_le_mul_left M bound
    _ ≤ k := by nlinarith only [hbudget,hfixed]

private theorem ratio_of_scaled {f : ℕ → ℕ} (lower : ∀ k, k ≤ f k)
    (small : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, m * (f k - k) ≤ k) :
    Tendsto (fun k : ℕ => (f k : ℝ) / k) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 0 < (m : ℝ) := lt_trans (one_div_pos.mpr hε) hm
  have hεm : 1 < (m : ℝ)*ε := (div_lt_iff₀ hε).mp hm
  obtain ⟨K,hK⟩ := small m
  refine ⟨max K 1,?_⟩
  intro k hk
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have low : (k : ℝ) ≤ f k := by exact_mod_cast lower k
  have high : (m : ℝ) * ((f k - k : ℕ) : ℝ) ≤ k := by exact_mod_cast hK k (by omega)
  rw [Nat.cast_sub (lower k)] at high
  have hgap : (f k : ℝ) - k ≤ k/m := (le_div_iff₀ hm').mpr (by linarith only [high])
  have herr : (k : ℝ)/m < ε*k := (div_lt_iff₀ hm').mpr (by
    nlinarith only [mul_lt_mul_of_pos_left hεm hk₀])
  have hratio : 1 ≤ (f k : ℝ)/k := (le_div_iff₀ hk₀).mpr (by simpa using low)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hratio)]
  apply (sub_lt_iff_lt_add).mpr
  apply (div_lt_iff₀ hk₀).mpr
  linarith only [lt_of_le_of_lt hgap herr]

theorem ratio_of_longArms (arms : LongArms) :
    Tendsto (fun k : ℕ => ((sInf (CollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => ((sInf (ConnectedCollisionSizes k) : ℕ) : ℝ) / k) atTop (𝓝 1) := by
  have H := connected_five_invariant_causal_deck_linear_bounds.1
  constructor
  · apply ratio_of_scaled
    · intro k
      have h := (H k).1
      omega
    · intro m
      obtain ⟨K,hK⟩ := scaled_gap_of_longArms arms m
      exact ⟨K,fun k hk => (Nat.mul_le_mul_left m (Nat.sub_le_sub_right (H k).2.1 k)).trans (hK k hk)⟩
  · apply ratio_of_scaled
    · intro k
      have h := (H k).1
      have h' := (H k).2.1
      omega
    · exact scaled_gap_of_longArms arms

end DeckPaths.Fold
