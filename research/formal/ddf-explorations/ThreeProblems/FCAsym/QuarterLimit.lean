import FCAsym.Quadratic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-! A logarithmic matching radius and the normalized four-set threshold. -/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Filter
open scoped Topology

private theorem dyadic_radius (n : ℕ) :
    4*n*7^(6*(Nat.log 2 n+3)) ≤ 8^(6*(Nat.log 2 n+3)) := by
  let k := Nat.log 2 n+3
  have h : 4*n ≤ 2^k := by
    have p := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
    calc
      4*n ≤ 4*2^(Nat.log 2 n+1) := Nat.mul_le_mul_left 4 p.le
      _ = 2^k := by
        change _ = 2^((Nat.log 2 n+1)+2)
        rw [pow_add]
        ring
  calc
    4*n*7^(6*k) ≤ 2^k * (7^6)^k := by
      rw [pow_mul]
      exact Nat.mul_le_mul_right _ h
    _ = (2*7^6)^k := (mul_pow _ _ _).symm
    _ ≤ (8^6)^k := Nat.pow_le_pow_left (by decide) k
    _ = 8^(6*k) := (pow_mul _ _ _).symm

private theorem radius_exists (n : ℕ) : ∃ r : ℕ, 4*n*7^r ≤ 8^r :=
  ⟨_,dyadic_radius n⟩

/-- The least radius meeting the four-uniform matching criterion. -/
noncomputable def matchingRadius (n : ℕ) : ℕ := Nat.find (radius_exists n)

theorem matchingRadius_spec (n : ℕ) : 4*n*7^(matchingRadius n) ≤ 8^(matchingRadius n) :=
  Nat.find_spec (radius_exists n)

theorem matchingRadius_min {n r : ℕ} (admissible : 4*n*7^r ≤ 8^r) :
    matchingRadius n ≤ r := Nat.find_min' (radius_exists n) admissible

theorem matchingRadius_logarithmic (n : ℕ) :
    matchingRadius n ≤ 6*(Nat.log 2 n+3) := matchingRadius_min (dyadic_radius n)

/-- The least admissible integer radius grows sublinearly. -/
theorem matchingRadius_div_tendsto_zero :
    Tendsto (fun n : ℕ => (matchingRadius n : ℝ) / n) atTop (𝓝 0) := by
  have logs : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have invs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have bound : Tendsto (fun n : ℕ => (6/Real.log 2)*(Real.log n/n) + 18*(n : ℝ)⁻¹)
      atTop (𝓝 0) := by
    simpa using (logs.const_mul (6/Real.log 2)).add (invs.const_mul 18)
  apply squeeze_zero (fun _ => by positivity) _ bound
  intro n
  have h : (matchingRadius n : ℝ) ≤ 6*((Nat.log 2 n : ℕ) + (3 : ℝ)) := by
    exact_mod_cast matchingRadius_logarithmic n
  have p : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using Real.natLog_le_logb n 2
  calc
    (matchingRadius n : ℝ) / n ≤ (6*(Real.log n / Real.log 2+3)) / n :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (6/Real.log 2)*(Real.log n/n) + 18*(n : ℝ)⁻¹ := by ring

/-- A finite quadratic upper estimate with a linear-times-radius error
gives the limiting coefficient. The matching lower estimate is unconditional. -/
theorem fcFour_tendsto_quarter_of_finite (C : ℕ)
    (upper : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 4*n*7^r ≤ 8^r →
      4*fcFour n ≤ n^2+C*n*(r+1)+4) :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (𝓝 ((1 : ℝ)/4)) := by
  have invs : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have quarter : Tendsto (fun _ : ℕ => (1 : ℝ)/4) atTop (𝓝 (1/4)) := tendsto_const_nhds
  have low : Tendsto (fun n : ℕ => (1 : ℝ)/4-(3/4)*(n : ℝ)⁻¹) atTop (𝓝 (1/4)) := by
    simpa using quarter.sub (invs.const_mul (3/4))
  have high : Tendsto (fun n : ℕ => (1 : ℝ)/4 +
      ((C : ℝ)/4)*((matchingRadius n : ℝ)/n+(n : ℝ)⁻¹) + ((n : ℝ)⁻¹)^2)
      atTop (𝓝 (1/4)) := by
    simpa using (quarter.add ((matchingRadius_div_tendsto_zero.add invs).const_mul ((C : ℝ)/4))).add
      (invs.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : (n : ℝ)^2+4 ≤ 4*(fcFour n : ℝ)+3*n := by exact_mod_cast fcFour_lower n
    change (1 : ℝ)/4-3/4*(n : ℝ)⁻¹ ≤ (fcFour n : ℝ)/(n : ℝ)^2
    rw [le_div_iff₀ (sq_pos_of_pos hn')]
    have eq : ((1 : ℝ)/4-3/4*(n : ℝ)⁻¹)*(n : ℝ)^2 = ((n : ℝ)^2-3*n)/4 := by
      field_simp
    linarith [eq]
  · filter_upwards [eventually_ge_atTop 1,upper] with n hn top
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h : 4*(fcFour n : ℝ) ≤ (n : ℝ)^2+(C : ℝ)*n*((matchingRadius n : ℝ)+1)+4 := by
      exact_mod_cast top _ (matchingRadius_spec n)
    change (fcFour n : ℝ)/(n : ℝ)^2 ≤ (1 : ℝ)/4 +
      ((C : ℝ)/4)*((matchingRadius n : ℝ)/n+(n : ℝ)⁻¹) + ((n : ℝ)⁻¹)^2
    rw [div_le_iff₀ (sq_pos_of_pos hn')]
    have eq : ((1 : ℝ)/4+((C : ℝ)/4)*((matchingRadius n : ℝ)/n+(n : ℝ)⁻¹)+
        ((n : ℝ)⁻¹)^2)*(n : ℝ)^2 = ((n : ℝ)^2+(C : ℝ)*n*((matchingRadius n : ℝ)+1)+4)/4 := by
      field_simp
    linarith [eq]

/-- Converting a scaled upper bound on deficient cardinalities to the actual
least forcing threshold costs four units after multiplying by four. -/
theorem fcFour_scaled_of_nonfc {n b : ℕ}
    (bound : ∀ G : Family (Fin n), FourUniform G → PoonenNonFC G → 4*G.card ≤ b) :
    4*fcFour n ≤ b+4 := by
  have force : fcFour n ≤ b/4+1 := by
    apply (fc_four_forcing_threshold _ _).2
    intro G hu large bad
    have deficient := (poonen_nonFC_iff_strict_separator G).2
      ((deficient_extension_iff_strict_separator G).1 bad)
    have h := bound G hu deficient
    omega
  omega

/-- The counting interface for the limiting coefficient. -/
theorem fcFour_tendsto_quarter_of_counts (C : ℕ)
    (upper : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 4*n*7^r ≤ 8^r →
      ∀ G : Family (Fin n), FourUniform G → PoonenNonFC G →
        4*G.card ≤ n^2+C*n*(r+1)) :
    Tendsto (fun n : ℕ => (fcFour n : ℝ)/(n : ℝ)^2) atTop (𝓝 ((1 : ℝ)/4)) := by
  apply fcFour_tendsto_quarter_of_finite C
  filter_upwards [upper] with n bound
  exact fun r hr => fcFour_scaled_of_nonfc (bound r hr)

end FCAsym

#print axioms FCAsym.fcFour_tendsto_quarter_of_finite
#print axioms FCAsym.fcFour_tendsto_quarter_of_counts
