import DDF.DeepReality.NonEquilibriumFluctuationTheorems
import DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation

/-!
# Measured work under a unitary drive

A transition records the initial and final energy measurement labels. Reversing
the drive takes the adjoint and exchanges the labels. Zero amplitudes contribute
to neither experiment. Work is the difference of the two measured energies.
-/

namespace DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR

open Finset Matrix
open DDF.DeepReality.NonEquilibriumFluctuationTheorems
open DDF.FrontierDiscovery.QuantumThermodynamicUncertaintyRelation
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)

noncomputable section

variable {n : ℕ}

abbrev Drive (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Path (n : ℕ) := Fin n × Fin n

/-- Conditional probability of measuring label `j` after starting at label `i`. -/
def born (U : Drive n) (i j : Fin n) : ℝ := ‖U j i‖ ^ 2

theorem born_reverse (U : Drive n) (i j : Fin n) : born Uᴴ j i = born U i j := by
  simp [born, Matrix.conjTranspose_apply]

/-- The diagonal of the Gram matrix normalizes each conditional law. -/
theorem born_probability (U : Drive n) (hU : Uᴴ * U = 1) (i : Fin n) :
    IsProbabilityOn univ (born U i) := by
  refine ⟨fun j _ ↦ sq_nonneg _, ?_⟩
  have h := congrArg (fun A : Drive n ↦ A i i) hU
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_mul', Matrix.one_apply_eq] at h
  exact_mod_cast h

/-- Joint law for the two measurements, with the Gibbs state of the starting spectrum. -/
def pathMass (E : Fin n → ℝ) (β : ℝ) (U : Drive n) : Path n → ℝ :=
  gibbsPaths E β (born U)

/-- Independently measured work for a drive from spectrum `E₀` to spectrum `E₁`. -/
abbrev work (E₀ E₁ : Fin n → ℝ) : Path n → ℝ := energyWork E₀ E₁

/-- Free-energy change computed from the two partition functions. -/
def deltaF (E₀ E₁ : Fin n → ℝ) (β : ℝ) : ℝ :=
  -(1 / β) * Real.log (partition E₁ β / partition E₀ β)

variable [NeZero n]

theorem deltaF_eq (E₀ E₁ : Fin n → ℝ) (β : ℝ) :
    deltaF E₀ E₁ β = freeEnergy E₁ β - freeEnergy E₀ β := by
  rw [deltaF, Real.log_div (partition_pos E₁ β).ne' (partition_pos E₀ β).ne']
  unfold freeEnergy
  ring

theorem path_probability (E : Fin n → ℝ) (β : ℝ) (U : Drive n) (hU : Uᴴ * U = 1) :
    IsProbabilityOn univ (pathMass E β U) :=
  gibbsPaths_probability E β (born_probability U hU)

/-- Microscopic balance holds even at zero matrix entries. -/
theorem quantum_path_balance (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) (U : Drive n) :
    PathBalance (Equiv.prodComm _ _) (pathMass E₀ β U) (work E₀ E₁)
      (pathMass E₁ β Uᴴ) (work E₁ E₀) β (deltaF E₀ E₁ β) := by
  have h := gibbs_pathBalance E₀ E₁ hβ (born U)
  simpa only [pathMass, deltaF_eq, funext (fun j ↦ funext (fun i ↦ born_reverse U i j))] using h

private theorem mass_pos (E : Fin n → ℝ) (β : ℝ) (U : Drive n) (z : Path n)
    (hz : 0 < born U z.1 z.2) : 0 < pathMass E β U z :=
  mul_pos (div_pos (Real.exp_pos _) (partition_pos E β)) hz

/-- Crooks' pathwise identity on exactly the transitions of positive Born weight. -/
theorem quantum_crooks_log_ratio (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (z : Path n) (hz : 0 < born U z.1 z.2) :
    Real.log (pathMass E₀ β U z / pathMass E₁ β Uᴴ z.swap) =
      β * (work E₀ E₁ z - deltaF E₀ E₁ β) := by
  have hr := mass_pos E₁ β Uᴴ z.swap ((born_reverse U z.1 z.2).symm ▸ hz)
  have hb := (quantum_path_balance E₀ E₁ hβ U).balance z
  change pathMass E₀ β U z = pathMass E₁ β Uᴴ z.swap * _ at hb
  rw [hb, mul_div_cancel_left₀ _ hr.ne', Real.log_exp]

/-- The uncentered exponential work moment, summed over the full measurement grid. -/
theorem quantum_jarzynski (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (hR : U * Uᴴ = 1) :
    (∑ i, ∑ j, pathMass E₀ β U (i, j) * Real.exp (-(β * work E₀ E₁ (i, j)))) =
      Real.exp (-(β * deltaF E₀ E₁ β)) := by
  have h := (quantum_path_balance E₀ E₁ hβ U).jarzynski
    (path_probability E₁ β Uᴴ (by simpa using hR))
  simpa only [mean, Fintype.sum_prod_type] using jarzynski_iff_exp_work.mp h

/-- Removing exactly the zero Born amplitudes allows logarithms on both protocols. -/
abbrev Edge (U : Drive n) := {z : Path n // 0 < born U z.1 z.2}

/-- Endpoint exchange maps the populated forward paths bijectively to the reverse ones. -/
def reverseEdge (U : Drive n) : Edge U ≃ Edge Uᴴ where
  toFun z := ⟨z.val.swap, (born_reverse U z.val.1 z.val.2).symm ▸ z.property⟩
  invFun z := ⟨z.val.swap, (born_reverse U z.val.2 z.val.1) ▸ z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [NeZero n] in
private theorem sum_edges (E : Fin n → ℝ) (β : ℝ) (U : Drive n) (f : Path n → ℝ) :
    (∑ z : Edge U, pathMass E β U z.val * f z.val) = mean (pathMass E β U) f := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun z : Path n ↦ 0 < born U z.1 z.2)
    (fun z ↦ pathMass E β U z * f z)
  have hz (z : {z : Path n // ¬0 < born U z.1 z.2}) :
      pathMass E β U z.val * f z.val = 0 := by
    have hh := le_antisymm (le_of_not_gt z.property) (sq_nonneg ‖U z.val.2 z.val.1‖)
    change (gibbsMass E β z.val.1 * born U z.val.1 z.val.2) * f z.val = 0
    rw [hh, mul_zero, zero_mul]
  simpa only [hz, sum_const_zero, add_zero, mean] using h

private theorem edge_normalized (E : Fin n → ℝ) (β : ℝ) (U : Drive n) (hU : Uᴴ * U = 1) :
    (∑ z : Edge U, pathMass E β U z.val) = 1 := by
  calc
    _ = ∑ z : Path n, pathMass E β U z := by
      simpa only [mean, mul_one] using sum_edges E β U (fun _ ↦ 1)
    _ = 1 := (path_probability E β U hU).2

/-- The physical forward and adjoint drives as positive laws on their actual supports. -/
def protocols (E₀ E₁ : Fin n → ℝ) (β : ℝ) (U : Drive n)
    (hF : Uᴴ * U = 1) (hR : U * Uᴴ = 1) : ProtocolPair (Edge U) (Edge Uᴴ) where
  reverse := reverseEdge U
  forward z := pathMass E₀ β U z.val
  backward z := pathMass E₁ β Uᴴ z.val
  forward_pos z := mass_pos _ _ _ _ z.property
  backward_pos z := mass_pos _ _ _ _ z.property
  forward_sum := edge_normalized _ _ _ hF
  backward_sum := edge_normalized _ _ _ (by simpa using hR)

/-- Mean dissipated work in thermal units for one direction of the experiment. -/
def dissipation (E₀ E₁ : Fin n → ℝ) (β : ℝ) (U : Drive n) : ℝ :=
  β * (mean (pathMass E₀ β U) (work E₀ E₁) - deltaF E₀ E₁ β)

/-- Averaging Crooks on support identifies the directed relative entropy with
the dissipated work evaluated on the full measurement grid. -/
theorem quantum_relative_entropy (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (hF : Uᴴ * U = 1) :
    relativeEntropy (fun z : Edge U ↦ pathMass E₀ β U z.val)
      (fun z ↦ pathMass E₁ β Uᴴ z.val.swap) = dissipation E₀ E₁ β U := by
  unfold relativeEntropy dissipation
  simp_rw [fun z : Edge U ↦ quantum_crooks_log_ratio E₀ E₁ hβ U z.val z.property]
  calc
    _ = ∑ z : Edge U, (β * (pathMass E₀ β U z.val * work E₀ E₁ z.val) -
        (β * deltaF E₀ E₁ β) * pathMass E₀ β U z.val) := by
      exact sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_edges, edge_normalized _ _ _ hF]; ring

/-- A fair choice of protocol gives each physical run its own measurement law. -/
def protocolMean (E₀ E₁ : Fin n → ℝ) (β : ℝ) (U : Drive n) (J K : Path n → ℝ) : ℝ :=
  (mean (pathMass E₀ β U) J + mean (pathMass E₁ β Uᴴ) K) / 2

private theorem average_eq (E₀ E₁ : Fin n → ℝ) (β : ℝ) (U : Drive n)
    (hF : Uᴴ * U = 1) (hR : U * Uᴴ = 1) (J K : Path n → ℝ) :
    (protocols E₀ E₁ β U hF hR).average (fun z ↦ J z.val) (fun z ↦ K z.val) =
      protocolMean E₀ E₁ β U J K := by
  simp only [ProtocolPair.average, protocols, protocolMean, sum_edges]

/-- The sharp two-protocol bound uses both independently measured dissipations. -/
theorem quantum_measured_work_tur (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (hF : Uᴴ * U = 1) (hR : U * Uᴴ = 1) (J K : Path n → ℝ)
    (hodd : ∀ z : Edge U, K z.val.swap = -J z.val)
    (h₂ : 0 < protocolMean E₀ E₁ β U (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2)) :
    binaryCost (Real.sqrt (protocolMean E₀ E₁ β U J K ^ 2 /
      protocolMean E₀ E₁ β U (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2))) ≤
      (dissipation E₀ E₁ β U + dissipation E₁ E₀ β Uᴴ) / 2 := by
  let D := protocols E₀ E₁ β U hF hR
  have havg := average_eq E₀ E₁ β U hF hR
  have hf : relativeEntropy D.forward (D.backward ∘ D.reverse) = dissipation E₀ E₁ β U :=
    quantum_relative_entropy E₀ E₁ hβ U hF
  have hr : relativeEntropy D.backward (D.forward ∘ D.reverse.symm) = dissipation E₁ E₀ β Uᴴ := by
    change relativeEntropy (fun z : Edge Uᴴ ↦ pathMass E₁ β Uᴴ z.val)
      (fun z ↦ pathMass E₀ β U z.val.swap) = _
    simpa only [Matrix.conjTranspose_conjTranspose] using
      quantum_relative_entropy E₁ E₀ hβ Uᴴ (by simpa using hR)
  have ht := D.two_protocol_TUR (fun z ↦ J z.val) (fun z ↦ K z.val) hodd
    ((havg (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2)).symm ▸ h₂)
  rw [hf, hr] at ht
  simpa only [D, havg J K, havg (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2)] using ht

/-- Cauchy-Schwarz twice bounds the signal by one minus the squared overlap
of the two square-root laws. Jensen bounds that overlap using forward entropy. -/
private theorem forward_signal_bound {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (D : ProtocolPair Ω Γ) (J : Ω → ℝ) (K : Γ → ℝ) (hodd : ∀ z, K (D.reverse z) = -J z) :
    D.average J K ^ 2 ≤ (1 - Real.exp (-relativeEntropy D.forward (D.backward ∘ D.reverse))) *
      D.average (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2) := by
  let p := D.forward
  let q := D.backward ∘ D.reverse
  let w (z : Ω) := (p z + q z) / 2
  let v (z : Ω) := (p z - q z) / 2
  have hp (z) : 0 < p z := D.forward_pos z
  have hq (z) : 0 < q z := D.backward_pos _
  have hw (z) : 0 < w z := div_pos (add_pos (hp z) (hq z)) (by norm_num)
  have hqsum : ∑ z, q z = 1 := (D.reverse.sum_comp D.backward).trans D.backward_sum
  have hwsum : ∑ z, w z = 1 := by
    simp only [w, ← sum_div, sum_add_distrib, hqsum, p, D.forward_sum]
    norm_num
  have hmean : D.average J K = ∑ z, v z * J z := by
    rw [ProtocolPair.average, ← D.reverse.sum_comp (fun z ↦ D.backward z * K z)]
    simp only [hodd, v, div_mul_eq_mul_div, sub_mul, ← sum_div, sum_sub_distrib, mul_neg,
      sum_neg_distrib, ← sub_eq_add_neg, p, q, Function.comp_apply]
  have hsecond : D.average (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2) = ∑ z, w z * J z ^ 2 := by
    rw [ProtocolPair.average, ← D.reverse.sum_comp (fun z ↦ D.backward z * K z ^ 2)]
    simp only [hodd, neg_sq, w, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib,
      p, q, Function.comp_apply]
  let d (z : Ω) := v z ^ 2 / w z
  let b (z : Ω) := p z * q z / w z
  have hcomp (z) : d z + b z = w z := by
    change v z ^ 2 / w z + p z * q z / w z = w z
    rw [← add_div, div_eq_iff (hw z).ne']
    dsimp [w, v]
    ring
  have hd (z) : 0 ≤ d z := div_nonneg (sq_nonneg _) (hw z).le
  have hb (z) : 0 ≤ b z := div_nonneg (mul_pos (hp z) (hq z)).le (hw z).le
  have hsecond₀ (z) : 0 ≤ w z * J z ^ 2 := mul_nonneg (hw z).le (sq_nonneg _)
  have hsignal : (∑ z, v z * J z) ^ 2 ≤ (∑ z, d z) * ∑ z, w z * J z ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ ↦ hd z) (fun z _ ↦ hsecond₀ z)
    intro z _
    exact le_of_eq (by dsimp [d]; field_simp [(hw z).ne'])
  let X (z : Ω) := -(Real.log (p z / q z) / 2)
  let a (z : Ω) := p z * Real.exp (X z)
  have ha (z) : a z ^ 2 = p z * q z := by
    have he : X z + X z = -Real.log (p z / q z) := by dsimp [X]; ring
    change (p z * Real.exp (X z)) ^ 2 = _
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, he, Real.exp_neg,
      Real.exp_log (div_pos (hp z) (hq z))]
    field_simp [(hp z).ne', (hq z).ne']
  have hover : (∑ z, a z) ^ 2 ≤ ∑ z, b z := by
    have hcs : (∑ z, a z) ^ 2 ≤ (∑ z, w z) * ∑ z, b z := by
      apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ ↦ (hw z).le) (fun z _ ↦ hb z)
      intro z _
      rw [ha]
      exact le_of_eq (by dsimp [b]; field_simp [(hw z).ne'])
    simpa only [hwsum, one_mul] using hcs
  have hX : mean p X = -(relativeEntropy p q / 2) := by
    unfold mean relativeEntropy
    simp only [X, mul_neg, mul_div_assoc', sum_neg_distrib, ← sum_div]
  have hj := exp_mean_le_mean_exp (p := p) ⟨fun z _ ↦ (hp z).le, D.forward_sum⟩ X
  rw [hX] at hj
  change Real.exp (-(relativeEntropy p q / 2)) ≤ ∑ z, a z at hj
  have hex := pow_le_pow_left₀ (Real.exp_pos _).le hj 2
  rw [sq (Real.exp _), ← Real.exp_add, show -(relativeEntropy p q / 2) +
    -(relativeEntropy p q / 2) = -relativeEntropy p q by ring] at hex
  have htotal : (∑ z, d z) + (∑ z, b z) = 1 := by
    simpa only [← sum_add_distrib, hcomp] using hwsum
  rw [hmean, hsecond]
  exact hsignal.trans (mul_le_mul_of_nonneg_right (by
    change (∑ z, d z) ≤ 1 - Real.exp (-relativeEntropy p q)
    linarith [hex.trans hover]) (sum_nonneg fun z _ ↦ hsecond₀ z))

/-- Forward dissipated work alone bounds the squared signal of every odd current.
The product form also covers observables that vanish on both supports. -/
theorem quantum_forward_work_tur (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (hF : Uᴴ * U = 1) (hR : U * Uᴴ = 1) (J K : Path n → ℝ)
    (hodd : ∀ z : Edge U, K z.val.swap = -J z.val) :
    protocolMean E₀ E₁ β U J K ^ 2 ≤ (1 - Real.exp (-dissipation E₀ E₁ β U)) *
      protocolMean E₀ E₁ β U (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2) := by
  let D := protocols E₀ E₁ β U hF hR
  have ht := forward_signal_bound D (fun z ↦ J z.val) (fun z ↦ K z.val) hodd
  have hf : relativeEntropy D.forward (D.backward ∘ D.reverse) = dissipation E₀ E₁ β U :=
    quantum_relative_entropy E₀ E₁ hβ U hF
  rw [hf] at ht
  have havg := average_eq E₀ E₁ β U hF hR
  simpa only [D, havg J K, havg (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2)] using ht

/-- For every current with a defined precision, the linear forward bound is
strict exactly when the drive has positive forward dissipation. -/
theorem quantum_forward_work_tur_strict (E₀ E₁ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β)
    (U : Drive n) (hF : Uᴴ * U = 1) (hR : U * Uᴴ = 1) (J K : Path n → ℝ)
    (hodd : ∀ z : Edge U, K z.val.swap = -J z.val)
    (h₂ : 0 < protocolMean E₀ E₁ β U (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2)) :
    protocolMean E₀ E₁ β U J K ^ 2 /
      protocolMean E₀ E₁ β U (fun z ↦ J z ^ 2) (fun z ↦ K z ^ 2) < dissipation E₀ E₁ β U ↔
      0 < dissipation E₀ E₁ β U := by
  constructor
  · exact lt_of_le_of_lt (div_nonneg (sq_nonneg _) h₂.le)
  · intro hd
    have h := (div_le_iff₀ h₂).mpr (quantum_forward_work_tur E₀ E₁ hβ U hF hR J K hodd)
    exact h.trans_lt (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hd.ne')])

end

end DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let localDecls := (← Lean.getEnv).constants.map₂
  unless localDecls.contains ``DDF.FrontierDiscovery.QuantumBornRuleMeasuredWorkTUR.quantum_forward_work_tur_strict do
    throwError "Missing measured-work declarations in dependency audit"
  for (name, info) in localDecls.toList do
    if info matches .thmInfo _ then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
