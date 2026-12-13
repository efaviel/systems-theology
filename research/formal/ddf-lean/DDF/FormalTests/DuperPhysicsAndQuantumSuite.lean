import Duper
import DDF.Physics
import Lean.Util.CollectAxioms

/-!
# Duper consequence tests for the finite and classical physics models

The tests pass instantiated physical laws to Duper. Arithmetic estimates and
explicit witnesses expose where the assumptions enter. The last command checks
the transitive logical dependencies of each theorem during elaboration.
-/

namespace DDF.FormalTests.DuperPhysicsAndQuantumSuite

open DDF.Physics
open scoped Matrix

section QuantumStates
open QuantumStatesAndObservables

/-- A trace-one qubit is pure exactly when its density matrix is singular. -/
theorem qubit_pure_iff_det_zero (ρ : DensityState (Fin 2)) :
    IsPure ρ ↔ ρ.matrix.det = 0 := by
  obtain ⟨x, y, z, _, coords⟩ := exists_bloch ρ
  have singular : (bloch x y z).det = 0 ↔ radiusSq x y z = 1 := by
    rw [det_bloch]
    norm_cast
    constructor <;> intro h <;> linarith
  duper [coords, pure_iff_radius coords, singular] {preprocessing := no_preprocessing}

/-- A nonzero commutator moment forces both measured variances to be positive,
including when the density matrix has a kernel. -/
theorem positive_variances_of_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityState ι) (A B : Observable ι)
    (detected : moment ρ (commutator A.matrix B.matrix) ≠ 0) :
    0 < variance ρ A ∧ 0 < variance ρ B := by
  have normPos := norm_pos_iff.mpr detected
  have lower : 0 < (‖moment ρ (commutator A.matrix B.matrix)‖ / 2) ^ 2 := by positivity
  have product := lower.trans_le (robertson_heisenberg ρ A B)
  have signs := mul_pos_iff.mp product
  duper [signs, (variance_nonneg ρ A).not_gt]

/-- Distinct qubits with identical coordinate counts can differ in rank.
The two witnesses have respectively zero and nonzero determinant. -/
theorem coordinate_law_hides_singularity :
    ∃ ρ σ : DensityState (Fin 2), ρ.matrix.det = 0 ∧ σ.matrix.det ≠ 0 ∧
      ∀ i, expectation ρ ((coordinateMeasurement _).proj i) =
        expectation σ ((coordinateMeasurement _).proj i) := by
  refine ⟨spinPlusX, maximallyMixed, ?_, ?_, coordinate_laws_coincide⟩
  · duper [spinPlusX_pure, qubit_pure_iff_det_zero spinPlusX]
  · have half : (1 / 2 : ℝ) ≠ 1 := by norm_num
    duper [qubit_pure_iff_det_zero maximallyMixed, qubit_pure_iff_purity_one maximallyMixed,
      maximallyMixed_purity, half] {preprocessing := no_preprocessing}

end QuantumStates

section Bell
open QuantumEntanglementAndBellInequality Real

/-- The attainable absolute singlet CHSH values have a maximum. The swapped
settings attain it even though the listed order gives zero at the same angles. -/
theorem singlet_attains_maximum :
    IsGreatest {s : ℝ | ∃ a b c d, s = |chsh singletCorrelation a b c d|} (2 * √2) ∧
      chsh singletCorrelation 0 (π / 2) (π / 4) (3 * π / 4) = 0 := by
  refine ⟨⟨⟨π / 2, 0, π / 4, 3 * π / 4, ?_⟩, ?_⟩, singlet_chsh_listed_order⟩
  · duper [singlet_chsh_violation.1] {preprocessing := no_preprocessing}
  · rintro s ⟨a, b, c, d, hs⟩
    duper [hs, singlet_chsh_bound a b c d]

/-- If all four local correlations approximate the singlet within the same
absolute error, that error is at least one quarter of the CHSH gap. -/
theorem local_uniform_error_floor {Λ : Type*} [Fintype Λ]
    (M : LocalModel Λ Bool Bool) (ε : ℝ)
    (fits : ∀ x y, |M.correlation x y -
      singletCorrelation (if x then π / 2 else 0) (if y then 3 * π / 4 else π / 4)| ≤ ε) :
    (√2 - 1) / 2 ≤ ε := by
  obtain ⟨q₀₀, q₀₁, q₁₀, q₁₁⟩ := singlet_angle_table
  have atPair (x y : Bool) := abs_le.mp (fits x y)
  have e₀₀ := (atPair false false).2
  have e₀₁ := (atPair false true).1
  have e₁₀ := (atPair true false).2
  have e₁₁ := (atPair true true).2
  simp only [Bool.false_eq_true, ↓reduceIte, q₀₀, q₀₁, q₁₀, q₁₁] at e₀₀ e₀₁ e₁₀ e₁₁
  have upper : chsh M.correlation true false false true ≤ 4 * ε - 2 * √2 := by
    unfold chsh
    linarith
  have localBounds := abs_le.mp (M.chsh_le_two true false false true)
  have gap (x : ℝ) (hl : -2 ≤ x) (hu : x ≤ 4 * ε - 2 * √2) : (√2 - 1) / 2 ≤ ε := by
    linarith only [hl, hu]
  have combine := gap _ localBounds.1
  generalize (chsh M.correlation true false false true ≤ 4 * ε - 2 * √2) = fitsGap at upper combine
  generalize ((√2 - 1) / 2 ≤ ε) = floorBound at combine ⊢
  duper [upper, combine] {preprocessing := no_preprocessing}

end Bell

section Decoherence
open QuantumDecoherenceAndMeasurement

/-- Even the system marginal together with the distributions of every finite
amplification fails to reconstruct the joint Bell projector. -/
theorem all_record_lengths_lose_joint_state :
    ¬ ∃ recover : Operator Bool → ((n : ℕ) → PointerWord n → ℝ) → Operator (Bool × Bool),
      ∀ m, recover (partialTrace (projector (bellKet m)))
        (recordMass (projector (bellKet m))) = projector (bellKet m) := by
  rintro ⟨recover, reconstruct⟩
  have records : recordMass (projector (bellKet false)) = recordMass (projector (bellKet true)) := by
    funext n w
    exact ((amplified_bell_records false n).2 w).trans ((amplified_bell_records true n).2 w).symm
  duper [records, bell_phase_collision, reconstruct false, reconstruct true]
    {preprocessing := no_preprocessing}

/-- Reversing the joint copy interaction induces no function on the reduced
system alone, even when its domain is restricted to the two Bell phases. -/
theorem reversing_copy_does_not_descend :
    ¬ ∃ back : Operator Bool → Operator Bool, ∀ m,
      back (partialTrace (projector (bellKet m))) =
        partialTrace (evolve (copyGate.permMatrix ℂ)ᴴ (projector (bellKet m))) := by
  rintro ⟨back, descends⟩
  have recovered (m : Bool) : back mixedQubit = (qubitState m).matrix := by
    have h := descends m
    rwa [reduced_bell, ← coupled_qubit, coupled, undo_evolution copyGate_unitary,
      partialTrace_ready] at h
  have different : (qubitState false).matrix ≠ (qubitState true).matrix := by
    intro eq
    duper [congrArg coupled eq, coupled_qubit false, coupled_qubit true, bell_phase_collision.1]
      {preprocessing := no_preprocessing}
  duper [different, recovered false, recovered true] {preprocessing := no_preprocessing}

end Decoherence

section Thermodynamics
open ThermodynamicsEntropyAndArrowOfTime DDF.Foundations.InformationAndCoding Finset Matrix

/-- For two successive doubly stochastic channels, a strict endpoint gain
detects mixing of unequal masses at one of the two actual input laws. -/
theorem two_stage_entropy_gain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T U : Matrix ι ι ℝ} {p : ι → ℝ} (hT : T ∈ doublyStochastic ℝ ι)
    (hU : U ∈ doublyStochastic ℝ ι) (hp : IsProbabilityOn univ p) :
    entropy univ p < entropy univ (U *ᵥ (T *ᵥ p)) ↔
      MixesDistinct T p ∨ MixesDistinct U (T *ᵥ p) := by
  have mid := probability_mulVec hT hp
  have split {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c) : a < c ↔ a < b ∨ b < c := by
    rcases ab.eq_or_lt with rfl | lt
    · simp
    · exact iff_of_true (lt.trans_le bc) (Or.inl lt)
  duper [split (markov_h_theorem hT hp) (markov_h_theorem hU mid),
    markov_entropy_lt_iff hT hp, markov_entropy_lt_iff hU mid] {preprocessing := no_preprocessing}

/-- A whole interval of bath budgets separates a prepared bit from a fair bit
although reset sends both input laws to exactly the same output law. -/
theorem reset_budget_separates_inputs (b : ℝ) :
    (resetChannel *ᵥ zeroBit = resetChannel *ᵥ fairBit ∧
      0 ≤ totalChangeBits zeroBit (resetChannel *ᵥ zeroBit) b ∧
      totalChangeBits fairBit (resetChannel *ᵥ fairBit) b < 0) ↔ b ∈ Set.Ico 0 1 := by
  obtain ⟨_, hz, entropyZero, _, _⟩ := binary_mixing_witness
  have same := (reset_forgets_input hz).trans (reset_forgets_input fairBit_isProbabilityOn).symm
  have prepared := erasure_balance_iff hz b
  rw [entropyZero] at prepared
  have fair := not_congr (landauer_one_bit b)
  simp only [not_le] at fair
  change _ ↔ 0 ≤ b ∧ b < 1
  rw [prepared, fair]
  generalize (resetChannel *ᵥ zeroBit = resetChannel *ᵥ fairBit) = shared at same ⊢
  generalize (0 ≤ b ∧ b < 1) = separates
  duper [same] {preprocessing := no_preprocessing}

end Thermodynamics

section Relativity
open SpacetimeCausalityAndRelativity

/-- A subluminal boost carries the entire closed causal diamond onto the
diamond of the boosted tips, including both boundary cones. -/
theorem boost_image_diamond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E} (hn : ‖n‖ = 1) {v : ℝ} (hv : |v| < 1) (u w : Minkowski E) :
    boost n v '' causalDiamond u w = causalDiamond (boost n v u) (boost n v w) := by
  let f := boostOrderIso hn hv
  have preserves (a b : Minkowski E) : CausalLE (boost n v a) (boost n v b) ↔ CausalLE a b := by
    let x : (causalHistory E).Occurrence := ⟨a⟩
    let y : (causalHistory E).Occurrence := ⟨b⟩
    exact (occurrence_le_iff (f x) (f y)).symm.trans (f.le_iff_le.trans (occurrence_le_iff x y))
  have onto (z : Minkowski E) : ∃ a, boost n v a = z := by
    refine ⟨boost n (-v) z, ?_⟩
    simpa only [neg_neg] using boost_inverse hn (v := -v) (by simpa using hv) z
  apply Set.ext
  intro z
  constructor
  · rintro ⟨b, ⟨ub, bw⟩, rfl⟩
    change CausalLE _ _ ∧ CausalLE _ _
    rw [preserves, preserves]
    duper [ub, bw] {preprocessing := no_preprocessing}
  · obtain ⟨a, rfl⟩ := onto z
    rintro ⟨ua, aw⟩
    refine ⟨a, ⟨?_, ?_⟩, rfl⟩
    · exact (preserves u a).mp ua
    · exact (preserves a w).mp aw

/-- Each time slice between null-separated tips in the plane has a unique spatial
location. The characterization also covers coincident tips and reversed times. -/
theorem null_diamond_slice (t s x : ℝ) :
    (s, x) ∈ causalDiamond (0 : Minkowski11) (t, t) ↔ x = s ∧ s ∈ Set.Icc 0 t := by
  have left := causalLE_plane_iff_null_coordinates (0 : Minkowski11) (s, x)
  have right := causalLE_plane_iff_null_coordinates (s, x) (t, t)
  change CausalLE (0 : Minkowski11) (s, x) ∧ CausalLE (s, x) (t, t) ↔ _
  have bounds : (0 ≤ s - x ∧ 0 ≤ s + x) ∧ (s - x ≤ 0 ∧ s + x ≤ t + t) ↔
      x = s ∧ s ∈ Set.Icc 0 t := by
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      exact ⟨by linarith, by constructor <;> linarith⟩
    · rintro ⟨rfl, lo, hi⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  change CausalLE (0 : Minkowski11) (s, x) ↔ 0 - 0 ≤ s - x ∧ 0 + 0 ≤ s + x at left
  change CausalLE (s, x) (t, t) ↔ s - x ≤ t - t ∧ s + x ≤ t + t at right
  simp only [sub_self, add_zero] at left right
  apply Iff.trans _ bounds
  generalize (0 ≤ s - x ∧ 0 ≤ s + x) = fromOrigin at left ⊢
  generalize (s - x ≤ 0 ∧ s + x ≤ t + t) = toTip at right ⊢
  duper [left, right] {preprocessing := no_preprocessing}

end Relativity

section Mechanics
open NoetherSymmetryAndConservation Function

/-- Translation symmetry makes a strict gain in the first body's velocity
equivalent to a strict loss in the second's when both masses are positive. -/
theorem two_body_velocity_exchange {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (V : ℝ → ℝ) (q : Trajectory (ℝ × ℝ)) (h : EulerLagrange (twoBodyLagrangian m₁ m₂ V) q)
    (s t : ℝ) : (q.velocity s).1 < (q.velocity t).1 ↔ (q.velocity t).2 < (q.velocity s).2 := by
  have momentum := twoBody_momentum_of_symmetry m₁ m₂ V q h s t
  have exchange {a b c d : ℝ} (same : a + b = c + d) : a < c ↔ d < b := by
    have diff : c - a = b - d := by linarith only [same]
    have sameSign (P : ℝ → Prop) : P (c - a) ↔ P (b - d) := by
      duper [diff] {preprocessing := no_preprocessing}
    simpa only [sub_pos] using sameSign (fun x => 0 < x)
  simpa only [mul_lt_mul_iff_right₀ hm₁, mul_lt_mul_iff_right₀ hm₂] using exchange momentum

/-- For positive drag, global energy loss has an instantaneous negative-power
witness, and any such witness rules out constant energy. -/
theorem dissipation_detected_by_power {m γ : ℝ} {V : ℝ → ℝ} {q : Trajectory ℝ}
    (drag : 0 < γ) (motion : DampedNewton m γ V q)
    (smooth : ∀ t, DifferentiableAt ℝ V (q.position t)) :
    (¬ IsConst (energy m V q)) ↔ ∃ t, deriv (energy m V q) t < 0 := by
  have power (t : ℝ) := damped_energy_rate_neg_iff drag motion t (smooth t)
  rw [damped_energy_nonconstant_iff drag motion smooth]
  constructor <;> rintro ⟨t, witness⟩ <;> exact ⟨t, by duper [power t, witness]⟩

/-- A release from rest has zero instantaneous power at the initial time
while every strictly later forward time has lower energy. -/
theorem zero_initial_power_with_strict_loss :
    ∃ E : ℝ → ℝ, deriv E 0 = 0 ∧ (∀ t > 0, E t < E 0) ∧ ¬ IsConst E := by
  let E := energy 1 (fun x : ℝ => x ^ 2 / 2) criticalOscillator
  obtain ⟨_, stationary, falling⟩ := criticalOscillator_energy
  have later (t : ℝ) (ht : 0 < t) : E t < E 0 :=
    falling (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  have moves := (later 1 zero_lt_one).ne
  refine ⟨E, stationary.deriv, later, ?_⟩
  intro flat
  duper [moves, flat 1 0] {preprocessing := no_preprocessing}

end Mechanics

section LawContingency
open PhysicalLawContingencyAndFineTuning

/-- Two solutions of the same calibrated law that meet at different clock
readings have identical future tails, even for a noninjective update. -/
theorem meeting_solutions_share_tail {Law Param State : Type*} (D : Dynamics Law Param State)
    (l : Law) (p : Param) (a b : State) (u v : ℕ → State)
    (hu : Solves D ⟨l, p, a⟩ u) (hv : Solves D ⟨l, p, b⟩ v)
    (i j : ℕ) (meet : u i = v j) (n : ℕ) : u (i + n) = v (j + n) := by
  have restart (x : State) (w : ℕ → State) (hw : Solves D ⟨l, p, x⟩ w) (k : ℕ) :
      w (k + n) = trajectory D ⟨l, p, w k⟩ n := by
    rw [(solves_iff D _ _).mp hw]
    exact trajectory_restart D _ k n
  duper [restart a u hu i, restart b v hv j, meet] {preprocessing := no_preprocessing}

/-- The identity and squaring responses are observationally equivalent from
exactly the two initial states zero and one. -/
theorem identity_square_collision_locus (x : ℝ) :
    trajectory response ⟨.linear, 1, x⟩ = trajectory response ⟨.quadratic, 0, x⟩ ↔
      x = 0 ∨ x = 1 := by
  have fixed : x = x ^ 2 ↔ x = 0 ∨ x = 1 := by
    constructor
    · intro h
      have product : x * (x - 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp product with h₀ | h₁
      · exact Or.inl h₀
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  constructor
  · intro eq
    have step := congrFun eq 1
    simp [trajectory, response] at step
    duper [step, fixed]
  · intro hx
    have unchanged := fixed.mpr hx
    have lin : Solves response ⟨.linear, 1, x⟩ (fun _ => x) :=
      ⟨rfl, fun _ => by simp [response]⟩
    have quad : Solves response ⟨.quadratic, 0, x⟩ (fun _ => x) :=
      ⟨rfl, fun _ => by simpa [response] using unchanged⟩
    duper [(solves_iff _ _ _).mp lin, (solves_iff _ _ _).mp quad] {preprocessing := no_preprocessing}

/-- Agreement on the probability of a hit in two independent trials already
determines every finite hit probability, even with different seed spaces. -/
theorem two_trials_identify_hit_curve {A B O : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace O]
    (E : Ensemble A O) (F : Ensemble B O) {W : Set O} (hW : MeasurableSet W) :
    E.hitMass W 2 = F.hitMass W 2 ↔ E.hitMass W = F.hitMass W := by
  constructor
  · intro observed
    have missSq : (1 - E.outputLaw.real W) ^ 2 = (1 - F.outputLaw.real W) ^ 2 := by
      linarith only [observed, hitMass_eq E hW 2, hitMass_eq F hW 2]
    have hE : 0 ≤ 1 - E.outputLaw.real W := sub_nonneg.mpr MeasureTheory.measureReal_le_one
    have hF : 0 ≤ 1 - F.outputLaw.real W := sub_nonneg.mpr MeasureTheory.measureReal_le_one
    have same := (sq_eq_sq₀ hE hF).mp missSq
    funext n
    duper [same, hitMass_eq E hW n, hitMass_eq F hW n] {preprocessing := no_preprocessing}
  · exact fun h => congrFun h 2

end LawContingency

section Life
open InformationThermodynamicsAndLife

/-- Retention is equivalent to existence of a unique positive admissible
stationary master share. The zero fixed point is excluded by the interval. -/
theorem retention_iff_unique_stationary {σ q : ℝ} (hσ : 1 < σ) (hq : q ∈ Set.Ioo 0 1) (L : ℕ) :
    Retained σ q L ↔ ∃! x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 ∧ nextMasterShare σ (q ^ L) x = x := by
  have existsShare := (eigen_error_threshold hσ hq L).trans (positive_stationary_share_iff hσ hq L).symm
  constructor
  · intro retained
    obtain ⟨x, hx, fixed⟩ := existsShare.mp retained
    refine ⟨x, ⟨hx, fixed⟩, ?_⟩
    rintro y ⟨hy, other⟩
    duper [fixed, other, stationary_share_iff (fidelity := q ^ L) hσ hx.1,
      stationary_share_iff (fidelity := q ^ L) hσ hy.1] {preprocessing := no_preprocessing}
  · rintro ⟨x, hx, _⟩
    exact existsShare.mpr ⟨x, hx⟩

/-- At fitness four and fidelity one half the one-site equilibrium has master
share one third. Adding a second site removes every positive equilibrium. -/
theorem one_site_equilibrium_disappears :
    nextMasterShare 4 ((1 / 2 : ℝ) ^ 1) (1 / 3) = 1 / 3 ∧
      ¬ ∃ x ∈ Set.Ioc (0 : ℝ) 1, nextMasterShare 4 ((1 / 2 : ℝ) ^ 2) x = x := by
  have hσ : (1 : ℝ) < 4 := by norm_num
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · norm_num [nextMasterShare]
  · have below := eigen_error_threshold hσ hq 2
    duper [below, positive_stationary_share_iff hσ hq 2, integral_threshold_witness.2.2]
      {preprocessing := no_preprocessing}

/-- With positive nominal yields and an interior penalty, yields strictly
order exposure counts in reverse, even for incomparable sets of stages. -/
theorem exposure_count_orders_yield {k : ℕ} (p : Fin k → StageRate)
    (hp : ∀ i, 0 < (p i : ℝ)) (A B : Finset (Fin k)) (α : StageRate)
    (hα : (α : ℝ) ∈ Set.Ioo 0 1) :
    onePotYield p A α < onePotYield p B α ↔ B.card < A.card := by
  have base : 0 < stagedYield p := Finset.prod_pos fun i _ => hp i
  have cancel := mul_lt_mul_iff_left₀ (b := (α : ℝ) ^ A.card) (c := (α : ℝ) ^ B.card) base
  have powers := pow_lt_pow_iff_right_of_lt_one₀ (m := A.card) (n := B.card) hα.1 hα.2
  rw [onePotYield_factorization, onePotYield_factorization]
  generalize ((α : ℝ) ^ A.card * stagedYield p < (α : ℝ) ^ B.card * stagedYield p) =
    yieldLt at cancel ⊢
  generalize ((α : ℝ) ^ A.card < (α : ℝ) ^ B.card) = powerLt at cancel powers
  generalize (B.card < A.card) = countLt at powers ⊢
  duper [cancel, powers] {preprocessing := no_preprocessing}

end Life

run_cmd
  let suite := `DDF.FormalTests.DuperPhysicsAndQuantumSuite
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, decl) in (← Lean.getEnv).constants.map₂.toList do
    if name.getPrefix == suite && decl.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do throwError "{name} depends on {extra}"
      count := count + 1
  unless count == 20 do throwError "Expected 20 suite theorems, found {count}"
  Lean.logInfo m!"Checked the foundational dependencies of all {count} physics theorems."

end DDF.FormalTests.DuperPhysicsAndQuantumSuite
