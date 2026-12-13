import DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
import DDF.Groundings.QuantumInfoEntropyDPIBridge

/-!
# Finite-blocklength asymmetric hypothesis testing

The decision to accept the null has probability T(x) at observation x.
Logarithms and binary entropy are in nats. The finite real KL statements
assume support inclusion. The extended binary inequality also covers
singular alternatives.
-/

namespace DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength

open Finset
open DDF.Foundations.InformationAndCoding
open DDF.Interop.MathlibKLDataProcessing
open DDF.Groundings.QuantumInfoEntropyDPIBridge
open scoped ENNReal

noncomputable section

variable {X : Type*} [Fintype X] {p q : X → ℝ}

/-- A randomized decision rule, including arbitrary randomization on ties. -/
abbrev Test (X : Type*) := X → Set.Icc (0 : ℝ) 1

def accept (p : X → ℝ) (T : Test X) : ℝ := ∑ x, p x * T x

def alpha (p : X → ℝ) (T : Test X) : ℝ := 1 - accept p T

def beta (q : X → ℝ) (T : Test X) : ℝ := accept q T

theorem accept_mem (hp : IsProbabilityOn univ p) (T : Test X) :
    accept p T ∈ Set.Icc 0 1 := by
  constructor
  · exact sum_nonneg fun x hx ↦ mul_nonneg (hp.1 x hx) (T x).2.1
  · calc
      _ ≤ ∑ x, p x * 1 := sum_le_sum fun x hx ↦
        mul_le_mul_of_nonneg_left (T x).2.2 (hp.1 x hx)
      _ = 1 := by simpa using hp.2

/-- Accept above the likelihood threshold, reject below, randomize at equality. -/
def likelihoodTest (p q : X → ℝ) (c : ℝ) (tie : Test X) : Test X := fun x ↦
  if c * q x < p x then ⟨1, by simp⟩
  else if p x < c * q x then ⟨0, by simp⟩ else tie x

/-- Exact minimum weighted error, including zero masses and likelihood ties. -/
theorem neymanPearson_risk (hp : IsProbabilityOn univ p) (q : X → ℝ) (c : ℝ) (tie : Test X) :
    alpha p (likelihoodTest p q c tie) + c * beta q (likelihoodTest p q c tie) =
      ∑ x, min (p x) (c * q x) := by
  unfold alpha beta accept
  rw [Finset.mul_sum]
  suffices h : ∑ x, (p x - p x * (likelihoodTest p q c tie x : ℝ) +
      c * (q x * (likelihoodTest p q c tie x : ℝ))) = ∑ x, min (p x) (c * q x) by
    simp only [sum_add_distrib, sum_sub_distrib, hp.2] at h
    linarith
  apply sum_congr rfl
  intro x _
  unfold likelihoodTest
  split_ifs with h h'
  · simp [min_eq_right h.le]
  · simp [min_eq_left h'.le]
  · rw [show p x = c * q x by linarith]
    simp
    ring

theorem neymanPearson (hp : IsProbabilityOn univ p) (q : X → ℝ) (c : ℝ)
    (tie T : Test X) :
    alpha p (likelihoodTest p q c tie) + c * beta q (likelihoodTest p q c tie) ≤
      alpha p T + c * beta q T := by
  rw [neymanPearson_risk hp]
  have h : ∑ x, min (p x) (c * q x) ≤
      ∑ x, (p x * (1 - (T x : ℝ)) + (c * q x) * T x) := by
    apply sum_le_sum
    intro x _
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left (p x) (c * q x))
      (sub_nonneg.mpr (T x).2.2)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right (p x) (c * q x)) (T x).2.1
    linarith
  simpa only [mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, hp.2, mul_assoc,
    ← Finset.mul_sum, alpha, beta, accept] using h

/-- Binary stochastic kernel of a randomized decision rule. -/
def binaryRows (T : Test X) (x : X) (b : Bool) : ℝ :=
  if b then T x else 1 - (T x : ℝ)

omit [Fintype X] in
theorem binaryRows_prob (T : Test X) (x : X) : IsProbabilityOn univ (binaryRows T x) := by
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · cases b
    · exact sub_nonneg.mpr (T x).2.2
    · exact (T x).2.1
  · simp [binaryRows]

private theorem output_true (T : Test X) : outputMass p (binaryRows T) true = accept p T := rfl

private theorem output_false (hp : IsProbabilityOn univ p) (T : Test X) :
    outputMass p (binaryRows T) false = alpha p T := by
  change ∑ x, p x * (1 - (T x : ℝ)) = _
  simp only [mul_sub, mul_one, sum_sub_distrib, hp.2, alpha, accept]

/-- Relative entropy in nats on compatible finite supports. -/
def klNats (p q : X → ℝ) : ℝ := ∑ x, p x * Real.log (p x / q x)

/-- Binary data processing in extended reals, including singular inputs. -/
theorem binaryDPI_extended (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (T : Test X) :
    extendedKL (outputMass_isProbabilityOn hp (binaryRows_prob T))
        (outputMass_isProbabilityOn hq (binaryRows_prob T)) ≤ extendedKL hp hq :=
  extendedKL_outputMass_le hp hq (binaryRows_prob T)

/-- The exact two-outcome KL inequality for arbitrary randomized tests. -/
theorem binaryDPI (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) (T : Test X) :
    (1 - alpha p T) * Real.log ((1 - alpha p T) / beta q T) +
      alpha p T * Real.log (alpha p T / (1 - beta q T)) ≤ klNats p q := by
  have h := klDivergence_outputMass_le hp hq (binaryRows_prob T) hs
  unfold klDivergence at h
  replace h := (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1 : ℝ) < 2))).1 h
  simpa only [Fintype.sum_bool, output_true, output_false hp, output_false hq, alpha, beta, sub_sub_cancel,
    klNats] using h

/-- Product masses on length-n words, including the empty word. -/
def iid (p : X → ℝ) (n : ℕ) (w : Fin n → X) : ℝ := ∏ i, p (w i)

theorem iid_prob (hp : IsProbabilityOn univ p) (n : ℕ) :
    IsProbabilityOn univ (iid p n) := by
  refine ⟨fun w _ ↦ prod_nonneg fun i _ ↦ hp.1 _ (mem_univ _), ?_⟩
  simp [iid, ← Fintype.prod_sum, hp.2]

theorem iid_support (hp : IsProbabilityOn univ p) (hs : SupportIncluded univ p q) (n : ℕ) :
    SupportIncluded univ (iid p n) (iid q n) := by
  intro w _ hw
  apply prod_pos
  intro i _
  apply hs _ (mem_univ _)
  apply lt_of_le_of_ne (hp.1 _ (mem_univ _))
  intro hz
  exact hw.ne' (Finset.prod_eq_zero (mem_univ i) hz.symm)

private theorem sum_cons {n : ℕ} (f : (Fin (n+1) → X) → ℝ) :
    ∑ w, f w = ∑ x, ∑ w, f (Fin.cons x w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ X)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem kl_atom_mul {a b u v : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hb : 0 < a → 0 < b) (hv : 0 < u → 0 < v) :
    (a*u) * Real.log ((a*u)/(b*v)) =
      a * Real.log (a/b) * u + a * (u * Real.log (u/v)) := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rcases hu.eq_or_lt with g | g
  · simp [← g]
  rw [mul_div_mul_comm, Real.log_mul (div_pos h (hb h)).ne' (div_pos g (hv g)).ne']
  ring

theorem iid_kl (hp : IsProbabilityOn univ p)
    (hs : SupportIncluded univ p q) (n : ℕ) :
    klNats (iid p n) (iid q n) = n * klNats p q := by
  induction n with
  | zero => simp [klNats, iid]
  | succ n ih =>
    change (∑ w, _) = _
    rw [sum_cons]
    have cons (r : X → ℝ) (x : X) (w : Fin n → X) :
        iid r (n+1) (Fin.cons x w) = r x * iid r n w := by simp [iid, Fin.prod_univ_succ]
    simp_rw [cons, kl_atom_mul (hp.1 _ (mem_univ _)) ((iid_prob hp n).1 _ (mem_univ _))
      (hs _ (mem_univ _)) (iid_support hp hs n _ (mem_univ _))]
    simp only [sum_add_distrib, ← Finset.mul_sum, (iid_prob hp n).2, mul_one,
      ← Finset.sum_mul, hp.2, one_mul, Nat.cast_succ]
    change klNats p q + klNats (iid p n) (iid q n) = _
    rw [ih]
    ring


/-- Least attainable Type-II error at a prescribed Type-I tolerance. -/
def optimalBeta (p q : X → ℝ) (ε : ℝ) : ℝ :=
  sInf {b | ∃ T : Test X, alpha p T ≤ ε ∧ beta q T = b}

private theorem calibrated_lower (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) (T : Test X) {ε : ℝ} (hε : ε < 1)
    (he : alpha p T = ε) :
    Real.exp (-(klNats p q + Real.binEntropy ε) / (1 - ε)) ≤ beta q T := by
  have hout := outputMass_supportIncluded hp hq (binaryRows_prob T) hs
  have ha : 0 < accept p T := by unfold alpha at he; linarith
  have hb : 0 < beta q T := hout true (mem_univ _) ha
  have ha' : 0 ≤ ε := by rw [← he]; exact sub_nonneg.mpr (accept_mem hp T).2
  have hrest : ε * Real.log ε ≤ ε * Real.log (ε / (1 - beta q T)) := by
    rcases ha'.eq_or_lt with hz | hz
    · simp [← hz]
    · have hf := hout false (mem_univ _) (by rwa [output_false hp, he])
      rw [output_false hq] at hf
      change 0 < 1 - beta q T at hf
      have hm := Real.log_nonpos hf.le (by unfold beta; linarith [(accept_mem hq T).1])
      rw [Real.log_div hz.ne' hf.ne']
      exact mul_le_mul_of_nonneg_left (by linarith) hz.le
  have h := binaryDPI hp hq hs T
  rw [he, Real.log_div (sub_pos.mpr hε).ne' hb.ne'] at h
  rw [← Real.le_log_iff_exp_le hb, div_le_iff₀ (sub_pos.mpr hε)]
  simp only [Real.binEntropy, Real.log_inv]
  linarith

/-- Calibration by independent rejection reaches any larger tolerance,
even where binary entropy is decreasing. -/
theorem beta_lower (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) (T : Test X) {ε : ℝ} (hε : ε < 1)
    (he : alpha p T ≤ ε) :
    Real.exp (-(klNats p q + Real.binEntropy ε) / (1 - ε)) ≤ beta q T := by
  let s := (1 - ε) / accept p T
  have hl : 1 - ε ≤ accept p T := by unfold alpha at he; linarith
  have ha := lt_of_lt_of_le (sub_pos.mpr hε) hl
  have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hε.le) ha.le
  have hs₁ : s ≤ 1 := (div_le_one ha).2 hl
  let U : Test X := fun x ↦ ⟨s * T x, mul_nonneg hs₀ (T x).2.1,
    (mul_le_of_le_one_left (T x).2.1 hs₁).trans (T x).2.2⟩
  have thin (r : X → ℝ) : accept r U = s * accept r T := by
    unfold accept
    rw [Finset.mul_sum]
    exact sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
  have hU : alpha p U = ε := by
    rw [alpha, thin, show s * accept p T = 1 - ε from div_mul_cancel₀ _ ha.ne']
    ring
  apply (calibrated_lower hp hq hs U hε hU).trans
  change accept q U ≤ accept q T
  rw [thin]
  exact mul_le_of_le_one_left (accept_mem hq T).1 hs₁

theorem optimalBeta_lower (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1) :
    Real.exp (-(klNats p q + Real.binEntropy ε) / (1 - ε)) ≤ optimalBeta p q ε := by
  let T : Test X := fun _ ↦ ⟨1, by simp⟩
  have ha : alpha p T = 0 := by simp [alpha, accept, T, hp.2]
  unfold optimalBeta
  refine le_csInf ?_ ?_
  · exact ⟨beta q T, T, ha ▸ hε₀, rfl⟩
  rintro _ ⟨U, hU, rfl⟩
  exact beta_lower hp hq hs U hε hU

/-- Finite-block converse for the optimized error. All logarithms are natural. -/
theorem stein_exponent_upper (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {n : ℕ} (hn : 0 < n)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1) :
    -Real.log (optimalBeta (iid p n) (iid q n) ε) / n ≤
      klNats p q / (1 - ε) + Real.binEntropy ε / (n * (1 - ε)) := by
  have h := optimalBeta_lower (iid_prob hp n) (iid_prob hq n) (iid_support hp hs n) hε₀ hε
  rw [iid_kl hp hs] at h
  have hpos := lt_of_lt_of_le (Real.exp_pos _) h
  have hlog := (Real.le_log_iff_exp_le hpos).2 h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  apply le_trans (neg_le_neg hlog)
  field_simp
  rfl


section Quantum

open Matrix
open scoped MatrixOrder ComplexOrder
open DDF.FrontierDiscovery.NonCommutativeOperatorInequalitiesAndTraceBounds
open DDF.Physics.QuantumStatesAndObservables (ProjectiveMeasurement)

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The accept effect of a binary POVM in the Loewner interval [0,I]. -/
abbrev Effect (d : Type*) [Fintype d] [DecidableEq d] :=
  Set.Icc (0 : HermitianMat d ℂ) 1

def binaryPOVM (T : Effect d) : POVM Bool d where
  mats b := if b then T.val else 1 - T.val
  nonneg b := by cases b <;> simp [T.2.1, sub_nonneg.mpr T.2.2]
  normalized := by simp

def quantumBeta (σ : MState d) (T : Effect d) := inner ℝ T.val σ.M

def quantumAlpha (ρ : MState d) (T : Effect d) := 1 - quantumBeta ρ T

theorem quantumBeta_trace (σ : MState d) (T : Effect d) :
    quantumBeta σ T = (T.val.mat * σ.m).trace.re :=
  HermitianMat.inner_eq_re_trace _ _

theorem quantumAlpha_trace (ρ : MState d) (T : Effect d) :
    quantumAlpha ρ T = 1 - (T.val.mat * ρ.m).trace.re := by
  rw [quantumAlpha, quantumBeta_trace]

theorem quantum_errors_measure (ρ σ : MState d) (T : Effect d) :
    ((binaryPOVM T).measure ρ false : ℝ) = quantumAlpha ρ T ∧
      ((binaryPOVM T).measure σ true : ℝ) = quantumBeta σ T := by
  refine ⟨?_, rfl⟩
  change inner ℝ (1 - T.val) ρ.M = _
  simp [inner_sub_left, quantumAlpha, quantumBeta]

/-- Natural-log quantum relative entropy contracts to the extended binary KL. -/
theorem quantum_binaryDPI (ρ σ : MState d) (T : Effect d) :
    ENNReal.ofReal (Real.log 2) *
      extendedKL (outcome_isProbabilityOn (binaryPOVM T) ρ)
        (outcome_isProbabilityOn (binaryPOVM T) σ) ≤ 𝐃(ρ‖σ) := by
  have h := sandwichedRenyiEntropy_DPI_eq_one ρ σ (binaryPOVM T).measureDiscard
  rw [POVM.measureDiscard_apply, POVM.measureDiscard_apply] at h
  rw [← diagonal_relativeEntropy]
  exact h

/-- Spectral likelihood test for arbitrary density operators. -/
def quantumLikelihoodTest (ρ σ : MState d) (c : ℝ) : Effect d :=
  ⟨HermitianMat.projLE (c • σ.M) ρ.M, HermitianMat.projLE_nonneg _ _,
    HermitianMat.projLE_le_one _ _⟩

private theorem projector_attains (A : HermitianMat d ℂ) :
    inner ℝ (HermitianMat.projLE 0 A) A = A⁺.trace := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.projLE_zero_cfc,
    HermitianMat.posPart_eq_cfc_ite]
  nth_rw 2 [← A.cfc_id]
  rw [← HermitianMat.mat_cfc_mul_apply]
  congr 4
  funext x
  split_ifs <;> simp_all

/-- The quantum likelihood projector minimizes the weighted sum of errors,
including for commuting hypotheses with degenerate joint eigenspaces. -/
theorem quantum_neymanPearson (ρ σ : MState d) (c : ℝ) (T : Effect d) :
    quantumAlpha ρ (quantumLikelihoodTest ρ σ c) +
        c * quantumBeta σ (quantumLikelihoodTest ρ σ c) ≤
      quantumAlpha ρ T + c * quantumBeta σ T := by
  let A := ρ.M - c • σ.M
  have h := (HermitianMat.inner_mono T.2.1 (HermitianMat.posPart_le (A := A))).trans
    (HermitianMat.inner_mono' (HermitianMat.posPart_nonneg A) T.2.2)
  rw [HermitianMat.one_inner, ← projector_attains] at h
  have hproj : HermitianMat.projLE 0 A = (quantumLikelihoodTest ρ σ c).val := by
    simp [quantumLikelihoodTest, HermitianMat.projLE_def, A]
  rw [hproj] at h
  simp only [A, inner_sub_right, HermitianMat.inner_smul_right] at h
  unfold quantumAlpha quantumBeta
  linarith

variable {m k : ℕ}

private def specType (σ : MState (Fin m)) := spectrum ℝ σ.m

private instance (σ : MState (Fin m)) : Fintype (specType σ) :=
  Fintype.ofFinite (spectrum ℝ σ.m)

/-- Number of distinct spectral values, including zero if it is an eigenvalue. -/
def spectralCount (σ : MState (Fin m)) := Fintype.card (specType σ)

theorem spectralCount_eq (σ : MState (Fin m)) :
    spectralCount σ = Nat.card (spectrum ℝ σ.m) :=
  (Nat.card_eq_fintype_card (α := specType σ)).symm

private def spectralValue (σ : MState (Fin m)) (j : Fin (spectralCount σ)) : spectrum ℝ σ.m :=
  (Fintype.equivFin (specType σ)).symm j

private def indicatorAt (a x : ℝ) : ℝ := if x = a then 1 else 0

private def spectralBlock (σ : MState (Fin m)) (j : Fin (spectralCount σ)) :=
  σ.M.cfc (indicatorAt (spectralValue σ j).val)

/-- One projector per distinct eigenvalue, regardless of its multiplicity. -/
def spectralMeasurement (σ : MState (Fin m)) :
    ProjectiveMeasurement (Fin m) (Fin (spectralCount σ)) where
  proj j := (spectralBlock σ j).mat
  hermitian j := (spectralBlock σ j).H
  idempotent j := by
    unfold spectralBlock
    rw [← HermitianMat.mat_cfc_mul_apply]
    congr 2
    funext x
    simp [indicatorAt]
  orthogonal i j hij := by
    have hne : (spectralValue σ i).val ≠ (spectralValue σ j).val := fun h ↦
      hij ((Fintype.equivFin (specType σ)).symm.injective (Subtype.ext h))
    unfold spectralBlock
    rw [← HermitianMat.mat_cfc_mul_apply]
    have hz : (fun x ↦ indicatorAt (spectralValue σ i).val x *
        indicatorAt (spectralValue σ j).val x) = fun _ ↦ 0 := by
      funext x
      simp [indicatorAt]
      grind
    simp [hz]
  complete := by
    classical
    unfold spectralBlock
    simp only [HermitianMat.mat_cfc]
    rw [← cfc_sum_univ]
    apply (_root_.cfc_congr (g := fun _ : ℝ ↦ 1) ?_).trans
      (cfc_one (R := ℝ) (ha := σ.Hermitian))
    intro x hx
    simp only [Finset.sum_apply]
    change (∑ j, indicatorAt (spectralValue σ j).val x) = 1
    let a : specType σ := (⟨x, hx⟩ : spectrum ℝ σ.m)
    let j : Fin (spectralCount σ) := Fintype.equivFin (specType σ) a
    have hj : spectralValue σ j = a := (Fintype.equivFin (specType σ)).symm_apply_apply a
    rw [Fintype.sum_eq_single j]
    · simp [indicatorAt, hj, a]
    · intro i hi
      apply ite_eq_right
      intro he
      apply hi
      apply (Fintype.equivFin (specType σ)).symm.injective
      exact (Subtype.ext he.symm : spectralValue σ i = a).trans hj.symm

private theorem spectralBlock_mul (σ : MState (Fin m)) (j : Fin (spectralCount σ)) :
    (spectralMeasurement σ).proj j * σ.m =
      (spectralValue σ j).val • (spectralMeasurement σ).proj j := by
  change (σ.M.cfc _).mat * σ.M.mat = _ • (σ.M.cfc _).mat
  nth_rw 2 [← σ.M.cfc_id]
  rw [← HermitianMat.mat_cfc_mul_apply, ← HermitianMat.mat_smul, ← HermitianMat.cfc_const_mul]
  congr 2
  funext x
  simp [indicatorAt, ite_mul, mul_ite]
  split_ifs <;> simp_all

private theorem spectralBlock_commute (σ : MState (Fin m)) (j : Fin (spectralCount σ)) :
    Commute ((spectralMeasurement σ).proj j) σ.m := by
  change Commute (σ.M.cfc _).mat σ.M.mat
  simpa only [HermitianMat.cfc_id] using σ.M.cfc_self_commute (indicatorAt (spectralValue σ j).val) id

private def pinchHermitian (P : ProjectiveMeasurement (Fin m) (Fin k))
    (A : HermitianMat (Fin m) ℂ) : HermitianMat (Fin m) ℂ :=
  ⟨pinch P A.mat, by change (pinch P A.mat)ᴴ = _; rw [← pinch_conjTranspose, A.H.eq]⟩

/-- The Heisenberg-picture pinching of the accept effect is a valid test. -/
def pinchTest (P : ProjectiveMeasurement (Fin m) (Fin k)) (T : Effect (Fin m)) : Effect (Fin m) :=
  ⟨pinchHermitian P T.val, HermitianMat.zero_le_iff.mpr
    (pinch_posSemidef P (HermitianMat.zero_le_iff.mp T.2.1)), by
      apply HermitianMat.le_iff.mpr
      have h := pinch_posSemidef P (HermitianMat.le_iff.mp T.2.2)
      have h1 := (pinch_eq_self_iff P 1).2 (fun _ ↦ Commute.one_right _)
      change (1 - pinch P T.val.mat).PosSemidef
      change (pinch P (1 - T.val.mat)).PosSemidef at h
      rwa [pinch_sub, h1] at h⟩

/-- Pinching the null state in the eigenspaces of the alternative. -/
def spectralPinch (σ ρ : MState (Fin m)) : MState (Fin m) where
  M := pinchHermitian (spectralMeasurement σ) ρ.M
  nonneg := HermitianMat.zero_le_iff.mpr (pinch_posSemidef _ ρ.psd)
  tr := by
    change (pinch _ ρ.m).trace.re = 1
    rw [trace_pinch, ρ.tr']
    rfl

theorem spectral_pinch_commutes (σ : MState (Fin m)) (A : Operator m) :
    Commute (pinch (spectralMeasurement σ) A) σ.m := by
  change (∑ j, _ * A * _) * σ.m = σ.m * ∑ j, _ * A * _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have h := spectralBlock_mul σ j
  have h' := (spectralBlock_commute σ j).eq.symm.trans h
  rw [Matrix.mul_assoc (_ * A), h, ← Matrix.mul_assoc σ.m, ← Matrix.mul_assoc σ.m, h']
  simp [Matrix.mul_assoc]

theorem spectralPinch_commutes (ρ σ : MState (Fin m)) :
    Commute (spectralPinch σ ρ).m σ.m := spectral_pinch_commutes σ ρ.m

/-- Pinching the test preserves the alternative probability exactly. The
spectral factor controls the loss of acceptance probability under the null. -/
theorem hayashi_testing_reduction (ρ σ : MState (Fin m)) (T : Effect (Fin m)) :
    let U := pinchTest (spectralMeasurement σ) T
    Commute U.val.mat σ.m ∧ quantumBeta σ U = quantumBeta σ T ∧
      1 - quantumAlpha ρ U = 1 - quantumAlpha (spectralPinch σ ρ) T ∧
      1 - quantumAlpha ρ T ≤ spectralCount σ * (1 - quantumAlpha ρ U) := by
  let P := spectralMeasurement σ
  have transfer (τ : MState (Fin m)) : quantumBeta τ (pinchTest P T) =
      quantumBeta (spectralPinch σ τ) T :=
    congrArg Complex.re (trace_pinch_mul P T.val.mat τ.m)
  have fixed := (pinch_eq_self_iff P σ.m).2 (spectralBlock_commute σ)
  have hβ : quantumBeta σ (pinchTest P T) = quantumBeta σ T := by
    simp only [quantumBeta_trace, show (pinchTest P T).val.mat = pinch P T.val.mat by rfl,
      trace_pinch_mul, fixed]
  have h := hayashi_pinching P ρ.psd
  have hM : ρ.M ≤ (spectralCount σ : ℝ) • (spectralPinch σ ρ).M := h
  have ht := HermitianMat.inner_mono T.2.1 hM
  rw [HermitianMat.inner_smul_right] at ht
  dsimp only
  simp only [quantumAlpha, sub_sub_cancel]
  exact ⟨spectral_pinch_commutes σ T.val.mat, hβ, transfer ρ, by rw [transfer]; exact ht⟩

/-- Optimal Type-II probability over all quantum accept effects. -/
def quantumOptimalBeta (ρ σ : MState d) (ε : ℝ) : ℝ :=
  sInf {b | ∃ T : Effect d, quantumAlpha ρ T ≤ ε ∧ quantumBeta σ T = b}

private theorem quantumOptimalBeta_le {ρ σ : MState d} {T : Effect d} {ε : ℝ}
    (h : quantumAlpha ρ T ≤ ε) : quantumOptimalBeta ρ σ ε ≤ quantumBeta σ T := by
  unfold quantumOptimalBeta
  refine csInf_le ⟨0, ?_⟩ ⟨T, h, rfl⟩
  rintro _ ⟨S, _, rfl⟩
  exact HermitianMat.inner_ge_zero S.2.1 σ.nonneg

private theorem le_quantumOptimalBeta {ρ σ : MState d} {ε b : ℝ} (hε : 0 ≤ ε)
    (h : ∀ T, quantumAlpha ρ T ≤ ε → b ≤ quantumBeta σ T) : b ≤ quantumOptimalBeta ρ σ ε := by
  let T : Effect d := ⟨1, zero_le_one, le_rfl⟩
  have hT : quantumAlpha ρ T = 0 := by simp [quantumAlpha, quantumBeta, T]
  unfold quantumOptimalBeta
  refine le_csInf ?_ ?_
  · exact ⟨_, T, hT ▸ hε, rfl⟩
  · rintro _ ⟨S, hS, rfl⟩; exact h S hS

/-- Two-sided comparison of the optimal Type-II error. Relaxing the required
power by the spectral count compensates for pinching the null state. -/
theorem hayashi_optimalBeta (ρ σ : MState (Fin m)) {ε : ℝ} (hε : 0 ≤ ε) :
    quantumOptimalBeta (spectralPinch σ ρ) σ (1 - (1-ε) / spectralCount σ) ≤
        quantumOptimalBeta ρ σ ε ∧
      quantumOptimalBeta ρ σ ε ≤ quantumOptimalBeta (spectralPinch σ ρ) σ ε := by
  obtain ⟨i⟩ := σ.nonempty
  have : Nonempty (specType σ) :=
    ⟨(⟨σ.M.H.eigenvalues i, σ.M.H.eigenvalues_mem_spectrum_real i⟩ : spectrum ℝ σ.m)⟩
  have hv : (0 : ℝ) < spectralCount σ := by
    exact_mod_cast (Fintype.card_pos (α := specType σ))
  constructor
  · apply le_quantumOptimalBeta hε
    intro T hT
    have ⟨_, _, he, hbound⟩ := hayashi_testing_reduction ρ σ T
    rw [he] at hbound
    apply quantumOptimalBeta_le
    have hpow : (1-ε) / spectralCount σ ≤ 1 - quantumAlpha (spectralPinch σ ρ) T := by
      rw [div_le_iff₀ hv, mul_comm]
      linarith
    linarith
  · apply le_quantumOptimalBeta hε
    intro T hT
    have ⟨_, hb, he, _⟩ := hayashi_testing_reduction ρ σ T
    rw [← hb]
    apply quantumOptimalBeta_le
    linarith

end Quantum


section Exponents

open Filter Topology

private def llr (p q : X → ℝ) (x : X) := Real.log (p x / q x)

private def score (f : X → ℝ) {n : ℕ} (w : Fin n → X) := ∑ i, f (w i)

private def moment (p f : X → ℝ) (t : ℝ) := ∑ x, p x * Real.exp (t * f x)

private theorem iid_moment (p f : X → ℝ) (t : ℝ) (n : ℕ) :
    ∑ w, iid p n w * Real.exp (t * score f w) = (moment p f t)^n := by
  simp only [score, Finset.mul_sum, Real.exp_sum, iid, ← Finset.prod_mul_distrib]
  simpa only [moment, Finset.prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin n) x ↦ p x * Real.exp (t * f x))).symm

/-- A negative mean gives a strictly contracting exponential moment. -/
private theorem small_moment (hp : IsProbabilityOn univ p) (f : X → ℝ)
    (h : ∑ x, p x * f x < 0) :
    ∃ t > 0, 0 ≤ moment p f t ∧ moment p f t < 1 := by
  have hd : HasDerivAt (moment p f) (∑ x, p x * f x) 0 := by
    apply HasDerivAt.fun_sum
    intro x _
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (f x)).exp.const_mul (p x))
  have hs := hd.tendsto_slope_zero_right.eventually_lt_const h
  have hright : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt⟩ := (hright.and hs).exists
  have ht' : 0 < t := ht
  refine ⟨t, ht', sum_nonneg (fun x hx ↦ mul_nonneg (hp.1 x hx) (Real.exp_pos _).le), ?_⟩
  have hz : moment p f 0 = 1 := by simp [moment, hp.2]
  simp only [zero_add, hz, smul_eq_mul] at hlt
  exact sub_neg.mp (neg_of_mul_neg_right hlt (inv_pos.mpr ht').le)

private theorem word_change_measure (hp : IsProbabilityOn univ p)
    (hs : SupportIncluded univ p q) {n : ℕ} {w : Fin n → X} (h : 0 < iid p n w) :
    iid p n w = Real.exp (score (llr p q) w) * iid q n w := by
  simp only [iid, score, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hi : 0 < p (w i) := by
    refine lt_of_le_of_ne (hp.1 _ (mem_univ _)) (fun hz ↦ ?_)
    exact h.ne' (Finset.prod_eq_zero (mem_univ i) hz.symm)
  have hq := hs _ (mem_univ _) hi
  rw [llr, Real.exp_log (div_pos hi hq), div_mul_cancel₀ _ hq.ne']

private theorem accept_complement (hp : IsProbabilityOn univ p) (T : Test X) :
    alpha p T = ∑ x, p x * (1 - (T x : ℝ)) := by
  simp [alpha, accept, mul_sub, sum_sub_distrib, hp.2]

/-- Direct part with an exponential Type-I bound at every rate below KL. -/
theorem stein_direct (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {r : ℝ} (hr : r < klNats p q) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, ∃ T : Test (Fin n → X),
      alpha (iid p n) T ≤ a^n ∧ beta (iid q n) T ≤ Real.exp (-(n : ℝ) * r) := by
  let f := fun x ↦ r - llr p q x
  have hmean : ∑ x, p x * f x < 0 := by
    simp only [f, mul_sub, sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    exact sub_neg.mpr hr
  obtain ⟨t, ht, ha, ha'⟩ := small_moment hp f hmean
  refine ⟨_, ⟨ha, ha'⟩, fun n ↦ ?_⟩
  let E := fun w : Fin n → X ↦ 0 < iid p n w ∧ n * r ≤ score (llr p q) w
  let T : Test (Fin n → X) := fun w ↦ if E w then ⟨1, by simp⟩ else ⟨0, by simp⟩
  refine ⟨T, ?_, ?_⟩
  · rw [accept_complement (iid_prob hp n), ← iid_moment]
    apply sum_le_sum
    intro w _
    have hn := (iid_prob hp n).1 w (mem_univ _)
    by_cases hw : E w
    · simp [T, hw, mul_nonneg hn (Real.exp_pos _).le]
    · simp only [T, ite_eq_right hw, sub_zero, mul_one]
      rcases hn.eq_or_lt with hz | hz
      · simp [← hz]
      have hlt := lt_of_not_ge (fun hle ↦ hw ⟨hz, hle⟩)
      have hf : score f w = n * r - score (llr p q) w := by
        simp [score, f, Finset.sum_sub_distrib]
      rw [hf]
      exact le_mul_of_one_le_right hn (Real.one_le_exp (by positivity : 0 ≤ t * (_ - _)))
  · calc
      _ ≤ ∑ w, Real.exp (-(n : ℝ) * r) * iid p n w := by
        apply sum_le_sum
        intro w _
        by_cases hw : E w
        · simp only [T, ite_eq_left hw, mul_one]
          rw [word_change_measure hp hs hw.1, ← mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_left ((iid_prob hq n).1 w (mem_univ _))
            (Real.one_le_exp (by linarith [hw.2]))
        · simp [T, hw, mul_nonneg (Real.exp_pos _).le ((iid_prob hp n).1 w (mem_univ _))]
      _ = _ := by rw [← Finset.mul_sum, (iid_prob hp n).2, mul_one]

/-- Strong converse at the sharp threshold. Above KL, even the null acceptance
probability is bounded by the sum of two geometrically decaying terms. -/
theorem stein_strong_converse (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {r : ℝ} (hr : klNats p q < r) :
    ∃ a ∈ Set.Ico (0 : ℝ) 1, ∃ b ∈ Set.Ico (0 : ℝ) 1,
      ∀ (n : ℕ) (T : Test (Fin n → X)), beta (iid q n) T ≤ Real.exp (-(n : ℝ) * r) →
        1 - alpha (iid p n) T ≤ a^n + b^n := by
  obtain ⟨s, hDs, hsr⟩ := exists_between hr
  let f := fun x ↦ llr p q x - s
  have hmean : ∑ x, p x * f x < 0 := by
    simp only [f, mul_sub, sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
    exact sub_neg.mpr hDs
  obtain ⟨t, ht, ha, ha'⟩ := small_moment hp f hmean
  refine ⟨_, ⟨ha, ha'⟩, Real.exp (s-r), ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr
    (sub_neg.mpr hsr)⟩, fun n T hT ↦ ?_⟩
  have htest : accept (iid p n) T ≤ (moment p f t)^n + Real.exp (n * s) * beta (iid q n) T := by
    rw [← iid_moment, beta, accept, accept, Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro w _
    have h₀ := (iid_prob hp n).1 w (mem_univ _)
    have h₁ := (iid_prob hq n).1 w (mem_univ _)
    have hβ := mul_nonneg (Real.exp_pos (n*s)).le (mul_nonneg h₁ (T w).2.1)
    have hα := mul_nonneg h₀ (Real.exp_pos (t * score f w)).le
    by_cases hw : n * s ≤ score (llr p q) w
    · have hf : score f w = score (llr p q) w - n * s := by
        simp [score, f, Finset.sum_sub_distrib]
      have he : 1 ≤ Real.exp (t * score f w) := by
        rw [Real.one_le_exp_iff, hf]
        exact mul_nonneg ht.le (sub_nonneg.mpr hw)
      exact (mul_le_mul_of_nonneg_left ((T w).2.2.trans he) h₀).trans (le_add_of_nonneg_right hβ)
    · apply le_trans _ (le_add_of_nonneg_left hα)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (T w).2.1
      rcases h₀.eq_or_lt with hz | hz
      · rw [← hz]; positivity
      · rw [word_change_measure hp hs hz]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_not_ge hw)) h₁
  simp only [alpha, sub_sub_cancel]
  apply htest.trans
  apply add_le_add_right
  calc
    _ ≤ Real.exp (n * s) * Real.exp (-(n : ℝ) * r) :=
      mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring

end Exponents


section FixedBudget

/-- Accept when the alternative cost is below the price of null mass.
The tie probability calibrates the test even on a single atom. -/
def budgetTest (p q : X → ℝ) (c : ℝ) (γ : Set.Icc (0 : ℝ) 1) : Test X := fun x ↦
  if q x < c * p x then ⟨1, by simp⟩ else if c * p x < q x then ⟨0, by simp⟩ else γ

private theorem threshold_quantile (hp : IsProbabilityOn univ p) (v : X → ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ c ∈ univ.image v, (∑ x, if v x < c then p x else 0) < u ∧
      u ≤ ∑ x, if v x ≤ c then p x else 0 := by
  classical
  let V := univ.image v
  let F := fun b ↦ ∑ x, if v x ≤ b then p x else 0
  let S := V.filter (fun b ↦ u ≤ F b)
  have hX : (univ : Finset X).Nonempty := by
    by_contra! h
    have := hp.2
    simp [h] at this
  have hV := hX.image v
  have hv (x : X) : v x ∈ V := mem_image_of_mem _ (mem_univ _)
  have hS : S.Nonempty := by
    refine ⟨V.max' hV, mem_filter.mpr ⟨V.max'_mem _, ?_⟩⟩
    simpa [F, fun x ↦ V.le_max' _ (hv x), hp.2] using hu'
  let c := S.min' hS
  obtain ⟨hcV, hcF⟩ := mem_filter.mp (S.min'_mem hS)
  refine ⟨c, hcV, ?_, hcF⟩
  let L := V.filter (· < c)
  by_cases hL : L.Nonempty
  · let b := L.max' hL
    obtain ⟨hbV, hbc⟩ := mem_filter.mp (L.max'_mem hL)
    have he (x : X) : v x < c ↔ v x ≤ b :=
      ⟨fun h ↦ L.le_max' _ (mem_filter.mpr ⟨hv x, h⟩), fun h ↦ h.trans_lt hbc⟩
    simp_rw [he]
    exact lt_of_not_ge fun h ↦ hbc.not_ge (S.min'_le _ (mem_filter.mpr ⟨hbV, h⟩))
  · have he (x : X) : ¬v x < c := fun h ↦ hL ⟨_, mem_filter.mpr ⟨hv x, h⟩⟩
    simpa [he] using hu

private theorem budgetTest_calibrate (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ c ≥ 0, ∃ γ : Set.Icc (0 : ℝ) 1, accept p (budgetTest p q c γ) = u := by
  classical
  let v := fun x ↦ q x / p x
  obtain ⟨c, hc, hl, hupp⟩ := threshold_quantile hp v hu hu'
  obtain ⟨x, _, hx⟩ := mem_image.mp hc
  have hc₀ : 0 ≤ c := hx ▸ div_nonneg (hq.1 x (mem_univ _)) (hp.1 x (mem_univ _))
  let l := ∑ x, if v x < c then p x else 0
  let e := ∑ x, if v x = c then p x else 0
  have hsplit : (∑ x, if v x ≤ c then p x else 0) = l + e := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro x _
    split_ifs <;> grind
  rw [hsplit] at hupp
  change l < u at hl
  have he : 0 < e := by linarith
  let γ : Set.Icc (0 : ℝ) 1 :=
    ⟨(u-l)/e, div_nonneg (sub_nonneg.mpr hl.le) he.le, (div_le_one he).2 (by linarith)⟩
  refine ⟨c, hc₀, γ, ?_⟩
  have hlin : accept p (budgetTest p q c γ) = l + e * γ := by
    unfold accept
    dsimp only [l, e]
    rw [Finset.sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases (hp.1 x (mem_univ _)).eq_or_lt with hz | hz
    · simp [← hz]
    · have hl' : q x < c * p x ↔ v x < c := (div_lt_iff₀ hz).symm
      have hg' : c * p x < q x ↔ c < v x := (lt_div_iff₀ hz).symm
      rcases lt_trichotomy (v x) c with h | h | h
      · simp [budgetTest, hl', h, h.ne]
      · simp [budgetTest, hl', hg', h]
      · simp [budgetTest, hl', hg', h, h.not_gt, h.ne']
  rw [hlin, show e * (γ : ℝ) = u-l by change e * ((u-l)/e) = _; field_simp]
  ring

/-- At every prescribed size below one, a randomized likelihood threshold
attains the infimum against all feasible tests, including for singular laws. -/
theorem fixed_size_neymanPearson (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1) :
    ∃ c ≥ 0, ∃ γ : Set.Icc (0 : ℝ) 1,
      alpha p (budgetTest p q c γ) = ε ∧ beta q (budgetTest p q c γ) = optimalBeta p q ε := by
  obtain ⟨c, hc, γ, hcal⟩ := budgetTest_calibrate hp hq (sub_pos.mpr hε) (by linarith : 1-ε ≤ 1)
  let U := budgetTest p q c γ
  have hα : alpha p U = ε := by simp [alpha, U, hcal]
  have best (T : Test X) (hT : alpha p T ≤ ε) : beta q U ≤ beta q T := by
    have h : ∑ x, (c * p x - q x) * (T x : ℝ) ≤ ∑ x, (c * p x - q x) * (U x : ℝ) := by
      apply sum_le_sum
      intro x _
      dsimp only [U, budgetTest]
      split_ifs with h h'
      · exact mul_le_mul_of_nonneg_left (T x).2.2 (sub_nonneg.mpr h.le)
      · exact mul_le_mul_of_nonpos_left (T x).2.1 (sub_nonpos.mpr h'.le)
      · rw [show c * p x - q x = 0 by linarith, zero_mul, zero_mul]
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← Finset.mul_sum] at h
    change c * accept p T - beta q T ≤ c * accept p U - beta q U at h
    have hpow : accept p U ≤ accept p T := by unfold alpha at hα hT; linarith
    linarith [mul_le_mul_of_nonneg_left hpow hc]
  refine ⟨c, hc, γ, hα, le_antisymm ?_ ?_⟩
  · unfold optimalBeta
    refine le_csInf ?_ ?_
    · exact ⟨_, U, hα.le, rfl⟩
    · rintro _ ⟨T, hT, rfl⟩; exact best T hT
  · unfold optimalBeta
    refine csInf_le ⟨0, ?_⟩ ?_
    · rintro _ ⟨T, _, rfl⟩; exact (accept_mem hq T).1
    · exact ⟨U, hα.le, rfl⟩

end FixedBudget

section Commuting

open Matrix
open scoped ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

private def rotateEffect (U : Matrix.unitaryGroup d ℂ) (T : Effect d) : Effect d :=
  ⟨T.val.conj U.val, HermitianMat.conj_nonneg _ T.2.1, by
    simpa only [HermitianMat.conj_one_unitary] using HermitianMat.conj_mono (M := U.val) T.2.2⟩

private def diagonalEffect (t : Test d) : Effect d :=
  ⟨HermitianMat.diagonal ℂ (fun i ↦ (t i : ℝ)),
    HermitianMat.diagonal_nonneg.mpr (fun i ↦ (t i).2.1), by
      rw [← HermitianMat.diagonal_one]
      exact HermitianMat.diagonal_le_diagonal.mpr (fun i ↦ (t i).2.2)⟩

private def effectDiagonal (T : Effect d) : Test d := fun i ↦
  ⟨(T.val.mat i i).re, (Complex.nonneg_iff.mp
    ((HermitianMat.zero_le_iff.mp T.2.1).diag_nonneg (i := i))).1, by
      have h := (Complex.nonneg_iff.mp
        ((HermitianMat.le_iff.mp T.2.2).diag_nonneg (i := i))).1
      change 0 ≤ ((1 : Matrix d d ℂ) i i - T.val.mat i i).re at h
      simpa using h⟩

private theorem inner_diagonal (T : Effect d) (p : d → ℝ) :
    inner ℝ T.val (HermitianMat.diagonal ℂ p) = accept p (effectDiagonal T) := by
  rw [HermitianMat.inner_eq_re_trace]
  simp [HermitianMat.diagonal_mat, Matrix.trace, Matrix.diag,
    accept, effectDiagonal, mul_comm]

/-- Equality of the full attainable error regions in a common eigenbasis,
including randomized tests and arbitrary quantum effects. -/
theorem commuting_error_region (ρ σ : MState d) (h : Commute ρ.m σ.m) :
    ∃ p q : d → ℝ, IsProbabilityOn univ p ∧ IsProbabilityOn univ q ∧
      ∀ a b : ℝ, (∃ T : Effect d, quantumAlpha ρ T = a ∧ quantumBeta σ T = b) ↔
        ∃ t : Test d, alpha p t = a ∧ beta q t = b := by
  obtain ⟨C, ⟨f, hf⟩, ⟨g, hg⟩⟩ :=
    (show Commute ρ.M.mat σ.M.mat from h).exists_HermitianMat_cfc
  let U := C.H.eigenvectorUnitary
  let law := fun (v : ℝ → ℝ) i ↦ v (C.H.eigenvalues i)
  have prob (τ : MState d) (v : ℝ → ℝ) (hv : τ.M = C.cfc v) :
      IsProbabilityOn univ (law v) := by
    have hpos := τ.nonneg
    rw [hv, HermitianMat.cfc_nonneg_iff] at hpos
    refine ⟨fun i _ ↦ hpos i, ?_⟩
    exact (HermitianMat.trace_cfc_eq C v).symm.trans (hv ▸ τ.tr)
  have repr (v : ℝ → ℝ) : C.cfc v = (HermitianMat.diagonal ℂ (law v)).conj U.val := by
    conv_lhs => rw [C.eq_conj_diagonal]
    rw [HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
    rfl
  have readout (T : Effect d) (τ : MState d) (v : ℝ → ℝ) (hv : τ.M = C.cfc v) :
      quantumBeta τ (rotateEffect U T) = accept (law v) (effectDiagonal T) := by
    change inner ℝ (T.val.conj U.val) τ.M = _
    rw [hv, repr, HermitianMat.inner_conj_unitary, inner_diagonal]
  refine ⟨law f, law g, prob ρ f hf, prob σ g hg, fun a b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨T, ha, hb⟩
    let T' := rotateEffect (star U) T
    have hinv : rotateEffect U T' = T := by
      apply Subtype.ext
      change (T.val.conj (star U).val).conj U.val = T.val
      simp [HermitianMat.conj_conj]
    refine ⟨effectDiagonal T', ?_, ?_⟩
    · rw [alpha, ← readout T' ρ f hf, hinv]; exact ha
    · rw [beta, ← readout T' σ g hg, hinv]; exact hb
  · rintro ⟨t, ha, hb⟩
    have hdiag : effectDiagonal (diagonalEffect t) = t := by
      funext i
      apply Subtype.ext
      change (Matrix.diagonal (fun j ↦ ((t j : ℝ) : ℂ)) i i).re = _
      simp
    refine ⟨rotateEffect U (diagonalEffect t), ?_, ?_⟩
    · rw [quantumAlpha, readout _ ρ f hf, hdiag]; exact ha
    · rw [readout _ σ g hg, hdiag]; exact hb

/-- Fixed-size optimum for any commuting pair, against every binary POVM. -/
theorem commuting_fixed_size (ρ σ : MState d) (h : Commute ρ.m σ.m)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < 1) :
    ∃ T : Effect d, quantumAlpha ρ T = ε ∧
      ∀ S : Effect d, quantumAlpha ρ S ≤ ε → quantumBeta σ T ≤ quantumBeta σ S := by
  obtain ⟨p, q, hp, hq, region⟩ := commuting_error_region ρ σ h
  obtain ⟨c, _, γ, ha, hb⟩ := fixed_size_neymanPearson hp hq hε₀ hε
  obtain ⟨T, hT, hbT⟩ := (region ε _).2 ⟨budgetTest p q c γ, ha, hb⟩
  refine ⟨T, hT, fun S hS ↦ ?_⟩
  obtain ⟨t, hat, hbt⟩ := (region _ _).1 ⟨S, rfl, rfl⟩
  rw [hbT, optimalBeta]
  refine csInf_le ⟨0, ?_⟩ ⟨t, hat.le.trans hS, hbt⟩
  rintro _ ⟨t', _, rfl⟩
  exact (accept_mem hq t').1

private theorem min_le_geometric {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : min a b ≤ a^s * b^(1-s) := by
  let m := min a b
  have hm : 0 ≤ m := le_min ha hb
  calc
    min a b = m^(s+(1-s)) := by rw [show s+(1-s) = 1 by ring, Real.rpow_one]
    _ = m^s * m^(1-s) := Real.rpow_add_of_nonneg hm hs.1 (sub_nonneg.mpr hs.2)
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hm (min_le_left _ _) hs.1)
      (Real.rpow_le_rpow hm (min_le_right _ _) (sub_nonneg.mpr hs.2))
      (Real.rpow_nonneg hm _) (Real.rpow_nonneg ha _)

/-- The classical Audenaert bound with the exact likelihood test on the left. -/
theorem audenaert_classical (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    {c s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) (tie : Test X) :
    alpha p (likelihoodTest p q c tie) + c * beta q (likelihoodTest p q c tie) ≤
      ∑ x, (p x)^s * (c*q x)^(1-s) := by
  rw [neymanPearson_risk hp]
  exact sum_le_sum fun x hx ↦ min_le_geometric (hp.1 x hx) (mul_nonneg hc (hq.1 x hx)) hs

/-- For commuting states the fractional-power trace bounds the actual
weighted error of the quantum likelihood projector. -/
theorem audenaert_commuting (ρ σ : MState d) (h : Commute ρ.m σ.m)
    {c s : ℝ} (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let T := quantumLikelihoodTest ρ σ c
    quantumAlpha ρ T + c * quantumBeta σ T ≤ inner ℝ (ρ.M ^ s) ((c • σ.M) ^ (1-s)) := by
  dsimp only
  let A := ρ.M - c • σ.M
  have hproj : (quantumLikelihoodTest ρ σ c).val = HermitianMat.projLE 0 A := by
    simp [quantumLikelihoodTest, HermitianMat.projLE_def, A]
  have exactRisk : quantumAlpha ρ (quantumLikelihoodTest ρ σ c) +
      c * quantumBeta σ (quantumLikelihoodTest ρ σ c) = 1 - A⁺.trace := by
    rw [← projector_attains, ← hproj]
    simp only [quantumAlpha, quantumBeta, A, inner_sub_right, HermitianMat.inner_smul_right]
    ring
  rw [exactRisk]
  obtain ⟨C, ⟨f, hf⟩, ⟨g, hg⟩⟩ :=
    (show Commute ρ.M.mat σ.M.mat from h).exists_HermitianMat_cfc
  have hfn := ρ.nonneg
  have hgn := σ.nonneg
  rw [hf, HermitianMat.cfc_nonneg_iff] at hfn
  rw [hg, HermitianMat.cfc_nonneg_iff] at hgn
  have hone := ρ.tr
  rw [hf, HermitianMat.trace_cfc_eq] at hone
  simp only [A, hf, hg, ← HermitianMat.cfc_const_mul, ← HermitianMat.cfc_sub_apply,
    HermitianMat.posPart_eq_cfc_max, ← HermitianMat.cfc_comp_apply,
    HermitianMat.trace_cfc_eq, HermitianMat.rpow_eq_cfc, HermitianMat.inner_eq_re_trace,
    ← HermitianMat.mat_cfc_mul_apply]
  change 1 - (∑ i, _) ≤ (C.cfc _).trace
  rw [HermitianMat.trace_cfc_eq]
  conv_lhs => rw [← hone, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have hmin := min_le_geometric (hfn i) (mul_nonneg hc (hgn i)) hs
  apply le_trans _ hmin
  apply le_min
  · exact sub_le_self _ (le_max_right _ _)
  · linarith only [le_max_left (f (C.H.eigenvalues i) - c * g (C.H.eigenvalues i)) 0]

end Commuting

open Filter Topology in
/-- At every fixed interior tolerance, the optimized i.i.d. exponent
converges to the single-letter KL divergence. -/
theorem stein_limit (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q)
    (hs : SupportIncluded univ p q) {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1) :
    Tendsto (fun n : ℕ ↦ -Real.log (optimalBeta (iid p n) (iid q n) ε) / n)
      atTop (𝓝 (klNats p q)) := by
  let B := fun n ↦ optimalBeta (iid p n) (iid q n) ε
  have hpos (n) : 0 < B n := (Real.exp_pos _).trans_le
    (optimalBeta_lower (iid_prob hp n) (iid_prob hq n) (iid_support hp hs n) hε₀.le hε)
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨s, hrs, hsD⟩ := exists_between hr
    obtain ⟨a, ha, direct⟩ := stein_direct hp hq hs hsD
    have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1 ha.2).eventually_lt_const hε₀
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hnat
    obtain ⟨T, haT, hbT⟩ := direct n
    have hB : B n ≤ beta (iid q n) T := by
      unfold B optimalBeta
      refine csInf_le ⟨0, ?_⟩ ⟨T, haT.trans hn.le, rfl⟩
      rintro _ ⟨S, _, rfl⟩; exact (accept_mem (iid_prob hq n) S).1
    have hlog := (Real.log_le_iff_le_exp (hpos n)).2 (hB.trans hbT)
    apply hrs.trans_le
    apply (le_div_iff₀ (by exact_mod_cast hnat : (0 : ℝ) < n)).2
    change s * n ≤ -Real.log (B n)
    linarith
  · intro r hr
    obtain ⟨s, hDs, hsr⟩ := exists_between hr
    obtain ⟨a, ha, b, hb, converse⟩ := stein_strong_converse hp hq hs hDs
    have hsum : Tendsto (fun n : ℕ ↦ a^n + b^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.1 ha.2).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2)
    filter_upwards [hsum.eventually_lt_const (sub_pos.mpr hε), eventually_gt_atTop (0 : ℕ)]
      with n hn hnat
    obtain ⟨c, _, γ, haT, hbT⟩ := fixed_size_neymanPearson (iid_prob hp n) (iid_prob hq n)
      hε₀.le hε
    have hB : Real.exp (-(n : ℝ) * s) < B n := by
      by_contra! h
      have hpow := converse n _ (hbT.le.trans h)
      rw [haT] at hpow
      exact hn.not_ge hpow
    have hlog := (Real.lt_log_iff_exp_lt (hpos n)).2 hB
    apply lt_trans _ hsr
    apply (div_lt_iff₀ (by exact_mod_cast hnat : (0 : ℝ) < n)).2
    change -Real.log (B n) < s * n
    linarith

end

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on unexpected foundation {dep}"
      count := count + 1
  unless count > 0 do throwError "No local theorems were audited"
  logInfo m!"Checked foundational dependencies of {count} local theorems."

end DDF.FrontierDiscovery.QuantumSteinLemmaFiniteBlocklength

