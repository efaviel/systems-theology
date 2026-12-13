import DDF.Foundations.InformationAndCoding
import DDF.Foundations.ProbabilityAndBayesianInference
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan

/-!
# Prefix codes and minimum description length

A finite list of binary words represents separately counted code entries. Its
Kraft mass supplies a coding prior when the mass is one. For a positive
likelihood the ideal conditional length is a real number of bits. Adding it to
the model length gives the negative log joint mass. Conditioning shifts every
score for the same observation by the same evidence term.
-/

namespace DDF.Interop.AlgorithmicInformationAndMDL

open Finset
open DDF.Foundations.InformationAndCoding
open DDF.Foundations.ProbabilityAndBayesianInference

variable {M D : Type*}

/-! ## Finite binary codebooks -/

/-- Distinct entries must be incomparable in the prefix order, in either order
of appearance. This also rules out two occurrences of the same word. -/
def IsPrefixFree (code : List (List Bool)) : Prop :=
  code.Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u

/-- Passing to a set preserves every entry of a prefix-free list. -/
theorem IsPrefixFree.nodup {code : List (List Bool)} (h : IsPrefixFree code) :
    code.Nodup := by
  change code.Pairwise (fun u v ↦ u ≠ v)
  apply List.Pairwise.imp _ h
  intro u v huv heq
  subst v
  exact huv.1 (List.prefix_refl u)

/-- The list condition gives Mathlib's prefix condition on the underlying alphabet. -/
theorem IsPrefixFree.toFinset {code : List (List Bool)} (h : IsPrefixFree code) :
    InformationTheory.IsPrefixFree (code.toFinset : Set (List Bool)) := by
  let R := fun u v : List Bool ↦ ¬ u <+: v ∧ ¬ v <+: u
  let : Std.Symm R := ⟨fun _ _ huv ↦ huv.symm⟩
  have hp : code.Pairwise R := h
  intro u hu v hv huv
  by_contra hne
  exact (hp.forall (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) hne).1 huv

/-- Kraft's inequality, with the sum taken over the original list of entries. -/
theorem kraft_inequality {code : List (List Bool)} (h : IsPrefixFree code) :
    (code.map (fun w ↦ (1 / 2 : ℝ) ^ w.length)).sum ≤ 1 := by
  rw [← List.sum_toFinset _ h.nodup]
  simpa using h.toFinset.finsetSum_one_div_card_pow_length_le_one

/-- The McMillan bound also applies when whole messages decode uniquely,
even if an individual codeword can be a prefix of another. -/
theorem kraft_mcmillan_inequality {code : List (List Bool)} (hn : code.Nodup)
    (hu : InformationTheory.IsUniquelyDecodable (code.toFinset : Set (List Bool))) :
    (code.map (fun w ↦ (1 / 2 : ℝ) ^ w.length)).sum ≤ 1 := by
  rw [← List.sum_toFinset _ hn]
  simpa using hu.finsetSum_one_div_card_pow_length_le_one

noncomputable section

/-- Dyadic mass assigned to a description of length `k`. -/
def codingPrior (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

theorem codingPrior_eq_rpow (k : ℕ) : codingPrior k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp [codingPrior]

theorem codingPrior_pos (k : ℕ) : 0 < codingPrior k :=
  pow_pos (by norm_num) _

/-- Summing the prior over model identifiers counts the codeword of each model
once, including any repetitions in the encoding. -/
theorem sum_codingPrior_eq_list_sum {n : ℕ} (word : Fin n → List Bool) :
    ∑ i, codingPrior (word i).length =
      ((List.ofFn word).map (fun w ↦ (1 / 2 : ℝ) ^ w.length)).sum := by
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, codingPrior]

/-- The dyadic prior of an indexed prefix code has total mass at most one. -/
theorem indexed_kraft_inequality {n : ℕ} {word : Fin n → List Bool}
    (h : IsPrefixFree (List.ofFn word)) : ∑ i, codingPrior (word i).length ≤ 1 := by
  rw [sum_codingPrior_eq_list_sum]
  exact kraft_inequality h

/-- Kraft equality is exactly normalization of the model weights on the codebook. -/
theorem codingPrior_isProbabilityOn_iff {code : List (List Bool)} (hn : code.Nodup) :
    IsProbabilityOn code.toFinset (fun w ↦ codingPrior w.length) ↔
      (code.map (fun w ↦ (1 / 2 : ℝ) ^ w.length)).sum = 1 := by
  rw [IsProbabilityOn, List.sum_toFinset _ hn]
  exact and_iff_right (fun w _ ↦ (codingPrior_pos w.length).le)

/-- A one-bit description and the two children of the other one-bit word. -/
def threeModelCode : Fin 3 → List Bool := ![[false], [true, false], [true, true]]

/-- This code attains the bound with lengths one, two and two. -/
theorem complete_three_word_code :
    let code := List.ofFn threeModelCode
    IsPrefixFree code ∧ IsProbabilityOn code.toFinset (fun w ↦ codingPrior w.length) := by
  dsimp only
  have h : IsPrefixFree [[false], [true, false], [true, true]] := by
    unfold IsPrefixFree
    decide
  exact ⟨h, (codingPrior_isProbabilityOn_iff h.nodup).2 (by norm_num)⟩

/-- A strict Kraft bound can hold for an overlapping code. It controls lengths
while prefix comparability also depends on the actual bits. -/
theorem kraft_bound_with_prefix_collision :
    let code := [[false], [false, true]]
    (code.map (fun w ↦ (1 / 2 : ℝ) ^ w.length)).sum = 3 / 4 ∧ ¬ IsPrefixFree code := by
  dsimp only
  exact ⟨by norm_num, by unfold IsPrefixFree; decide⟩

/-! ## Two-part descriptions and finite Bayesian conditioning -/

/-- An ideal conditional length in bits. Its probability interpretation uses
positive mass because the real logarithm in Lean is total at zero. -/
def idealLength (mass : ℝ) : ℝ := -Real.logb 2 mass

theorem idealLength_codingPrior (k : ℕ) : idealLength (codingPrior k) = k := by
  rw [idealLength, codingPrior_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]

/-- The dyadic entropy sum equals the length weighted by coding mass. When the
mass sums to one, the right side is the expected description length. -/
theorem entropy_codingPrior {s : Finset M} (length : M → ℕ) :
    entropy s (fun m ↦ codingPrior (length m)) =
      ∑ m ∈ s, codingPrior (length m) * length m := by
  apply Finset.sum_congr rfl
  intro m _
  have hk := idealLength_codingPrior (length m)
  unfold idealLength at hk
  rw [entropyTerm_eq, ← hk]
  ring

/-- The length of a two-part description, in bits. -/
def mdl (modelBits : ℕ) (dataBits : ℝ) : ℝ := modelBits + dataBits

/-- MDL for a model and an observation with the ideal conditional data code. -/
def mdlScore (length : M → ℕ) (likelihood : M → D → ℝ) (m : M) (d : D) : ℝ :=
  mdl (length m) (idealLength (likelihood m d))

/-- Joint weight before conditioning on the observed datum. -/
def codingJoint (length : M → ℕ) (likelihood : M → D → ℝ) (md : M × D) : ℝ :=
  codingPrior (length md.1) * likelihood md.1 md.2

/-- A complete model code and normalized conditional laws define a joint law. -/
theorem codingJoint_isProbabilityOn [Fintype M] [Fintype D]
    {length : M → ℕ} {likelihood : M → D → ℝ}
    (complete : ∑ m, codingPrior (length m) = 1)
    (law : ∀ m, IsProbabilityOn univ (likelihood m)) :
    IsProbabilityOn univ (codingJoint length likelihood) := by
  refine ⟨fun md _ ↦ mul_nonneg (codingPrior_pos _).le ((law md.1).1 _ (mem_univ _)), ?_⟩
  simpa only [Fintype.sum_prod_type, codingJoint, ← Finset.mul_sum, (law _).2, mul_one]
    using complete

/-- Decomposing joint information into model bits and conditional data bits. -/
theorem mdl_eq_neg_log_joint (k : ℕ) {p : ℝ} (hp : 0 < p) :
    mdl k (idealLength p) = -Real.logb 2 (codingPrior k * p) := by
  rw [Real.logb_mul (codingPrior_pos k).ne' hp.ne', neg_add, ← idealLength, idealLength_codingPrior]
  rfl

section Posterior

variable [Fintype M] {length : M → ℕ} {likelihood : M → D → ℝ} {d : D}

/-- A single supported model suffices for positive evidence. Other models may
assign zero likelihood to this observation. -/
theorem codingEvidence_pos (hn : ∀ m, 0 ≤ likelihood m d) {m : M}
    (hm : 0 < likelihood m d) : 0 < secondMarginal (codingJoint length likelihood) d :=
  (mul_pos (codingPrior_pos (length m)) hm).trans_le
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (codingPrior_pos (length i)).le (hn i))
      (Finset.mem_univ m))

/-- The exact shift from posterior information to description length is the
information content of the observed datum. -/
theorem mdl_eq_neg_log_posterior (hn : ∀ m, 0 ≤ likelihood m d) {m : M}
    (hm : 0 < likelihood m d) :
    mdlScore length likelihood m d =
      -Real.logb 2 (posteriorMass (codingJoint length likelihood) m d) +
        idealLength (secondMarginal (codingJoint length likelihood) d) := by
  have hz := codingEvidence_pos (length := length) hn hm
  have hj : 0 < codingJoint length likelihood (m, d) := mul_pos (codingPrior_pos _) hm
  rw [mdlScore, mdl_eq_neg_log_joint _ hm, posteriorMass, Real.logb_div hj.ne' hz.ne', idealLength]
  unfold codingJoint
  ring

/-- Weak MDL preference is precisely weak posterior preference in the opposite
direction, so the ordering retains all ties. -/
theorem mdl_iff_bayesian_posterior (hn : ∀ m, 0 ≤ likelihood m d) {a b : M}
    (ha : 0 < likelihood a d) (hb : 0 < likelihood b d) :
    mdlScore length likelihood a d ≤ mdlScore length likelihood b d ↔
      posteriorMass (codingJoint length likelihood) b d ≤
        posteriorMass (codingJoint length likelihood) a d := by
  have hz := codingEvidence_pos (length := length) hn ha
  rw [mdl_eq_neg_log_posterior hn ha, mdl_eq_neg_log_posterior hn hb,
    add_le_add_iff_right, neg_le_neg_iff]
  exact Real.logb_le_logb (by norm_num) (div_pos (mul_pos (codingPrior_pos _) hb) hz)
    (div_pos (mul_pos (codingPrior_pos _) ha) hz)

/-- Minimizing over the supported models maximizes the posterior over *all*
models, including those that assign probability zero to the observation. -/
theorem mdl_minimizer_iff_map (hn : ∀ m, 0 ≤ likelihood m d) {a : M}
    (ha : 0 < likelihood a d) :
    (∀ b, 0 < likelihood b d → mdlScore length likelihood a d ≤ mdlScore length likelihood b d) ↔
      ∀ b, posteriorMass (codingJoint length likelihood) b d ≤
        posteriorMass (codingJoint length likelihood) a d := by
  constructor
  · intro h b
    rcases (hn b).eq_or_lt with hzero | hb
    · have hz := codingEvidence_pos (length := length) hn ha
      simpa [posteriorMass, codingJoint, ← hzero] using
        (div_nonneg (mul_nonneg (codingPrior_pos (length a)).le ha.le) hz.le :
          0 ≤ codingPrior (length a) * likelihood a d /
            secondMarginal (codingJoint length likelihood) d)
    · exact (mdl_iff_bayesian_posterior hn ha hb).1 (h b hb)
  · intro h b hb
    exact (mdl_iff_bayesian_posterior hn ha hb).2 (h b)

/-- If the observation is possible under at least one candidate, a supported
MDL minimizer and a global posterior maximizer can be chosen to coincide. -/
theorem exists_mdl_map (hn : ∀ m, 0 ≤ likelihood m d) (hs : ∃ m, 0 < likelihood m d) :
    ∃ a, 0 < likelihood a d ∧
      (∀ b, 0 < likelihood b d → mdlScore length likelihood a d ≤ mdlScore length likelihood b d) ∧
      ∀ b, posteriorMass (codingJoint length likelihood) b d ≤
        posteriorMass (codingJoint length likelihood) a d := by
  classical
  let support := univ.filter (fun m ↦ 0 < likelihood m d)
  obtain ⟨m, hm⟩ := hs
  have hmem (b : M) : b ∈ support ↔ 0 < likelihood b d := by simp [support]
  obtain ⟨a, ha, hbest⟩ := support.exists_min_image (fun b ↦ mdlScore length likelihood b d)
    ⟨m, (hmem m).2 hm⟩
  have hmin := fun b (hb : 0 < likelihood b d) ↦ hbest b ((hmem b).2 hb)
  exact ⟨a, (hmem a).1 ha, hmin, (mdl_minimizer_iff_map hn ((hmem a).1 ha)).1 hmin⟩

end Posterior

/-! ## Exact bit penalties -/

/-- The score gap is the extra model length less the log likelihood ratio. -/
theorem mdl_gap_eq_bits_sub_log_ratio (k extra : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    mdl (k + extra) (idealLength p) - mdl k (idealLength q) =
      (extra : ℝ) - Real.logb 2 (p / q) := by
  rw [Real.logb_div hp.ne' hq.ne']
  simp only [mdl, idealLength, Nat.cast_add]
  ring

/-- A model spending `extra` more bits strictly wins exactly when its likelihood
ratio exceeds the corresponding power of two. -/
theorem exact_bit_penalty_threshold (k extra : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    mdl (k + extra) (idealLength p) < mdl k (idealLength q) ↔ (2 : ℝ) ^ extra < p / q := by
  rw [← sub_neg, mdl_gap_eq_bits_sub_log_ratio k extra hp hq, sub_neg,
    Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hp hq), Real.rpow_natCast]

/-- At the exact threshold the two scores agree. -/
theorem exact_bit_penalty_tie (k extra : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    mdl (k + extra) (idealLength p) = mdl k (idealLength q) ↔ p / q = (2 : ℝ) ^ extra := by
  rw [← sub_eq_zero, mdl_gap_eq_bits_sub_log_ratio k extra hp hq, sub_eq_zero, eq_comm,
    Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (div_pos hp hq), Real.rpow_natCast,
    eq_comm]

/-- Below the threshold the simpler model wins strictly. -/
theorem exact_bit_penalty_loss (k extra : ℕ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    mdl k (idealLength q) < mdl (k + extra) (idealLength p) ↔ p / q < (2 : ℝ) ^ extra := by
  rw [← sub_pos, mdl_gap_eq_bits_sub_log_ratio k extra hp hq, sub_pos,
    Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos hp hq), Real.rpow_natCast]

/-- For a fixed pair of model identifiers the threshold depends only on their
length difference and the likelihoods of the same observation. -/
theorem mdlScore_lt_iff_bayesFactor {length : M → ℕ} {likelihood : M → D → ℝ}
    {a b : M} {d : D} {extra : ℕ} (hlen : length a = length b + extra)
    (ha : 0 < likelihood a d) (hb : 0 < likelihood b d) :
    mdlScore length likelihood a d < mdlScore length likelihood b d ↔
      (2 : ℝ) ^ extra < BayesFactor (likelihood a d) (likelihood b d) ha.le hb := by
  simpa only [mdlScore, hlen, BayesFactor] using exact_bit_penalty_threshold (length b) extra ha hb

/-- Every penalty admits a tie at strictly interior, complementary likelihoods.
The construction uses the finite Bayes factor realization of a positive ratio. -/
theorem bit_penalty_tie_realizable (k extra : ℕ) :
    ∃ p q : Likelihood, p.val < 1 ∧ q.val < 1 ∧ p.val + q.val = 1 ∧
      mdl (k + extra) (idealLength p) = mdl k (idealLength q) := by
  obtain ⟨p, q, hp, hq, hsum, hratio⟩ :=
    positive_ratio_realizable (⟨(2 : ℝ) ^ extra, by positivity⟩ : PositiveOdds)
  exact ⟨p, q, hp, hq, hsum, (exact_bit_penalty_tie _ _ p.property.1 q.property.1).2 hratio⟩

/-- Even the same one-bit penalty can yield a loss, a tie, or a win, with the
simpler model fixed throughout and each alternative fitting the datum better. -/
theorem one_bit_three_outcomes (k : ℕ) :
    mdl k (idealLength (1 / 4)) < mdl (k + 1) (idealLength (3 / 8)) ∧
    mdl (k + 1) (idealLength (1 / 2)) = mdl k (idealLength (1 / 4)) ∧
    mdl (k + 1) (idealLength (3 / 4)) < mdl k (idealLength (1 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply (exact_bit_penalty_loss k 1 (by norm_num) (by norm_num)).2
    norm_num
  · apply (exact_bit_penalty_tie k 1 (by norm_num) (by norm_num)).2
    norm_num
  · apply (exact_bit_penalty_threshold k 1 (by norm_num) (by norm_num)).2
    norm_num

/-! ## A finite experiment -/

/-- Three Bernoulli models give the positive observation likelihoods one
quarter, one half, and three quarters, respectively. -/
def threeModelLikelihood (m : Fin 3) (d : Bool) : ℝ :=
  let p := ((m.val : ℝ) + 1) / 4
  if d then p else 1 - p

/-- The dyadic code and the three likelihood rows give a normalized experiment.
The first two models tie after observing `true`. The third has the largest
posterior despite sharing the second model's two-bit description length. -/
theorem three_model_posterior :
    let joint := codingJoint (fun m ↦ (threeModelCode m).length) threeModelLikelihood
    IsProbabilityOn univ joint ∧ secondMarginal joint true = 7 / 16 ∧
      posteriorMass joint 0 true = 2 / 7 ∧ posteriorMass joint 1 true = 2 / 7 ∧
      posteriorMass joint 2 true = 3 / 7 := by
  dsimp only
  constructor
  · apply codingJoint_isProbabilityOn
    · rw [sum_codingPrior_eq_list_sum threeModelCode]
      exact (codingPrior_isProbabilityOn_iff complete_three_word_code.1.nodup).1
        complete_three_word_code.2
    · intro m
      constructor
      · intro d _
        fin_cases m <;> cases d <;> norm_num [threeModelLikelihood]
      · simp [threeModelLikelihood]
  · norm_num [posteriorMass, secondMarginal, codingJoint, codingPrior, threeModelCode,
      threeModelLikelihood, Fin.sum_univ_succ]

/-- Extending the real-valued score to a null likelihood can spuriously favor
an impossible observation, even when both model descriptions have equal length. -/
theorem zero_likelihood_counterexample (k : ℕ) :
    mdl k (idealLength 0) < mdl k (idealLength (1 / 2)) ∧
      codingPrior k * 0 < codingPrior k * (1 / 2) := by
  have hhalf : idealLength (1 / 2) = 1 := by
    simpa [codingPrior] using idealLength_codingPrior 1
  constructor
  · rw [hhalf]
    simp [mdl, idealLength]
  · exact mul_lt_mul_of_pos_left (by norm_num) (codingPrior_pos k)

end

end DDF.Interop.AlgorithmicInformationAndMDL
