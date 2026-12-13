import DDF.Meta.KernelHygieneAndVacuityAudit
import Foundation.FirstOrder.Incompleteness.First
import Foundation.FirstOrder.Incompleteness.Consistency
import Foundation.FirstOrder.Incompleteness.Definability
import DDF.Interop.FixedPointSelfReferenceAndLimits
import DDF.Reality.TruthEncounterAndEpistemicLight

/-!
# Arithmetic truth, proof, and self-certification

A sentence denotes the set of arithmetic structures satisfying it. At the
standard natural numbers, this gives the objective truth predicate used below.
The proof status of the same sentence records what a specified theory derives
on each side. Gödel incompleteness puts sentences of opposite truth value in a
single fiber of this observation.

The consistency sentence is Foundation's arithmetization of the absence of a
proof of absurdity. Its interpretation, its derivability, and the existence of
a model in which it fails are separate conclusions with explicit hypotheses.

The quotation interface is realized by Foundation's numeral substitution and
syntactic diagonal. It produces a specific sentence on which each proposed
arithmetic definition of truth reverses the correct verdict.
-/

namespace DDF.Groundings.FoundationGodelIncompletenessBridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open DDF.Interop.FixedPointSelfReferenceAndLimits (QuotedLanguage)
open DDF.Reality.TruthEncounterAndEpistemicLight
  (ObjectiveTruth truth_recoverable_iff_constant_on_fibers)

/-- The worlds in which a given arithmetic sentence holds. -/
def interpretation (σ : ArithmeticSentence) : Set (Tarski.SmallStruc ℒₒᵣ) :=
  {M | M ⊧ σ}

/-- Objective truth with the standard structure on the natural numbers designated. -/
abbrev StandardTruth (σ : ArithmeticSentence) : Prop :=
  ObjectiveTruth (ℕ↓[ℒₒᵣ]) (interpretation σ)

/-- The two observations available from a theory are a proof and a refutation. -/
def proofProfile (T : ArithmeticTheory) (σ : ArithmeticSentence) : Prop × Prop :=
  (T ⊢ σ, T ⊢ ∼σ)

section FirstIncompleteness

/-- A recursively enumerable, Σ₁-sound extension of R₀ misses a standard truth.
This is Foundation's semantic form of the first incompleteness theorem. -/
theorem exists_truth_without_proof (T : ArithmeticTheory)
    [T.RE] [𝗥₀ ⪯ T] [T.SoundOnHierarchy 𝚺 1] :
    ∃ σ : ArithmeticSentence, StandardTruth σ ∧ T ⊬ σ :=
  exists_true_but_unprovable_sentence_of_RE_of_sigma1sound T

/-- Incompleteness gives an explicit kind of information loss: the profile of
an independent sentence equals that of its negation even though precisely one
is true in the standard structure. -/
theorem opposite_truths_with_same_profile {T : ArithmeticTheory} (h : Incomplete T) :
    ∃ σ : ArithmeticSentence, proofProfile T σ = proofProfile T (∼σ) ∧
      ¬ (StandardTruth σ ↔ StandardTruth (∼σ)) := by
  obtain ⟨σ, noProof, noRefutation⟩ := incomplete_def.mp h
  refine ⟨σ, ?_, ?_⟩
  · simp [proofProfile, noProof, noRefutation]
  · change ¬ ((ℕ↓[ℒₒᵣ] ⊧ σ) ↔ (ℕ↓[ℒₒᵣ] ⊧ ∼σ))
    rw [Semantics.Not.models_not]
    exact iff_not_self

/-- Even an unrestricted external rule on the two proof-status bits cannot
recover truth. The fiber criterion turns the independent pair into a proof
against every such rule, including noncomputable ones. -/
theorem proof_profile_does_not_determine_truth {T : ArithmeticTheory} (h : Incomplete T) :
    ¬ ∃ readout : Set (Prop × Prop),
      {σ | StandardTruth σ} = proofProfile T ⁻¹' readout := by
  intro decoder
  obtain ⟨σ, same, opposite⟩ := opposite_truths_with_same_profile h
  exact opposite ((truth_recoverable_iff_constant_on_fibers _ _).mp decoder σ (∼σ) same)

/-- The first theorem applies at the weak base R₀ when Σ₁ soundness is given. -/
theorem proof_profile_limit_over_R0 (T : ArithmeticTheory)
    [T.RE] [𝗥₀ ⪯ T] [T.SoundOnHierarchy 𝚺 1] :
    ¬ ∃ readout : Set (Prop × Prop),
      {σ | StandardTruth σ} = proofProfile T ⁻¹' readout :=
  proof_profile_does_not_determine_truth (incomplete_of_RE T)

end FirstIncompleteness

section Consistency

variable (T : ArithmeticTheory) [T.Δ₁] [𝗜𝚺₁ ⪯ T]

/-- Foundation's concrete second incompleteness theorem
`FFL.FirstOrder.Arithmetic.consistent_unprovable` specializes
`ProvabilityAbstraction.con_unprovable` to this standard proof predicate. -/
theorem consistency_unprovable [Consistent T] : T ⊬ T.consistent.val :=
  ProvabilityAbstraction.con_unprovable (𝔅 := T.standardProvability)

private theorem standardTruth_iff_eval (σ : ArithmeticSentence) :
    StandardTruth σ ↔ σ.Evalb (M := ℕ) ![] := Iff.rfl

/-- Standard truth of the arithmetized sentence is exactly external consistency.
This identifies the content of the particular sentence whose proof is excluded. -/
theorem consistency_truth_iff : StandardTruth T.consistent.val ↔ Consistent T := by
  exact (standardTruth_iff_eval T.consistent.val).trans
    ((Bootstrapping.consistent.defined (V := ℕ) T).trans (Bootstrapping.standard_consistent T))

/-- The very sentence that expresses the external consistency fact cannot be
certified by the theory whose proofs it codes. -/
theorem consistency_true_but_unprovable [Consistent T] :
    StandardTruth T.consistent.val ∧ T ⊬ T.consistent.val :=
  ⟨(consistency_truth_iff T).mpr inferInstance, consistency_unprovable T⟩

/-- An auditor may use any sentence as a certificate. A theorem of the object
theory connecting it to consistency already suffices to rule out its proof. -/
theorem certificate_entailing_consistency_unprovable [Consistent T]
    {certificate : ArithmeticSentence} (covers : T ⊢ certificate 🡒 T.consistent.val) :
    T ⊬ certificate :=
  fun certified => consistency_unprovable T (covers ⨀ certified)

/-- Completeness supplies a model of the same consistent theory which sees a
proof of absurdity. The standard structure sees none. The standard structure
need not itself model all the axioms of the theory. -/
theorem model_disagreement_about_consistency [Consistent T] :
    StandardTruth T.consistent.val ∧
      ∃ M : Tarski.SmallStruc ℒₒᵣ, M ⊧* T ∧ ¬ ObjectiveTruth M (interpretation T.consistent.val) := by
  have adjoined : Consistent (insert (∼T.consistent.val) T) :=
    unprovable_iff_consistent_adjoin.mp (consistency_unprovable T)
  obtain ⟨M, hM⟩ := Theory.small_satisfiable_of_consistent adjoined
  have facts : M ⊭ T.consistent.val ∧ M ⊧* T := by simpa using hM
  exact ⟨(consistency_truth_iff T).mpr inferInstance, M, facts.2, facts.1⟩

/-- Internal local reflection at a sentence is provable precisely when the
sentence is provable. This instantiates Löb's theorem for actual proofs. -/
theorem reflection_provable_iff (σ : ArithmeticSentence) :
    (T ⊢ T.standardProvability σ 🡒 σ) ↔ T ⊢ σ :=
  ⟨ProvabilityAbstraction.löb_theorem (𝔅 := T.standardProvability), C_of_conseq⟩

/-- A Σ₁-sound theory also fails to refute the consistency sentence. The same
sentence is thereby both objectively true and independent. -/
theorem consistency_true_and_independent [T.SoundOnHierarchy 𝚺 1] :
    StandardTruth T.consistent.val ∧ Independent T T.consistent.val :=
  ⟨(consistency_truth_iff T).mpr inferInstance,
    ProvabilityAbstraction.con_independent (𝔅 := T.standardProvability)⟩

end Consistency

/-- For an r.e. theory the Craig presentation has the same theorems and a
Δ₁ axiom predicate. Its consistency sentence supplies a specific true sentence
outside the original theory even under the sole correctness assumption of
consistency. -/
theorem craig_consistency_true_but_unprovable (T : ArithmeticTheory)
    [T.RE] [𝗜𝚺₁ ⪯ T] [Consistent T] :
    StandardTruth T.craig.consistent.val ∧ T ⊬ T.craig.consistent.val := by
  have : 𝗜𝚺₁ ⪯ T.craig := WeakerThan.trans (𝓣 := T) inferInstance inferInstance
  obtain ⟨truth, gap⟩ := consistency_true_but_unprovable T.craig
  exact ⟨truth, fun h => gap (WeakerThan.pbl (𝓣 := T.craig) h)⟩

section Quotation

open Bootstrapping.Arithmetic (substNumeral substNumeral_app_quote)

private theorem truth_subst_quote (p : ArithmeticSemisentence 1) {k : ℕ}
    (q : ArithmeticSemisentence k) :
    StandardTruth (p/[⌜q⌝]) ↔ (ℕ ⊧/![⌜q⌝] p) := by
  rw [standardTruth_iff_eval]
  simp

/-- The coding law behind the pullback of a unary predicate along the
diagonal. In the standard model the output of `ssnum` at the repeated input
is exactly the code of the result of substituting a formula's own numeral. -/
private theorem diagonal_substitution_truth (p q : ArithmeticSemisentence 1) :
    StandardTruth ((diag p)/[⌜q⌝]) ↔ StandardTruth (p/[⌜(q/[⌜q⌝] : ArithmeticSentence)⌝]) := by
  rw [truth_subst_quote, truth_subst_quote, ← substNumeral_app_quote (V := ℕ) q q]
  simp [diag]

/-- Foundation's closed sentences, natural number codes, and unary formulas
realize the DDF quotation interface. Both quoting operations use actual Gödel
numbers. Substitution uses the numeral for the supplied natural number. -/
noncomputable def arithmeticQuotation :
    QuotedLanguage ArithmeticSentence ℕ (ArithmeticSemisentence 1) where
  holds := StandardTruth
  quote σ := ⌜σ⌝
  name p := ⌜p⌝
  subst p n := p/[↑n]
  pullDiagonal := diag
  pull_spec p q := by
    simpa only [Sentence.coe_quote] using diagonal_substitution_truth p q
  negate p := ∼p
  negate_spec p n := by
    change (ℕ↓[ℒₒᵣ] ⊧ (∼p)/[↑n]) ↔ ¬ (ℕ↓[ℒₒᵣ] ⊧ p/[↑n])
    simp

-- Rewrite the quoted terms before evaluating truth so the kernel need not compute their codes.
private theorem quotation_diagonal (p : ArithmeticSemisentence 1) :
    arithmeticQuotation.diagonalSentence p = fixedpoint p := by
  unfold QuotedLanguage.diagonalSentence fixedpoint
  exact congrArg (fun t : ArithmeticTerm Empty => (diag p)/[t]) (Sentence.coe_quote (diag p))

private theorem quotation_test (p : ArithmeticSemisentence 1) (σ : ArithmeticSentence) :
    arithmeticQuotation.subst p (arithmeticQuotation.quote σ) = p/[⌜σ⌝] :=
  congrArg (fun t : ArithmeticTerm Empty => p/[t]) (Sentence.coe_quote σ)

private theorem quotation_holds (σ : ArithmeticSentence) :
    arithmeticQuotation.holds σ ↔ StandardTruth σ := Iff.rfl

private theorem quotation_negate (p : ArithmeticSemisentence 1) :
    arithmeticQuotation.negate p = ∼p := rfl

/-- Foundation's fixed point for the negated candidate is the concrete liar
supplied by the DDF quotation theorem. Its standard truth is the opposite
of the proposed verdict on its own code. -/
theorem liar_reverses_candidate (τ : ArithmeticSemisentence 1) :
    StandardTruth (fixedpoint (∼τ)) ↔
      ¬ StandardTruth (τ/[⌜fixedpoint (∼τ)⌝]) := by
  simpa only [quotation_holds, quotation_test, quotation_diagonal, quotation_negate]
    using arithmeticQuotation.liar_sentence τ

/-- Semantic Tarski undefinability, in the form of Foundation's
`FFL.FirstOrder.Arithmetic.undefinability_of_truth`. No effectiveness or
soundness hypothesis on a theory is needed for this semantic statement. -/
theorem standard_truth_undefinable :
    ¬ ∃ τ : ArithmeticSemisentence 1,
      ∀ σ : ArithmeticSentence, StandardTruth σ ↔ StandardTruth (τ/[⌜σ⌝]) := by
  rintro ⟨τ, correct⟩
  exact iff_not_self ((correct (fixedpoint (∼τ))).symm.trans (liar_reverses_candidate τ))

private theorem negated_diagonal (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T]
    (τ : ArithmeticSemisentence 1) :
    T ⊢ fixedpoint (∼τ) 🡘 ∼(τ/[⌜fixedpoint (∼τ)⌝]) := by
  simpa only [LogicalConnective.HomClass.map_neg] using diagonal (T := T) (∼τ)

private theorem incompatible_biconditionals {T : ArithmeticTheory} [Consistent T]
    {σ π : ArithmeticSentence} (positive : T ⊢ σ 🡘 π) (negative : T ⊢ σ 🡘 ∼π) : False :=
  Consistent.not_bot (𝓢 := T) (by cl_prover [positive, negative])

/-- The syntactic version isolates a particular unprovable biconditional in
each consistent extension of IΣ₁. The diagonal biconditional itself is a
theorem of the object theory, so semantic soundness is unnecessary. -/
theorem liar_truth_biconditional_unprovable (T : ArithmeticTheory)
    [𝗜𝚺₁ ⪯ T] [Consistent T] (τ : ArithmeticSemisentence 1) :
    T ⊬ fixedpoint (∼τ) 🡘 τ/[⌜fixedpoint (∼τ)⌝] :=
  fun positive => incompatible_biconditionals positive (negated_diagonal T τ)

/-- No candidate has all its disquotation biconditionals derivable. This is
the internal schema in Foundation's `not_exists_tarski_predicate`. -/
theorem internal_truth_schema_impossible (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] [Consistent T] :
    ¬ ∃ τ : ArithmeticSemisentence 1, ∀ σ : ArithmeticSentence, T ⊢ σ 🡘 τ/[⌜σ⌝] := by
  rintro ⟨τ, schema⟩
  exact liar_truth_biconditional_unprovable T τ (schema _)

/-- Outside arithmetic the set of codes of true sentences exists. Injectivity
of Foundation's coding makes this a faithful readout even though every unary
arithmetic formula fails on its own diagonal test. -/
theorem external_truth_set_and_internal_limit :
    (∃ S : Set ℕ, ∀ σ : ArithmeticSentence, (⌜σ⌝ : ℕ) ∈ S ↔ StandardTruth σ) ∧
    (∀ τ : ArithmeticSemisentence 1, ∃ σ : ArithmeticSentence,
      ¬ (StandardTruth σ ↔ StandardTruth (τ/[⌜σ⌝]))) := by
  constructor
  · refine ⟨(fun σ : ArithmeticSentence => (⌜σ⌝ : ℕ)) '' {σ | StandardTruth σ}, ?_⟩
    intro σ
    constructor
    · rintro ⟨π, truth, sameCode⟩
      exact Sentence.quote_inj_iff.mp sameCode ▸ truth
    · exact fun truth => ⟨σ, truth, rfl⟩
  · intro τ
    refine ⟨fixedpoint (∼τ), fun verdict => ?_⟩
    exact iff_not_self (verdict.symm.trans (liar_reverses_candidate τ))

end Quotation

section EffectiveTheories

/-- A decision procedure for theoremhood would represent both its positive
and negative answers in arithmetic. On the fixed point of its negation, a
positive answer contradicts consistency and a negative answer yields a proof.
This argument requires no effective enumeration of the theory's axioms. -/
theorem theoremhood_not_computable (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] [Consistent T] :
    ¬ ComputablePred (fun σ : ArithmeticSentence => T ⊢ σ) := by
  classical
  intro decision
  let read (n : ℕ) := (Encodable.decode (α := ArithmeticSentence) n).getD ⊥
  have readComputable : Computable read :=
    Computable.option_getD Computable.decode (Computable.const ⊥)
  have coded : ComputablePred (fun n => T ⊢ read n) :=
    computablePred_iff_computable_decide.mpr (decision.decide.comp readComputable)
  let τ := codeOfComputablePred (fun n => T ⊢ read n)
  let δ := fixedpoint (∼τ)
  have reads : read (⌜δ⌝ : ℕ) = δ := by simp [read, Sentence.quote_eq_encode_nat, Encodable.encodek]
  have diagonalLaw : T ⊢ δ 🡘 ∼(τ/[⌜δ⌝]) := negated_diagonal T τ
  have rejects : T ⊬ δ := by
    intro proof
    have positive : T ⊢ τ/[⌜δ⌝] := by
      simpa only [Sentence.coe_quote] using codeOfComputablePred_provable (T := T) coded
        (x := (⌜δ⌝ : ℕ)) (by simpa only [reads] using proof)
    exact Consistent.not_bot (𝓢 := T) (neg_mdp (C_of_E_mp diagonalLaw ⨀ proof) positive)
  have negative : T ⊢ ∼(τ/[⌜δ⌝]) := by
    simpa only [Sentence.coe_quote] using codeOfComputablePred_provable_neg (T := T) coded
      (x := (⌜δ⌝ : ℕ)) (by simpa only [reads] using rejects)
  exact rejects (C_of_E_mpr diagonalLaw ⨀ negative)

/-- Mere consistency suffices for the two-sided limit over IΣ₁. If the
theory were complete, enumerating proofs of a sentence and of its negation
would enumerate complementary predicates. Post's theorem would then decide
theoremhood, contradicting the diagonal argument. -/
theorem incomplete_of_effective_consistent (T : ArithmeticTheory)
    [T.RE] [𝗜𝚺₁ ⪯ T] [Consistent T] : Incomplete T := by
  apply not_complete_iff_incomplete.mp
  intro total
  apply theoremhood_not_computable T
  have negateComputable : Computable (fun σ : ArithmeticSentence => ∼σ) :=
    computable_iff_sigma1_simulate (f := Bootstrapping.neg (V := ℕ) ℒₒᵣ) (by definability)
      fun σ => by simp [← Sentence.quote_eq_encode_nat, Sentence.quote_def, Semiformula.quote_def]
  have proofs : REPred (fun σ : ArithmeticSentence => T ⊢ σ) := Theory.rePred_theory
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨proofs, (proofs.comp negateComputable).of_eq ?_⟩
  intro σ
  exact ⟨fun refutation proof => Consistent.not_bot (𝓢 := T) (neg_mdp refutation proof),
    fun noProof => (total.con σ).resolve_left noProof⟩

/-- No postprocessing of the two proof statuses gives standard truth for all
sentences of a consistent, recursively enumerable extension of IΣ₁. -/
theorem consistent_theory_profile_limit (T : ArithmeticTheory)
    [T.RE] [𝗜𝚺₁ ⪯ T] [Consistent T] :
    ¬ ∃ readout : Set (Prop × Prop),
      {σ | StandardTruth σ} = proofProfile T ⁻¹' readout :=
  proof_profile_does_not_determine_truth (incomplete_of_effective_consistent T)

end EffectiveTheories

/-- Peano arithmetic instantiates the limits with no abstract theory or
soundness parameter. The consistency sentence is true, independent, and
false in some model of PA. -/
theorem peano_consistency_boundary :
    StandardTruth 𝗣𝗔.consistent.val ∧ Independent 𝗣𝗔 𝗣𝗔.consistent.val ∧
      ∃ M : Tarski.SmallStruc ℒₒᵣ, M ⊧* 𝗣𝗔 ∧ ¬ ObjectiveTruth M (interpretation 𝗣𝗔.consistent.val) :=
  ⟨(consistency_true_and_independent 𝗣𝗔).1, (consistency_true_and_independent 𝗣𝗔).2,
    (model_disagreement_about_consistency 𝗣𝗔).2⟩

#ddf_audit_axioms

end DDF.Groundings.FoundationGodelIncompletenessBridge
