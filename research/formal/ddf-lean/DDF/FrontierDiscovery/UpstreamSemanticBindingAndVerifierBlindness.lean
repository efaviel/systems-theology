import Mathlib
import DDF.Foundations.ModalAndOntology

/-!
# Upstream Semantic Binding, Downstream Exact-Verifier Blindness, and Witnessed Symmetric Choice

This module formalizes two structural frontiers in verification theory and symmetry-preserving
decision procedures:

## Part I: Upstream Semantic Binding vs. Downstream Exact-Verifier Blindness
1. **Factored Two-Stage Pipelines (`FactoredPipeline`, `DownstreamSoundComplete`)**:
   A verification system factors into an upstream semantic binding stage
   `bind : IntendedSpec → EncodedForm` and a downstream verifier
   `verify : EncodedForm → Witness → Bool` evaluated against a formal predicate `FormalHolds`
   on `EncodedForm`, while end-to-end correctness is judged by `IntendedHolds` on `IntendedSpec`.
2. **Downstream Exact-Verifier Blindness (`sound_complete_verifier_gives_zero_bound_on_misbound_semantics`)**:
   Even when `verify` is 100% sound and complete on `EncodedForm`
   (`(∃ w, verify f w = true) ↔ FormalHolds f`), its downstream formal error rate is `0`,
   yet end-to-end semantic error equals upstream binding error identically on every finite
   workload (`endToEnd_error_rate_eq_upstream_of_sound_complete`). On any nonempty misbound
   workload (`¬ IntendedHolds s ∧ FormalHolds (bind s)`), downstream pass rate is `1` and downstream
   error rate is `0`, while end-to-end semantic error rate is `1` (fidelity `0`). No purely
   downstream verifier refinement can lower semantic error; end-to-end fidelity `≥ 1 - ε`
   requires `upstreamBindingErrorRate ≤ ε`, enforced by an independent upstream double-sieve
   binding audit inspecting `(s, bind s)` (`upstream_double_sieve_audit_bounds_semantic_error`,
   `downstream_only_audit_cannot_separate_binding_collision`).
3. **Explicit Arithmetic Density-Shift Witness (`dyadicBlockSet`)**:
   For `A = ⋃_{k ≥ 0} [2^(2k), 2^(2k + 1)) ⊆ ℕ`, we prove exact counting identities
   `3 * |A ∩ [0, 2^(2m))| = 2^(2m) - 1` and `3 * |A ∩ [0, 2^(2m + 1))| = 2 * 2^(2m + 1) - 1`,
   global sandwich bounds `1/3 - 1/(3*N) ≤ densityRatio A N ≤ 2/3` for all `N ≥ 1`,
   exact asymptotic limits `lowerDensity A = 1/3` and `upperDensity A = 2/3`, strict
   subsequence bounds (`< 1/3 < 1/2` along `2^(2m)` and `≥ 5/8 > 1/2` along `2^(2m + 1)` for
   `m ≥ 1`), and non-existence of natural asymptotic density (`dyadicBlockSet_no_natural_density`).
   Substituting an upper-density formal predicate for a natural-density (or lower-density)
   intended specification flips truth on `dyadicBlockSet` while passing a 100%-exact proof kernel.
4. **Structural Isomorphism with Synthetase Double-Sieve Mischarging (`formal_kernel_and_ribosome_blindness_isomorphic`)**:
   We construct an explicit pipeline isomorphism (`PipelineEquiv`) between the analytic
   formal-proof density-misbinding pipeline and biological aminoacyl-tRNA synthetase mischarging
   followed by a 100%-accurate ribosomal codon-anticodon check (`Ala-tRNA^Cys` at codon `UGU`),
   proving both systems obey identical error-transport and upstream double-sieve audit laws.

## Part II: Witnessed Symmetric Choice Strictly Exceeding Choiceless Counting
5. **Automorphism-Certified Symmetric Choice (`RelStruct`, `RelAut`, `CertifiedChoice`, `CertifiedChoiceSeq`)**:
   On finite relational structures `RelStruct V`, a choice between `a` and `b` relative to
   history `H : List V` is automorphism-certified iff some `σ ∈ RelAut G` fixes every element
   of `H` pointwise and maps `a` to `b`.
6. **Orbit-Invariance Soundness (`witnessed_symmetric_choice_is_order_and_choice_invariant`)**:
   For any automorphism-invariant evaluator `Eval : RelStruct V → List V → Answer`, any
   single certified choice satisfies `Eval G (a :: H) = Eval G (b :: H)`, any finite
   inductive sequence of certified choices satisfies `Eval G H₁ = Eval G H₂`, and any
   certified stabilizing swap satisfies `Eval G (a :: b :: H) = Eval G (b :: a :: H)`
   (zero choice bias and zero ordering bias).
7. **Strict Separation Over Choiceless 1-WL and Counting Invariants (`witnessed_choice_separates_counting_indistinguishable_structures`)**:
   On the concrete 6-vertex 2-regular Cayley graphs `graphC6` (`C_6`) and `graphTwoK3`
   (`K_3 ⊔ K_3`), every vertex degree, degree histogram, `k`-step walk count, and every
   `t`-round 1-WL color refinement scheme (`WLScheme C` for arbitrary `C` and arbitrary `t`)
   collides identically. Yet 1 step of automorphism-certified choice (selecting any seed
   vertex `v₀ : Fin 6`, certified by vertex transitivity) followed by 3-step reachability
   (`evalAllReachable3`), exact distance-3 testing (`evalHasDist3`), or 3-round individualized
   1-WL refinement produces a 100% choice-invariant answer that strictly separates `graphC6`
   (`true`) from `graphTwoK3` (`false`).

## Explicit Boundary Notes
- Part I models deterministic two-stage factored pipelines with finite-workload empirical error
  rates over `ℚ` and exact real asymptotic density over `ℝ`. Stochastic verifier noise or
  probabilistic sampling bounds are outside the exact-verifier scope here.
- Part II proves indistinguishability for all 1-WL multiset-refinement schemes and regular
  degree/walk-counting invariants; higher-order folklore `k`-WL (`k ≥ 2`, equivalently oblivious
  `(k + 1)`-WL) or triangle-counting logics are outside 1-WL and do separate `C_6` from
  `K_3 ⊔ K_3`.
-/

namespace DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness

universe u u₁ u₂ u₃

/-! ## Part I, Section 1: Factored Two-Stage Pipelines and Exact-Verifier Blindness -/

section FactoredPipelineCore

/-- A two-stage factored verification pipeline separating upstream semantic binding
(`bind : IntendedSpec → EncodedForm`) from downstream verification
(`verify : EncodedForm → Witness → Bool`). -/
structure FactoredPipeline (IntendedSpec EncodedForm Witness : Type*) where
  bind : IntendedSpec → EncodedForm
  verify : EncodedForm → Witness → Bool
  IntendedHolds : IntendedSpec → Prop
  FormalHolds : EncodedForm → Prop

/-- Downstream acceptance of an encoded form `f`: some witness passes `verify`. -/
def FactoredPipeline.DownstreamAccepts {S F W : Type*}
    (P : FactoredPipeline S F W) (f : F) : Prop :=
  ∃ w : W, P.verify f w = true

/-- Downstream soundness on `EncodedForm`: every accepted witness implies `FormalHolds f`. -/
def FactoredPipeline.DownstreamSound {S F W : Type*}
    (P : FactoredPipeline S F W) : Prop :=
  ∀ f : F, ∀ w : W, P.verify f w = true → P.FormalHolds f

/-- Downstream completeness on `EncodedForm`: every formally valid `f` admits an accepted witness. -/
def FactoredPipeline.DownstreamComplete {S F W : Type*}
    (P : FactoredPipeline S F W) : Prop :=
  ∀ f : F, P.FormalHolds f → ∃ w : W, P.verify f w = true

/-- Combined 100% downstream soundness and completeness on `EncodedForm`. -/
def FactoredPipeline.DownstreamSoundComplete {S F W : Type*}
    (P : FactoredPipeline S F W) : Prop :=
  ∀ f : F, P.DownstreamAccepts f ↔ P.FormalHolds f

/-- Stronger pointwise exactness on `EncodedForm` when every witness checks `FormalHolds f` directly. -/
def FactoredPipeline.DownstreamPointwiseExact {S F W : Type*}
    (P : FactoredPipeline S F W) : Prop :=
  ∀ f : F, ∀ w : W, P.verify f w = true ↔ P.FormalHolds f

/-- Upstream binding faithfulness at specification `s`: formal truth agrees with intended truth. -/
def FactoredPipeline.FaithfullyBound {S F W : Type*}
    (P : FactoredPipeline S F W) (s : S) : Prop :=
  P.FormalHolds (P.bind s) ↔ P.IntendedHolds s

/-- Upstream misbinding false-positive witness: intended specification is false, yet its formal
encoding holds. -/
def FactoredPipeline.MisboundFalsePositive {S F W : Type*}
    (P : FactoredPipeline S F W) (s : S) : Prop :=
  ¬ P.IntendedHolds s ∧ P.FormalHolds (P.bind s)

/-- Audited end-to-end acceptance combining an upstream binding audit `audit : S → F → Bool`
with downstream verification. -/
def FactoredPipeline.AuditedAccepts {S F W : Type*}
    (P : FactoredPipeline S F W) (audit : S → F → Bool) (s : S) : Prop :=
  audit s (P.bind s) = true ∧ P.DownstreamAccepts (P.bind s)

theorem FactoredPipeline.downstreamSoundComplete_iff {S F W : Type*}
    (P : FactoredPipeline S F W) :
    P.DownstreamSoundComplete ↔ P.DownstreamSound ∧ P.DownstreamComplete := by
  constructor
  · intro h
    refine ⟨fun f w hw => (h f).mp ⟨w, hw⟩, fun f hf => (h f).mpr hf⟩
  · rintro ⟨hs, hc⟩ f
    exact ⟨fun ⟨w, hw⟩ => hs f w hw, hc f⟩

theorem FactoredPipeline.DownstreamPointwiseExact.toSoundComplete {S F W : Type*} [Nonempty W]
    {P : FactoredPipeline S F W} (hex : P.DownstreamPointwiseExact) :
    P.DownstreamSoundComplete := by
  intro f
  constructor
  · rintro ⟨w, hw⟩
    exact (hex f w).mp hw
  · intro hf
    obtain ⟨w⟩ := ‹Nonempty W›
    exact ⟨w, (hex f w).mpr hf⟩

/-- A structure-preserving isomorphism between two factored verification pipelines. -/
structure PipelineEquiv {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    (P₁ : FactoredPipeline S₁ F₁ W₁) (P₂ : FactoredPipeline S₂ F₂ W₂) where
  specEquiv : S₁ ≃ S₂
  formEquiv : F₁ ≃ F₂
  witEquiv : W₁ ≃ W₂
  bind_comm : ∀ s : S₁, formEquiv (P₁.bind s) = P₂.bind (specEquiv s)
  verify_comm : ∀ (f : F₁) (w : W₁), P₂.verify (formEquiv f) (witEquiv w) = P₁.verify f w
  intended_iff : ∀ s : S₁, P₁.IntendedHolds s ↔ P₂.IntendedHolds (specEquiv s)
  formal_iff : ∀ f : F₁, P₁.FormalHolds f ↔ P₂.FormalHolds (formEquiv f)

def PipelineEquiv.refl {S F W : Type*} (P : FactoredPipeline S F W) : PipelineEquiv P P where
  specEquiv := Equiv.refl S
  formEquiv := Equiv.refl F
  witEquiv := Equiv.refl W
  bind_comm _ := rfl
  verify_comm _ _ := rfl
  intended_iff _ := Iff.rfl
  formal_iff _ := Iff.rfl

def PipelineEquiv.symm {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) : PipelineEquiv P₂ P₁ where
  specEquiv := e.specEquiv.symm
  formEquiv := e.formEquiv.symm
  witEquiv := e.witEquiv.symm
  bind_comm s₂ := by
    have h := e.bind_comm (e.specEquiv.symm s₂)
    rw [Equiv.apply_symm_apply] at h
    exact e.formEquiv.symm_apply_eq.mpr h.symm
  verify_comm f₂ w₂ := by
    have h := e.verify_comm (e.formEquiv.symm f₂) (e.witEquiv.symm w₂)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  intended_iff s₂ := by
    have h := e.intended_iff (e.specEquiv.symm s₂)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  formal_iff f₂ := by
    have h := e.formal_iff (e.formEquiv.symm f₂)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

def PipelineEquiv.trans {S₁ F₁ W₁ S₂ F₂ W₂ S₃ F₃ W₃ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    {P₃ : FactoredPipeline S₃ F₃ W₃}
    (e₁ : PipelineEquiv P₁ P₂) (e₂ : PipelineEquiv P₂ P₃) : PipelineEquiv P₁ P₃ where
  specEquiv := e₁.specEquiv.trans e₂.specEquiv
  formEquiv := e₁.formEquiv.trans e₂.formEquiv
  witEquiv := e₁.witEquiv.trans e₂.witEquiv
  bind_comm s := by
    show e₂.formEquiv (e₁.formEquiv (P₁.bind s)) = P₃.bind (e₂.specEquiv (e₁.specEquiv s))
    rw [e₁.bind_comm, e₂.bind_comm]
  verify_comm f w := by
    show P₃.verify (e₂.formEquiv (e₁.formEquiv f)) (e₂.witEquiv (e₁.witEquiv w)) = P₁.verify f w
    rw [e₂.verify_comm, e₁.verify_comm]
  intended_iff s := (e₁.intended_iff s).trans (e₂.intended_iff (e₁.specEquiv s))
  formal_iff f := (e₁.formal_iff f).trans (e₂.formal_iff (e₁.formEquiv f))

theorem PipelineEquiv.downstreamAccepts_iff {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) (f : F₁) :
    P₁.DownstreamAccepts f ↔ P₂.DownstreamAccepts (e.formEquiv f) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e.witEquiv w, (e.verify_comm f w).trans hw⟩
  · rintro ⟨w₂, hw₂⟩
    refine ⟨e.witEquiv.symm w₂, ?_⟩
    have h := e.verify_comm f (e.witEquiv.symm w₂)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans hw₂

theorem PipelineEquiv.downstreamSoundComplete_iff {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) :
    P₁.DownstreamSoundComplete ↔ P₂.DownstreamSoundComplete := by
  constructor
  · intro h f₂
    have h1 := h (e.formEquiv.symm f₂)
    have hacc := e.downstreamAccepts_iff (e.formEquiv.symm f₂)
    have hform := e.formal_iff (e.formEquiv.symm f₂)
    rw [Equiv.apply_symm_apply] at hacc hform
    exact hacc.symm.trans (h1.trans hform)
  · intro h f₁
    exact (e.downstreamAccepts_iff f₁).trans ((h (e.formEquiv f₁)).trans (e.formal_iff f₁).symm)

theorem PipelineEquiv.faithfullyBound_iff {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) (s : S₁) :
    P₁.FaithfullyBound s ↔ P₂.FaithfullyBound (e.specEquiv s) := by
  unfold FactoredPipeline.FaithfullyBound
  have hf := e.formal_iff (P₁.bind s)
  rw [e.bind_comm s] at hf
  exact iff_congr hf (e.intended_iff s)

theorem PipelineEquiv.misboundFalsePositive_iff {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) (s : S₁) :
    P₁.MisboundFalsePositive s ↔ P₂.MisboundFalsePositive (e.specEquiv s) := by
  unfold FactoredPipeline.MisboundFalsePositive
  have hf := e.formal_iff (P₁.bind s)
  rw [e.bind_comm s] at hf
  exact and_congr (not_congr (e.intended_iff s)) hf

end FactoredPipelineCore

section QuantitativeErrorRates

open scoped Classical

/-- Downstream verifier error rate on a finite specification workload `T`: fraction of specs
in `T` where downstream acceptance disagrees with `FormalHolds (bind s)`. -/
noncomputable def downstreamErrorRate {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) : ℚ :=
  ((T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s)))).card : ℚ) /
    (T.card : ℚ)

/-- Upstream semantic-binding error rate on a finite workload `T`: fraction of specs in `T`
where `FormalHolds (bind s)` disagrees with `IntendedHolds s`. -/
noncomputable def upstreamBindingErrorRate {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) : ℚ :=
  ((T.filter (fun s => ¬ P.FaithfullyBound s)).card : ℚ) / (T.card : ℚ)

/-- End-to-end semantic error rate on a finite workload `T`: fraction of specs in `T` where
downstream acceptance disagrees with `IntendedHolds s`. -/
noncomputable def endToEndSemanticErrorRate {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) : ℚ :=
  ((T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s))).card : ℚ) /
    (T.card : ℚ)

/-- End-to-end semantic fidelity rate `1 - endToEndSemanticErrorRate P T`. -/
noncomputable def semanticFidelityRate {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) : ℚ :=
  1 - endToEndSemanticErrorRate P T

/-- Downstream pass rate on a finite workload `T`. -/
noncomputable def downstreamPassRate {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) : ℚ :=
  ((T.filter (fun s => P.DownstreamAccepts (P.bind s))).card : ℚ) / (T.card : ℚ)

/-- False-acceptance rate of an upstream binding audit `audit` on false intended specs. -/
noncomputable def auditMissRate {S F W : Type*}
    (P : FactoredPipeline S F W) (audit : S → F → Bool) (T : Finset S) : ℚ :=
  ((T.filter (fun s => audit s (P.bind s) = true ∧ ¬ P.IntendedHolds s)).card : ℚ) /
    (T.card : ℚ)

/-- End-to-end false-positive rate of the combined upstream-audited and downstream-verified
pipeline. -/
noncomputable def auditedFalsePositiveRate {S F W : Type*}
    (P : FactoredPipeline S F W) (audit : S → F → Bool) (T : Finset S) : ℚ :=
  ((T.filter (fun s => P.AuditedAccepts audit s ∧ ¬ P.IntendedHolds s)).card : ℚ) /
    (T.card : ℚ)

theorem downstream_error_rate_zero_of_sound_complete {S F W : Type*}
    (P : FactoredPipeline S F W) (hsc : P.DownstreamSoundComplete) (T : Finset S) :
    downstreamErrorRate P T = 0 := by
  unfold downstreamErrorRate
  have hempty :
      T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s _ hne
    exact hne (hsc (P.bind s))
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

theorem endToEnd_error_rate_eq_upstream_of_sound_complete {S F W : Type*}
    (P : FactoredPipeline S F W) (hsc : P.DownstreamSoundComplete) (T : Finset S) :
    endToEndSemanticErrorRate P T = upstreamBindingErrorRate P T := by
  unfold endToEndSemanticErrorRate upstreamBindingErrorRate
  have hfilt :
      T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s)) =
        T.filter (fun s => ¬ P.FaithfullyBound s) := by
    refine Finset.filter_congr (fun s _ => ?_)
    exact not_congr (iff_congr (hsc (P.bind s)) Iff.rfl)
  rw [hfilt]

/-- Two-sided error-rate triangle inequality valid for arbitrary (even imperfect) downstream
verifiers. -/
theorem error_rate_triangle_inequality {S F W : Type*}
    (P : FactoredPipeline S F W) (T : Finset S) :
    endToEndSemanticErrorRate P T ≤ downstreamErrorRate P T + upstreamBindingErrorRate P T ∧
    upstreamBindingErrorRate P T ≤ endToEndSemanticErrorRate P T + downstreamErrorRate P T := by
  unfold endToEndSemanticErrorRate downstreamErrorRate upstreamBindingErrorRate
  constructor
  · have hsub :
        T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s)) ⊆
          T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s))) ∪
            T.filter (fun s => ¬ P.FaithfullyBound s) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_union] at hs ⊢
      by_cases hd : P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s)
      · exact Or.inr ⟨hs.1, fun hu => hs.2 (hd.trans hu)⟩
      · exact Or.inl ⟨hs.1, hd⟩
    have hcard :
        (T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s))).card ≤
          (T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s)))).card +
            (T.filter (fun s => ¬ P.FaithfullyBound s)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg T.card)
  · have hsub :
        T.filter (fun s => ¬ P.FaithfullyBound s) ⊆
          T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s)) ∪
            T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s))) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_union] at hs ⊢
      by_cases he : P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s
      · exact Or.inr ⟨hs.1, fun hd => hs.2 (hd.symm.trans he)⟩
      · exact Or.inl ⟨hs.1, he⟩
    have hcard :
        (T.filter (fun s => ¬ P.FaithfullyBound s)).card ≤
          (T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.IntendedHolds s))).card +
            (T.filter (fun s => ¬ (P.DownstreamAccepts (P.bind s) ↔ P.FormalHolds (P.bind s)))).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg T.card)

/-- Pipeline isomorphisms preserve all empirical error rates and fidelity rates across
transported finite workloads. -/
theorem PipelineEquiv.error_rates_eq {S₁ F₁ W₁ S₂ F₂ W₂ : Type*}
    {P₁ : FactoredPipeline S₁ F₁ W₁} {P₂ : FactoredPipeline S₂ F₂ W₂}
    (e : PipelineEquiv P₁ P₂) (T : Finset S₁) :
    let T₂ := T.map e.specEquiv.toEmbedding
    downstreamErrorRate P₂ T₂ = downstreamErrorRate P₁ T ∧
    upstreamBindingErrorRate P₂ T₂ = upstreamBindingErrorRate P₁ T ∧
    endToEndSemanticErrorRate P₂ T₂ = endToEndSemanticErrorRate P₁ T ∧
    downstreamPassRate P₂ T₂ = downstreamPassRate P₁ T ∧
    semanticFidelityRate P₂ T₂ = semanticFidelityRate P₁ T := by
  have hcard_filter :
      ∀ {Q₁ : S₁ → Prop} {Q₂ : S₂ → Prop} [DecidablePred Q₁] [DecidablePred Q₂],
        (∀ s : S₁, Q₁ s ↔ Q₂ (e.specEquiv s)) →
        ((T.map e.specEquiv.toEmbedding).filter Q₂).card = (T.filter Q₁).card := by
    intro Q₁ Q₂ _ _ hQ
    have hset :
        (T.map e.specEquiv.toEmbedding).filter Q₂ =
          (T.filter Q₁).map e.specEquiv.toEmbedding := by
      ext s₂
      simp only [Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨s₁, hs₁, rfl⟩, hq2⟩
        exact ⟨s₁, ⟨hs₁, (hQ s₁).mpr hq2⟩, rfl⟩
      · rintro ⟨s₁, ⟨hs₁, hq1⟩, rfl⟩
        exact ⟨⟨s₁, hs₁, rfl⟩, (hQ s₁).mp hq1⟩
    rw [hset, Finset.card_map]
  have hdown :
      downstreamErrorRate P₂ (T.map e.specEquiv.toEmbedding) = downstreamErrorRate P₁ T := by
    unfold downstreamErrorRate
    rw [Finset.card_map]
    congr 2
    refine @hcard_filter _ _ _ _ (fun s => ?_)
    have hacc := e.downstreamAccepts_iff (P₁.bind s)
    have hform := e.formal_iff (P₁.bind s)
    rw [e.bind_comm s] at hacc hform
    exact not_congr (iff_congr hacc hform)
  have hup :
      upstreamBindingErrorRate P₂ (T.map e.specEquiv.toEmbedding) = upstreamBindingErrorRate P₁ T := by
    unfold upstreamBindingErrorRate
    rw [Finset.card_map]
    congr 2
    exact @hcard_filter _ _ _ _ (fun s => not_congr (e.faithfullyBound_iff s))
  have he2e :
      endToEndSemanticErrorRate P₂ (T.map e.specEquiv.toEmbedding) = endToEndSemanticErrorRate P₁ T := by
    unfold endToEndSemanticErrorRate
    rw [Finset.card_map]
    congr 2
    refine @hcard_filter _ _ _ _ (fun s => ?_)
    have hacc := e.downstreamAccepts_iff (P₁.bind s)
    rw [e.bind_comm s] at hacc
    exact not_congr (iff_congr hacc (e.intended_iff s))
  have hpass :
      downstreamPassRate P₂ (T.map e.specEquiv.toEmbedding) = downstreamPassRate P₁ T := by
    unfold downstreamPassRate
    rw [Finset.card_map]
    congr 2
    refine @hcard_filter _ _ _ _ (fun s => ?_)
    have hacc := e.downstreamAccepts_iff (P₁.bind s)
    rwa [e.bind_comm s] at hacc
  have hfid :
      semanticFidelityRate P₂ (T.map e.specEquiv.toEmbedding) = semanticFidelityRate P₁ T := by
    dsimp only [semanticFidelityRate]
    rw [he2e]
  exact ⟨hdown, hup, he2e, hpass, hfid⟩

/-- **Downstream Exact-Verifier Blindness Theorem.**
For any factored pipeline `P` with a 100%-sound-and-complete downstream verifier on `EncodedForm`:
1. Every misbound specification (`¬ IntendedHolds s ∧ FormalHolds (bind s)`) is accepted by
   `verify` with a passing witness, even though `IntendedHolds s` is false.
2. On every nonempty misbound workload `T`, downstream formal error rate is `0` and downstream
   pass rate is `1` (100% formal pass), while end-to-end semantic error rate is `1` (100%
   semantic falsity) and semantic fidelity is `0`.
3. Replacing the downstream verifier by ANY other sound-and-complete downstream verifier
   `verify'` on `(F, FormalHolds)` leaves `endToEndSemanticErrorRate` identically equal to
   `upstreamBindingErrorRate P T`.
4. Achieving end-to-end semantic fidelity `≥ 1 - ε` holds if and only if
   `upstreamBindingErrorRate P T ≤ ε`. -/
theorem sound_complete_verifier_gives_zero_bound_on_misbound_semantics
    {S : Type u₁} {F : Type u₂} {W : Type u₃}
    (P : FactoredPipeline S F W) (hsc : P.DownstreamSoundComplete) :
    (∀ s : S, P.MisboundFalsePositive s →
      (∃ w : W, P.verify (P.bind s) w = true) ∧ ¬ P.IntendedHolds s) ∧
    (∀ T : Finset S, T.Nonempty → (∀ s ∈ T, P.MisboundFalsePositive s) →
      downstreamErrorRate P T = 0 ∧
      downstreamPassRate P T = 1 ∧
      endToEndSemanticErrorRate P T = 1 ∧
      semanticFidelityRate P T = 0) ∧
    (∀ {W' : Type u₃} (verify' : F → W' → Bool),
      let P' : FactoredPipeline S F W' :=
        { bind := P.bind
          verify := verify'
          IntendedHolds := P.IntendedHolds
          FormalHolds := P.FormalHolds }
      P'.DownstreamSoundComplete →
      ∀ T : Finset S,
        endToEndSemanticErrorRate P' T = upstreamBindingErrorRate P T) ∧
    (∀ (T : Finset S) (ε : ℚ),
      1 - ε ≤ semanticFidelityRate P T ↔ upstreamBindingErrorRate P T ≤ ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s ⟨hnot, hform⟩
    exact ⟨(hsc (P.bind s)).mpr hform, hnot⟩
  · intro T hne hmis
    have hTpos : (0 : ℚ) < (T.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hne
    have hTne : (T.card : ℚ) ≠ 0 := hTpos.ne'
    have hdown0 : downstreamErrorRate P T = 0 :=
      downstream_error_rate_zero_of_sound_complete P hsc T
    have hpass1 : downstreamPassRate P T = 1 := by
      unfold downstreamPassRate
      have hall : T.filter (fun s => P.DownstreamAccepts (P.bind s)) = T := by
        rw [Finset.filter_eq_self]
        intro s hs
        exact (hsc (P.bind s)).mpr (hmis s hs).2
      rw [hall, div_self hTne]
    have he2e1 : endToEndSemanticErrorRate P T = 1 := by
      rw [endToEnd_error_rate_eq_upstream_of_sound_complete P hsc T]
      unfold upstreamBindingErrorRate
      have hall : T.filter (fun s => ¬ P.FaithfullyBound s) = T := by
        rw [Finset.filter_eq_self]
        intro s hs hiff
        exact (hmis s hs).1 (Iff.mp hiff (hmis s hs).2)
      rw [hall, div_self hTne]
    have hfid0 : semanticFidelityRate P T = 0 := by
      dsimp only [semanticFidelityRate]
      rw [he2e1]
      ring
    exact ⟨hdown0, hpass1, he2e1, hfid0⟩
  · intro W' verify' P' hsc' T
    exact endToEnd_error_rate_eq_upstream_of_sound_complete P' hsc' T
  · intro T ε
    dsimp only [semanticFidelityRate]
    rw [endToEnd_error_rate_eq_upstream_of_sound_complete P hsc T]
    constructor <;> intro h <;> linarith

/-- **Upstream Double-Sieve Audit Bound.**
Gating downstream acceptance with an independent upstream audit `audit : S → F → Bool`
bounds end-to-end false positives by `auditMissRate`, and drives false positives to `0`
whenever `audit` certifies binding faithfulness on `T`. -/
theorem upstream_double_sieve_audit_bounds_semantic_error
    {S F W : Type*} (P : FactoredPipeline S F W) (audit : S → F → Bool) (T : Finset S) :
    auditedFalsePositiveRate P audit T ≤ auditMissRate P audit T ∧
    (P.DownstreamSoundComplete →
      (∀ s ∈ T, audit s (P.bind s) = true → P.FaithfullyBound s) →
      auditedFalsePositiveRate P audit T = 0) := by
  constructor
  · unfold auditedFalsePositiveRate auditMissRate
    have hsub :
        T.filter (fun s => P.AuditedAccepts audit s ∧ ¬ P.IntendedHolds s) ⊆
        T.filter (fun s => audit s (P.bind s) = true ∧ ¬ P.IntendedHolds s) := by
      intro s hs
      simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.1.1, hs.2.2⟩
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg T.card)
  · intro hsc hsound
    unfold auditedFalsePositiveRate
    have hempty :
        T.filter (fun s => P.AuditedAccepts audit s ∧ ¬ P.IntendedHolds s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs ⟨⟨haud, hacc⟩, hnot⟩
      have hform : P.FormalHolds (P.bind s) := (hsc (P.bind s)).mp hacc
      exact hnot (Iff.mp (hsound s hs haud) hform)
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Impossibility of Downstream-Only Auditing Under Binding Collisions.**
If an audit function ignores `IntendedSpec` (inspecting only `EncodedForm`), and two specs
`s_good`, `s_bad` collide on the same encoded form (`P.bind s_good = P.bind s_bad`), then
accepting `s_good` forces accepting `s_bad` regardless of `¬ P.IntendedHolds s_bad`. -/
theorem downstream_only_audit_cannot_separate_binding_collision
    {S F W : Type*} (P : FactoredPipeline S F W) (audit : S → F → Bool)
    (hblind : ∀ s₁ s₂ f, audit s₁ f = audit s₂ f)
    {s_good s_bad : S} (hcoll : P.bind s_good = P.bind s_bad)
    (hacc_good : P.AuditedAccepts audit s_good) :
    P.AuditedAccepts audit s_bad :=
  ((DDF.Foundations.ModalAndOntology.factors_through_pred_iff P.bind (P.AuditedAccepts audit)).mp
    ⟨fun f => audit s_good f = true ∧ P.DownstreamAccepts f, fun s => by
      dsimp only
      unfold FactoredPipeline.AuditedAccepts
      rw [hblind s_good s (P.bind s)]⟩
    s_good s_bad hcoll).mp hacc_good

end QuantitativeErrorRates

/-! ## Part I, Section 2: Explicit Arithmetic Density-Shift Witness (Dyadic Blocks) -/

section DyadicDensityWitness

open Filter Set
open scoped Topology Classical

/-- Explicit dyadic alternating-block subset of `ℕ`:
`A = {n : ℕ | ∃ k, 2 ^ (2 * k) ≤ n ∧ n < 2 ^ (2 * k + 1)}`. -/
def dyadicBlockSet : Set ℕ :=
  {n : ℕ | ∃ k : ℕ, 2 ^ (2 * k) ≤ n ∧ n < 2 ^ (2 * k + 1)}

/-- Counting function `|{n < N : n ∈ A}|`. -/
noncomputable def countBelow (A : Set ℕ) (N : ℕ) : ℕ :=
  Nat.count (· ∈ A) N

/-- Empirical density ratio `|{n < N : n ∈ A}| / N` in `ℝ`. -/
noncomputable def densityRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  (countBelow A N : ℝ) / (N : ℝ)

/-- Natural asymptotic density predicate: `densityRatio A N → d` as `N → ∞`. -/
def HasNaturalDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (densityRatio A) atTop (𝓝 d)

/-- Lower asymptotic density `liminf_{N → ∞} densityRatio A N`. -/
noncomputable def lowerDensity (A : Set ℕ) : ℝ :=
  Filter.liminf (densityRatio A) atTop

/-- Upper asymptotic density `limsup_{N → ∞} densityRatio A N`. -/
noncomputable def upperDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (densityRatio A) atTop

private theorem nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem zero_notMem_dyadicBlockSet : 0 ∉ dyadicBlockSet := by
  rintro ⟨k, hk, _⟩
  have hpos : 0 < 2 ^ (2 * k) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * k)
  omega

theorem mem_dyadicBlockSet_of_Ico {m n : ℕ}
    (hlo : 2 ^ (2 * m) ≤ n) (hhi : n < 2 ^ (2 * m + 1)) :
    n ∈ dyadicBlockSet :=
  ⟨m, hlo, hhi⟩

theorem notMem_dyadicBlockSet_of_Ico {m n : ℕ}
    (hlo : 2 ^ (2 * m + 1) ≤ n) (hhi : n < 2 ^ (2 * (m + 1))) :
    n ∉ dyadicBlockSet := by
  rintro ⟨k, hk1, hk2⟩
  by_cases hkm : k ≤ m
  · have hpow : 2 ^ (2 * k + 1) ≤ 2 ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · have hpow : 2 ^ (2 * (m + 1)) ≤ 2 ^ (2 * k) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

theorem countBelow_add_of_all_mem (A : Set ℕ) (a d : ℕ)
    (h : ∀ n, a ≤ n → n < a + d → n ∈ A) :
    countBelow A (a + d) = countBelow A a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    unfold countBelow
    rw [Nat.count_succ]
    have hmem : a + d ∈ A := h (a + d) (Nat.le_add_right a d) (by omega)
    rw [ite_eq_left hmem]
    have hprev := ih (fun n h1 h2 => h n h1 (by omega))
    unfold countBelow at hprev
    omega

theorem countBelow_add_of_none_mem (A : Set ℕ) (a d : ℕ)
    (h : ∀ n, a ≤ n → n < a + d → n ∉ A) :
    countBelow A (a + d) = countBelow A a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    unfold countBelow
    rw [Nat.count_succ]
    have hnot : a + d ∉ A := h (a + d) (Nat.le_add_right a d) (by omega)
    rw [ite_eq_right hnot, Nat.add_zero]
    exact ih (fun n h1 h2 => h n h1 (by omega))

theorem countBelow_dyadic_odd_of_even (m : ℕ) :
    countBelow dyadicBlockSet (2 ^ (2 * m + 1)) =
      countBelow dyadicBlockSet (2 ^ (2 * m)) + 2 ^ (2 * m) := by
  have hsplit : 2 ^ (2 * m + 1) = 2 ^ (2 * m) + 2 ^ (2 * m) := by
    rw [pow_succ 2 (2 * m)]
    ring
  rw [hsplit]
  exact countBelow_add_of_all_mem dyadicBlockSet (2 ^ (2 * m)) (2 ^ (2 * m))
    (fun n hlo hhi => mem_dyadicBlockSet_of_Ico hlo (hsplit.symm ▸ hhi))

theorem countBelow_dyadic_next_even (m : ℕ) :
    countBelow dyadicBlockSet (2 ^ (2 * (m + 1))) =
      countBelow dyadicBlockSet (2 ^ (2 * m + 1)) := by
  have hsplit : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, pow_succ 2 (2 * m + 1)]
    ring
  rw [hsplit]
  exact countBelow_add_of_none_mem dyadicBlockSet (2 ^ (2 * m + 1)) (2 ^ (2 * m + 1))
    (fun n hlo hhi => notMem_dyadicBlockSet_of_Ico hlo (hsplit.symm ▸ hhi))

/-- Exact closed-form count along even powers of 2: `3 * C(2^(2m)) = 2^(2m) - 1`. -/
theorem three_mul_countBelow_dyadic_even (m : ℕ) :
    3 * countBelow dyadicBlockSet (2 ^ (2 * m)) = 2 ^ (2 * m) - 1 := by
  induction m with
  | zero =>
    have h1 : countBelow dyadicBlockSet 1 = 0 := by
      unfold countBelow
      exact (@Nat.count_one _ _).trans (ite_eq_right zero_notMem_dyadicBlockSet)
    simp [h1]
  | succ m ih =>
    rw [countBelow_dyadic_next_even, countBelow_dyadic_odd_of_even]
    have hpos : 1 ≤ 2 ^ (2 * m) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * m)
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq, pow_add]
      ring
    omega

/-- Exact closed-form count along odd powers of 2: `3 * C(2^(2m+1)) = 2 * 2^(2m+1) - 1`. -/
theorem three_mul_countBelow_dyadic_odd (m : ℕ) :
    3 * countBelow dyadicBlockSet (2 ^ (2 * m + 1)) = 2 * 2 ^ (2 * m + 1) - 1 := by
  rw [countBelow_dyadic_odd_of_even]
  have hev := three_mul_countBelow_dyadic_even m
  have hpos : 1 ≤ 2 ^ (2 * m) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * m)
  have hpow : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by
    rw [pow_succ 2 (2 * m)]
    ring
  omega

/-- Global counting sandwich for all `N ≥ 1`: `N - 1 ≤ 3 * C(N) ≤ 2 * N`. -/
theorem dyadicBlockSet_count_bounds (N : ℕ) (hN : 1 ≤ N) :
    N - 1 ≤ 3 * countBelow dyadicBlockSet N ∧ 3 * countBelow dyadicBlockSet N ≤ 2 * N := by
  let m : ℕ := Nat.log 4 N
  have hlo4 : 4 ^ m ≤ N := Nat.pow_log_le_self 4 (by omega)
  have hhi4 : N < 4 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 4) N
  have h4m : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    rfl
  have h4m1 : 4 ^ (m + 1) = 2 ^ (2 * (m + 1)) := by
    rw [pow_mul]
    rfl
  have hlo : 2 ^ (2 * m) ≤ N := h4m ▸ hlo4
  have hhi : N < 2 ^ (2 * (m + 1)) := h4m1 ▸ hhi4
  have hpow1 : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by
    rw [pow_succ 2 (2 * m)]
    ring
  have hpow2 : 2 ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq, pow_succ 2 (2 * m + 1)]
    ring
  have hpos_m : 1 ≤ 2 ^ (2 * m) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * m)
  by_cases hmid : N ≤ 2 ^ (2 * m + 1)
  · have hsplit : N = 2 ^ (2 * m) + (N - 2 ^ (2 * m)) := by omega
    have hc :
        countBelow dyadicBlockSet N =
          countBelow dyadicBlockSet (2 ^ (2 * m)) + (N - 2 ^ (2 * m)) := by
      conv_lhs => rw [hsplit]
      exact countBelow_add_of_all_mem dyadicBlockSet (2 ^ (2 * m)) (N - 2 ^ (2 * m))
        (fun n h1 h2 => mem_dyadicBlockSet_of_Ico h1 (by omega))
    have hev := three_mul_countBelow_dyadic_even m
    omega
  · have hsplit : N = 2 ^ (2 * m + 1) + (N - 2 ^ (2 * m + 1)) := by omega
    have hc :
        countBelow dyadicBlockSet N = countBelow dyadicBlockSet (2 ^ (2 * m + 1)) := by
      conv_lhs => rw [hsplit]
      exact countBelow_add_of_none_mem dyadicBlockSet (2 ^ (2 * m + 1)) (N - 2 ^ (2 * m + 1))
        (fun n h1 h2 => notMem_dyadicBlockSet_of_Ico h1 (by omega))
    have hodd := three_mul_countBelow_dyadic_odd m
    omega

theorem densityRatio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ densityRatio A N :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem densityRatio_le_one (A : Set ℕ) (N : ℕ) : densityRatio A N ≤ 1 := by
  unfold densityRatio countBelow
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have hle : (Nat.count (· ∈ A) N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.count_le (· ∈ A)
    exact (div_le_one (by exact_mod_cast hpos)).mpr hle

theorem densityRatio_isBoundedUnder_le (A : Set ℕ) :
    atTop.IsBoundedUnder (· ≤ ·) (densityRatio A) :=
  isBoundedUnder_of ⟨1, densityRatio_le_one A⟩

theorem densityRatio_isBoundedUnder_ge (A : Set ℕ) :
    atTop.IsBoundedUnder (· ≥ ·) (densityRatio A) :=
  isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩

theorem densityRatio_isCoboundedUnder_le (A : Set ℕ) :
    atTop.IsCoboundedUnder (· ≤ ·) (densityRatio A) :=
  (densityRatio_isBoundedUnder_ge A).isCoboundedUnder_le

theorem densityRatio_isCoboundedUnder_ge (A : Set ℕ) :
    atTop.IsCoboundedUnder (· ≥ ·) (densityRatio A) :=
  (densityRatio_isBoundedUnder_le A).isCoboundedUnder_ge

/-- Exact real density ratio along `N_m = 2^(2m)`. -/
theorem densityRatio_dyadic_even (m : ℕ) :
    densityRatio dyadicBlockSet (2 ^ (2 * m)) = 1 / 3 - 1 / (3 * (2 : ℝ) ^ (2 * m)) := by
  have hnat := three_mul_countBelow_dyadic_even m
  have hpos : 1 ≤ 2 ^ (2 * m) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * m)
  have hnat' : 3 * countBelow dyadicBlockSet (2 ^ (2 * m)) + 1 = 2 ^ (2 * m) := by omega
  have hcast :
      (3 : ℝ) * (countBelow dyadicBlockSet (2 ^ (2 * m)) : ℝ) + 1 = (2 : ℝ) ^ (2 * m) := by
    exact_mod_cast hnat'
  have hcount :
      (countBelow dyadicBlockSet (2 ^ (2 * m)) : ℝ) = ((2 : ℝ) ^ (2 * m) - 1) / 3 := by
    linarith
  dsimp only [densityRatio]
  rw [hcount]
  push_cast
  have hden : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  field_simp [hden] <;> ring

/-- Exact real density ratio along `M_m = 2^(2m + 1)`. -/
theorem densityRatio_dyadic_odd (m : ℕ) :
    densityRatio dyadicBlockSet (2 ^ (2 * m + 1)) = 2 / 3 - 1 / (3 * (2 : ℝ) ^ (2 * m + 1)) := by
  have hnat := three_mul_countBelow_dyadic_odd m
  have hpos : 1 ≤ 2 ^ (2 * m + 1) := pow_pos (by decide : 0 < (2 : ℕ)) (2 * m + 1)
  have hnat' : 3 * countBelow dyadicBlockSet (2 ^ (2 * m + 1)) + 1 = 2 * 2 ^ (2 * m + 1) := by
    omega
  have hcast :
      (3 : ℝ) * (countBelow dyadicBlockSet (2 ^ (2 * m + 1)) : ℝ) + 1 =
        2 * (2 : ℝ) ^ (2 * m + 1) := by
    exact_mod_cast hnat'
  have hcount :
      (countBelow dyadicBlockSet (2 ^ (2 * m + 1)) : ℝ) = (2 * (2 : ℝ) ^ (2 * m + 1) - 1) / 3 := by
    linarith
  dsimp only [densityRatio]
  rw [hcount]
  push_cast
  have hden : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
  field_simp [hden] <;> ring

/-- Along `N_m = 2^(2m)`, `densityRatio dyadicBlockSet N_m` stays strictly below `1/3`
(and hence `≤ 1/3 < 1/2`). -/
theorem densityRatio_dyadic_even_lt_one_third (m : ℕ) :
    densityRatio dyadicBlockSet (2 ^ (2 * m)) < 1 / 3 := by
  rw [densityRatio_dyadic_even m]
  have hpos : (0 : ℝ) < 1 / (3 * (2 : ℝ) ^ (2 * m)) := by positivity
  linarith

/-- Along `M_m = 2^(2m + 1)` for `m ≥ 1`, `densityRatio dyadicBlockSet M_m ≥ 5/8 > 1/2`. -/
theorem densityRatio_dyadic_odd_ge_five_eighths {m : ℕ} (hm : 1 ≤ m) :
    (5 : ℝ) / 8 ≤ densityRatio dyadicBlockSet (2 ^ (2 * m + 1)) := by
  have hpow_nat : 8 ≤ 2 ^ (2 * m + 1) := by
    calc
      8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpow_real : (8 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 1) := by exact_mod_cast hpow_nat
  have hden_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ (2 * m + 1) := by positivity
  have hinv : (1 : ℝ) / (3 * (2 : ℝ) ^ (2 * m + 1)) ≤ 1 / 24 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 24)]
    linarith
  rw [densityRatio_dyadic_odd m]
  linarith

theorem densityRatio_dyadic_le_two_thirds (N : ℕ) (hN : 1 ≤ N) :
    densityRatio dyadicBlockSet N ≤ 2 / 3 := by
  have hbound := (dyadicBlockSet_count_bounds N hN).2
  have hcast : (3 : ℝ) * (countBelow dyadicBlockSet N : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast hbound
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  dsimp only [densityRatio]
  rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem densityRatio_dyadic_ge_one_third_sub (N : ℕ) (hN : 1 ≤ N) :
    1 / 3 - 1 / (3 * (N : ℝ)) ≤ densityRatio dyadicBlockSet N := by
  have hbound := (dyadicBlockSet_count_bounds N hN).1
  have hnat' : N ≤ 3 * countBelow dyadicBlockSet N + 1 := by omega
  have hcast : (N : ℝ) ≤ 3 * (countBelow dyadicBlockSet N : ℝ) + 1 := by exact_mod_cast hnat'
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have h3N : (0 : ℝ) < 3 * (N : ℝ) := by positivity
  have hlhs : (1 : ℝ) / 3 - 1 / (3 * (N : ℝ)) = ((N : ℝ) - 1) / (3 * (N : ℝ)) := by
    field_simp [hNne] <;> ring
  rw [hlhs]
  dsimp only [densityRatio]
  rw [div_le_div_iff₀ h3N hNpos]
  nlinarith

private theorem tendsto_two_pow_even :
    Tendsto (fun m : ℕ => 2 ^ (2 * m)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun m hm => ?_⟩
  have h1 : m < 2 ^ m := nat_lt_two_pow m
  have h2 : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem tendsto_two_pow_odd :
    Tendsto (fun m : ℕ => 2 ^ (2 * m + 1)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun m hm => ?_⟩
  have h1 : m < 2 ^ m := nat_lt_two_pow m
  have h2 : 2 ^ m ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-- Subsequence limit along `N_m = 2^(2m)` equals `1/3`. -/
theorem tendsto_densityRatio_dyadic_even :
    Tendsto (fun m : ℕ => densityRatio dyadicBlockSet (2 ^ (2 * m))) atTop (𝓝 (1 / 3 : ℝ)) := by
  have h4 : Tendsto (fun m : ℕ => ((1 : ℝ) / 4) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr : Tendsto (fun m : ℕ => (1 / 3 : ℝ) * ((1 : ℝ) / 4) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using h4.const_mul (1 / 3 : ℝ)
  have hsub :
      Tendsto (fun m : ℕ => (1 / 3 : ℝ) - (1 / 3 : ℝ) * ((1 : ℝ) / 4) ^ m) atTop (𝓝 (1 / 3 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub herr
  refine hsub.congr (fun m => ?_)
  have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
    rw [pow_mul]
    norm_num
  have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  rw [densityRatio_dyadic_even m, hpow, div_pow, one_pow]
  field_simp [h4ne] <;> ring

/-- Subsequence limit along `M_m = 2^(2m + 1)` equals `2/3`. -/
theorem tendsto_densityRatio_dyadic_odd :
    Tendsto (fun m : ℕ => densityRatio dyadicBlockSet (2 ^ (2 * m + 1))) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h4 : Tendsto (fun m : ℕ => ((1 : ℝ) / 4) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have herr : Tendsto (fun m : ℕ => (1 / 6 : ℝ) * ((1 : ℝ) / 4) ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using h4.const_mul (1 / 6 : ℝ)
  have hsub :
      Tendsto (fun m : ℕ => (2 / 3 : ℝ) - (1 / 6 : ℝ) * ((1 : ℝ) / 4) ^ m) atTop (𝓝 (2 / 3 : ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub herr
  refine hsub.congr (fun m => ?_)
  have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
    rw [pow_succ (2 : ℝ) (2 * m), pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    ring
  have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  rw [densityRatio_dyadic_odd m, hpow, div_pow, one_pow]
  field_simp [h4ne] <;> ring

/-- **Non-Existence of Natural Asymptotic Density on `dyadicBlockSet`.** -/
theorem dyadicBlockSet_no_natural_density :
    ¬ ∃ d : ℝ, HasNaturalDensity dyadicBlockSet d := by
  rintro ⟨d, hd⟩
  change Tendsto (densityRatio dyadicBlockSet) atTop (𝓝 d) at hd
  have heven : Tendsto (fun m : ℕ => densityRatio dyadicBlockSet (2 ^ (2 * m))) atTop (𝓝 d) :=
    hd.comp tendsto_two_pow_even
  have hodd : Tendsto (fun m : ℕ => densityRatio dyadicBlockSet (2 ^ (2 * m + 1))) atTop (𝓝 d) :=
    hd.comp tendsto_two_pow_odd
  have hd1 : d = 1 / 3 := tendsto_nhds_unique heven tendsto_densityRatio_dyadic_even
  have hd2 : d = 2 / 3 := tendsto_nhds_unique hodd tendsto_densityRatio_dyadic_odd
  linarith

/-- Exact lower asymptotic density of `dyadicBlockSet`: `lowerDensity dyadicBlockSet = 1 / 3`. -/
theorem lowerDensity_dyadicBlockSet : lowerDensity dyadicBlockSet = 1 / 3 := by
  apply le_antisymm
  · unfold lowerDensity
    refine Filter.liminf_le_of_le (densityRatio_isBoundedUnder_ge dyadicBlockSet) (fun b hb => ?_)
    have hb' : ∀ᶠ m in atTop, b ≤ densityRatio dyadicBlockSet (2 ^ (2 * m)) :=
      tendsto_two_pow_even.eventually hb
    obtain ⟨m, hm⟩ := hb'.exists
    exact le_trans hm (densityRatio_dyadic_even_lt_one_third m).le
  · by_contra hlt
    push Not at hlt
    set b : ℝ := (lowerDensity dyadicBlockSet + 1 / 3) / 2
    have hb_gt : lowerDensity dyadicBlockSet < b := by dsimp only [b]; linarith
    have hb_lt : b < 1 / 3 := by dsimp only [b]; linarith
    have h3gap : 0 < 3 * (1 / 3 - b) := by linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (3 * (1 / 3 - b)))
    have hev : ∀ᶠ N in atTop, b ≤ densityRatio dyadicBlockSet N := by
      filter_upwards [eventually_ge_atTop (max K 1)] with N hN
      have hN1 : 1 ≤ N := le_trans (le_max_right K 1) hN
      have hNK : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left K 1) hN
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hNgt : 1 / (3 * (1 / 3 - b)) < (N : ℝ) := lt_of_lt_of_le hK hNK
      have hmul : 1 < (N : ℝ) * (3 * (1 / 3 - b)) := (div_lt_iff₀ h3gap).mp hNgt
      have hcomm : (1 / 3 - b) * (3 * (N : ℝ)) = (N : ℝ) * (3 * (1 / 3 - b)) := by ring
      have hinv : 1 / (3 * (N : ℝ)) ≤ 1 / 3 - b := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
        linarith
      have hlo := densityRatio_dyadic_ge_one_third_sub N hN1
      linarith
    have hle : b ≤ lowerDensity dyadicBlockSet :=
      Filter.le_liminf_of_le (densityRatio_isCoboundedUnder_ge dyadicBlockSet) hev
    linarith

/-- Exact upper asymptotic density of `dyadicBlockSet`: `upperDensity dyadicBlockSet = 2 / 3`. -/
theorem upperDensity_dyadicBlockSet : upperDensity dyadicBlockSet = 2 / 3 := by
  apply le_antisymm
  · unfold upperDensity
    refine Filter.limsup_le_of_le (densityRatio_isCoboundedUnder_le dyadicBlockSet) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact densityRatio_dyadic_le_two_thirds N hN
  · unfold upperDensity
    refine Filter.le_limsup_of_le (densityRatio_isBoundedUnder_le dyadicBlockSet) (fun b hb => ?_)
    have hb' : ∀ᶠ m in atTop, densityRatio dyadicBlockSet (2 ^ (2 * m + 1)) ≤ b :=
      tendsto_two_pow_odd.eventually hb
    exact le_of_tendsto tendsto_densityRatio_dyadic_odd hb'

/-- Faithful reference set `Set.univ : Set ℕ` has exact natural, lower, and upper density `1`. -/
theorem countBelow_univ (N : ℕ) : countBelow (Set.univ : Set ℕ) N = N := by
  induction N with
  | zero =>
    unfold countBelow
    rfl
  | succ n ih =>
    have h := countBelow_add_of_all_mem (Set.univ : Set ℕ) n 1 (fun _ _ _ => trivial)
    omega

theorem densityRatio_univ_of_pos {N : ℕ} (hN : 1 ≤ N) :
    densityRatio (Set.univ : Set ℕ) N = 1 := by
  dsimp only [densityRatio]
  rw [countBelow_univ]
  exact div_self (by exact_mod_cast (show N ≠ 0 by omega))

theorem hasNaturalDensity_univ : HasNaturalDensity (Set.univ : Set ℕ) 1 := by
  unfold HasNaturalDensity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (densityRatio_univ_of_pos hN).symm

theorem lowerDensity_univ : lowerDensity (Set.univ : Set ℕ) = 1 :=
  Filter.Tendsto.liminf_eq hasNaturalDensity_univ

theorem upperDensity_univ : upperDensity (Set.univ : Set ℕ) = 1 :=
  Filter.Tendsto.limsup_eq hasNaturalDensity_univ

/-- **Complete Arithmetic Density-Shift Separation Summary on `dyadicBlockSet`.**
Summarizes the strict oscillation of `densityRatio dyadicBlockSet` between `1/3` and `2/3`,
non-existence of natural density, exact separation `lowerDensity ≤ 1/3 < 1/2 < 2/3 ≤ upperDensity`,
and the truth-value flip when substituting upper density for natural or lower density. -/
theorem density_shift_misformalization_witness :
    (∀ m : ℕ, densityRatio dyadicBlockSet (2 ^ (2 * m)) ≤ 1 / 3 ∧
      densityRatio dyadicBlockSet (2 ^ (2 * m)) < 1 / 2) ∧
    (∀ m : ℕ, 1 ≤ m → (5 : ℝ) / 8 ≤ densityRatio dyadicBlockSet (2 ^ (2 * m + 1)) ∧
      (1 : ℝ) / 2 < densityRatio dyadicBlockSet (2 ^ (2 * m + 1))) ∧
    lowerDensity dyadicBlockSet = 1 / 3 ∧
    upperDensity dyadicBlockSet = 2 / 3 ∧
    lowerDensity dyadicBlockSet ≤ 1 / 3 ∧
    (2 : ℝ) / 3 ≤ upperDensity dyadicBlockSet ∧
    ¬ (∃ d : ℝ, HasNaturalDensity dyadicBlockSet d) ∧
    ¬ (∃ d : ℝ, HasNaturalDensity dyadicBlockSet d ∧ (1 : ℝ) / 2 ≤ d) ∧
    ¬ ((1 : ℝ) / 2 ≤ lowerDensity dyadicBlockSet) ∧
    ((1 : ℝ) / 2 ≤ upperDensity dyadicBlockSet) := by
  refine ⟨?_, ?_, lowerDensity_dyadicBlockSet, upperDensity_dyadicBlockSet, ?_, ?_,
    dyadicBlockSet_no_natural_density, ?_, ?_, ?_⟩
  · intro m
    have hlt := densityRatio_dyadic_even_lt_one_third m
    exact ⟨hlt.le, by linarith⟩
  · intro m hm
    have hge := densityRatio_dyadic_odd_ge_five_eighths hm
    exact ⟨hge, by linarith⟩
  · exact lowerDensity_dyadicBlockSet.le
  · exact upperDensity_dyadicBlockSet.ge
  · rintro ⟨d, hd, _⟩
    exact dyadicBlockSet_no_natural_density ⟨d, hd⟩
  · rw [lowerDensity_dyadicBlockSet]
    norm_num
  · rw [upperDensity_dyadicBlockSet]
    norm_num

end DyadicDensityWitness

/-! ## Part I, Section 3: Formal-Proof Misbinding and Ribosomal Mischarging Isomorphism -/

section FormalAndRibosomeCore

/-- Target arithmetic sets in the formal density-verification benchmark. -/
inductive DensityTargetSet where
  | univSet
  | dyadicOscSet
  deriving DecidableEq

/-- Underlying subset of `ℕ` denoted by each benchmark target. -/
def DensityTargetSet.toSet : DensityTargetSet → Set ℕ
  | .univSet => Set.univ
  | .dyadicOscSet => dyadicBlockSet

/-- Formalized upper-density claim templates accepted or rejected by the proof kernel. -/
inductive DensityClaimKind where
  | upperAtLeastHalf
  | upperAtMostQuarter
  deriving DecidableEq

/-- Proof-term certificate candidates checked by the formal proof kernel. -/
inductive ProofCertificate where
  | validDerivation
  | malformedDerivation
  deriving DecidableEq

/-- Concrete formal-proof pipeline where the upstream formalizer silently weakens the
intended natural-density specification (`∃ d, HasNaturalDensity A d ∧ 1/2 ≤ d`) into the
upper-density formal statement (`1/2 ≤ upperDensity A`), while the downstream proof kernel
is 100% sound and complete on encoded formal statements. -/
noncomputable def formalDensityPipeline :
    FactoredPipeline DensityTargetSet (DensityTargetSet × DensityClaimKind) ProofCertificate where
  bind t := (t, .upperAtLeastHalf)
  verify f w :=
    match f.2, w with
    | .upperAtLeastHalf, .validDerivation => true
    | _, _ => false
  IntendedHolds t := ∃ d : ℝ, HasNaturalDensity t.toSet d ∧ (1 : ℝ) / 2 ≤ d
  FormalHolds f :=
    match f.2 with
    | .upperAtLeastHalf => (1 : ℝ) / 2 ≤ upperDensity f.1.toSet
    | .upperAtMostQuarter => upperDensity f.1.toSet ≤ (1 : ℝ) / 4

/-- Amino acids in the Chapeville-Fersht ribosomal decoding model at mRNA codon `UGU`
(which encodes Cysteine `cys`). -/
inductive AminoAcid where
  | cys
  | ala
  deriving DecidableEq

/-- tRNA anticodons (written in antiparallel 3'-to-5' pairing orientation against mRNA):
`aca` (`3'-ACA-5'`) is Watson-Crick complementary to mRNA codon `5'-UGU-3'` (`tRNA^Cys`), while
`cga` (`3'-CGA-5'`) is non-complementary (complementary to Alanine codon `5'-GCU-3'`, `tRNA^Ala`). -/
inductive Anticodon where
  | aca
  | cga
  deriving DecidableEq

/-- A charged tRNA molecule pairing a covalently attached amino acid with an anticodon loop. -/
structure ChargedTRNA where
  carriedAA : AminoAcid
  anticodon : Anticodon
  deriving DecidableEq

/-- Ribosomal A-site accommodation states tested against the mRNA `UGU` codon. -/
inductive RibosomeCheck where
  | watsonCrickAccommodation
  | rejectedApproach
  deriving DecidableEq

/-- Upstream aminoacyl-tRNA synthetase charging map that mischarges Alanine onto `tRNA^Cys`
(producing `Ala-tRNA^Cys`, matching the Chapeville Raney-nickel mischarging state). -/
def synthetaseMischarge (aa : AminoAcid) : ChargedTRNA :=
  ⟨aa, .aca⟩

/-- Downstream 100%-accurate ribosomal codon-anticodon check at mRNA codon `UGU`: inspects
only the anticodon (`aca` matches `UGU`), completely blind to `carriedAA`. -/
def ribosomeCodonMatch (trna : ChargedTRNA) (chk : RibosomeCheck) : Bool :=
  match trna.anticodon, chk with
  | .aca, .watsonCrickAccommodation => true
  | _, _ => false

/-- Concrete biological ribosomal decoding pipeline at mRNA codon `UGU` (encoding `cys`). -/
def ribosomePipeline : FactoredPipeline AminoAcid ChargedTRNA RibosomeCheck where
  bind := synthetaseMischarge
  verify := ribosomeCodonMatch
  IntendedHolds aa := aa = AminoAcid.cys
  FormalHolds trna := trna.anticodon = Anticodon.aca

/-- Independent upstream synthetase double-sieve hydrolytic editing audit: checks that the
loaded amino acid matches the cognate tRNA identity (`cys` on `aca`). -/
def synthetaseDoubleSieve (aa : AminoAcid) (trna : ChargedTRNA) : Bool :=
  decide (aa = AminoAcid.cys ∧ trna.carriedAA = AminoAcid.cys ∧ trna.anticodon = Anticodon.aca)

/-- Independent upstream formalization audit on the two-target benchmark `DensityTargetSet`,
verifying that the bound target satisfies the intended natural-density condition rather than a
weakened upper-density substitute. -/
def densityBindingAudit (t : DensityTargetSet) (f : DensityTargetSet × DensityClaimKind) : Bool :=
  decide (t = .univSet ∧ f = (.univSet, .upperAtLeastHalf))

theorem formalDensityPipeline_formalHolds_iff (f : DensityTargetSet × DensityClaimKind) :
    formalDensityPipeline.FormalHolds f ↔ f.2 = .upperAtLeastHalf := by
  rcases f with ⟨t, k⟩
  cases t <;> cases k
  · exact ⟨fun _ => rfl, fun _ => by
      simp only [formalDensityPipeline, DensityTargetSet.toSet, upperDensity_univ]
      norm_num⟩
  · exact ⟨fun h => by
      simp only [formalDensityPipeline, DensityTargetSet.toSet, upperDensity_univ] at h
      norm_num at h, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => by
      simp only [formalDensityPipeline, DensityTargetSet.toSet, upperDensity_dyadicBlockSet]
      norm_num⟩
  · exact ⟨fun h => by
      simp only [formalDensityPipeline, DensityTargetSet.toSet, upperDensity_dyadicBlockSet] at h
      norm_num at h, fun h => by cases h⟩

theorem formalDensityPipeline_sound_complete :
    formalDensityPipeline.DownstreamSoundComplete := by
  rintro ⟨t, k⟩
  rw [formalDensityPipeline_formalHolds_iff (t, k)]
  constructor
  · rintro ⟨w, hw⟩
    cases k <;> cases w <;> simp [formalDensityPipeline] at hw ⊢
  · intro hk
    change k = .upperAtLeastHalf at hk
    subst hk
    exact ⟨.validDerivation, rfl⟩

theorem formalDensityPipeline_intended_iff (t : DensityTargetSet) :
    formalDensityPipeline.IntendedHolds t ↔ t = .univSet := by
  cases t
  · constructor
    · intro _; rfl
    · intro _
      exact ⟨1, hasNaturalDensity_univ, by norm_num⟩
  · constructor
    · rintro ⟨d, hd, _⟩
      exact False.elim (dyadicBlockSet_no_natural_density ⟨d, hd⟩)
    · intro h
      cases h

theorem formalDensityPipeline_misbound_dyadic :
    formalDensityPipeline.MisboundFalsePositive .dyadicOscSet := by
  refine ⟨?_, ?_⟩
  · rw [formalDensityPipeline_intended_iff]
    intro h
    cases h
  · rw [formalDensityPipeline_formalHolds_iff]
    rfl

theorem ribosomePipeline_sound_complete :
    ribosomePipeline.DownstreamSoundComplete := by
  rintro ⟨_, ac⟩
  constructor
  · rintro ⟨chk, hchk⟩
    cases ac <;> cases chk <;> simp [ribosomePipeline, ribosomeCodonMatch] at hchk ⊢
  · intro hac
    change ac = .aca at hac
    subst hac
    exact ⟨.watsonCrickAccommodation, rfl⟩

theorem ribosomePipeline_misbound_ala :
    ribosomePipeline.MisboundFalsePositive .ala := by
  refine ⟨?_, rfl⟩
  intro h
  cases h

/-- Explicit structural isomorphism (`PipelineEquiv`) between the formal-proof density
misbinding pipeline and the biological synthetase-mischarging / ribosomal decoding pipeline. -/
noncomputable def formalDensityToRibosomeEquiv :
    PipelineEquiv formalDensityPipeline ribosomePipeline where
  specEquiv :=
    { toFun := fun t => match t with | .univSet => .cys | .dyadicOscSet => .ala
      invFun := fun aa => match aa with | .cys => .univSet | .ala => .dyadicOscSet
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun aa => by cases aa <;> rfl }
  formEquiv :=
    { toFun := fun f =>
        match f.1, f.2 with
        | .univSet, .upperAtLeastHalf => ⟨.cys, .aca⟩
        | .univSet, .upperAtMostQuarter => ⟨.cys, .cga⟩
        | .dyadicOscSet, .upperAtLeastHalf => ⟨.ala, .aca⟩
        | .dyadicOscSet, .upperAtMostQuarter => ⟨.ala, .cga⟩
      invFun := fun trna =>
        match trna.carriedAA, trna.anticodon with
        | .cys, .aca => (.univSet, .upperAtLeastHalf)
        | .cys, .cga => (.univSet, .upperAtMostQuarter)
        | .ala, .aca => (.dyadicOscSet, .upperAtLeastHalf)
        | .ala, .cga => (.dyadicOscSet, .upperAtMostQuarter)
      left_inv := fun f => by rcases f with ⟨t, k⟩; cases t <;> cases k <;> rfl
      right_inv := fun trna => by rcases trna with ⟨aa, ac⟩; cases aa <;> cases ac <;> rfl }
  witEquiv :=
    { toFun := fun w =>
        match w with
        | .validDerivation => .watsonCrickAccommodation
        | .malformedDerivation => .rejectedApproach
      invFun := fun chk =>
        match chk with
        | .watsonCrickAccommodation => .validDerivation
        | .rejectedApproach => .malformedDerivation
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun chk => by cases chk <;> rfl }
  bind_comm := fun t => by cases t <;> rfl
  verify_comm := fun f w => by rcases f with ⟨t, k⟩; cases t <;> cases k <;> cases w <;> rfl
  intended_iff := fun t => by
    rw [formalDensityPipeline_intended_iff]
    cases t <;> simp [ribosomePipeline]
  formal_iff := fun f => by
    rw [formalDensityPipeline_formalHolds_iff]
    rcases f with ⟨t, k⟩
    cases t <;> cases k <;> simp [ribosomePipeline]

end FormalAndRibosomeCore

section FormalAndRibosomeIsomorphismTheorems

open scoped Classical

private theorem misbound_singleton_rates {S F W : Type*}
    (P : FactoredPipeline S F W) (hsc : P.DownstreamSoundComplete)
    {s₀ : S} (hmis : P.MisboundFalsePositive s₀) :
    downstreamErrorRate P ({s₀} : Finset S) = 0 ∧
    downstreamPassRate P ({s₀} : Finset S) = 1 ∧
    endToEndSemanticErrorRate P ({s₀} : Finset S) = 1 ∧
    semanticFidelityRate P ({s₀} : Finset S) = 0 :=
  (sound_complete_verifier_gives_zero_bound_on_misbound_semantics P hsc).2.1
    ({s₀} : Finset S) (Finset.singleton_nonempty s₀)
    (fun s hs => by rw [Finset.mem_singleton.mp hs]; exact hmis)

private theorem ribosomePipeline_audited_fp_zero (T : Finset AminoAcid) :
    auditedFalsePositiveRate ribosomePipeline synthetaseDoubleSieve T = 0 := by
  refine (upstream_double_sieve_audit_bounds_semantic_error
    ribosomePipeline synthetaseDoubleSieve T).2 ribosomePipeline_sound_complete ?_
  intro aa _ haud
  cases aa
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · change false = true at haud
    cases haud

private theorem formalDensityPipeline_audited_fp_zero (T : Finset DensityTargetSet) :
    auditedFalsePositiveRate formalDensityPipeline densityBindingAudit T = 0 := by
  refine (upstream_double_sieve_audit_bounds_semantic_error
    formalDensityPipeline densityBindingAudit T).2 formalDensityPipeline_sound_complete ?_
  intro t _ haud
  cases t
  · unfold FactoredPipeline.FaithfullyBound
    rw [formalDensityPipeline_formalHolds_iff, formalDensityPipeline_intended_iff]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · change false = true at haud
    cases haud

/-- **Formal-Kernel and Ribosomal-Decoding Blindness Isomorphism Theorem.**
Establishes an exact `PipelineEquiv` between the two-target formal-proof semantic misbinding
benchmark (on `Set.univ` and the explicit `dyadicBlockSet` density-shift witness) and the
two-amino-acid biological tRNA mischarging model (`Cys-tRNA^Cys` vs `Ala-tRNA^Cys` at codon
`UGU`), proving:
1. Both downstream verifiers are 100% sound and complete (`downstreamErrorRate = 0`).
2. Both accept misbound inputs with pass rate `1` and downstream error rate `0`, yet incur
   `endToEndSemanticErrorRate = 1` (fidelity `0`) on the misbound workload.
3. Achieving end-to-end semantic fidelity `≥ 1 - ε` strictly requires upstream binding error
   rate `≤ ε` (no purely anticodon-level or purely encoded-form-level check suffices).
4. Independent upstream double-sieve editing (`synthetaseDoubleSieve` / `densityBindingAudit`)
   eliminates false positives completely (`auditedFalsePositiveRate = 0`) while accepting
   cognate / faithfully bound inputs. -/
theorem formal_kernel_and_ribosome_blindness_isomorphic :
    Nonempty (PipelineEquiv formalDensityPipeline ribosomePipeline) ∧
    formalDensityPipeline.DownstreamSoundComplete ∧
    ribosomePipeline.DownstreamSoundComplete ∧
    (downstreamErrorRate formalDensityPipeline ({.dyadicOscSet} : Finset DensityTargetSet) = 0 ∧
      downstreamPassRate formalDensityPipeline ({.dyadicOscSet} : Finset DensityTargetSet) = 1 ∧
      endToEndSemanticErrorRate formalDensityPipeline ({.dyadicOscSet} : Finset DensityTargetSet) = 1 ∧
      semanticFidelityRate formalDensityPipeline ({.dyadicOscSet} : Finset DensityTargetSet) = 0) ∧
    (downstreamErrorRate ribosomePipeline ({.ala} : Finset AminoAcid) = 0 ∧
      downstreamPassRate ribosomePipeline ({.ala} : Finset AminoAcid) = 1 ∧
      endToEndSemanticErrorRate ribosomePipeline ({.ala} : Finset AminoAcid) = 1 ∧
      semanticFidelityRate ribosomePipeline ({.ala} : Finset AminoAcid) = 0) ∧
    (∀ (T : Finset AminoAcid) (ε : ℚ),
      1 - ε ≤ semanticFidelityRate ribosomePipeline T ↔
        upstreamBindingErrorRate ribosomePipeline T ≤ ε) ∧
    (∀ T : Finset AminoAcid,
      auditedFalsePositiveRate ribosomePipeline synthetaseDoubleSieve T = 0) ∧
    ribosomePipeline.AuditedAccepts synthetaseDoubleSieve .cys ∧
    (∀ T : Finset DensityTargetSet,
      auditedFalsePositiveRate formalDensityPipeline densityBindingAudit T = 0) ∧
    formalDensityPipeline.AuditedAccepts densityBindingAudit .univSet ∧
    (∀ check : ChargedTRNA → Bool,
      (∀ aa₁ aa₂ ac, check ⟨aa₁, ac⟩ = check ⟨aa₂, ac⟩) →
      check (synthetaseMischarge .cys) = true →
      check (synthetaseMischarge .ala) = true) :=
  ⟨⟨formalDensityToRibosomeEquiv⟩,
    formalDensityPipeline_sound_complete,
    ribosomePipeline_sound_complete,
    misbound_singleton_rates formalDensityPipeline formalDensityPipeline_sound_complete
      formalDensityPipeline_misbound_dyadic,
    misbound_singleton_rates ribosomePipeline ribosomePipeline_sound_complete
      ribosomePipeline_misbound_ala,
    (sound_complete_verifier_gives_zero_bound_on_misbound_semantics
      ribosomePipeline ribosomePipeline_sound_complete).2.2.2,
    ribosomePipeline_audited_fp_zero,
    ⟨rfl, ⟨.watsonCrickAccommodation, rfl⟩⟩,
    formalDensityPipeline_audited_fp_zero,
    ⟨rfl, ⟨.validDerivation, rfl⟩⟩,
    fun check hanticodon_only hcys =>
      ((DDF.Foundations.ModalAndOntology.factors_through_pred_iff
          ChargedTRNA.anticodon (fun t => check t = true)).mp
        ⟨fun ac => check ⟨.cys, ac⟩ = true, fun ⟨aa, ac⟩ => by
          dsimp only
          rw [hanticodon_only .cys aa ac]⟩
        (synthetaseMischarge .cys) (synthetaseMischarge .ala) rfl).mp hcys⟩

end FormalAndRibosomeIsomorphismTheorems

/-! ## Part II, Section 4: Relational Structures and Witnessed Symmetric Choice -/

section WitnessedSymmetricChoice

/-- A relational structure on vertex set `V` carrying vertex colors and a binary relation. -/
structure RelStruct (V : Type*) where
  color : V → ℕ
  adj : V → V → Prop

/-- Structure-preserving isomorphism between two relational structures. -/
structure RelIso {V W : Type*} (G : RelStruct V) (K : RelStruct W) where
  toEquiv : V ≃ W
  map_color : ∀ v : V, K.color (toEquiv v) = G.color v
  map_adj : ∀ u v : V, K.adj (toEquiv u) (toEquiv v) ↔ G.adj u v

/-- Automorphism of a relational structure `G`. -/
abbrev RelAut {V : Type*} (G : RelStruct V) := RelIso G G

instance {V W : Type*} {G : RelStruct V} {K : RelStruct W} :
    CoeFun (RelIso G K) (fun _ => V → W) where
  coe φ := φ.toEquiv

def RelIso.refl {V : Type*} (G : RelStruct V) : RelIso G G where
  toEquiv := Equiv.refl V
  map_color _ := rfl
  map_adj _ _ := Iff.rfl

def RelIso.symm {V W : Type*} {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) : RelIso K G where
  toEquiv := φ.toEquiv.symm
  map_color w := by
    have h := φ.map_color (φ.toEquiv.symm w)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  map_adj u v := by
    have h := φ.map_adj (φ.toEquiv.symm u) (φ.toEquiv.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

def RelIso.trans {U V W : Type*} {G : RelStruct U} {H : RelStruct V} {K : RelStruct W}
    (φ : RelIso G H) (ψ : RelIso H K) : RelIso G K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_color u := (ψ.map_color (φ.toEquiv u)).trans (φ.map_color u)
  map_adj u v := (ψ.map_adj (φ.toEquiv u) (φ.toEquiv v)).trans (φ.map_adj u v)

@[simp] theorem RelIso.refl_apply {V : Type*} (G : RelStruct V) (v : V) :
    (RelIso.refl G) v = v := rfl

@[simp] theorem RelIso.trans_apply {U V W : Type*} {G : RelStruct U} {H : RelStruct V}
    {K : RelStruct W} (φ : RelIso G H) (ψ : RelIso H K) (u : U) :
    (φ.trans ψ) u = ψ (φ u) := rfl

@[simp] theorem RelIso.symm_apply_apply {V W : Type*} {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) (v : V) : φ.symm (φ v) = v :=
  φ.toEquiv.symm_apply_apply v

@[simp] theorem RelIso.apply_symm_apply {V W : Type*} {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) (w : W) : φ (φ.symm w) = w :=
  φ.toEquiv.apply_symm_apply w

/-- An automorphism `σ` fixes choice history `H` pointwise. -/
def FixesHistory {V : Type*} {G : RelStruct V} (σ : RelAut G) (H : List V) : Prop :=
  ∀ x ∈ H, σ x = x

/-- **Witnessed Symmetric Choice Step**: relative to choice history `H : List V`, choosing `a`
vs `b` is automorphism-certified iff some `σ ∈ RelAut G` fixes `H` pointwise and maps `a` to `b`. -/
def CertifiedChoice {V : Type*} (G : RelStruct V) (H : List V) (a b : V) : Prop :=
  ∃ σ : RelAut G, FixesHistory σ H ∧ σ a = b

theorem CertifiedChoice.refl {V : Type*} (G : RelStruct V) (H : List V) (a : V) :
    CertifiedChoice G H a a :=
  ⟨RelIso.refl G, fun _ _ => rfl, rfl⟩

theorem CertifiedChoice.symm {V : Type*} {G : RelStruct V} {H : List V} {a b : V}
    (h : CertifiedChoice G H a b) : CertifiedChoice G H b a := by
  obtain ⟨σ, hfix, hab⟩ := h
  refine ⟨σ.symm, ?_, ?_⟩
  · intro x hx
    calc
      σ.symm x = σ.symm (σ x) := by rw [hfix x hx]
      _ = x := σ.symm_apply_apply x
  · calc
      σ.symm b = σ.symm (σ a) := by rw [hab]
      _ = a := σ.symm_apply_apply a

theorem CertifiedChoice.trans {V : Type*} {G : RelStruct V} {H : List V} {a b c : V}
    (h₁ : CertifiedChoice G H a b) (h₂ : CertifiedChoice G H b c) :
    CertifiedChoice G H a c := by
  obtain ⟨σ₁, hf₁, hab⟩ := h₁
  obtain ⟨σ₂, hf₂, hbc⟩ := h₂
  refine ⟨σ₁.trans σ₂, ?_, ?_⟩
  · intro x hx
    simp only [RelIso.trans_apply, hf₁ x hx, hf₂ x hx]
  · simp only [RelIso.trans_apply, hab, hbc]

theorem list_map_eq_self_of_fixes {V : Type*} {f : V → V} {H : List V}
    (hfix : ∀ x ∈ H, f x = x) : H.map f = H := by
  induction H with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [hfix x (by simp), ih (fun y hy => hfix y (by simp [hy]))]

theorem list_map_relIso_trans {U V W : Type*} {G : RelStruct U} {H : RelStruct V}
    {K : RelStruct W} (φ : RelIso G H) (ψ : RelIso H K) (L : List U) :
    L.map (φ.trans ψ) = (L.map φ).map ψ := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, RelIso.trans_apply, ih]

/-- Inductive multi-step certified choice derivation relating two choice histories `H₁` and `H₂`
built from a common base by arbitrary finite sequences of automorphism-certified choices. -/
inductive CertifiedChoiceSeq {V : Type*} (G : RelStruct V) : List V → List V → Prop
  | base (H : List V) : CertifiedChoiceSeq G H H
  | step {H₁ H₂ : List V} {a b : V}
      (hprev : CertifiedChoiceSeq G H₁ H₂)
      (τ : RelAut G) (hτ : H₁.map τ = H₂)
      (hcert : CertifiedChoice G H₂ (τ a) b) :
      CertifiedChoiceSeq G (a :: H₁) (b :: H₂)

theorem CertifiedChoiceSeq.exists_aut {V : Type*} {G : RelStruct V} {H₁ H₂ : List V}
    (h : CertifiedChoiceSeq G H₁ H₂) :
    ∃ σ : RelAut G, H₁.map σ = H₂ := by
  induction h with
  | base H =>
    exact ⟨RelIso.refl G, list_map_eq_self_of_fixes (fun _ _ => rfl)⟩
  | step _ τ hτ hcert _ =>
    obtain ⟨ρ, hfix, hρ⟩ := hcert
    refine ⟨τ.trans ρ, ?_⟩
    simp only [List.map_cons, RelIso.trans_apply, hρ]
    congr 1
    rw [list_map_relIso_trans, hτ, list_map_eq_self_of_fixes hfix]

/-- Automorphism-invariance of a decision procedure `Eval : RelStruct V → List V → Answer`. -/
def IsAutInvariant {V Answer : Type*} (Eval : RelStruct V → List V → Answer) : Prop :=
  ∀ (G : RelStruct V) (σ : RelAut G) (H : List V), Eval G (H.map σ) = Eval G H

/-- **Orbit-Invariance Soundness Theorem.**
For any automorphism-invariant decision procedure `Eval`:
1. Single-step choice invariance: any automorphism-certified choice `a ~_H b` yields the exact
   same evaluation (`Eval G (a :: H) = Eval G (b :: H)`).
2. Multi-step inductive sequence invariance: any finite sequence of certified choices
   (`CertifiedChoiceSeq G H₁ H₂`) yields `Eval G H₁ = Eval G H₂`.
3. Order-invariance: any stabilizing automorphism swapping `a` and `b` yields
   `Eval G (a :: b :: H) = Eval G (b :: a :: H)` (zero ordering bias).
4. Orbit-constant initial choice: if `RelAut G` acts transitively on `V`, then every pair of
   initial choices `a, b : V` is certified and yields `Eval G [a] = Eval G [b]`. -/
theorem witnessed_symmetric_choice_is_order_and_choice_invariant
    {V Answer : Type*} (Eval : RelStruct V → List V → Answer)
    (hinv : IsAutInvariant Eval) (G : RelStruct V) :
    (∀ (H : List V) (a b : V), CertifiedChoice G H a b → Eval G (a :: H) = Eval G (b :: H)) ∧
    (∀ (H₁ H₂ : List V), CertifiedChoiceSeq G H₁ H₂ → Eval G H₁ = Eval G H₂) ∧
    (∀ (H : List V) (a b : V),
      (∃ σ : RelAut G, FixesHistory σ H ∧ σ a = b ∧ σ b = a) →
      Eval G (a :: b :: H) = Eval G (b :: a :: H)) ∧
    ((∀ a b : V, ∃ σ : RelAut G, σ a = b) →
      ∀ a b : V, CertifiedChoice G [] a b ∧ Eval G [a] = Eval G [b]) := by
  let OrbitRel : List V → List V → Prop := fun H₁ H₂ => ∃ σ : RelAut G, H₁.map σ = H₂
  have hOrbit : ∀ H₁ H₂, OrbitRel H₁ H₂ → Eval G H₁ = Eval G H₂ := by
    rintro H₁ H₂ ⟨σ, hmap⟩
    rw [← hinv G σ H₁, hmap]
  have hFactor : ∀ H₁ H₂, Quot.mk OrbitRel H₁ = Quot.mk OrbitRel H₂ → Eval G H₁ = Eval G H₂ := by
    intro H₁ H₂ hq
    haveI : Nonempty Answer := ⟨Eval G H₁⟩
    exact (DDF.Foundations.ModalAndOntology.factors_through_fun_iff
      (Quot.mk OrbitRel) (Eval G)).mp
      ⟨Quot.lift (Eval G) hOrbit, fun _ => rfl⟩ H₁ H₂ hq
  have hsingle :
      ∀ (H : List V) (a b : V), CertifiedChoice G H a b → Eval G (a :: H) = Eval G (b :: H) := by
    intro H a b ⟨σ, hfix, hab⟩
    exact hFactor (a :: H) (b :: H) (Quot.sound ⟨σ, by
      simp only [List.map_cons, hab, list_map_eq_self_of_fixes hfix]⟩)
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · intro H₁ H₂ hseq
    exact hFactor H₁ H₂ (Quot.sound hseq.exists_aut)
  · intro H a b ⟨σ, hfix, hab, hba⟩
    exact hFactor (a :: b :: H) (b :: a :: H) (Quot.sound ⟨σ, by
      simp only [List.map_cons, hab, hba, list_map_eq_self_of_fixes hfix]⟩)
  · intro htrans a b
    obtain ⟨σ, hσ⟩ := htrans a b
    have hcert : CertifiedChoice G [] a b := ⟨σ, (fun _ hx => by cases hx), hσ⟩
    exact ⟨hcert, hsingle [] a b hcert⟩

/-- Coordinate-frame relabeling transport: any isomorphism `φ : RelIso G K` transports
automorphism-certified choices bijectively. -/
theorem iso_transports_certified_choice {V W : Type*} {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) (H : List V) (a b : V) :
    CertifiedChoice G H a b ↔ CertifiedChoice K (H.map φ) (φ a) (φ b) := by
  constructor
  · rintro ⟨σ, hfix, hab⟩
    refine ⟨φ.symm.trans (σ.trans φ), ?_, ?_⟩
    · intro w hw
      rw [List.mem_map] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      simp only [RelIso.trans_apply, RelIso.symm_apply_apply, hfix x hx]
    · simp only [RelIso.trans_apply, RelIso.symm_apply_apply, hab]
  · rintro ⟨τ, hfix, hab⟩
    refine ⟨φ.trans (τ.trans φ.symm), ?_, ?_⟩
    · intro x hx
      have hmem : φ x ∈ H.map φ := List.mem_map.mpr ⟨x, hx, rfl⟩
      simp only [RelIso.trans_apply, hfix (φ x) hmem, RelIso.symm_apply_apply]
    · simp only [RelIso.trans_apply, hab, RelIso.symm_apply_apply]

end WitnessedSymmetricChoice

/-! ## Part II, Section 5: 1-WL Color Refinement and Choiceless Counting Invariants -/

section WLCore

/-- A 1-WL (Weisfeiler-Leman) local color refinement scheme over an arbitrary color type `C`:
starts from vertex labels via `init` and updates each vertex from its current color together
with the unordered multiset of its neighbors' colors via `refine`. -/
structure WLScheme (C : Type*) where
  init : ℕ → C
  refine : C → Multiset C → C

/-- Canonical Boolean reachability propagation scheme in 1-WL: `true` marks propagate along
adjacency at each refinement round. -/
def reachWLScheme : WLScheme Bool where
  init c := decide (c = 1)
  refine b nbrs := b || decide (true ∈ nbrs)

/-- Pure scalar recurrence traced by 1-WL on any uniformly `c₀`-colored `d`-regular structure. -/
def wlRegularSeq {C : Type*} (S : WLScheme C) (c₀ d : ℕ) : ℕ → C
  | 0 => S.init c₀
  | t + 1 => S.refine (wlRegularSeq S c₀ d t) (Multiset.replicate d (wlRegularSeq S c₀ d t))

/-- Reachability within at most `k` directed steps in `G`. -/
def ReachableIn {V : Type*} (G : RelStruct V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachableIn G k u v ∨ ∃ w : V, ReachableIn G k u w ∧ G.adj w v

theorem ReachableIn.iso_iff {V W : Type*} {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) :
    ∀ (k : ℕ) (u v : V), ReachableIn K k (φ u) (φ v) ↔ ReachableIn G k u v
  | 0, u, v => φ.toEquiv.apply_eq_iff_eq
  | k + 1, u, v => by
    unfold ReachableIn
    refine or_congr (ReachableIn.iso_iff φ k u v) ?_
    constructor
    · rintro ⟨w, hreach, hadj⟩
      refine ⟨φ.symm w, ?_, ?_⟩
      · have h1 := (ReachableIn.iso_iff φ k u (φ.symm w)).mp
        rw [φ.apply_symm_apply] at h1
        exact h1 hreach
      · have h2 : K.adj (φ (φ.symm w)) (φ v) ↔ G.adj (φ.symm w) v := φ.map_adj (φ.symm w) v
        rw [φ.apply_symm_apply] at h2
        exact h2.mp hadj
    · rintro ⟨w, hreach, hadj⟩
      exact ⟨φ w, (ReachableIn.iso_iff φ k u w).mpr hreach, (φ.map_adj w v).mpr hadj⟩

end WLCore

section WLDefinitions

open scoped Classical

/-- Out-neighborhood finset of vertex `v` in a finite relational structure `G`. -/
noncomputable def neighbors {V : Type*} [Fintype V] (G : RelStruct V) (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.adj v u)

@[simp] theorem mem_neighbors {V : Type*} [Fintype V] (G : RelStruct V) (v u : V) :
    u ∈ neighbors G v ↔ G.adj v u := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Local degree of vertex `v` in `G`. -/
noncomputable def vertexDegree {V : Type*} [Fintype V] (G : RelStruct V) (v : V) : ℕ :=
  (neighbors G v).card

/-- Exact number of `k`-step walks starting from vertex `v` in `G`. -/
noncomputable def walkCount {V : Type*} [Fintype V] (G : RelStruct V) : ℕ → V → ℕ
  | 0, _ => 1
  | k + 1, v => ∑ u ∈ neighbors G v, walkCount G k u

/-- `t`-round 1-WL vertex coloring of `G` under scheme `S`. -/
noncomputable def wlColor {V C : Type*} [Fintype V] (S : WLScheme C) (G : RelStruct V) :
    ℕ → V → C
  | 0, v => S.init (G.color v)
  | t + 1, v => S.refine (wlColor S G t v) ((neighbors G v).val.map (wlColor S G t))

/-- Global `t`-round 1-WL color histogram (unordered multiset of all vertex colors). -/
noncomputable def wlHistogram {V C : Type*} [Fintype V] (S : WLScheme C) (G : RelStruct V)
    (t : ℕ) : Multiset C :=
  Finset.univ.val.map (wlColor S G t)

/-- Individualizing vertex `v₀` by assigning it distinguished color `1` (all other vertices `0`). -/
noncomputable def individualize {V : Type*} (G : RelStruct V) (v₀ : V) : RelStruct V where
  color v := if v = v₀ then 1 else 0
  adj := G.adj

theorem neighbors_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : RelStruct V} {K : RelStruct W} (φ : RelIso G K) (v : V) :
    neighbors K (φ v) = (neighbors G v).map φ.toEquiv.toEmbedding := by
  ext w
  simp only [mem_neighbors, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hadj
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have h : K.adj (φ v) (φ (φ.symm w)) ↔ G.adj v (φ.symm w) := φ.map_adj v (φ.symm w)
    rw [φ.apply_symm_apply] at h
    exact h.mp hadj
  · rintro ⟨u, hadj, rfl⟩
    exact (φ.map_adj v u).mpr hadj

theorem wlColor_iso {V W C : Type*} [Fintype V] [Fintype W]
    (S : WLScheme C) {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) (t : ℕ) (v : V) :
    wlColor S K t (φ v) = wlColor S G t v := by
  induction t generalizing v with
  | zero =>
    exact congrArg S.init (φ.map_color v)
  | succ t ih =>
    simp only [wlColor, ih v, neighbors_iso φ v]
    congr 1
    rw [Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl (fun u _ => ih u)

theorem wlHistogram_iso {V W C : Type*} [Fintype V] [Fintype W]
    (S : WLScheme C) {G : RelStruct V} {K : RelStruct W}
    (φ : RelIso G K) (t : ℕ) :
    wlHistogram S K t = wlHistogram S G t := by
  unfold wlHistogram
  rw [← Finset.map_univ_equiv φ.toEquiv, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl (fun v _ => wlColor_iso S φ t v)

/-- Individualized 1-WL color histogram is choice-invariant under automorphism-certified choice. -/
theorem individualize_wlHistogram_choice_invariant {V C : Type*} [Fintype V]
    (S : WLScheme C) (G : RelStruct V) (t : ℕ) {a b : V}
    (hcert : CertifiedChoice G [] a b) :
    wlHistogram S (individualize G a) t = wlHistogram S (individualize G b) t := by
  obtain ⟨σ, _, hab⟩ := hcert
  let φ : RelIso (individualize G a) (individualize G b) :=
    { toEquiv := σ.toEquiv
      map_color := fun v => by
        change (if σ v = b then 1 else 0) = (if v = a then 1 else 0)
        rw [← hab]
        have hiff : σ v = σ a ↔ v = a := σ.toEquiv.apply_eq_iff_eq
        by_cases hv : v = a
        · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
        · rw [ite_eq_right (fun h => hv (hiff.mp h)), ite_eq_right hv]
      map_adj := σ.map_adj }
  exact (wlHistogram_iso S φ t).symm

/-- Every `d`-regular structure has identical `k`-step open walk count `d ^ k` from every vertex. -/
theorem walkCount_regular {V : Type*} [Fintype V] (G : RelStruct V) {d : ℕ}
    (hdeg : ∀ v : V, vertexDegree G v = d) :
    ∀ (k : ℕ) (v : V), walkCount G k v = d ^ k
  | 0, _ => rfl
  | k + 1, v => by
    simp only [walkCount]
    have hsum : ∑ u ∈ neighbors G v, walkCount G k u = ∑ _u ∈ neighbors G v, d ^ k :=
      Finset.sum_congr rfl (fun u _ => walkCount_regular G hdeg k u)
    rw [hsum, Finset.sum_const, smul_eq_mul, show (neighbors G v).card = d from hdeg v, pow_succ d k]
    ring

/-- **Regularity Collapse of 1-WL**: on any uniformly `c₀`-colored `d`-regular finite structure,
every vertex receives the exact same `t`-round 1-WL color `wlRegularSeq S c₀ d t`. -/
theorem wlColor_regular_constant {V C : Type*} [Fintype V]
    (S : WLScheme C) (G : RelStruct V) {c₀ d : ℕ}
    (hcol : ∀ v : V, G.color v = c₀) (hdeg : ∀ v : V, vertexDegree G v = d) :
    ∀ (t : ℕ) (v : V), wlColor S G t v = wlRegularSeq S c₀ d t
  | 0, v => by
    simp only [wlColor, wlRegularSeq, hcol v]
  | t + 1, v => by
    simp only [wlColor, wlRegularSeq, wlColor_regular_constant S G hcol hdeg t v]
    congr 1
    have hmap :
        (neighbors G v).val.map (wlColor S G t) =
          (neighbors G v).val.map (Function.const V (wlRegularSeq S c₀ d t)) :=
      Multiset.map_congr rfl (fun u _ => wlColor_regular_constant S G hcol hdeg t u)
    rw [hmap, Multiset.map_const]
    change Multiset.replicate (vertexDegree G v) (wlRegularSeq S c₀ d t) = _
    rw [hdeg v]

theorem wlHistogram_regular_constant {V C : Type*} [Fintype V]
    (S : WLScheme C) (G : RelStruct V) {c₀ d : ℕ}
    (hcol : ∀ v : V, G.color v = c₀) (hdeg : ∀ v : V, vertexDegree G v = d) (t : ℕ) :
    wlHistogram S G t = Multiset.replicate (Fintype.card V) (wlRegularSeq S c₀ d t) := by
  unfold wlHistogram
  have hmap :
      Finset.univ.val.map (wlColor S G t) =
        Finset.univ.val.map (Function.const V (wlRegularSeq S c₀ d t)) :=
    Multiset.map_congr rfl (fun v _ => wlColor_regular_constant S G hcol hdeg t v)
  rw [hmap, Multiset.map_const]
  change Multiset.replicate (Finset.univ : Finset V).card (wlRegularSeq S c₀ d t) = _
  rw [Finset.card_univ]

/-- **Universal Choiceless Counting / 1-WL Indistinguishability of Regular Structures**:
any two uniformly colored `d`-regular structures of equal cardinality collide identically on
vertex degrees, degree histograms, `k`-step walk counts, and all `t`-round 1-WL schemes. -/
theorem regular_same_order_wl_indistinguishable
    {V₁ : Type u₁} {V₂ : Type u₂} [Fintype V₁] [Fintype V₂]
    (G₁ : RelStruct V₁) (G₂ : RelStruct V₂) {c₀ d : ℕ}
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hcol₁ : ∀ v : V₁, G₁.color v = c₀) (hcol₂ : ∀ v : V₂, G₂.color v = c₀)
    (hdeg₁ : ∀ v : V₁, vertexDegree G₁ v = d) (hdeg₂ : ∀ v : V₂, vertexDegree G₂ v = d) :
    (∀ v₁ v₂, vertexDegree G₁ v₁ = vertexDegree G₂ v₂) ∧
    Finset.univ.val.map (vertexDegree G₁) = Finset.univ.val.map (vertexDegree G₂) ∧
    (∀ k v₁ v₂, walkCount G₁ k v₁ = walkCount G₂ k v₂) ∧
    (∀ k, (∑ v : V₁, walkCount G₁ k v) = (∑ v : V₂, walkCount G₂ k v)) ∧
    (∀ (C : Type u) (S : WLScheme C) (t : ℕ) (v₁ : V₁) (v₂ : V₂),
      wlColor S G₁ t v₁ = wlColor S G₂ t v₂) ∧
    (∀ (C : Type u) (S : WLScheme C) (t : ℕ),
      wlHistogram S G₁ t = wlHistogram S G₂ t) := by
  refine ⟨fun v₁ v₂ => by rw [hdeg₁ v₁, hdeg₂ v₂], ?_, ?_, ?_, ?_, ?_⟩
  · have hm₁ : Finset.univ.val.map (vertexDegree G₁) = Multiset.replicate (Fintype.card V₁) d := by
      have h :
          Finset.univ.val.map (vertexDegree G₁) =
            Finset.univ.val.map (Function.const V₁ d) :=
        Multiset.map_congr rfl (fun v _ => hdeg₁ v)
      rw [h, Multiset.map_const]
      change Multiset.replicate (Finset.univ : Finset V₁).card d = _
      rw [Finset.card_univ]
    have hm₂ : Finset.univ.val.map (vertexDegree G₂) = Multiset.replicate (Fintype.card V₂) d := by
      have h :
          Finset.univ.val.map (vertexDegree G₂) =
            Finset.univ.val.map (Function.const V₂ d) :=
        Multiset.map_congr rfl (fun v _ => hdeg₂ v)
      rw [h, Multiset.map_const]
      change Multiset.replicate (Finset.univ : Finset V₂).card d = _
      rw [Finset.card_univ]
    rw [hm₁, hm₂, hcard]
  · intro k v₁ v₂
    rw [walkCount_regular G₁ hdeg₁ k v₁, walkCount_regular G₂ hdeg₂ k v₂]
  · intro k
    have hs₁ : (∑ v : V₁, walkCount G₁ k v) = Fintype.card V₁ * d ^ k := by
      rw [Finset.sum_congr rfl (fun v _ => walkCount_regular G₁ hdeg₁ k v),
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hs₂ : (∑ v : V₂, walkCount G₂ k v) = Fintype.card V₂ * d ^ k := by
      rw [Finset.sum_congr rfl (fun v _ => walkCount_regular G₂ hdeg₂ k v),
        Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hs₁, hs₂, hcard]
  · intro C S t v₁ v₂
    rw [wlColor_regular_constant S G₁ hcol₁ hdeg₁ t v₁,
      wlColor_regular_constant S G₂ hcol₂ hdeg₂ t v₂]
  · intro C S t
    rw [wlHistogram_regular_constant S G₁ hcol₁ hdeg₁ t,
      wlHistogram_regular_constant S G₂ hcol₂ hdeg₂ t, hcard]

/-- On any symmetric structure `G`, `t` rounds of `reachWLScheme` after individualizing `v₀`
mark vertex `u` as `true` iff `u` is reachable from `v₀` in at most `t` steps. -/
theorem wlColor_reachWLScheme_individualize_iff {V : Type*} [Fintype V]
    (G : RelStruct V) (hsym : ∀ u v, G.adj u v → G.adj v u) (v₀ : V) :
    ∀ (t : ℕ) (u : V),
      wlColor reachWLScheme (individualize G v₀) t u = true ↔ ReachableIn G t v₀ u
  | 0, u => by
    simp only [wlColor, reachWLScheme, individualize, ReachableIn, decide_eq_true_eq]
    by_cases h : u = v₀
    · simp [h]
    · simp [h, Ne.symm h]
  | t + 1, u => by
    simp only [wlColor, reachWLScheme, Bool.or_eq_true, decide_eq_true_eq, ReachableIn]
    refine or_congr (wlColor_reachWLScheme_individualize_iff G hsym v₀ t u) ?_
    rw [Multiset.mem_map]
    constructor
    · rintro ⟨w, hw_mem, hw_col⟩
      have hadj : G.adj u w := (mem_neighbors (individualize G v₀) u w).mp hw_mem
      exact ⟨w, (wlColor_reachWLScheme_individualize_iff G hsym v₀ t w).mp hw_col, hsym u w hadj⟩
    · rintro ⟨w, hreach, hadj⟩
      refine ⟨w, ?_, (wlColor_reachWLScheme_individualize_iff G hsym v₀ t w).mpr hreach⟩
      exact (mem_neighbors (individualize G v₀) u w).mpr (hsym w u hadj)

/-- Orbit-invariant boolean evaluator checking whether every vertex is reachable within 3 steps
from the chosen vertex at the head of history `H`. -/
noncomputable def evalAllReachable3 {V : Type*} [Fintype V]
    (G : RelStruct V) (H : List V) : Bool :=
  match H with
  | [] => false
  | v₀ :: _ => decide (∀ u : V, ReachableIn G 3 v₀ u)

/-- Orbit-invariant boolean evaluator checking whether there exists a vertex at exact graph
distance 3 from the chosen vertex at the head of history `H`. -/
noncomputable def evalHasDist3 {V : Type*} [Fintype V]
    (G : RelStruct V) (H : List V) : Bool :=
  match H with
  | [] => false
  | v₀ :: _ => decide (∃ u : V, ReachableIn G 3 v₀ u ∧ ¬ ReachableIn G 2 v₀ u)

private theorem evalAllReachable3_cons_eq_true {V : Type*} [Fintype V]
    (G : RelStruct V) (v₀ : V) (rest : List V) :
    evalAllReachable3 G (v₀ :: rest) = true ↔ ∀ u : V, ReachableIn G 3 v₀ u := by
  simp only [evalAllReachable3, decide_eq_true_eq]

private theorem evalAllReachable3_cons_eq_false {V : Type*} [Fintype V]
    (G : RelStruct V) (v₀ : V) (rest : List V) :
    evalAllReachable3 G (v₀ :: rest) = false ↔ ¬ ∀ u : V, ReachableIn G 3 v₀ u := by
  simp only [evalAllReachable3, decide_eq_false_iff_not]

private theorem evalHasDist3_cons_eq_true {V : Type*} [Fintype V]
    (G : RelStruct V) (v₀ : V) (rest : List V) :
    evalHasDist3 G (v₀ :: rest) = true ↔
      ∃ u : V, ReachableIn G 3 v₀ u ∧ ¬ ReachableIn G 2 v₀ u := by
  simp only [evalHasDist3, decide_eq_true_eq]

private theorem evalHasDist3_cons_eq_false {V : Type*} [Fintype V]
    (G : RelStruct V) (v₀ : V) (rest : List V) :
    evalHasDist3 G (v₀ :: rest) = false ↔
      ¬ ∃ u : V, ReachableIn G 3 v₀ u ∧ ¬ ReachableIn G 2 v₀ u := by
  simp only [evalHasDist3, decide_eq_false_iff_not]

theorem evalAllReachable3_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : RelStruct V} {K : RelStruct W} (φ : RelIso G K) (H : List V) :
    evalAllReachable3 K (H.map φ) = evalAllReachable3 G H := by
  cases H with
  | nil => rfl
  | cons v₀ _ =>
    simp only [List.map_cons, evalAllReachable3]
    apply decide_eq_decide.mpr
    constructor
    · intro h u
      exact (ReachableIn.iso_iff φ 3 v₀ u).mp (h (φ u))
    · intro h w
      have hw := (ReachableIn.iso_iff φ 3 v₀ (φ.symm w)).mpr (h (φ.symm w))
      rwa [φ.apply_symm_apply] at hw

theorem evalHasDist3_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : RelStruct V} {K : RelStruct W} (φ : RelIso G K) (H : List V) :
    evalHasDist3 K (H.map φ) = evalHasDist3 G H := by
  cases H with
  | nil => rfl
  | cons v₀ _ =>
    simp only [List.map_cons, evalHasDist3]
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨w, h3, h2⟩
      refine ⟨φ.symm w, ?_, ?_⟩
      · have h := (ReachableIn.iso_iff φ 3 v₀ (φ.symm w)).mp
        rw [φ.apply_symm_apply] at h
        exact h h3
      · intro h2'
        have h := (ReachableIn.iso_iff φ 2 v₀ (φ.symm w)).mpr h2'
        rw [φ.apply_symm_apply] at h
        exact h2 h
    · rintro ⟨u, h3, h2⟩
      refine ⟨φ u, (ReachableIn.iso_iff φ 3 v₀ u).mpr h3, ?_⟩
      intro h2'
      exact h2 ((ReachableIn.iso_iff φ 2 v₀ u).mp h2')

theorem evalAllReachable3_autInvariant (V : Type*) [Fintype V] :
    IsAutInvariant (evalAllReachable3 (V := V)) :=
  fun _ σ H => evalAllReachable3_iso σ H

theorem evalHasDist3_autInvariant (V : Type*) [Fintype V] :
    IsAutInvariant (evalHasDist3 (V := V)) :=
  fun _ σ H => evalHasDist3_iso σ H

end WLDefinitions

/-! ## Part II, Section 6: Explicit Separation Witness (`C_6` vs `K_3 ⊔ K_3`) -/

section ConcreteFin6Graphs

/-- Cayley-graph relational structure on `Fin 6` generated by `±s` with uniform vertex color `0`. -/
def fin6Cayley (s : Fin 6) : RelStruct (Fin 6) where
  color _ := 0
  adj x y := y = x + s ∨ x = y + s

/-- 6-cycle `C_6` on `Fin 6`. -/
def graphC6 : RelStruct (Fin 6) := fin6Cayley 1

/-- Disjoint union of two triangles `K_3 ⊔ K_3` on `Fin 6` (components `{0, 2, 4}` and `{1, 3, 5}`). -/
def graphTwoK3 : RelStruct (Fin 6) := fin6Cayley 2

/-- Additive shift permutation `x ↦ x + d` on `Fin 6`. -/
def fin6ShiftEquiv (d : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun x := x + d
  invFun x := x - d
  left_inv x := add_sub_cancel_right x d
  right_inv x := sub_add_cancel x d

/-- Reflection permutation `x ↦ (v₀ + v₀) - x` on `Fin 6` fixing `v₀`. -/
def fin6ReflectEquiv (v₀ : Fin 6) : Fin 6 ≃ Fin 6 where
  toFun x := (v₀ + v₀) - x
  invFun x := (v₀ + v₀) - x
  left_inv x := sub_sub_cancel (v₀ + v₀) x
  right_inv x := sub_sub_cancel (v₀ + v₀) x

/-- Shift automorphism of `fin6Cayley s`. -/
def fin6CayleyShiftAut (s d : Fin 6) : RelAut (fin6Cayley s) where
  toEquiv := fin6ShiftEquiv d
  map_color _ := rfl
  map_adj x y := by
    change (y + d = (x + d) + s ∨ (x + d) = (y + d) + s) ↔ (y = x + s ∨ x = y + s)
    have hshift : ∀ a b : Fin 6, b + d = (a + d) + s ↔ b = a + s := by
      intro a b
      constructor
      · intro h
        calc
          b = (b + d) - d := by abel
          _ = ((a + d) + s) - d := by rw [h]
          _ = a + s := by abel
      · intro h
        calc
          b + d = (a + s) + d := by rw [h]
          _ = (a + d) + s := by abel
    exact or_congr (hshift x y) (hshift y x)

/-- Reflection automorphism of `fin6Cayley s` fixing `v₀` and swapping `v₀ + s` with `v₀ - s`. -/
def fin6CayleyReflectAut (s v₀ : Fin 6) : RelAut (fin6Cayley s) where
  toEquiv := fin6ReflectEquiv v₀
  map_color _ := rfl
  map_adj x y := by
    change ((v₀ + v₀) - y = ((v₀ + v₀) - x) + s ∨ ((v₀ + v₀) - x) = ((v₀ + v₀) - y) + s) ↔
      (y = x + s ∨ x = y + s)
    have href : ∀ a b : Fin 6, (v₀ + v₀) - b = ((v₀ + v₀) - a) + s ↔ a = b + s := by
      intro a b
      constructor
      · intro h
        calc
          a = ((v₀ + v₀) - b) - (((v₀ + v₀) - a) + s) + (b + s) := by abel
          _ = (((v₀ + v₀) - a) + s) - (((v₀ + v₀) - a) + s) + (b + s) := by rw [h]
          _ = b + s := by abel
      · intro h
        calc
          (v₀ + v₀) - b = (v₀ + v₀) - (b + s) + s := by abel
          _ = ((v₀ + v₀) - a) + s := by rw [← h]
    exact (or_congr (href x y) (href y x)).trans or_comm

theorem fin6Cayley_symm (s : Fin 6) (u v : Fin 6) (h : (fin6Cayley s).adj u v) :
    (fin6Cayley s).adj v u :=
  Or.symm h

/-- Both `graphC6` and `graphTwoK3` are vertex-transitive: every choice between `a` and `b`
from the empty history is automorphism-certified. -/
theorem fin6Cayley_certifiedChoice_empty (s a b : Fin 6) :
    CertifiedChoice (fin6Cayley s) [] a b :=
  ⟨fin6CayleyShiftAut s (b - a), (fun _ hx => by cases hx), by
    change a + (b - a) = b
    abel⟩

/-- Neighbor-swap symmetry around any chosen seed `v₀` in `fin6Cayley s`. -/
theorem fin6Cayley_certifiedSwap_neighbors (s v₀ : Fin 6) :
    ∃ σ : RelAut (fin6Cayley s),
      FixesHistory σ [v₀] ∧ σ (v₀ + s) = v₀ - s ∧ σ (v₀ - s) = v₀ + s := by
  refine ⟨fin6CayleyReflectAut s v₀, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    rw [hx]
    change (v₀ + v₀) - v₀ = v₀
    abel
  · change (v₀ + v₀) - (v₀ + s) = v₀ - s
    abel
  · change (v₀ + v₀) - (v₀ - s) = v₀ + s
    abel

private theorem fin6_one_add_one_ne_zero : (1 : Fin 6) + 1 ≠ 0 := by decide

private theorem fin6_two_add_two_ne_zero : (2 : Fin 6) + 2 ≠ 0 := by decide

theorem graphC6_reach1_zero (w : Fin 6) (hw : ReachableIn graphC6 1 0 w) :
    w = 0 ∨ w = 1 ∨ w = 5 := by
  rcases hw with rfl | ⟨x, rfl, hadj⟩
  · exact Or.inl rfl
  · rcases hadj with rfl | h0
    · exact Or.inr (Or.inl (by decide))
    · fin_cases w
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact Or.inr (Or.inr rfl)

theorem graphC6_not_reach2_zero_three : ¬ ReachableIn graphC6 2 0 3 := by
  rintro (h1 | ⟨w, hw, hadj⟩)
  · rcases graphC6_reach1_zero 3 h1 with h | h | h <;> exact absurd h (by decide)
  · rcases graphC6_reach1_zero w hw with rfl | rfl | rfl <;>
      rcases hadj with h | h <;> exact absurd h (by decide)

theorem graphC6_reach3_zero_all (u : Fin 6) : ReachableIn graphC6 3 0 u := by
  have h01 : graphC6.adj 0 1 := Or.inl (by decide)
  have h12 : graphC6.adj 1 2 := Or.inl (by decide)
  have h23 : graphC6.adj 2 3 := Or.inl (by decide)
  have h05 : graphC6.adj 0 5 := Or.inr (by decide)
  have h54 : graphC6.adj 5 4 := Or.inr (by decide)
  fin_cases u
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr ⟨0, rfl, h01⟩))
  · exact Or.inl (Or.inr ⟨1, Or.inr ⟨0, rfl, h01⟩, h12⟩)
  · exact Or.inr ⟨2, Or.inr ⟨1, Or.inr ⟨0, rfl, h01⟩, h12⟩, h23⟩
  · exact Or.inl (Or.inr ⟨5, Or.inr ⟨0, rfl, h05⟩, h54⟩)
  · exact Or.inl (Or.inl (Or.inr ⟨0, rfl, h05⟩))

theorem graphTwoK3_adj_mod2 (x y : Fin 6) (h : graphTwoK3.adj x y) :
    x.val % 2 = y.val % 2 := by
  rcases h with rfl | rfl
  · fin_cases x <;> rfl
  · fin_cases y <;> rfl

theorem graphTwoK3_reach_mod2 :
    ∀ (k : ℕ) (u v : Fin 6), ReachableIn graphTwoK3 k u v → u.val % 2 = v.val % 2
  | 0, _, _, rfl => rfl
  | k + 1, u, v, Or.inl h => graphTwoK3_reach_mod2 k u v h
  | k + 1, u, v, Or.inr ⟨w, hw, hadj⟩ =>
    (graphTwoK3_reach_mod2 k u w hw).trans (graphTwoK3_adj_mod2 w v hadj)

theorem graphTwoK3_not_reach3_zero_one : ¬ ReachableIn graphTwoK3 3 0 1 := by
  intro h
  have hm := graphTwoK3_reach_mod2 3 0 1 h
  exact absurd hm (by decide)

theorem graphTwoK3_reach3_implies_reach2 (u : Fin 6) (hu : ReachableIn graphTwoK3 3 0 u) :
    ReachableIn graphTwoK3 2 0 u := by
  have hm : (0 : Fin 6).val % 2 = u.val % 2 := graphTwoK3_reach_mod2 3 0 u hu
  have h02 : graphTwoK3.adj 0 2 := Or.inl (by decide)
  have h04 : graphTwoK3.adj 0 4 := Or.inr (by decide)
  fin_cases u
  · exact Or.inl (Or.inl rfl)
  · exact absurd hm (by decide)
  · exact Or.inl (Or.inr ⟨0, rfl, h02⟩)
  · exact absurd hm (by decide)
  · exact Or.inl (Or.inr ⟨0, rfl, h04⟩)
  · exact absurd hm (by decide)

end ConcreteFin6Graphs

section ConcreteSeparationTheorems

open scoped Classical

theorem neighbors_fin6Cayley (s v : Fin 6) :
    neighbors (fin6Cayley s) v = ({v + s, v - s} : Finset (Fin 6)) := by
  ext u
  simp only [mem_neighbors, fin6Cayley, Finset.mem_insert, Finset.mem_singleton]
  have hsub : v = u + s ↔ u = v - s := by
    constructor
    · intro h
      calc
        u = (u + s) - s := by abel
        _ = v - s := by rw [← h]
    · intro h
      calc
        v = (v - s) + s := by abel
        _ = u + s := by rw [← h]
  exact or_congr Iff.rfl hsub

theorem fin6Cayley_two_regular (s : Fin 6) (hs : s + s ≠ 0) (v : Fin 6) :
    vertexDegree (fin6Cayley s) v = 2 := by
  unfold vertexDegree
  rw [neighbors_fin6Cayley]
  have hne : v + s ≠ v - s := by
    intro heq
    apply hs
    calc
      s + s = (v + s) - (v - s) := by abel
      _ = (v - s) - (v - s) := by rw [heq]
      _ = 0 := by abel
  exact Finset.card_pair hne

theorem graphC6_two_regular (v : Fin 6) : vertexDegree graphC6 v = 2 :=
  fin6Cayley_two_regular 1 fin6_one_add_one_ne_zero v

theorem graphTwoK3_two_regular (v : Fin 6) : vertexDegree graphTwoK3 v = 2 :=
  fin6Cayley_two_regular 2 fin6_two_add_two_ne_zero v

theorem evalAllReachable3_graphC6 (v₀ : Fin 6) :
    evalAllReachable3 graphC6 [v₀] = true := by
  have hinv := (witnessed_symmetric_choice_is_order_and_choice_invariant
    (evalAllReachable3 (V := Fin 6)) (evalAllReachable3_autInvariant (Fin 6)) graphC6).1
    [] 0 v₀ (fin6Cayley_certifiedChoice_empty 1 0 v₀)
  rw [← hinv, evalAllReachable3_cons_eq_true]
  exact graphC6_reach3_zero_all

theorem evalAllReachable3_graphTwoK3 (v₀ : Fin 6) :
    evalAllReachable3 graphTwoK3 [v₀] = false := by
  have hinv := (witnessed_symmetric_choice_is_order_and_choice_invariant
    (evalAllReachable3 (V := Fin 6)) (evalAllReachable3_autInvariant (Fin 6)) graphTwoK3).1
    [] 0 v₀ (fin6Cayley_certifiedChoice_empty 2 0 v₀)
  rw [← hinv, evalAllReachable3_cons_eq_false]
  exact fun hall => graphTwoK3_not_reach3_zero_one (hall 1)

theorem evalHasDist3_graphC6 (v₀ : Fin 6) :
    evalHasDist3 graphC6 [v₀] = true := by
  have hinv := (witnessed_symmetric_choice_is_order_and_choice_invariant
    (evalHasDist3 (V := Fin 6)) (evalHasDist3_autInvariant (Fin 6)) graphC6).1
    [] 0 v₀ (fin6Cayley_certifiedChoice_empty 1 0 v₀)
  rw [← hinv, evalHasDist3_cons_eq_true]
  exact ⟨3, graphC6_reach3_zero_all 3, graphC6_not_reach2_zero_three⟩

theorem evalHasDist3_graphTwoK3 (v₀ : Fin 6) :
    evalHasDist3 graphTwoK3 [v₀] = false := by
  have hinv := (witnessed_symmetric_choice_is_order_and_choice_invariant
    (evalHasDist3 (V := Fin 6)) (evalHasDist3_autInvariant (Fin 6)) graphTwoK3).1
    [] 0 v₀ (fin6Cayley_certifiedChoice_empty 2 0 v₀)
  rw [← hinv, evalHasDist3_cons_eq_false]
  rintro ⟨u, h3, h2⟩
  exact h2 (graphTwoK3_reach3_implies_reach2 u h3)

theorem graphC6_not_iso_graphTwoK3 : IsEmpty (RelIso graphC6 graphTwoK3) := by
  refine ⟨fun φ => ?_⟩
  let IsoRel : RelStruct (Fin 6) → RelStruct (Fin 6) → Prop := fun G K => Nonempty (RelIso G K)
  let P : RelStruct (Fin 6) → Prop := fun G => ∃ v : Fin 6, evalAllReachable3 G [v] = true
  have hInv : ∀ G K : RelStruct (Fin 6), IsoRel G K → P G = P K := by
    rintro G K ⟨ψ⟩
    apply propext
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨ψ v, ?_⟩
      have heq := evalAllReachable3_iso ψ [v]
      simp only [List.map_cons, List.map_nil] at heq
      exact heq.trans hv
    · rintro ⟨w, hw⟩
      refine ⟨ψ.symm w, ?_⟩
      have heq := evalAllReachable3_iso ψ.symm [w]
      simp only [List.map_cons, List.map_nil] at heq
      exact heq.trans hw
  have hobs : Quot.mk IsoRel graphC6 = Quot.mk IsoRel graphTwoK3 := Quot.sound ⟨φ⟩
  have hC6 : P graphC6 := ⟨0, evalAllReachable3_graphC6 0⟩
  have hnK3 : ¬ P graphTwoK3 := fun ⟨v, hv⟩ =>
    Bool.noConfusion ((evalAllReachable3_graphTwoK3 v).symm.trans hv)
  exact DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
    (obs := Quot.mk IsoRel) (P := P) hobs hC6 hnK3
    ⟨Quot.lift P hInv, fun _ => Iff.rfl⟩

/-- 1 step of automorphism-certified choice plus 3 rounds of 1-WL strictly separates `graphC6`
from `graphTwoK3`, while remaining 100% choice-invariant. -/
theorem individualized_wl_separates_C6_and_TwoK3 (v₀ : Fin 6) :
    wlHistogram reachWLScheme (individualize graphC6 v₀) 3 ≠
      wlHistogram reachWLScheme (individualize graphTwoK3 v₀) 3 := by
  have hC6_eq :
      wlHistogram reachWLScheme (individualize graphC6 v₀) 3 =
        wlHistogram reachWLScheme (individualize graphC6 0) 3 :=
    (individualize_wlHistogram_choice_invariant reachWLScheme graphC6 3
      (fin6Cayley_certifiedChoice_empty 1 0 v₀)).symm
  have hK3_eq :
      wlHistogram reachWLScheme (individualize graphTwoK3 v₀) 3 =
        wlHistogram reachWLScheme (individualize graphTwoK3 0) 3 :=
    (individualize_wlHistogram_choice_invariant reachWLScheme graphTwoK3 3
      (fin6Cayley_certifiedChoice_empty 2 0 v₀)).symm
  rw [hC6_eq, hK3_eq]
  have hall_true :
      ∀ u : Fin 6, wlColor reachWLScheme (individualize graphC6 0) 3 u = true := fun u =>
    (wlColor_reachWLScheme_individualize_iff graphC6 (fin6Cayley_symm 1) 0 3 u).mpr
      (graphC6_reach3_zero_all u)
  have hC6_not_false : false ∉ wlHistogram reachWLScheme (individualize graphC6 0) 3 := by
    unfold wlHistogram
    rw [Multiset.mem_map]
    rintro ⟨u, _, hu⟩
    rw [hall_true u] at hu
    exact Bool.noConfusion hu
  have hK3_false : false ∈ wlHistogram reachWLScheme (individualize graphTwoK3 0) 3 := by
    unfold wlHistogram
    rw [Multiset.mem_map]
    refine ⟨(1 : Fin 6), Finset.mem_univ (1 : Fin 6), ?_⟩
    cases hval : wlColor reachWLScheme (individualize graphTwoK3 0) 3 1 with
    | false => rfl
    | true =>
      exact False.elim (graphTwoK3_not_reach3_zero_one
        ((wlColor_reachWLScheme_individualize_iff graphTwoK3 (fin6Cayley_symm 2) 0 3 1).mp hval))
  intro heq
  rw [heq] at hC6_not_false
  exact hC6_not_false hK3_false

/-- **Strict Expressive Separation Over Choiceless Vertex-Degree and 1-WL Counting Invariants.**
Constructs the concrete pair `graphC6` (`C_6`) and `graphTwoK3` (`K_3 ⊔ K_3`) on `Fin 6` and proves:
1. They are genuinely non-isomorphic (`IsEmpty (RelIso graphC6 graphTwoK3)`).
2. Every vertex degree, degree histogram, `k`-step walk count, and every `t`-round 1-WL color
   and global color histogram (for every color type `C`, every `WLScheme C`, and every round
   `t : ℕ`) collide identically on `graphC6` and `graphTwoK3`.
3. Every initial vertex choice `v₀ : Fin 6` is automorphism-certified (`CertifiedChoice G [] a b`
   for all `a, b : Fin 6`).
4. Both automorphism-invariant evaluators `evalAllReachable3` and `evalHasDist3` are 100%
   choice-invariant and evaluate to `true` on `graphC6` and `false` on `graphTwoK3` for every
   seed vertex `v₀ : Fin 6`.
5. Even 1-WL itself, after 1 step of automorphism-certified choice (`individualize G v₀`),
   remains choice-invariant yet strictly separates `graphC6` from `graphTwoK3` at round `3`. -/
theorem witnessed_choice_separates_counting_indistinguishable_structures :
    IsEmpty (RelIso graphC6 graphTwoK3) ∧
    (∀ v₁ v₂ : Fin 6, vertexDegree graphC6 v₁ = vertexDegree graphTwoK3 v₂) ∧
    Finset.univ.val.map (vertexDegree graphC6) = Finset.univ.val.map (vertexDegree graphTwoK3) ∧
    (∀ (k : ℕ) (v₁ v₂ : Fin 6), walkCount graphC6 k v₁ = walkCount graphTwoK3 k v₂) ∧
    (∀ (C : Type u) (S : WLScheme C) (t : ℕ) (v₁ v₂ : Fin 6),
      wlColor S graphC6 t v₁ = wlColor S graphTwoK3 t v₂) ∧
    (∀ (C : Type u) (S : WLScheme C) (t : ℕ),
      wlHistogram S graphC6 t = wlHistogram S graphTwoK3 t) ∧
    (∀ a b : Fin 6, CertifiedChoice graphC6 [] a b ∧ CertifiedChoice graphTwoK3 [] a b) ∧
    IsAutInvariant (evalAllReachable3 (V := Fin 6)) ∧
    IsAutInvariant (evalHasDist3 (V := Fin 6)) ∧
    (∀ v₀ : Fin 6,
      evalAllReachable3 graphC6 [v₀] = true ∧
      evalAllReachable3 graphTwoK3 [v₀] = false ∧
      evalHasDist3 graphC6 [v₀] = true ∧
      evalHasDist3 graphTwoK3 [v₀] = false) ∧
    (∀ (C : Type u) (S : WLScheme C) (t : ℕ) (a b : Fin 6),
      wlHistogram S (individualize graphC6 a) t = wlHistogram S (individualize graphC6 b) t ∧
      wlHistogram S (individualize graphTwoK3 a) t = wlHistogram S (individualize graphTwoK3 b) t) ∧
    (∀ v₀ : Fin 6,
      wlHistogram reachWLScheme (individualize graphC6 v₀) 3 ≠
        wlHistogram reachWLScheme (individualize graphTwoK3 v₀) 3) := by
  have hind :
      (∀ v₁ v₂ : Fin 6, vertexDegree graphC6 v₁ = vertexDegree graphTwoK3 v₂) ∧
      Finset.univ.val.map (vertexDegree graphC6) = Finset.univ.val.map (vertexDegree graphTwoK3) ∧
      (∀ k v₁ v₂, walkCount graphC6 k v₁ = walkCount graphTwoK3 k v₂) ∧
      (∀ k, (∑ v : Fin 6, walkCount graphC6 k v) = (∑ v : Fin 6, walkCount graphTwoK3 k v)) ∧
      (∀ (C : Type u) (S : WLScheme C) (t : ℕ) (v₁ v₂ : Fin 6),
        wlColor S graphC6 t v₁ = wlColor S graphTwoK3 t v₂) ∧
      (∀ (C : Type u) (S : WLScheme C) (t : ℕ),
        wlHistogram S graphC6 t = wlHistogram S graphTwoK3 t) :=
    regular_same_order_wl_indistinguishable graphC6 graphTwoK3 rfl
      (fun _ => rfl) (fun _ => rfl) graphC6_two_regular graphTwoK3_two_regular
  refine ⟨graphC6_not_iso_graphTwoK3,
    hind.1,
    hind.2.1,
    hind.2.2.1,
    hind.2.2.2.2.1,
    hind.2.2.2.2.2,
    fun a b => ⟨fin6Cayley_certifiedChoice_empty 1 a b, fin6Cayley_certifiedChoice_empty 2 a b⟩,
    evalAllReachable3_autInvariant (Fin 6),
    evalHasDist3_autInvariant (Fin 6),
    fun v₀ => ⟨evalAllReachable3_graphC6 v₀, evalAllReachable3_graphTwoK3 v₀,
      evalHasDist3_graphC6 v₀, evalHasDist3_graphTwoK3 v₀⟩,
    fun _ S t a b =>
      ⟨individualize_wlHistogram_choice_invariant S graphC6 t
          (fin6Cayley_certifiedChoice_empty 1 a b),
       individualize_wlHistogram_choice_invariant S graphTwoK3 t
          (fin6Cayley_certifiedChoice_empty 2 a b)⟩,
    individualized_wl_separates_C6_and_TwoK3⟩

end ConcreteSeparationTheorems

end DDF.FrontierDiscovery.UpstreamSemanticBindingAndVerifierBlindness
