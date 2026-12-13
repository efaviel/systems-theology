import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic
import DDF.Foundations.ModalAndOntology

/-!
# Finite-Vocabulary Compression Limits, Center-Preserving Re-Grounding, and Framing-Induced Choice Reversal

This standalone mathematical module develops four coupled formal results over
finite vocabularies, relational interpretations, reference-dependent lotteries
in `ℚ`, and identity-factored standing predicates:

1. **Pigeonhole Compression Residual**: Any map `enc : S → V` from a finite
   state space `S` into a strictly smaller finite vocabulary `V`
   (`Fintype.card V < Fintype.card S`) forces collisions, strictly positive
   worst-case distortion under any `ℚ`-valued positive separation function, a
   quantitative lower bound `Fintype.card S - Fintype.card V` (for
   `[DecidableEq S]`, in natural-number truncated subtraction) on the count of
   misreconstructed states, a summed distortion lower bound, and a sharp
   `δ / 2` half-separation lower bound even when the decoder is allowed to
   output arbitrary compromise points in an ambient space `M` equipped with a
   `ℚ`-valued symmetric distance satisfying the triangle inequality.
   *Boundary*: When `Fintype.card S ≤ Fintype.card V` and `S` is nonempty,
   lossless zero-distortion encoding and decoding exist.

2. **Center-Preserving Re-Grounding**: Given any semantic interpretation
   `I₁ : V → P` of a surface vocabulary `V` and any relation-preserving
   automorphism `σ : P ≃ P` displacing `I₁ v₀`, the re-grounded interpretation
   `I₂ := σ ∘ I₁` preserves every token equality and every structural relation
   while shifting the designated center `I₁ v₀ ≠ I₂ v₀`. Consequently, no
   surface probe reading only the pullback equality and structural adjacency
   relations on `V` can identify `I v₀` across all interpretations `I : V → P`,
   and every finite token stream `w : List V` has identical length, pairwise
   equality, and pairwise adjacency under `I₁` and `I₂`. A concrete non-trivial
   finite witness on the four-cycle `Fin 4` is constructed.
   *Boundary*: A structurally rigid anchor (such as a unique universal root)
   is fixed by every `R`-automorphism `σ : P ≃ P`, ruling out
   automorphism-induced center-shifting re-grounding of that anchor.

3. **Framing-Induced Preference Reversal Under Identical State-Space Facts**:
   Modeling lotteries as finite `ℚ`-valued probability distributions
   (`FiniteLottery n`) evaluated by reference-dependent expected value
   (`expectedValue`), holding two physical lotteries `L_safe` and `L_risky`
   completely fixed and shifting only the framing reference point `ref`
   strictly flips preference from `L_safe` to `L_risky`. Both a piecewise-linear
   loss-averse value function (`lam > 1`) and a strictly increasing S-shaped
   diminishing-sensitivity prospect value function (where `L_safe` and
   `L_risky` even have identical expected physical outcomes) are proved with
   closed-form rational preference gaps and exact numerical witnesses.
   *Boundary*: When `lam = 1` in the linear model (no loss aversion and no
   curvature), expected value shifts by the constant `-ref`, so preference is
   strictly invariant across all reference shifts.

4. **Standing Invariance Under Linguistic Compression**: Modeling expressive
   profiles as pairs `AgentExpression B S V` of an ontic bearer `bearer : B`
   and a partial encoding `encode : S → Option V`, any vocabulary-polymorphic
   bearer-standing predicate `Standing` satisfying `FactorsThroughIdentity` is
   strictly invariant under arbitrary coarsening `q : V → W` and under complete
   emptiness of an agent's expressive vocabulary `V₀`. Factoring through ontic
   identity is proved to be both sufficient and necessary for re-encoding
   invariance, contrasted against an expressive-capacity-gated predicate that
   breaks under constant coarsening or vocabulary erasure, and synthesized
   directly with the Section 1 pigeonhole distortion theorems.
-/

namespace DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal

open scoped BigOperators

/-! ## Section 1: Pigeonhole Compression Residual and Quantization Bounds -/

section CompressionLimits

/-- Any vocabulary map `enc : S → V` from a strictly larger finite state space
`S` to a smaller finite vocabulary `V` forces at least one distinct pair of
states to collide onto the same token. -/
theorem finite_vocabulary_forces_collision
    {S V : Type*} [Fintype S] [Fintype V]
    (enc : S → V) (hcard : Fintype.card V < Fintype.card S) :
    ∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ enc s₁ = enc s₂ :=
  Fintype.exists_ne_map_eq_of_card_lt enc hcard

/-- Under any positive separation function (`dist s₁ s₂ > 0` for `s₁ ≠ s₂`),
every decoder `dec : V → S` incurs strictly positive distortion on at least one
state whenever `Fintype.card V < Fintype.card S`. -/
theorem finite_vocabulary_nonzero_distortion
    {S V : Type*} [Fintype S] [Fintype V]
    (enc : S → V) (hcard : Fintype.card V < Fintype.card S)
    (dist : S → S → ℚ) (hsep : ∀ s₁ s₂, s₁ ≠ s₂ → 0 < dist s₁ s₂)
    (dec : V → S) :
    ∃ s : S, 0 < dist s (dec (enc s)) := by
  obtain ⟨s₁, s₂, hne, heq⟩ := finite_vocabulary_forces_collision enc hcard
  obtain ⟨s, hs⟩ := Classical.not_forall.mp
    (fun h : ∀ z : S, dec (enc z) = z =>
      DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
        (obs := enc) (target := id) heq hne ⟨dec, h⟩)
  exact ⟨s, hsep s (dec (enc s)) (Ne.symm hs)⟩

/-- Equivalently, no decoder achieves nonpositive (in particular zero)
worst-case distortion when the vocabulary is strictly smaller than the state
space. -/
theorem no_zero_worst_case_distortion
    {S V : Type*} [Fintype S] [Fintype V]
    (enc : S → V) (hcard : Fintype.card V < Fintype.card S)
    (dist : S → S → ℚ) (hsep : ∀ s₁ s₂, s₁ ≠ s₂ → 0 < dist s₁ s₂) :
    ¬ ∃ dec : V → S, ∀ s : S, dist s (dec (enc s)) ≤ 0 := by
  rintro ⟨dec, hzero⟩
  obtain ⟨s, hpos⟩ := finite_vocabulary_nonzero_distortion enc hcard dist hsep dec
  exact (not_le_of_gt hpos) (hzero s)

/-- Quantitative fiber-counting bound: for any encoder `enc : S → V` and
in-domain decoder `dec : V → S`, at least `Fintype.card S - Fintype.card V`
distinct states fail exact reconstruction. -/
theorem min_distorted_state_count
    {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S]
    (enc : S → V) (dec : V → S) :
    Fintype.card S - Fintype.card V ≤
      (Finset.univ.filter fun s : S => dec (enc s) ≠ s).card := by
  let recovered : Finset S := Finset.univ.filter fun s : S => dec (enc s) = s
  have hinj : Set.InjOn enc (recovered : Set S) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h₁ : dec (enc s₁) = s₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
    have h₂ : dec (enc s₂) = s₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
    rw [← h₁, heq, h₂]
  have hrec : recovered.card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn enc
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  have hsub : (Finset.univ.filter fun s : S => ¬ dec (enc s) = s) =
      (Finset.univ.filter fun s : S => dec (enc s) ≠ s) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have hpart : recovered.card +
      (Finset.univ.filter fun s : S => dec (enc s) ≠ s).card = Fintype.card S := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
      (fun s : S => dec (enc s) = s)
    rw [hsub] at h
    simpa only [recovered, Finset.card_univ] using h
  omega

/-- Under a nonnegative distortion function bounded below by `δ ≥ 0` on distinct
states, the summed in-domain distortion across `S` is at least
`(Fintype.card S - Fintype.card V) * δ`. -/
theorem total_in_domain_distortion_lower_bound
    {S V : Type*} [Fintype S] [Fintype V] [DecidableEq S]
    (enc : S → V) (dec : V → S)
    (dist : S → S → ℚ) (δ : ℚ)
    (hnonneg : ∀ s₁ s₂, 0 ≤ dist s₁ s₂)
    (hsep : ∀ s₁ s₂, s₁ ≠ s₂ → δ ≤ dist s₁ s₂)
    (hδ : 0 ≤ δ) :
    ((Fintype.card S - Fintype.card V : ℕ) : ℚ) * δ ≤
      ∑ s : S, dist s (dec (enc s)) := by
  let distorted : Finset S := Finset.univ.filter fun s : S => dec (enc s) ≠ s
  have hcount : Fintype.card S - Fintype.card V ≤ distorted.card :=
    min_distorted_state_count enc dec
  have hcount_q : ((Fintype.card S - Fintype.card V : ℕ) : ℚ) ≤ (distorted.card : ℚ) :=
    Nat.cast_le.mpr hcount
  calc
    ((Fintype.card S - Fintype.card V : ℕ) : ℚ) * δ
        ≤ (distorted.card : ℚ) * δ :=
      mul_le_mul_of_nonneg_right hcount_q hδ
    _ = ∑ _s ∈ distorted, δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ distorted, dist s (dec (enc s)) := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hne : dec (enc s) ≠ s := (Finset.mem_filter.mp hs).2
      exact hsep s (dec (enc s)) hne.symm
    _ ≤ ∑ s ∈ (Finset.univ : Finset S), dist s (dec (enc s)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ distorted)
        fun s _ _ => hnonneg s (dec (enc s))

/-- Ambient quantization bound: even if a decoder is allowed to map tokens into
arbitrary compromise points in an ambient space `M` equipped with a `ℚ`-valued
symmetric distance satisfying the triangle inequality, any compression with
`Fintype.card V < Fintype.card S` forces worst-case distortion at least half
the minimum separation `δ / 2`. -/
theorem ambient_metric_half_separation_bound
    {S V M : Type*} [Fintype S] [Fintype V]
    (enc : S → V) (hcard : Fintype.card V < Fintype.card S)
    (embed : S → M) (dec : V → M)
    (distM : M → M → ℚ) (δ : ℚ)
    (hsym : ∀ x y, distM x y = distM y x)
    (htri : ∀ x y z, distM x z ≤ distM x y + distM y z)
    (hsep : ∀ s₁ s₂, s₁ ≠ s₂ → δ ≤ distM (embed s₁) (embed s₂)) :
    ∃ s : S, δ / 2 ≤ distM (embed s) (dec (enc s)) := by
  obtain ⟨s₁, s₂, hne, heq⟩ := finite_vocabulary_forces_collision enc hcard
  have h12 : δ ≤ distM (embed s₁) (embed s₂) := hsep s₁ s₂ hne
  have htri' : distM (embed s₁) (embed s₂) ≤
      distM (embed s₁) (dec (enc s₁)) + distM (dec (enc s₁)) (embed s₂) :=
    htri (embed s₁) (dec (enc s₁)) (embed s₂)
  have hswap : distM (dec (enc s₁)) (embed s₂) = distM (embed s₂) (dec (enc s₂)) := by
    rw [hsym, heq]
  rw [hswap] at htri'
  by_cases h : δ / 2 ≤ distM (embed s₁) (dec (enc s₁))
  · exact ⟨s₁, h⟩
  · push Not at h
    exact ⟨s₂, by linarith⟩

/-- Sharpness of the ambient half-separation bound: compressing two points in
`ℚ` at distance `δ ≥ 0` into a one-symbol vocabulary `Unit` achieves worst-case
distortion exactly `δ / 2` by decoding to the midpoint. -/
theorem ambient_half_separation_sharp (δ : ℚ) (hδ : 0 ≤ δ) :
    let embed : Bool → ℚ := fun b => if b then δ else 0
    let enc : Bool → Unit := fun _ => ()
    let dec : Unit → ℚ := fun _ => δ / 2
    Fintype.card Unit < Fintype.card Bool ∧
    (∀ s₁ s₂ : Bool, s₁ ≠ s₂ → δ ≤ |embed s₁ - embed s₂|) ∧
    (∀ s : Bool, |embed s - dec (enc s)| = δ / 2) := by
  dsimp only
  have hhalf : 0 ≤ δ / 2 := by linarith
  refine ⟨by rw [Fintype.card_unit, Fintype.card_bool]; norm_num, ?_, ?_⟩
  · intro s₁ s₂ hne
    cases s₁ <;> cases s₂
    · exact (hne rfl).elim
    · simp [abs_of_nonneg hδ]
    · simp [abs_of_nonneg hδ]
    · exact (hne rfl).elim
  · intro s
    cases s
    · simp [abs_of_nonneg hhalf]
    · have hsub : δ - δ / 2 = δ / 2 := by ring
      simp [hsub, abs_of_nonneg hhalf]

/-- Boundary theorem (sharpness of the cardinality hypothesis): whenever the
vocabulary is at least as large as a nonempty finite state space
(`Fintype.card S ≤ Fintype.card V`), lossless zero-distortion encoding and
decoding exist. -/
theorem lossless_encoding_exists_of_card_le
    {S V : Type*} [Fintype S] [Fintype V] [Nonempty S]
    (hcard : Fintype.card S ≤ Fintype.card V)
    (dist : S → S → ℚ) (hself : ∀ s, dist s s = 0) :
    ∃ (enc : S → V) (dec : V → S),
      (∀ s, dec (enc s) = s) ∧ (∀ s, dist s (dec (enc s)) = 0) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨⇑e, Function.invFun ⇑e, ?_, ?_⟩
  · intro s
    exact Function.leftInverse_invFun e.injective s
  · intro s
    rw [Function.leftInverse_invFun e.injective s]
    exact hself s

end CompressionLimits

/-! ## Section 2: Center-Preserving Re-Grounding (Shared Vocabulary, Distinct Ground) -/

section CenterPreservingRegrounding

/-- Re-grounding via a relation-preserving automorphism: given any indexed
family of structural relations `R`, any interpretation `I₁ : V → P` of a
surface vocabulary `V`, and any automorphism `σ : P ≃ P` preserving every `R i`
while displacing `I₁ v₀`, the re-grounded interpretation `I₂ := σ ∘ I₁`
preserves every token equality and every structural relation while strictly
shifting the designated center `I₁ v₀ ≠ I₂ v₀`. -/
theorem regrounding_preserves_relations_and_shifts_center
    {V P ι : Type*} (R : ι → P → P → Prop) (v₀ : V) (I₁ : V → P)
    (σ : P ≃ P) (hR : ∀ i x y, R i (σ x) (σ y) ↔ R i x y)
    (hshift : σ (I₁ v₀) ≠ I₁ v₀) :
    let I₂ : V → P := σ ∘ I₁
    (∀ u v, I₁ u = I₁ v ↔ I₂ u = I₂ v) ∧
    (∀ i u v, R i (I₁ u) (I₁ v) ↔ R i (I₂ u) (I₂ v)) ∧
    I₁ v₀ ≠ I₂ v₀ := by
  dsimp only
  refine ⟨fun _ _ => σ.injective.eq_iff.symm,
    fun i u v => (hR i (I₁ u) (I₁ v)).symm, hshift.symm⟩

/-- Shared vocabulary and surface structural relations underdetermine the
designated grounding center: `I₁` and `I₂ := σ ∘ I₁` induce identical surface
equality and structural adjacency matrices on `V`, map the center token `v₀` to
distinct ground elements `I₁ v₀ ≠ I₂ v₀`, and agree on every surface-level
observer depending solely on token equality and pullback adjacency. -/
theorem shared_vocabulary_underdetermines_center
    {V P : Type*} (R : P → P → Prop) (v₀ : V) (I₁ : V → P)
    (σ : P ≃ P) (hR : ∀ x y, R (σ x) (σ y) ↔ R x y)
    (hshift : σ (I₁ v₀) ≠ I₁ v₀) :
    let I₂ : V → P := σ ∘ I₁
    (∀ u v, I₁ u = I₁ v ↔ I₂ u = I₂ v) ∧
    (∀ u v, R (I₁ u) (I₁ v) ↔ R (I₂ u) (I₂ v)) ∧
    I₁ v₀ ≠ I₂ v₀ ∧
    ∀ obs : (V → V → Prop) → (V → V → Prop) → Prop,
      obs (fun u v => I₁ u = I₁ v) (fun u v => R (I₁ u) (I₁ v)) ↔
      obs (fun u v => I₂ u = I₂ v) (fun u v => R (I₂ u) (I₂ v)) := by
  dsimp only
  have heq : (fun u v : V => I₁ u = I₁ v) = (fun u v : V => (σ ∘ I₁) u = (σ ∘ I₁) v) := by
    funext u v
    exact propext σ.injective.eq_iff.symm
  have hrel : (fun u v : V => R (I₁ u) (I₁ v)) = (fun u v : V => R ((σ ∘ I₁) u) ((σ ∘ I₁) v)) := by
    funext u v
    exact propext (hR (I₁ u) (I₁ v)).symm
  refine ⟨fun _ _ => σ.injective.eq_iff.symm, fun u v => (hR (I₁ u) (I₁ v)).symm,
    hshift.symm, fun judge => ?_⟩
  exact (DDF.Foundations.ModalAndOntology.factors_through_pred_iff
    (obs := fun I : V → P => ((fun u v => I u = I v), (fun u v => R (I u) (I v))))
    (P := fun I => judge (fun u v => I u = I v) (fun u v => R (I u) (I v)))).mp
    ⟨fun p => judge p.1 p.2, fun _ => Iff.rfl⟩ I₁ (σ ∘ I₁) (Prod.ext heq hrel)

/-- No surface probe reading only the token-equality and structural-adjacency
matrices over `V` can identify the grounding center `I v₀` across all
interpretations `I : V → P`. -/
theorem no_surface_probe_identifies_center
    {V P : Type*} (R : P → P → Prop) (v₀ : V) (I₁ : V → P)
    (σ : P ≃ P) (hR : ∀ x y, R (σ x) (σ y) ↔ R x y)
    (hshift : σ (I₁ v₀) ≠ I₁ v₀) :
    ¬ ∃ probe : (V → V → Prop) → (V → V → Prop) → P,
      ∀ I : V → P, probe (fun u v => I u = I v) (fun u v => R (I u) (I v)) = I v₀ := by
  rintro ⟨probe, hprobe⟩
  have heq : (fun u v : V => I₁ u = I₁ v) = (fun u v : V => (σ ∘ I₁) u = (σ ∘ I₁) v) := by
    funext u v
    exact propext σ.injective.eq_iff.symm
  have hrel : (fun u v : V => R (I₁ u) (I₁ v)) = (fun u v : V => R ((σ ∘ I₁) u) ((σ ∘ I₁) v)) := by
    funext u v
    exact propext (hR (I₁ u) (I₁ v)).symm
  exact DDF.Foundations.ModalAndOntology.no_functional_of_fiber_separation
    (obs := fun I : V → P => ((fun u v => I u = I v), (fun u v => R (I u) (I v))))
    (target := fun I : V → P => I v₀)
    (x := I₁) (y := σ ∘ I₁)
    (Prod.ext heq hrel) hshift.symm
    ⟨fun p => probe p.1 p.2, hprobe⟩

/-- Utterance-stream underdetermination: for any finite sequence of surface
tokens `w : List V`, the semantic referent streams `w.map I₁` and `w.map I₂`
have the same length and identical pairwise equality and adjacency relations at
every pair of indices while anchoring `v₀` at distinct ground centers. -/
theorem utterance_stream_underdetermines_center
    {V P : Type*} (R : P → P → Prop) (v₀ : V) (I₁ : V → P)
    (σ : P ≃ P) (hR : ∀ x y, R (σ x) (σ y) ↔ R x y)
    (hshift : σ (I₁ v₀) ≠ I₁ v₀) (w : List V) :
    let I₂ : V → P := σ ∘ I₁
    (w.map I₁).length = (w.map I₂).length ∧
    (∀ i j : Fin w.length,
      I₁ w[i.val] = I₁ w[j.val] ↔ I₂ w[i.val] = I₂ w[j.val]) ∧
    (∀ i j : Fin w.length,
      R (I₁ w[i.val]) (I₁ w[j.val]) ↔ R (I₂ w[i.val]) (I₂ w[j.val])) ∧
    I₁ v₀ ≠ I₂ v₀ := by
  dsimp only
  refine ⟨by simp, fun _ _ => σ.injective.eq_iff.symm,
    fun i j => (hR (I₁ w[i.val]) (I₁ w[j.val])).symm, hshift.symm⟩

/-- Non-trivial four-cycle adjacency on `Fin 4`: each vertex is adjacent to its
immediate predecessor and successor modulo `4`. -/
def cycleAdj (x y : Fin 4) : Prop :=
  y = x + 1 ∨ x = y + 1

/-- Unit rotation automorphism on `Fin 4` shifting every vertex by `+ 1`. -/
def rot4 : Fin 4 ≃ Fin 4 where
  toFun x := x + 1
  invFun x := x + 3
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

/-- Unit rotation is an automorphism of the four-cycle `(Fin 4, cycleAdj)`. -/
theorem cycleAdj_rot4 (x y : Fin 4) : cycleAdj (rot4 x) (rot4 y) ↔ cycleAdj x y := by
  fin_cases x <;> fin_cases y <;> (simp only [cycleAdj, rot4, Equiv.coe_fn_mk]; decide)

/-- Non-trivial finite witness of center-preserving re-grounding: on the
four-cycle `(Fin 4, cycleAdj)` (having both adjacent and non-adjacent pairs),
two bijective interpretations `I₁, I₂ : Fin 4 → Fin 4` share the exact same
vocabulary `Fin 4`, preserve every token equality and every structural
adjacency, and shift the center element `I₁ 0 ≠ I₂ 0`, while no surface probe
can recover the center. -/
theorem exists_regrounded_interpretations_same_relations :
    (∃ x y : Fin 4, cycleAdj x y) ∧
    (∃ x y : Fin 4, ¬ cycleAdj x y) ∧
    ∃ (I₁ I₂ : Fin 4 → Fin 4),
      Function.Bijective I₁ ∧
      Function.Bijective I₂ ∧
      (∀ u v, I₁ u = I₁ v ↔ I₂ u = I₂ v) ∧
      (∀ u v, cycleAdj (I₁ u) (I₁ v) ↔ cycleAdj (I₂ u) (I₂ v)) ∧
      I₁ 0 ≠ I₂ 0 ∧
      ¬ ∃ probe : (Fin 4 → Fin 4 → Prop) → (Fin 4 → Fin 4 → Prop) → Fin 4,
          ∀ I : Fin 4 → Fin 4,
            probe (fun u v => I u = I v) (fun u v => cycleAdj (I u) (I v)) = I 0 := by
  have hshift : rot4 0 ≠ 0 := by
    simp only [rot4, Equiv.coe_fn_mk]
    decide
  have hunder :=
    shared_vocabulary_underdetermines_center cycleAdj 0 id rot4 cycleAdj_rot4 hshift
  have hnoprobe :=
    no_surface_probe_identifies_center cycleAdj 0 id rot4 cycleAdj_rot4 hshift
  refine ⟨⟨0, 1, by simp only [cycleAdj]; decide⟩,
    ⟨0, 2, by simp only [cycleAdj]; decide⟩,
    id, (rot4 : Fin 4 → Fin 4), Function.bijective_id, rot4.bijective,
    hunder.1, hunder.2.1, hunder.2.2.1, hnoprobe⟩

/-- Boundary theorem (structural rigidity): if a relational frame `(P, R)`
possesses a unique universal root `c` (`∀ x, R c x`, and no other element
satisfies this property), then every `R`-automorphism `σ : P ≃ P` must fix `c`.
Automorphism-induced center-shifting re-grounding of `c` therefore requires an
`R`-automorphism that moves `c`. -/
theorem rigid_anchor_prevents_regrounding
    {P : Type*} (R : P → P → Prop) (c : P)
    (hroot : ∀ x, R c x)
    (huniq : ∀ y, (∀ x, R y x) → y = c)
    (σ : P ≃ P) (hR : ∀ x y, R (σ x) (σ y) ↔ R x y) :
    σ c = c := by
  apply huniq (σ c)
  intro x
  have hx : R (σ c) (σ (σ.symm x)) := (hR c (σ.symm x)).mpr (hroot (σ.symm x))
  simpa only [Equiv.apply_symm_apply] using hx

end CenterPreservingRegrounding

/-! ## Section 3: Framing-Induced Preference Reversal Under Identical Outcomes -/

section FramingPreferenceReversal

/-- A finite-support rational lottery with `n` indexed outcomes. -/
structure FiniteLottery (n : ℕ) where
  outcome : Fin n → ℚ
  prob : Fin n → ℚ
  prob_nonneg : ∀ i, 0 ≤ prob i
  prob_sum : ∑ i, prob i = 1

/-- Objective expected physical outcome of a finite lottery, completely
independent of any framing reference point. -/
def expectedOutcome {n : ℕ} (L : FiniteLottery n) : ℚ :=
  ∑ i, L.prob i * L.outcome i

/-- Reference-dependent expected value of a finite lottery evaluated under
value function `val ref x` at reference point `ref`. -/
def expectedValue {n : ℕ} (val : ℚ → ℚ → ℚ) (ref : ℚ) (L : FiniteLottery n) : ℚ :=
  ∑ i, L.prob i * val ref (L.outcome i)

/-- Strict preference of lottery `L₁` over `L₂` under value function `val` and
reference point `ref`. -/
def Prefers {n : ℕ} (val : ℚ → ℚ → ℚ) (ref : ℚ) (L₁ L₂ : FiniteLottery n) : Prop :=
  expectedValue val ref L₂ < expectedValue val ref L₁

/-- A degenerate sure lottery paying `x` with probability `1`, represented on
`Fin 2` so safe and binary risky lotteries inhabit the exact same type. -/
def sureLottery (x : ℚ) : FiniteLottery 2 where
  outcome := fun _ => x
  prob := fun i => if i.val = 0 then 1 else 0
  prob_nonneg := fun i => by fin_cases i <;> simp
  prob_sum := by rw [Fin.sum_univ_two]; simp

/-- A binary risky lottery paying `x_hi` with probability `p` and `x_lo` with
probability `1 - p`. -/
def binaryLottery (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x_hi x_lo : ℚ) :
    FiniteLottery 2 where
  outcome := fun i => if i.val = 0 then x_hi else x_lo
  prob := fun i => if i.val = 0 then p else 1 - p
  prob_nonneg := fun i => by
    fin_cases i
    · simpa using hp0
    · simp; linarith
  prob_sum := by
    rw [Fin.sum_univ_two]
    simp

@[simp]
theorem expectedOutcome_sureLottery (x : ℚ) :
    expectedOutcome (sureLottery x) = x := by
  unfold expectedOutcome sureLottery
  rw [Fin.sum_univ_two]
  simp

@[simp]
theorem expectedOutcome_binaryLottery (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x_hi x_lo : ℚ) :
    expectedOutcome (binaryLottery p hp0 hp1 x_hi x_lo) = p * x_hi + (1 - p) * x_lo := by
  unfold expectedOutcome binaryLottery
  rw [Fin.sum_univ_two]
  simp

@[simp]
theorem expectedValue_sureLottery (val : ℚ → ℚ → ℚ) (ref x : ℚ) :
    expectedValue val ref (sureLottery x) = val ref x := by
  unfold expectedValue sureLottery
  rw [Fin.sum_univ_two]
  simp

@[simp]
theorem expectedValue_binaryLottery (val : ℚ → ℚ → ℚ) (ref p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x_hi x_lo : ℚ) :
    expectedValue val ref (binaryLottery p hp0 hp1 x_hi x_lo) =
      p * val ref x_hi + (1 - p) * val ref x_lo := by
  unfold expectedValue binaryLottery
  rw [Fin.sum_univ_two]
  simp

/-! ### Model 3A: Piecewise-Linear Loss-Averse Value Function -/

/-- Piecewise-linear reference-dependent value function with linear gain
`x - ref` for `ref ≤ x` and steeper loss `lam * (x - ref)` for `x < ref`. -/
def linearLossVal (lam ref x : ℚ) : ℚ :=
  if ref ≤ x then x - ref else lam * (x - ref)

/-- Boundary lemma: when `lam = 1` (no loss aversion), `linearLossVal 1 ref`
reduces expected value to `expectedOutcome L - ref`. -/
theorem expectedValue_linearLossVal_one {n : ℕ} (ref : ℚ) (L : FiniteLottery n) :
    expectedValue (linearLossVal 1) ref L = expectedOutcome L - ref := by
  have hval : ∀ x : ℚ, linearLossVal 1 ref x = x - ref := by
    intro x
    unfold linearLossVal
    split_ifs <;> ring
  calc
    expectedValue (linearLossVal 1) ref L
        = ∑ i, L.prob i * (L.outcome i - ref) := by
          unfold expectedValue
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hval (L.outcome i)]
    _ = (∑ i, L.prob i * L.outcome i) - (∑ i, L.prob i) * ref := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = expectedOutcome L - ref := by
          rw [L.prob_sum, one_mul]
          rfl

/-- Boundary theorem (impossibility of framing reversal under linear valuation):
when `lam = 1`, preference order is strictly invariant under every shift of the
reference point `ref₁` to `ref₂`. Within the `linearLossVal` family, `lam = 1`
eliminates all framing reversals; breaking linearity (via a kink such as loss
aversion `lam > 1`, or via nonlinear curvature as in `prospectVal`) is
therefore required for a reference shift to flip preference. -/
theorem no_framing_reversal_when_linear {n : ℕ} (ref₁ ref₂ : ℚ)
    (L₁ L₂ : FiniteLottery n) :
    Prefers (linearLossVal 1) ref₁ L₁ L₂ ↔ Prefers (linearLossVal 1) ref₂ L₁ L₂ := by
  simp only [Prefers, expectedValue_linearLossVal_one]
  constructor <;> intro h <;> linarith

/-- Piecewise-linear loss-aversion framing reversal: with fixed physical
lotteries `L_safe` (sure `x_s`) and `L_risky` (`p` at `x_hi`, `1 - p` at
`x_lo`) whose objective expectation `μ = p * x_hi + (1 - p) * x_lo` satisfies
`x_s < μ` within the loss-aversion window
`μ - x_s < (1 - p) * (lam - 1) * (x_s - x_lo)`, shifting only the reference
point from status-quo baseline `ref₁ = x_s` to any deprivation frame
`ref₂ ≥ x_hi` strictly flips preference from `L_safe` to `L_risky`. -/
theorem linearLossVal_framing_reversal
    (lam p x_lo x_s x_hi ref₂ : ℚ)
    (hlam : 1 < lam)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : x_lo < x_s) (hhi : x_s < x_hi)
    (hmean : x_s < p * x_hi + (1 - p) * x_lo)
    (hwin : (p * x_hi + (1 - p) * x_lo) - x_s < (1 - p) * (lam - 1) * (x_s - x_lo))
    (href₂ : x_hi ≤ ref₂) :
    let L_safe := sureLottery x_s
    let L_risky := binaryLottery p hp0.le hp1.le x_hi x_lo
    Prefers (linearLossVal lam) x_s L_safe L_risky ∧
    Prefers (linearLossVal lam) ref₂ L_risky L_safe := by
  intro L_safe L_risky
  simp only [Prefers, L_safe, L_risky, expectedValue_sureLottery, expectedValue_binaryLottery]
  have h1 : linearLossVal lam x_s x_s = 0 := by
    unfold linearLossVal
    rw [if_pos le_rfl]
    ring
  have h2 : linearLossVal lam x_s x_hi = x_hi - x_s := by
    unfold linearLossVal
    rw [if_pos hhi.le]
  have h3 : linearLossVal lam x_s x_lo = lam * (x_lo - x_s) := by
    unfold linearLossVal
    rw [if_neg (not_le_of_gt hlo)]
  have h4 : linearLossVal lam ref₂ x_s = lam * (x_s - ref₂) := by
    unfold linearLossVal
    rw [if_neg (not_le_of_gt (lt_of_lt_of_le hhi href₂))]
  have h5 : linearLossVal lam ref₂ x_lo = lam * (x_lo - ref₂) := by
    unfold linearLossVal
    rw [if_neg (not_le_of_gt (lt_of_lt_of_le (hlo.trans hhi) href₂))]
  have h6 : linearLossVal lam ref₂ x_hi = lam * (x_hi - ref₂) := by
    unfold linearLossVal
    by_cases heq : ref₂ = x_hi
    · subst heq
      rw [if_pos le_rfl]
      ring
    · rw [if_neg (not_le_of_gt (lt_of_le_of_ne href₂ (Ne.symm heq)))]
  rw [h1, h2, h3, h4, h5, h6]
  constructor
  · have hid₁ : p * (x_hi - x_s) + (1 - p) * (lam * (x_lo - x_s)) =
        ((p * x_hi + (1 - p) * x_lo) - x_s) - (1 - p) * (lam - 1) * (x_s - x_lo) := by ring
    linarith
  · have hid₂ : (p * (lam * (x_hi - ref₂)) + (1 - p) * (lam * (x_lo - ref₂))) -
        lam * (x_s - ref₂) = lam * ((p * x_hi + (1 - p) * x_lo) - x_s) := by ring
    have hpos : 0 < lam * ((p * x_hi + (1 - p) * x_lo) - x_s) :=
      mul_pos (by linarith) (sub_pos.mpr hmean)
    linarith

/-- Explicit rational witness for piecewise-linear loss-aversion framing
reversal (`lam = 2`, `x_lo = 0`, `x_s = 200`, `x_hi = 600`, `p = 2 / 5`). -/
theorem linearLossVal_concrete_reversal :
    let L_safe := sureLottery 200
    let L_risky := binaryLottery (2 / 5) (by norm_num) (by norm_num) 600 0
    expectedValue (linearLossVal 2) 200 L_safe = 0 ∧
    expectedValue (linearLossVal 2) 200 L_risky = -80 ∧
    expectedValue (linearLossVal 2) 600 L_safe = -800 ∧
    expectedValue (linearLossVal 2) 600 L_risky = -720 ∧
    Prefers (linearLossVal 2) 200 L_safe L_risky ∧
    Prefers (linearLossVal 2) 600 L_risky L_safe := by
  intro L_safe L_risky
  have h1 : expectedValue (linearLossVal 2) 200 L_safe = 0 := by
    dsimp only [L_safe]
    rw [expectedValue_sureLottery]
    unfold linearLossVal
    rw [if_pos (show (200 : ℚ) ≤ 200 by norm_num)]
    norm_num
  have h2 : expectedValue (linearLossVal 2) 200 L_risky = -80 := by
    dsimp only [L_risky]
    rw [expectedValue_binaryLottery]
    unfold linearLossVal
    rw [if_pos (show (200 : ℚ) ≤ 600 by norm_num),
        if_neg (show ¬ (200 : ℚ) ≤ 0 by norm_num)]
    norm_num
  have h3 : expectedValue (linearLossVal 2) 600 L_safe = -800 := by
    dsimp only [L_safe]
    rw [expectedValue_sureLottery]
    unfold linearLossVal
    rw [if_neg (show ¬ (600 : ℚ) ≤ 200 by norm_num)]
    norm_num
  have h4 : expectedValue (linearLossVal 2) 600 L_risky = -720 := by
    dsimp only [L_risky]
    rw [expectedValue_binaryLottery]
    unfold linearLossVal
    rw [if_pos (show (600 : ℚ) ≤ 600 by norm_num),
        if_neg (show ¬ (600 : ℚ) ≤ 0 by norm_num)]
    norm_num
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · unfold Prefers
    rw [h1, h2]
    norm_num
  · unfold Prefers
    rw [h3, h4]
    norm_num

/-! ### Model 3B: S-Shaped Diminishing-Sensitivity Prospect Value Function -/

/-- Diminishing-sensitivity S-shaped prospect value function over `ℚ` with
loss-scaling parameter `lam` and curvature scale `k`:
- on gains (`ref ≤ x`), `k * (x - ref) / (k + (x - ref))` (strictly increasing
  and strictly concave on binary mixtures for `k > 0`);
- on losses (`x < ref`), `lam * k * (x - ref) / (k - (x - ref))` (strictly
  increasing and strictly convex on binary mixtures for `lam > 0, k > 0`, and
  steeper than gains by factor `lam > 1` under loss aversion). -/
def prospectVal (lam k ref x : ℚ) : ℚ :=
  if ref ≤ x then
    k * (x - ref) / (k + (x - ref))
  else
    lam * k * (x - ref) / (k - (x - ref))

@[simp]
theorem prospectVal_self (lam k ref : ℚ) : prospectVal lam k ref ref = 0 := by
  unfold prospectVal
  rw [if_pos le_rfl]
  simp

theorem prospectVal_of_le (lam k ref x : ℚ) (hx : ref ≤ x) :
    prospectVal lam k ref x = k * (x - ref) / (k + (x - ref)) := by
  unfold prospectVal
  exact if_pos hx

theorem prospectVal_of_le_ref (lam k ref x : ℚ) (hx : x ≤ ref) :
    prospectVal lam k ref x = lam * k * (x - ref) / (k - (x - ref)) := by
  unfold prospectVal
  by_cases heq : x = ref
  · subst heq
    rw [if_pos le_rfl]
    simp
  · rw [if_neg (not_le_of_gt (lt_of_le_of_ne hx heq))]

/-- Exact loss-aversion reflection identity: for any positive excursion `d > 0`,
a loss of magnitude `d` below `ref` hurts by exactly `lam` times the value of
an equal gain `d` above `ref`, and strictly more whenever `lam > 1`. -/
theorem prospectVal_loss_aversion (lam k ref d : ℚ)
    (hlam : 1 < lam) (hk : 0 < k) (hd : 0 < d) :
    -prospectVal lam k ref (ref - d) = lam * prospectVal lam k ref (ref + d) ∧
    prospectVal lam k ref (ref + d) < -prospectVal lam k ref (ref - d) := by
  have hgain : prospectVal lam k ref (ref + d) = k * d / (k + d) := by
    rw [prospectVal_of_le lam k ref (ref + d) (by linarith)]
    have h1 : ref + d - ref = d := by ring
    rw [h1]
  have hloss : prospectVal lam k ref (ref - d) = -(lam * k * d / (k + d)) := by
    rw [prospectVal_of_le_ref lam k ref (ref - d) (by linarith)]
    have h1 : ref - d - ref = -d := by ring
    have h2 : k - -d = k + d := by ring
    rw [h1, h2]
    ring
  have hpos : 0 < k * d / (k + d) := div_pos (mul_pos hk hd) (by linarith)
  have hsym : -prospectVal lam k ref (ref - d) = lam * prospectVal lam k ref (ref + d) := by
    rw [hgain, hloss]
    ring
  refine ⟨hsym, ?_⟩
  rw [hsym, hgain]
  have hmul := mul_lt_mul_of_pos_right hlam hpos
  linarith

/-- For every `lam > 0` and `k > 0`, `prospectVal lam k ref` is strictly
monotone increasing in outcome `x`, confirming genuine preference for higher
outcomes at every fixed reference point. -/
theorem prospectVal_strictMono (lam k ref : ℚ) (hlam : 0 < lam) (hk : 0 < k) :
    StrictMono (prospectVal lam k ref) := by
  intro x y hxy
  by_cases hx : ref ≤ x
  · have hy : ref ≤ y := hx.trans hxy.le
    rw [prospectVal_of_le _ _ _ _ hx, prospectVal_of_le _ _ _ _ hy]
    have hdx : 0 < k + (x - ref) := by linarith
    have hdy : 0 < k + (y - ref) := by linarith
    have hdiff : k * (y - ref) / (k + (y - ref)) - k * (x - ref) / (k + (x - ref)) =
        k ^ 2 * (y - x) / ((k + (x - ref)) * (k + (y - ref))) := by
      field_simp [hdx.ne', hdy.ne']
      ring
    have hpos : 0 < k ^ 2 * (y - x) / ((k + (x - ref)) * (k + (y - ref))) :=
      div_pos (mul_pos (pow_pos hk 2) (sub_pos.mpr hxy)) (mul_pos hdx hdy)
    linarith
  · push Not at hx
    by_cases hy : ref ≤ y
    · rw [prospectVal_of_le_ref _ _ _ _ hx.le, prospectVal_of_le _ _ _ _ hy]
      have hneg : lam * k * (x - ref) / (k - (x - ref)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam hk) (sub_neg.mpr hx))
          (by linarith)
      have hnonneg : 0 ≤ k * (y - ref) / (k + (y - ref)) :=
        div_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hy)) (by linarith)
      linarith
    · push Not at hy
      rw [prospectVal_of_le_ref _ _ _ _ hx.le, prospectVal_of_le_ref _ _ _ _ hy.le]
      have hdx : 0 < k - (x - ref) := by linarith
      have hdy : 0 < k - (y - ref) := by linarith
      have hdiff : lam * k * (y - ref) / (k - (y - ref)) -
          lam * k * (x - ref) / (k - (x - ref)) =
          lam * k ^ 2 * (y - x) / ((k - (x - ref)) * (k - (y - ref))) := by
        field_simp [hdx.ne', hdy.ne']
        ring
      have hpos : 0 < lam * k ^ 2 * (y - x) / ((k - (x - ref)) * (k - (y - ref))) :=
        div_pos (mul_pos (mul_pos hlam (pow_pos hk 2)) (sub_pos.mpr hxy)) (mul_pos hdx hdy)
      linarith

/-- Exact strict concavity gap of `prospectVal` on the gain domain
(`ref ≤ x_lo < x_hi`): the sure mean outcome `x_s = p * x_hi + (1 - p) * x_lo`
strictly beats the risky binary gamble by an explicit positive rational margin. -/
theorem prospectVal_gain_concave_gap
    (lam k ref p x_lo x_hi : ℚ)
    (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : ref ≤ x_lo) (hlohi : x_lo < x_hi) :
    let x_s := p * x_hi + (1 - p) * x_lo
    prospectVal lam k ref x_s -
        (p * prospectVal lam k ref x_hi + (1 - p) * prospectVal lam k ref x_lo) =
      k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 /
        ((k + (x_lo - ref)) * (k + (x_hi - ref)) * (k + (x_s - ref))) ∧
    0 < prospectVal lam k ref x_s -
        (p * prospectVal lam k ref x_hi + (1 - p) * prospectVal lam k ref x_lo) := by
  intro x_s
  have hxs_ge : ref ≤ x_s := by
    have hdiff : x_s - x_lo = p * (x_hi - x_lo) := by dsimp only [x_s]; ring
    have hpos : 0 < p * (x_hi - x_lo) := mul_pos hp0 (sub_pos.mpr hlohi)
    linarith
  have hhi_ge : ref ≤ x_hi := hlo.trans hlohi.le
  rw [prospectVal_of_le _ _ _ _ hxs_ge,
      prospectVal_of_le _ _ _ _ hhi_ge,
      prospectVal_of_le _ _ _ _ hlo]
  have hd_lo : 0 < k + (x_lo - ref) := by linarith
  have hd_hi : 0 < k + (x_hi - ref) := by linarith
  have hd_s : 0 < k + (x_s - ref) := by linarith
  have hgap :
      k * (x_s - ref) / (k + (x_s - ref)) -
        (p * (k * (x_hi - ref) / (k + (x_hi - ref))) +
          (1 - p) * (k * (x_lo - ref) / (k + (x_lo - ref)))) =
      k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 /
        ((k + (x_lo - ref)) * (k + (x_hi - ref)) * (k + (x_s - ref))) := by
    field_simp [hd_lo.ne', hd_hi.ne', hd_s.ne']
    dsimp only [x_s]
    ring
  refine ⟨hgap, ?_⟩
  rw [hgap]
  have hnum : 0 < k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 :=
    mul_pos (mul_pos (mul_pos (pow_pos hk 2) hp0) (sub_pos.mpr hp1))
      (pow_pos (sub_pos.mpr hlohi) 2)
  have hden : 0 < (k + (x_lo - ref)) * (k + (x_hi - ref)) * (k + (x_s - ref)) :=
    mul_pos (mul_pos hd_lo hd_hi) hd_s
  exact div_pos hnum hden

/-- Exact strict convexity gap of `prospectVal` on the loss domain
(`x_lo < x_hi ≤ ref`): the risky binary gamble strictly beats the sure mean
outcome `x_s = p * x_hi + (1 - p) * x_lo` by an explicit positive rational
margin proportional to `lam`. -/
theorem prospectVal_loss_convex_gap
    (lam k ref p x_lo x_hi : ℚ)
    (hlam : 0 < lam) (hk : 0 < k) (hp0 : 0 < p) (hp1 : p < 1)
    (hhi : x_hi ≤ ref) (hlohi : x_lo < x_hi) :
    let x_s := p * x_hi + (1 - p) * x_lo
    (p * prospectVal lam k ref x_hi + (1 - p) * prospectVal lam k ref x_lo) -
        prospectVal lam k ref x_s =
      lam * k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 /
        ((k - (x_lo - ref)) * (k - (x_hi - ref)) * (k - (x_s - ref))) ∧
    0 < (p * prospectVal lam k ref x_hi + (1 - p) * prospectVal lam k ref x_lo) -
        prospectVal lam k ref x_s := by
  intro x_s
  have hxs_le : x_s ≤ ref := by
    have hdiff : x_hi - x_s = (1 - p) * (x_hi - x_lo) := by dsimp only [x_s]; ring
    have hpos : 0 < (1 - p) * (x_hi - x_lo) := mul_pos (sub_pos.mpr hp1) (sub_pos.mpr hlohi)
    linarith
  have hlo_le : x_lo ≤ ref := hlohi.le.trans hhi
  rw [prospectVal_of_le_ref _ _ _ _ hhi,
      prospectVal_of_le_ref _ _ _ _ hlo_le,
      prospectVal_of_le_ref _ _ _ _ hxs_le]
  have hd_lo : 0 < k - (x_lo - ref) := by linarith
  have hd_hi : 0 < k - (x_hi - ref) := by linarith
  have hd_s : 0 < k - (x_s - ref) := by linarith
  have hgap :
      (p * (lam * k * (x_hi - ref) / (k - (x_hi - ref))) +
        (1 - p) * (lam * k * (x_lo - ref) / (k - (x_lo - ref)))) -
        lam * k * (x_s - ref) / (k - (x_s - ref)) =
      lam * k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 /
        ((k - (x_lo - ref)) * (k - (x_hi - ref)) * (k - (x_s - ref))) := by
    field_simp [hd_lo.ne', hd_hi.ne', hd_s.ne']
    dsimp only [x_s]
    ring
  refine ⟨hgap, ?_⟩
  rw [hgap]
  have hnum : 0 < lam * k ^ 2 * p * (1 - p) * (x_hi - x_lo) ^ 2 :=
    mul_pos (mul_pos (mul_pos (mul_pos hlam (pow_pos hk 2)) hp0) (sub_pos.mpr hp1))
      (pow_pos (sub_pos.mpr hlohi) 2)
  have hden : 0 < (k - (x_lo - ref)) * (k - (x_hi - ref)) * (k - (x_s - ref)) :=
    mul_pos (mul_pos hd_lo hd_hi) hd_s
  exact div_pos hnum hden

/-- Framing-induced preference reversal under identical state-space facts:
holding the underlying physical lotteries `L_safe` and `L_risky` completely
fixed (with identical expected physical outcomes), shifting only the reference
point from any gain-frame baseline `ref₁ ≤ x_lo` to any deprivation/loss-frame
baseline `x_hi ≤ ref₂` strictly flips
`expectedValue (prospectVal lam k) ref₁ L_safe > expectedValue (prospectVal lam k) ref₁ L_risky`
into
`expectedValue (prospectVal lam k) ref₂ L_risky > expectedValue (prospectVal lam k) ref₂ L_safe`. -/
theorem framing_shift_reverses_preference_with_identical_outcomes
    (lam k p x_lo x_hi ref₁ ref₂ : ℚ)
    (hlam : 1 < lam) (hk : 0 < k)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hlohi : x_lo < x_hi)
    (href₁ : ref₁ ≤ x_lo) (href₂ : x_hi ≤ ref₂) :
    let x_s := p * x_hi + (1 - p) * x_lo
    let L_safe := sureLottery x_s
    let L_risky := binaryLottery p hp0.le hp1.le x_hi x_lo
    expectedOutcome L_safe = expectedOutcome L_risky ∧
    expectedValue (prospectVal lam k) ref₁ L_risky <
      expectedValue (prospectVal lam k) ref₁ L_safe ∧
    expectedValue (prospectVal lam k) ref₂ L_safe <
      expectedValue (prospectVal lam k) ref₂ L_risky ∧
    Prefers (prospectVal lam k) ref₁ L_safe L_risky ∧
    Prefers (prospectVal lam k) ref₂ L_risky L_safe := by
  intro x_s L_safe L_risky
  have hmean : expectedOutcome L_safe = expectedOutcome L_risky := by
    simp only [L_safe, L_risky, expectedOutcome_sureLottery, expectedOutcome_binaryLottery, x_s]
  have hgain_gap := (prospectVal_gain_concave_gap lam k ref₁ p x_lo x_hi hk hp0 hp1 href₁ hlohi).2
  have hloss_gap := (prospectVal_loss_convex_gap lam k ref₂ p x_lo x_hi
    (by linarith) hk hp0 hp1 href₂ hlohi).2
  have hgain : expectedValue (prospectVal lam k) ref₁ L_risky <
      expectedValue (prospectVal lam k) ref₁ L_safe := by
    simp only [L_safe, L_risky, expectedValue_sureLottery, expectedValue_binaryLottery, x_s]
    exact sub_pos.mp hgain_gap
  have hloss : expectedValue (prospectVal lam k) ref₂ L_safe <
      expectedValue (prospectVal lam k) ref₂ L_risky := by
    simp only [L_safe, L_risky, expectedValue_sureLottery, expectedValue_binaryLottery, x_s]
    exact sub_pos.mp hloss_gap
  exact ⟨hmean, hgain, hloss, hgain, hloss⟩

/-- Classic 600-unit Tversky-Kahneman prospect framing instance
(`x_lo = 0`, `x_s = 200`, `x_hi = 600`, `p = 1 / 3`, `k = 200`, gain frame
`ref₁ = 0` vs deprivation frame `ref₂ = 600`): for every `lam > 1`, both
lotteries have identical physical expectation `200`, the gain frame gives
`100 > 50` (strictly preferring `L_safe`), and the loss frame gives
`-100 * lam > -(400 / 3) * lam` (strictly preferring `L_risky`). -/
theorem tversky_kahneman_600_reversal (lam : ℚ) (hlam : 1 < lam) :
    let L_safe := sureLottery 200
    let L_risky := binaryLottery (1 / 3) (by norm_num) (by norm_num) 600 0
    expectedOutcome L_safe = 200 ∧
    expectedOutcome L_risky = 200 ∧
    expectedValue (prospectVal lam 200) 0 L_safe = 100 ∧
    expectedValue (prospectVal lam 200) 0 L_risky = 50 ∧
    expectedValue (prospectVal lam 200) 600 L_safe = -(400 / 3) * lam ∧
    expectedValue (prospectVal lam 200) 600 L_risky = -100 * lam ∧
    Prefers (prospectVal lam 200) 0 L_safe L_risky ∧
    Prefers (prospectVal lam 200) 600 L_risky L_safe := by
  intro L_safe L_risky
  have hm1 : expectedOutcome L_safe = 200 := by
    dsimp only [L_safe]
    rw [expectedOutcome_sureLottery]
  have hm2 : expectedOutcome L_risky = 200 := by
    dsimp only [L_risky]
    rw [expectedOutcome_binaryLottery]
    norm_num
  have hg1 : expectedValue (prospectVal lam 200) 0 L_safe = 100 := by
    dsimp only [L_safe]
    rw [expectedValue_sureLottery, prospectVal_of_le lam 200 0 200 (by norm_num)]
    norm_num
  have hg2 : expectedValue (prospectVal lam 200) 0 L_risky = 50 := by
    dsimp only [L_risky]
    rw [expectedValue_binaryLottery, prospectVal_of_le lam 200 0 600 (by norm_num),
        prospectVal_self]
    norm_num
  have hl1 : expectedValue (prospectVal lam 200) 600 L_safe = -(400 / 3) * lam := by
    dsimp only [L_safe]
    rw [expectedValue_sureLottery, prospectVal_of_le_ref lam 200 600 200 (by norm_num)]
    have hden : (200 : ℚ) - (200 - 600) = 600 := by norm_num
    rw [hden]
    ring
  have hl2 : expectedValue (prospectVal lam 200) 600 L_risky = -100 * lam := by
    dsimp only [L_risky]
    rw [expectedValue_binaryLottery, prospectVal_self,
        prospectVal_of_le_ref lam 200 600 0 (by norm_num)]
    have hden : (200 : ℚ) - (0 - 600) = 800 := by norm_num
    rw [hden]
    ring
  refine ⟨hm1, hm2, hg1, hg2, hl1, hl2, ?_, ?_⟩
  · unfold Prefers
    rw [hg1, hg2]
    norm_num
  · unfold Prefers
    rw [hl1, hl2]
    linarith

/-- Loss-aversion amplification of the framing reversal margin: for a fair
binary gamble (`p = 1 / 2`), shifting from baseline gain framing (`ref₁ = x_lo`)
to full deprivation framing (`ref₂ = x_hi`) amplifies the strict preference gap
by the exact loss-aversion factor `lam > 1`. -/
theorem symmetric_loss_aversion_amplifies_reversal_margin
    (lam k x_lo x_hi : ℚ) (hlam : 1 < lam) (hk : 0 < k) (hlohi : x_lo < x_hi) :
    let x_s := (1 / 2 : ℚ) * x_hi + (1 - 1 / 2) * x_lo
    let L_safe := sureLottery x_s
    let L_risky := binaryLottery (1 / 2) (by norm_num) (by norm_num) x_hi x_lo
    let gainGap :=
      expectedValue (prospectVal lam k) x_lo L_safe -
      expectedValue (prospectVal lam k) x_lo L_risky
    let lossGap :=
      expectedValue (prospectVal lam k) x_hi L_risky -
      expectedValue (prospectVal lam k) x_hi L_safe
    lossGap = lam * gainGap ∧ gainGap < lossGap := by
  intro x_s L_safe L_risky gainGap lossGap
  have hg := prospectVal_gain_concave_gap lam k x_lo (1 / 2) x_lo x_hi
    hk (by norm_num) (by norm_num) le_rfl hlohi
  have hl := prospectVal_loss_convex_gap lam k x_hi (1 / 2) x_lo x_hi
    (by linarith) hk (by norm_num) (by norm_num) le_rfl hlohi
  have hgain_eq : gainGap =
      k ^ 2 * (1 / 2) * (1 - 1 / 2) * (x_hi - x_lo) ^ 2 /
        ((k + (x_lo - x_lo)) * (k + (x_hi - x_lo)) * (k + (x_s - x_lo))) := by
    dsimp only [gainGap, L_safe, L_risky]
    rw [expectedValue_sureLottery, expectedValue_binaryLottery]
    exact hg.1
  have hloss_eq : lossGap =
      lam * k ^ 2 * (1 / 2) * (1 - 1 / 2) * (x_hi - x_lo) ^ 2 /
        ((k - (x_lo - x_hi)) * (k - (x_hi - x_hi)) * (k - (x_s - x_hi))) := by
    dsimp only [lossGap, L_safe, L_risky]
    rw [expectedValue_sureLottery, expectedValue_binaryLottery]
    exact hl.1
  have hden_eq :
      (k - (x_lo - x_hi)) * (k - (x_hi - x_hi)) * (k - (x_s - x_hi)) =
      (k + (x_lo - x_lo)) * (k + (x_hi - x_lo)) * (k + (x_s - x_lo)) := by
    dsimp only [x_s]
    ring
  have hratio : lossGap = lam * gainGap := by
    rw [hloss_eq, hgain_eq, hden_eq]
    ring
  have hgain_pos : 0 < gainGap := by
    dsimp only [gainGap, L_safe, L_risky]
    rw [expectedValue_sureLottery, expectedValue_binaryLottery]
    exact hg.2
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have hmul := mul_lt_mul_of_pos_right hlam hgain_pos
  linarith

end FramingPreferenceReversal

/-! ## Section 4: Standing Invariance Under Linguistic Compression -/

section StandingInvariance

universe u

/-- An expressive profile pairs an ontic bearer identity `bearer : B` with a
partial encoding `encode : S → Option V` into a vocabulary `V`. Returning `none`
models states that the vocabulary cannot express at all, accommodating both
partial vocabularies and completely empty vocabularies (`IsEmpty V`). -/
structure AgentExpression (B S V : Type*) where
  bearer : B
  encode : S → Option V

/-- Coarsen an agent's expressive vocabulary along any compression/quotient map
`q : V → W` while leaving ontic bearer identity unchanged. -/
def coarsenVocabulary {B S V W : Type*} (q : V → W)
    (a : AgentExpression B S V) : AgentExpression B S W where
  bearer := a.bearer
  encode := fun s => (a.encode s).map q

/-- Completely erase an agent's expressive vocabulary into a target vocabulary
`V₀` (including an empty type `[IsEmpty V₀]`) while preserving ontic identity. -/
def eraseVocabulary {B S V V₀ : Type*}
    (a : AgentExpression B S V) : AgentExpression B S V₀ where
  bearer := a.bearer
  encode := fun _ => none

/-- A vocabulary-polymorphic bearer-standing predicate `Standing` factors
through ontic identity when some predicate `base : B → Prop` on bearer
identities alone determines `Standing` across every vocabulary `V`. -/
def FactorsThroughIdentity {B S : Type*}
    (Standing : ∀ {V : Type u}, AgentExpression B S V → Prop) : Prop :=
  ∃ base : B → Prop, ∀ {V : Type u} (a : AgentExpression B S V),
    Standing a ↔ base a.bearer

/-- Every agent profile over an empty vocabulary `V₀` encodes no states. -/
theorem empty_vocabulary_encodes_nothing
    {B S V₀ : Type*} [IsEmpty V₀] (b : AgentExpression B S V₀) (s : S) :
    b.encode s = none := by
  cases h : b.encode s with
  | none => rfl
  | some v => exact (IsEmpty.false v).elim

/-- Any bearer-standing predicate factoring through ontic identity is strictly
invariant under arbitrary coarsening `q : V → W` of the agent's vocabulary,
under explicit vocabulary erasure into an empty vocabulary `V₀`, and across
every empty-vocabulary profile sharing the same ontic identity. -/
theorem standing_invariant_under_vocabulary_coarsening
    {B S : Type*}
    (Standing : ∀ {V : Type u}, AgentExpression B S V → Prop)
    (hfactor : FactorsThroughIdentity Standing)
    {V W V₀ : Type u} [IsEmpty V₀]
    (q : V → W) (a : AgentExpression B S V) (b : AgentExpression B S V₀)
    (hbearer : b.bearer = a.bearer) :
    (Standing (coarsenVocabulary q a) ↔ Standing a) ∧
    (Standing (eraseVocabulary (V₀ := V₀) a) ↔ Standing a) ∧
    (∀ s, b.encode s = none) ∧
    (Standing b ↔ Standing a) := by
  obtain ⟨base, hbase⟩ := hfactor
  have hinv := (DDF.Foundations.ModalAndOntology.factors_through_pred_iff
    (obs := fun p : Σ U : Type u, AgentExpression B S U => p.2.bearer)
    (P := fun p => Standing p.2)).mp ⟨base, fun p => (hbase p.2).symm⟩
  exact ⟨hinv ⟨W, coarsenVocabulary q a⟩ ⟨V, a⟩ rfl,
    hinv ⟨V₀, eraseVocabulary (V₀ := V₀) a⟩ ⟨V, a⟩ rfl,
    fun s => empty_vocabulary_encodes_nothing b s,
    hinv ⟨V₀, b⟩ ⟨V, a⟩ hbearer⟩

/-- Exact characterization: a vocabulary-polymorphic standing predicate factors
through ontic identity if and only if it is invariant across all pairs of
expressive profiles sharing the same bearer identity. -/
theorem factors_through_identity_iff_reencoding_invariant
    {B S : Type*}
    (Standing : ∀ {V : Type u}, AgentExpression B S V → Prop) :
    FactorsThroughIdentity Standing ↔
      ∀ {V W : Type u} (a : AgentExpression B S V) (b : AgentExpression B S W),
        a.bearer = b.bearer → (Standing a ↔ Standing b) := by
  have hiff := DDF.Foundations.ModalAndOntology.factors_through_pred_iff
    (obs := fun p : Σ U : Type u, AgentExpression B S U => p.2.bearer)
    (P := fun p => Standing p.2)
  constructor
  · rintro ⟨base, hbase⟩ V W a b hEq
    exact hiff.mp ⟨base, fun p => (hbase p.2).symm⟩ ⟨V, a⟩ ⟨W, b⟩ hEq
  · intro hinv
    obtain ⟨base, hbase⟩ := hiff.mpr fun x y hEq => hinv x.2 y.2 hEq
    refine ⟨base, ?_⟩
    intro V a
    exact (hbase ⟨V, a⟩).symm

/-- An expressive-capacity-gated standing rule requiring an agent to
distinguish at least two states in its vocabulary. -/
def ExpressiveStanding {B S : Type*} {V : Type u} (a : AgentExpression B S V) : Prop :=
  ∃ s₁ s₂ : S, a.encode s₁ ≠ a.encode s₂

/-- Boundary contrast: an expressive-capacity-gated standing rule does not
factor through ontic identity. Whenever an encoder separates at least two
states, the agent satisfies `ExpressiveStanding`, yet constant vocabulary
coarsening or replacement by any empty vocabulary destroys `ExpressiveStanding`
without altering ontic bearer identity. -/
theorem vocabulary_gated_standing_fails_under_coarsening
    {B S : Type*} (b : B) {V W V₀ : Type u} [IsEmpty V₀]
    (enc : S → V) {s₁ s₂ : S} (hsep : enc s₁ ≠ enc s₂) (w₀ : W) :
    let a : AgentExpression B S V := ⟨b, fun s => some (enc s)⟩
    ExpressiveStanding a ∧
    ¬ ExpressiveStanding (coarsenVocabulary (fun _ : V => w₀) a) ∧
    (∀ e : AgentExpression B S V₀, ¬ ExpressiveStanding e) ∧
    ¬ FactorsThroughIdentity (B := B) (S := S)
        (fun {U : Type u} (x : AgentExpression B S U) => ExpressiveStanding x) := by
  intro a
  have hrich : ExpressiveStanding a := by
    refine ⟨s₁, s₂, ?_⟩
    intro h
    exact hsep (Option.some.inj h)
  have hcoarse : ¬ ExpressiveStanding (coarsenVocabulary (fun _ : V => w₀) a) := by
    rintro ⟨_, _, hxy⟩
    exact hxy rfl
  have hempty : ∀ e : AgentExpression B S V₀, ¬ ExpressiveStanding e := by
    rintro e ⟨x, y, hxy⟩
    rw [empty_vocabulary_encodes_nothing e x, empty_vocabulary_encodes_nothing e y] at hxy
    exact hxy rfl
  have hnotfac : ¬ FactorsThroughIdentity (B := B) (S := S)
      (fun {U : Type u} (x : AgentExpression B S U) => ExpressiveStanding x) := by
    rintro ⟨base, hbase⟩
    exact DDF.Foundations.ModalAndOntology.no_classifier_of_fiber_separation
      (obs := fun p : Σ U : Type u, AgentExpression B S U => p.2.bearer)
      (P := fun p => ExpressiveStanding p.2)
      (x := ⟨V, a⟩) (y := ⟨W, coarsenVocabulary (fun _ : V => w₀) a⟩)
      rfl hrich hcoarse ⟨base, fun p => (hbase p.2).symm⟩
  exact ⟨hrich, hcoarse, hempty, hnotfac⟩

/-- Synthesis theorem connecting compression distortion (Section 1) and
standing invariance (Section 4): even when `Fintype.card V < Fintype.card S`
forces encoder collisions and strictly positive worst-case reconstruction
distortion for every decoder `dec : V → S`, any bearer-standing predicate
factoring through ontic identity takes the exact same truth value on the
compressed agent, the uncompressed agent, and every empty-vocabulary profile
with the same bearer identity. -/
theorem pigeonhole_distortion_preserves_ontic_standing
    {B : Type*} {S V V₀ : Type u} [Fintype S] [Fintype V] [IsEmpty V₀]
    (hcard : Fintype.card V < Fintype.card S)
    (b : B) (enc : S → V)
    (dist : S → S → ℚ) (hsep : ∀ s₁ s₂, s₁ ≠ s₂ → 0 < dist s₁ s₂)
    (Standing : ∀ {U : Type u}, AgentExpression B S U → Prop)
    (hfactor : FactorsThroughIdentity Standing)
    (e : AgentExpression B S V₀) (he : e.bearer = b) :
    let a_full : AgentExpression B S S := ⟨b, fun s => some s⟩
    let a_comp : AgentExpression B S V := coarsenVocabulary enc a_full
    (∃ s₁ s₂ : S, s₁ ≠ s₂ ∧ enc s₁ = enc s₂) ∧
    (∀ dec : V → S, ∃ s : S, 0 < dist s (dec (enc s))) ∧
    (Standing a_comp ↔ Standing a_full) ∧
    (Standing e ↔ Standing a_full) := by
  intro a_full a_comp
  have hcol := finite_vocabulary_forces_collision enc hcard
  have hdist := fun dec => finite_vocabulary_nonzero_distortion enc hcard dist hsep dec
  have hinv := standing_invariant_under_vocabulary_coarsening Standing hfactor enc a_full e he
  exact ⟨hcol, hdist, hinv.1, hinv.2.2.2⟩

end StandingInvariance

end DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
