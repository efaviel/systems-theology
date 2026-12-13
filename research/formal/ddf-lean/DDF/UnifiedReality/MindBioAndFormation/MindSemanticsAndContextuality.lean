import DDF.DeepReality.MontagueCompositionalLinguistics
import DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
import DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals
import DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
import DDF.MindAndLanguage.SemanticsReferenceAndTruth
import DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.MindAndLanguage.PredictiveMindAndAttention
import DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism
import DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
import DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer
import DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import Lean.Util.CollectAxioms

/-!
# Mind, semantics, indexical binding, and contextuality frontier

This module formalizes four cross-layer results linking intensional semantics,
symbol grounding, phenomenal valence, hierarchical composition, and quantum
contextuality, together with a sharp rational refinement of the Claassen and
Bodien clinical precautionary thresholds and a Hubinger mimicry prior-shift
calculation.

1. **Self-locating transparency (`SelfLocating`):** Under an observation-fiber
   epistemic accessibility relation, Montague's `knowledge_substitution_iff`
   unifies first-person self-location, present-tense awareness (`KnowsNow`),
   and qualitative post-gap return (`FreshMatterMultiInstantiable`) as one
   singleton-fiber criterion. Timeless `¬ KnowsNow` is exact Frege opacity.
2. **Grounding budget (`GroundingBudget`):** The complete true first-order
   theory is permutation-invariant, so complete theory plus grounding probes on
   an anchor set `K` recovers reference if and only if `Kᶜ.Subsingleton`
   (matching `separates_singleton_meanings_iff`). Theory alone buys zero
   anchors, and concrete `Bool` and `Fin 3` witnesses establish the sharp
   cardinality threshold.
3. **Content, valence, and the clock (`ContentValenceClock`):** Grounded
   intentional content (`ExpressesContent`) and phenomenal moral standing
   (`HasStanding`) are completely orthogonal (all four cells are inhabited in
   one carrier type), while present-tense felt valence (`onset ≤ now`) has the
   exact mirror joint-factorization structure of `countdown_needs_both_respects`
   and is orthogonal to `KnowsNow`.
4. **Bag, string, derivation tree, and contextuality (`CompositionHierarchy`):**
   Strict four-step separation from permutation-invariant precision pooling
   (bag of readings) to ordered strings (`Perm` flips truth) to syntax
   derivation trees (scope ambiguity solved by a `Reading` hidden variable) to
   quantum Kochen-Specker contextuality (`no_noncontextual_magic_square`,
   capped at `5 / 6` with no hidden variable of any type).
5. **Sharp precautionary thresholds (`PrecautionaryThresholds`):** Exact
   rational separation between `claassenLoss` (`L > 7`), `expectedStandingLoss`
   at `12 / 84` (`L > 6`), Bodien's sharp 5% false-positive floor
   (`L > 69217 / 66171`), and Hubinger behavioral mimicry prior dominance
   (maximum required-prior shift `7 / 6392` at `α = 99 / 100`, `L = 7`).
-/

namespace DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality

open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)

noncomputable section

/-! ## Section 1: Self-Locating Transparency (`"I"`, `"now"`, and Post-Gap Return) -/

section SelfLocating

open DDF.DeepReality.MontagueCompositionalLinguistics
open DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
open DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
open DDF.Theology.ClassicalAttributesCoherence (Agency OmniscientAt)
open DDF.Foundations.ModalAndOntology (KripkeFrame)

universe u v

/-- A canonical Montague model whose epistemic accessibility relation is exact
indistinguishability under an observation map `obs : X → O`. -/
def obsEpistemicModel {X : Type u} {O : Type v} (obs : X → O) (x₀ : X) : Model X X where
  refer := fun _ _ => x₀
  noun := fun _ _ _ => False
  verb := fun _ _ _ _ => False
  visible := fun _ _ => False
  accessible x y := obs x = obs y

/-- **P1a (Self-Locating Transparency = Singleton Fiber):**
When epistemic accessibility is observational indistinguishability (`obs x = obs y`),
the self-locating individual concept `id` ("I" / "now" / "this body") is
intersubstitutable with the rigid designator `rigid x` across every knowledge
report at `x` if and only if the observation fiber of `x` is a singleton. -/
theorem self_locating_transparent_iff_singleton_fiber {X : Type u} {O : Type v}
    (obs : X → O) (M : Model X X) (acc : ∀ x y, M.accessible x y ↔ obs x = obs y) (x : X) :
    (∀ P : X → X → Prop,
        knowledge M (predication P id) x ↔ knowledge M (predication P (rigid x)) x) ↔
      ∀ y, obs y = obs x → y = x := by
  rw [knowledge_substitution_iff M id (rigid x) x]
  constructor
  · intro h y hy
    exact h y ((acc x y).mpr hy.symm)
  · intro h y hy
    exact h y ((acc x y).mp hy).symm

/-- **P1b (Present-Tense Awareness = Global Self-Locating Transparency):**
A state trajectory `state : T → State` satisfies `KnowsNow state` if and only if
the self-locating concept `id` ("now") is epistemically transparent against
`rigid t` at every moment `t : T`. -/
theorem knowsNow_iff_now_transparent {T : Type u} {State : Type v} [Nonempty T]
    (state : T → State) (M : Model T T)
    (acc : ∀ s t, M.accessible s t ↔ state s = state t) :
    KnowsNow state ↔ ∀ t (P : T → T → Prop),
      knowledge M (predication P id) t ↔ knowledge M (predication P (rigid t)) t := by
  constructor
  · rintro ⟨readNow, hleft⟩ t
    exact (self_locating_transparent_iff_singleton_fiber state M acc t).mpr
      (fun y hy => hleft.injective hy)
  · intro htrans
    have hinj : Function.Injective state := fun s t hst =>
      (self_locating_transparent_iff_singleton_fiber state M acc t).mp (htrans t) s hst
    exact ⟨Function.invFun state, Function.leftInverse_invFun hinj⟩

/-- **P1c (Qualitative Multi-Instantiability = Everywhere Self-Opaque):**
A renewed-body profile map `profileB : B → Q` is qualitatively multi-instantiable
(`FreshMatterMultiInstantiable`) if and only if self-locating epistemic
transparency fails at every renewed body `b : B`. -/
theorem multiInstantiable_iff_self_opaque_everywhere {B : Type u} {Q : Type v}
    (profileB : B → Q) (M : Model B B)
    (acc : ∀ b c, M.accessible b c ↔ profileB b = profileB c) :
    FreshMatterMultiInstantiable profileB ↔ ∀ b, ¬ ∀ P : B → B → Prop,
      knowledge M (predication P id) b ↔ knowledge M (predication P (rigid b)) b := by
  constructor
  · intro hmulti b htrans
    obtain ⟨c, hne, hprof⟩ := hmulti b
    exact hne ((self_locating_transparent_iff_singleton_fiber profileB M acc b).mp htrans c hprof)
  · intro hopaque b
    have hnot : ¬ ∀ c, profileB c = profileB b → c = b := fun hsing =>
      hopaque b ((self_locating_transparent_iff_singleton_fiber profileB M acc b).mpr hsing)
    rw [not_forall] at hnot
    obtain ⟨c, hc⟩ := hnot
    rw [Classical.not_imp] at hc
    exact ⟨c, hc.2, hc.1⟩

/-- **`¬ KnowsNow` Is Exact Frege Opacity:**
In any `TimelessEternity` over a linear time order with two distinct moments
`s < t`, `¬ KnowsNow` holds and exhibits the exact witness pattern of
`StarExample.frege_opacity` at every moment `u : T`: `id` and `rigid u` co-refer
at `u`, both satisfy the actual-moment predicate `P _ x := x = u`, the rigid
predication is known, the self-locating predication is not known, and its
negation is epistemically possible. -/
theorem timeless_now_opacity_is_frege_opacity {W Move : Type*} {T : Type u} {State : Type v}
    [LinearOrder T] (A : Agency W Move) (I : KripkeFrame W)
    (L : TimelessEternity A I T State) (w : W) {s t : T} (later : s < t)
    (M : Model T T)
    (acc : ∀ u v, M.accessible u v ↔ L.life.stateAt w u = L.life.stateAt w v) :
    ¬ KnowsNow (L.life.stateAt w) ∧
    (∀ u : T,
      let P : T → T → Prop := fun _ x => x = u
      id u = rigid u u ∧
      predication P (rigid u) u ∧
      predication P id u ∧
      knowledge M (predication P (rigid u)) u ∧
      ¬ knowledge M (predication P id) u ∧
      ∃ v, M.accessible u v ∧ ¬ predication P id v) ∧
    (StarExample.model.refer .morningStar .actual =
        StarExample.model.refer .eveningStar .actual ∧
      (knowsVisible .morningStar).eval StarExample.model .actual ∧
      ¬ (knowsVisible .eveningStar).eval StarExample.model .actual) := by
  have hnotNow : ¬ KnowsNow (L.life.stateAt w) := fun hnow =>
    indexical_states_differ hnow later.ne ((L.immutable w).1 s t)
  refine ⟨hnotNow, fun u => ?_,
    StarExample.frege_opacity.1, StarExample.frege_opacity.2.2.2.1,
    StarExample.frege_opacity.2.2.2.2.1⟩
  have hother : ∃ v : T, v ≠ u := by
    by_cases hu : u = s
    · exact ⟨t, hu ▸ later.ne'⟩
    · exact ⟨s, Ne.symm hu⟩
  obtain ⟨v, hne⟩ := hother
  have hacc : M.accessible u v := (acc u v).mpr ((L.immutable w).1 u v)
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, ?_, v, hacc, hne⟩
  intro hknows
  exact hne (hknows v hacc)

/-- **Post-Gap Escape (ii) Rewritten as Self-Locating Transparency:**
Under `embodied_gap_exhaustive_escape_classification`, the qualitative-profile
uniqueness clause of escape (ii) at a returning body `b1` is equivalent to
Montague self-locating transparency at `b1`, so every model of universal
numerical return under disjoint renewed matter accepts fresh-matter extrinsic
symmetry breaking, a fresh-matter self-transparent returning body, or
matter-anchored Hall feasibility. -/
theorem embodied_gap_escape_ii_self_transparency_classification
    {A : Type*} {B : Type u} {Q : Type v} {M_mat : Type*} [DecidableEq M_mat]
    (lifeTokens : A → Finset M_mat) (renewedTokens : B → Finset M_mat)
    (returns : A → B → Prop) (profileB : B → Q)
    (M : Model B B) (acc : ∀ b c, M.accessible b c ↔ profileB b = profileB c)
    (disjointRenewed : DisjointRenewedMatter renewedTokens)
    (univRet : UniversalNumericalReturn returns) :
    (∀ b1 : B,
      (∀ b2, profileB b2 = profileB b1 → b2 = b1) ↔
        ∀ P : B → B → Prop,
          knowledge M (predication P id) b1 ↔ knowledge M (predication P (rigid b1)) b1) ∧
    ((∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
        profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
      (∃ a b1, returns a b1 ∧ Disjoint (lifeTokens a) (renewedTokens b1) ∧
        ∀ P : B → B → Prop,
          knowledge M (predication P id) b1 ↔ knowledge M (predication P (rigid b1)) b1) ∨
      (MatterAnchoredReturn lifeTokens renewedTokens returns ∧
        RetainsDisjointCore lifeTokens ∧
        ∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card)) := by
  have heq (b1 : B) := (self_locating_transparent_iff_singleton_fiber profileB M acc b1).symm
  refine ⟨heq, ?_⟩
  rcases embodied_gap_exhaustive_escape_classification
      lifeTokens renewedTokens returns profileB disjointRenewed univRet with
    h1 | ⟨a, b1, hret, hdisj, huniq⟩ | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨a, b1, hret, hdisj, (heq b1).mp huniq⟩)
  · exact Or.inr (Or.inr h3)

end SelfLocating

/-! ## Section 2: Grounding Budget (Complete Theory + Anchors `↔ Kᶜ.Subsingleton`) -/

section GroundingBudget

open DDF.MindAndLanguage.SemanticsReferenceAndTruth
open DDF.MindAndLanguage.LanguageAcquisitionAndCompositionality
  (Separates separates_singleton_meanings_iff)

/-- **P2 (Exact Grounding Budget Under Complete First-Order Theory):**
On any nonempty domain `V`, the complete set of true sentences together with
grounding probes on an anchor subset `K ⊆ V` recovers the referent of `subject`
across all interpretations if and only if `Kᶜ.Subsingleton`. Because
`truth_transport` makes the complete theory invariant under every domain
permutation, theory alone buys zero anchors. -/
theorem reference_from_theory_and_anchors_iff {V : Type*} [Nonempty V] (K : Set V) :
    (∃ locate : (K → Prop) × Set Sentence → V, ∀ M : Model V,
        locate (fun a => M.designate true = a, {p | Truth M p}) = eval M subject) ↔
      Kᶜ.Subsingleton := by
  classical
  constructor
  · rintro ⟨locate, hloc⟩ x hx y hy
    let M : Model V := ⟨fun _ => x, id, fun _ => ∅⟩
    let e : V ≃ V := Equiv.swap x y
    let M' : Model V := M.transport e
    have hTh : {p | Truth M' p} = {p | Truth M p} :=
      Set.ext (truth_transport M e)
    have hProbes :
        (fun a : K => M'.designate true = a.1) = (fun a : K => M.designate true = a.1) := by
      funext a
      have hxne : x ≠ a.1 := fun h => hx (h ▸ a.2)
      have hyne : y ≠ a.1 := fun h => hy (h ▸ a.2)
      have hM' : M'.designate true = y := Equiv.swap_apply_left x y
      have hM : M.designate true = x := rfl
      rw [hM', hM]
      exact propext ⟨fun h => (hyne h).elim, fun h => (hxne h).elim⟩
    have hEq : eval M' subject = eval M subject := by
      rw [← hloc M', ← hloc M, hProbes, hTh]
    have hyx : y = x := by
      simpa [M', M, eval, denote, subject, Model.transport, e] using hEq
    exact hyx.symm
  · intro hsub
    refine ⟨fun obs =>
      if h : ∃ a : K, obs.1 a then (Classical.choose h).1
      else if h' : ∃ v : V, v ∉ K then Classical.choose h'
      else Classical.arbitrary V, ?_⟩
    intro M
    dsimp only
    by_cases hv : M.designate true ∈ K
    · have hex : ∃ a : K, M.designate true = a.1 := ⟨⟨M.designate true, hv⟩, rfl⟩
      rw [dite_eq_left hex]
      exact (Classical.choose_spec hex).symm
    · have hnot : ¬ ∃ a : K, M.designate true = a.1 := by
        rintro ⟨a, ha⟩
        exact hv (ha ▸ a.2)
      have hex' : ∃ v : V, v ∉ K := ⟨M.designate true, hv⟩
      rw [dite_eq_right hnot, dite_eq_left hex']
      exact hsub (Classical.choose_spec hex') hv

/-- **Boolean `GroundingProbe`, Permutation Stabilizer, and Singleton-Separation Equivalence:**
1. Every permutation `e : V ≃ V` preserves all Boolean grounding probes anchored
   in `K` across all models if and only if `e` fixes `K` pointwise.
2. Boolean `GroundingProbe.read` on `K` plus the complete theory recovers
   reference if and only if `Kᶜ.Subsingleton`, which is simultaneously equivalent
   to `Separates K (Set.range singleton)` from `LanguageAcquisitionAndCompositionality`.
3. Specializing `K = ∅` generalizes `no_reference_from_complete_theory` from
   `Bool` to any nonempty domain: complete theory alone recovers reference if
   and only if `Subsingleton V`. -/
theorem grounding_budget_probe_and_singleton_equivalence {V : Type*} [Nonempty V] [DecidableEq V]
    (K : Set V) :
    ((∀ e : V ≃ V, (∀ a : K, ∀ M : Model V,
        (GroundingProbe.mk true a.1).read (M.transport e) =
          (GroundingProbe.mk true a.1).read M) ↔ ∀ a ∈ K, e a = a) ∧
      ((∃ locate : (K → Bool) × Set Sentence → V, ∀ M : Model V,
          locate (fun a => (GroundingProbe.mk true a.1).read M, {p | Truth M p}) =
            eval M subject) ↔ Kᶜ.Subsingleton) ∧
      (Separates K (Set.range (fun v : V => ({v} : Set V))) ↔ Kᶜ.Subsingleton) ∧
      ((∃ locate : Set Sentence → V, ∀ M : Model V,
          locate {p | Truth M p} = eval M subject) ↔ Subsingleton V)) := by
  refine ⟨?_, ?_, separates_singleton_meanings_iff K, ?_⟩
  · intro e
    constructor
    · intro h a ha
      exact (GroundingProbe.preserves_read_iff ⟨true, a⟩ e).mp (h ⟨a, ha⟩)
    · intro hfix a
      exact (GroundingProbe.preserves_read_iff ⟨true, a.1⟩ e).mpr (hfix a.1 a.2)
  · rw [← reference_from_theory_and_anchors_iff K]
    constructor
    · rintro ⟨locate, hloc⟩
      refine ⟨fun obs => locate (fun a => @decide (obs.1 a) (Classical.propDecidable _), obs.2),
        fun M => ?_⟩
      have hread : (fun a : K => @decide (M.designate true = a.1) (Classical.propDecidable _)) =
          (fun a : K => (GroundingProbe.mk true a.1).read M) := by
        funext a
        unfold GroundingProbe.read
        by_cases h : M.designate true = a.1 <;> simp [h]
      dsimp only
      rw [hread]
      exact hloc M
    · rintro ⟨locate, hloc⟩
      refine ⟨fun obs => locate (fun a => obs.1 a = true, obs.2), fun M => ?_⟩
      have hread : (fun a : K => (GroundingProbe.mk true a.1).read M = true) =
          (fun a : K => M.designate true = a.1) := by
        funext a
        simp [GroundingProbe.read]
      dsimp only
      rw [hread]
      exact hloc M
  · have hemp : ((∅ : Set V)ᶜ).Subsingleton ↔ Subsingleton V := by
      constructor
      · intro h
        exact ⟨fun x y => h (Set.mem_compl (Set.notMem_empty x)) (Set.mem_compl (Set.notMem_empty y))⟩
      · intro _ x _ y _
        exact Subsingleton.elim x y
    rw [← hemp, ← reference_from_theory_and_anchors_iff (∅ : Set V)]
    constructor
    · rintro ⟨locate, hloc⟩
      exact ⟨fun obs => locate obs.2, fun M => hloc M⟩
    · rintro ⟨locate, hloc⟩
      refine ⟨fun th => locate (fun a => a.2.elim, th), fun M => ?_⟩
      have hfun : (fun a : (∅ : Set V) => (a.2.elim : Prop)) =
          (fun a : (∅ : Set V) => M.designate true = a.1) :=
        funext fun a => a.2.elim
      rw [hfun]
      exact hloc M

/-- **Non-Vacuous Concrete Witnesses of the Sharp `n - 1` Grounding Budget:**
On `Bool`, zero anchors fail while one anchor (`{true}`) suffices.
On `Fin 3`, zero anchors and one anchor (`{0}`) both fail even with the
complete true theory, while two anchors (`{0, 1}`) succeed. -/
theorem grounding_budget_fin3_and_bool_witnesses :
    (¬ ∃ locate : Set Sentence → Bool, ∀ M : Model Bool,
        locate {p | Truth M p} = eval M subject) ∧
    (∃ locate : (({true} : Set Bool) → Prop) × Set Sentence → Bool, ∀ M : Model Bool,
        locate (fun a => M.designate true = a, {p | Truth M p}) = eval M subject) ∧
    (¬ ∃ locate : Set Sentence → Fin 3, ∀ M : Model (Fin 3),
        locate {p | Truth M p} = eval M subject) ∧
    (¬ ∃ locate : (({(0 : Fin 3)} : Set (Fin 3)) → Prop) × Set Sentence → Fin 3,
        ∀ M : Model (Fin 3),
          locate (fun a => M.designate true = a, {p | Truth M p}) = eval M subject) ∧
    (∃ locate : (({(0 : Fin 3), 1} : Set (Fin 3)) → Prop) × Set Sentence → Fin 3,
        ∀ M : Model (Fin 3),
          locate (fun a => M.designate true = a, {p | Truth M p}) = eval M subject) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(grounding_budget_probe_and_singleton_equivalence (V := Bool) ∅).2.2.2]
    intro h
    exact Bool.noConfusion (h.elim true false)
  · rw [reference_from_theory_and_anchors_iff ({true} : Set Bool)]
    intro x hx y hy
    cases x <;> cases y <;> simp_all
  · rw [(grounding_budget_probe_and_singleton_equivalence (V := Fin 3) ∅).2.2.2]
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (h.elim 0 1)
  · rw [reference_from_theory_and_anchors_iff ({(0 : Fin 3)} : Set (Fin 3))]
    intro hsub
    have h1 : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := by decide
    have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3))ᶜ := by decide
    exact (by decide : (1 : Fin 3) ≠ 2) (hsub h1 h2)
  · rw [reference_from_theory_and_anchors_iff ({(0 : Fin 3), 1} : Set (Fin 3))]
    intro x hx y hy
    fin_cases x <;> fin_cases y <;> simp_all

end GroundingBudget

/-! ## Section 3: Grounded Content, Felt Valence, and the Present-Tense Clock -/

section ContentValenceClock

open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
open DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity (KnowsNow indexical_states_differ)
open DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals
  (countdown_needs_both_respects)

private theorem foldl_add_replicate_one (s t : ℕ) :
    (List.replicate t 1).foldl (· + ·) s = s + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.foldl_cons]
    rw [ih (s + 1)]
    omega

private theorem foldl_add_replicate_zero (s t : ℕ) :
    (List.replicate t 0).foldl (· + ·) s = s := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.foldl_cons, Nat.add_zero]
    exact ih s

/-- **P3a (No Standing Judge From Full Profile Plus Content Map):**
Even handed both the complete interactive public profile and the exact internal
intentional content map `S → Set W`, no judge can decide phenomenal moral
standing `HasStanding`. -/
theorem no_standing_judge_from_profile_and_content (valence : ℕ → ℝ) :
    ¬ ∃ judge : (List ℕ → Bool × ℕ) × (ℕ → Set ℕ) → Prop, ∀ present : Bool,
      let s := counterAfter id (if present then some 0 else none) valence
      judge (s.machine.profile, s.content) ↔ s.HasStanding := by
  rintro ⟨judge, hcorrect⟩
  have hyes : (counterAfter id (some 0) valence).HasStanding :=
    (counterAfter_spec id (some 0) valence).2.mpr rfl
  have hno : ¬ (counterAfter id none valence).HasStanding := by
    rw [(counterAfter_spec id none valence).2]
    decide
  have hjudge := (hcorrect true).mpr hyes
  exact hno ((hcorrect false).mp hjudge)

/-- **P3b (Full `2 x 2` Orthogonality of Grounded Content and Moral Standing):**
Varying monitor resolution (`id` vs. `min · 1`) independently of tone onset
(`some 0` vs. `none`) realizes every cell of `(ExpressesContent × HasStanding)`
inside the same `Subject ℕ ℕ Bool ℕ ℕ` carrier type. -/
theorem grounded_content_orthogonal_to_valence (valence : ℕ → ℝ) (fine present : Bool) :
    let s := counterAfter (if fine then id else fun n => min n 1)
      (if present then some 0 else none) valence
    (s.ExpressesContent ↔ fine = true) ∧ (s.HasStanding ↔ present = true) := by
  dsimp only
  constructor
  · cases fine with
    | true =>
      simp only [ite_true, iff_true]
      exact (report_resolution_changes_content_recovery
        (toneAfter (if present then some 0 else none) valence)).1
    | false =>
      simp only [Bool.false_eq_true, ite_false, iff_false]
      intro hc
      have hsame := (Subject.expressesContent_iff _).mp hc [1] [2] rfl 1
      exact (by decide : (1 : ℕ) ≠ 2) (hsame.mp rfl)
  · cases present with
    | true =>
      simp only [ite_true, iff_true]
      exact (counterAfter_spec _ (some 0) valence).2.mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, iff_false]
      rw [(counterAfter_spec _ none valence).2]
      decide

/-- Explicit existential witness inhabiting all four cells of
`(ExpressesContent × HasStanding)` inside `Subject ℕ ℕ Bool ℕ ℕ`. -/
theorem four_cells_content_and_standing_inhabited (valence : ℕ → ℝ) :
    (∃ s : Subject ℕ ℕ Bool ℕ ℕ, s.ExpressesContent ∧ s.HasStanding) ∧
    (∃ s : Subject ℕ ℕ Bool ℕ ℕ, s.ExpressesContent ∧ ¬ s.HasStanding) ∧
    (∃ s : Subject ℕ ℕ Bool ℕ ℕ, ¬ s.ExpressesContent ∧ s.HasStanding) ∧
    (∃ s : Subject ℕ ℕ Bool ℕ ℕ, ¬ s.ExpressesContent ∧ ¬ s.HasStanding) := by
  have hTT := grounded_content_orthogonal_to_valence valence true true
  have hTF := grounded_content_orthogonal_to_valence valence true false
  have hFT := grounded_content_orthogonal_to_valence valence false true
  have hFF := grounded_content_orthogonal_to_valence valence false false
  exact ⟨⟨_, hTT.1.mpr rfl, hTT.2.mpr rfl⟩,
    ⟨_, hTF.1.mpr rfl, fun h => Bool.noConfusion (hTF.2.mp h)⟩,
    ⟨_, fun h => Bool.noConfusion (hFT.1.mp h), hFT.2.mpr rfl⟩,
    ⟨_, fun h => Bool.noConfusion (hFF.1.mp h), fun h => Bool.noConfusion (hFF.2.mp h)⟩⟩

/-- **P3c (Present-Tense Felt Tone Requires Both Onset Fact and Clock):**
Driven one tick per moment, `counterAfter id (some onset) valence` has a public
report that acts as an exact `KnowsNow` clock identical across all onsets. Yet
"is a felt tone present now?" (`onset ≤ t`) cannot factor through the clock
alone and cannot factor through the onset fact alone, while the pair
`(onset, clock)` determines it exactly. -/
theorem present_tone_needs_onset_and_clock (valence : ℕ → ℝ) :
    let subj := fun onset : ℕ => counterAfter id (some onset) valence
    let tick := fun t : ℕ => List.replicate t 1
    let felt := fun onset t =>
      ((subj onset).qualia ((subj onset).machine.state (tick t))).isSome
    KnowsNow (fun t => ((subj 0).machine.profile (tick t)).2) ∧
    (∀ o o', (subj o).machine.profile = (subj o').machine.profile) ∧
    (¬ ∃ g : ℕ → Bool, ∀ o t, g (((subj o).machine.profile (tick t)).2) = felt o t) ∧
    (¬ ∃ f : ℕ → Bool, ∀ o t, f o = felt o t) ∧
    (∃ k : ℕ × ℕ → Bool, ∀ o t, k (o, ((subj o).machine.profile (tick t)).2) = felt o t) := by
  intro subj tick felt
  have hstate (o t : ℕ) : (subj o).machine.state (tick t) = t := by
    change (List.replicate t 1).foldl (· + ·) 0 = t
    rw [foldl_add_replicate_one, Nat.zero_add]
  have hclock (o t : ℕ) : ((subj o).machine.profile (tick t)).2 = t := hstate o t
  have hfelt (o t : ℕ) : felt o t = decide (o ≤ t) := by
    change (toneAfter (some o) valence ((subj o).machine.state (tick t))).isSome = decide (o ≤ t)
    rw [hstate o t]
    by_cases hlt : t < o
    · have hnot : ¬ o ≤ t := Nat.not_le_of_lt hlt
      simp [toneAfter, hlt, hnot]
    · have hle : o ≤ t := Nat.le_of_not_lt hlt
      simp [toneAfter, hlt, hle]
  refine ⟨⟨id, fun t => hclock 0 t⟩, fun _ _ => rfl, ?_, ?_,
    ⟨fun p => decide (p.1 ≤ p.2), fun o t => by rw [hclock o t, hfelt o t]⟩⟩
  · rintro ⟨g, hg⟩
    have h0 := hg 0 0
    have h1 := hg 1 0
    rw [hclock 0 0, hfelt 0 0] at h0
    rw [hclock 1 0, hfelt 1 0] at h1
    exact Bool.noConfusion (h0.symm.trans h1)
  · rintro ⟨f, hf⟩
    have h0 := hf 1 0
    have h1 := hf 1 1
    rw [hfelt 1 0] at h0
    rw [hfelt 1 1] at h1
    exact Bool.noConfusion (h0.symm.trans h1)

/-- **`KnowsNow` Is Completely Orthogonal to Phenomenal Standing:**
Pairing `some 0` vs. `none` onsets with ticking (`List.replicate t 1`) vs.
idling (`List.replicate t 0`) histories inhabits all four cells of
`(KnowsNow × HasStanding)`. -/
theorem knowsNow_orthogonal_to_standing (valence : ℕ → ℝ) (clocked present : Bool) :
    let s := counterAfter id (if present then some 0 else none) valence
    let hist := fun t : ℕ => List.replicate t (if clocked then 1 else 0)
    (KnowsNow (fun t => (s.machine.profile (hist t)).2) ↔ clocked = true) ∧
    (s.HasStanding ↔ present = true) := by
  dsimp only
  constructor
  · cases clocked with
    | true =>
      simp only [ite_true, iff_true]
      refine ⟨id, fun t => ?_⟩
      change (List.replicate t 1).foldl (· + ·) 0 = t
      rw [foldl_add_replicate_one, Nat.zero_add]
    | false =>
      simp only [Bool.false_eq_true, ite_false, iff_false]
      intro hnow
      have h0 : ((counterAfter id (if present then some 0 else none) valence).machine.profile
          (List.replicate 0 0)).2 = 0 := by
        change (List.replicate 0 0).foldl (· + ·) 0 = 0
        exact foldl_add_replicate_zero 0 0
      have h1 : ((counterAfter id (if present then some 0 else none) valence).machine.profile
          (List.replicate 1 0)).2 = 0 := by
        change (List.replicate 1 0).foldl (· + ·) 0 = 0
        exact foldl_add_replicate_zero 0 1
      exact indexical_states_differ hnow Nat.zero_ne_one (h0.trans h1.symm)
  · cases present with
    | true =>
      simp only [ite_true, iff_true]
      exact (counterAfter_spec _ (some 0) valence).2.mpr rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, iff_false]
      rw [(counterAfter_spec _ none valence).2]
      decide

/-- **Exact Mirror Joint-Factorization Structure (`present_tone` vs. `countdown_needs_both_respects`):**
Instantiating `countdown_needs_both_respects` on integer onset/clock coordinates
places the signed countdown `onset - now` side-by-side with the Boolean present-tone
predicate `onset ≤ now`: in both, the timeless world-fact channel alone fails,
the clock channel alone fails, and the joint pair recovers the indexical verdict. -/
theorem present_tone_mirrors_countdown_joint_factorization (valence : ℕ → ℝ) :
    ((¬ ∃ f : ℤ → ℤ, ∀ o t : ℤ, f o = o - t) ∧
      (¬ ∃ g : ℤ → ℤ, ∀ o t : ℤ, g t = o - t) ∧
      (∃ k : ℤ × ℤ → ℤ, ∀ o t : ℤ, k (o, t) = o - t)) ∧
    (let subj := fun onset : ℕ => counterAfter id (some onset) valence
     let tick := fun t : ℕ => List.replicate t 1
     let felt := fun onset t =>
       ((subj onset).qualia ((subj onset).machine.state (tick t))).isSome
     (¬ ∃ g : ℕ → Bool, ∀ o t, g (((subj o).machine.profile (tick t)).2) = felt o t) ∧
     (¬ ∃ f : ℕ → Bool, ∀ o t, f o = felt o t) ∧
     (∃ k : ℕ × ℕ → Bool, ∀ o t, k (o, ((subj o).machine.profile (tick t)).2) = felt o t)) := by
  have hcount := countdown_needs_both_respects
    (W := ℤ) (DS := ℤ) (HS := ℤ)
    (d := fun o _ => o) (h := fun _ t => t) (day := id)
    (timeless := fun _ _ _ => rfl)
    (readsDay := ⟨id, fun _ _ => rfl⟩)
    (readsNow := ⟨id, fun _ _ => rfl⟩)
    (w₁ := 0) (w₂ := 1) (t₀ := 0) rfl (by decide)
  have htone := present_tone_needs_onset_and_clock valence
  exact ⟨hcount, htone.2.2⟩

end ContentValenceClock

/-! ## Section 4: Bag, String, Syntax Derivation Tree, and Contextuality Separation -/

section CompositionHierarchy

open DDF.DeepReality.MontagueCompositionalLinguistics
open DDF.MindAndLanguage.PredictiveMindAndAttention (Estimate Hierarchy)
open DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism

/-- A role-asymmetric Montague model in which Ada is the unique person, Ben is
the unique astronomer, and love holds only from Ada to Ben. -/
def roleAsymmetryModel : Model Unit ScopeExample.Person where
  refer := fun _ _ => .ada
  noun
    | .person, _, x => x = .ada
    | .astronomer, _, x => x = .ben
  verb
    | .loves, _, x, y => x = .ada ∧ y = .ben
    | .observes, _, _, _ => False
  visible := fun _ _ => True
  accessible := fun _ _ => True

private theorem role_words_perm :
    (["every", "person", "loves", "some", "astronomer"] : List String).Perm
      ["every", "astronomer", "loves", "some", "person"] := by
  apply List.Perm.cons "every"
  have h1 : (["person", "loves", "some", "astronomer"] : List String).Perm
      ["person", "loves", "astronomer", "some"] :=
    List.Perm.cons "person" (List.Perm.cons "loves" (List.Perm.swap "astronomer" "some" []))
  have h2 : (["person", "loves", "astronomer", "some"] : List String).Perm
      ["person", "astronomer", "loves", "some"] :=
    List.Perm.cons "person" (List.Perm.swap "astronomer" "loves" ["some"])
  have h3 : (["person", "astronomer", "loves", "some"] : List String).Perm
      ["astronomer", "person", "loves", "some"] :=
    List.Perm.swap "astronomer" "person" ["loves", "some"]
  have h4 : (["astronomer", "person", "loves", "some"] : List String).Perm
      ["astronomer", "loves", "person", "some"] :=
    List.Perm.cons "astronomer" (List.Perm.swap "loves" "person" ["some"])
  have h5 : (["astronomer", "loves", "person", "some"] : List String).Perm
      ["astronomer", "loves", "some", "person"] :=
    List.Perm.cons "astronomer" (List.Perm.cons "loves" (List.Perm.swap "some" "person" []))
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **No Bag-of-Words Truth Assignment for Role-Sensitive Clauses:**
Permuting the exact same five words flips truth in `roleAsymmetryModel`, so no
multiset (bag-of-words) predicate can match clause truth. -/
theorem no_bag_of_words_truth_assignment :
    ¬ ∃ bagTruth : Multiset String → Prop, ∀ r : Reading,
      bagTruth (r.words : Multiset String) ↔ r.term.eval roleAsymmetryModel () := by
  rintro ⟨bagTruth, hbag⟩
  let r₁ : Reading := ⟨everySome .person .loves .astronomer, .subjectWide⟩
  let r₂ : Reading := ⟨everySome .astronomer .loves .person, .subjectWide⟩
  have hr₁ : r₁.term.eval roleAsymmetryModel () := by
    apply (subjectWide_truth roleAsymmetryModel .person .loves .astronomer ()).mpr
    intro x hx
    exact ⟨.ben, rfl, hx, rfl⟩
  have hr₂ : ¬ r₂.term.eval roleAsymmetryModel () := by
    intro h
    obtain ⟨y, _, hben, _⟩ :=
      (subjectWide_truth roleAsymmetryModel .astronomer .loves .person ()).mp h .ben rfl
    exact ScopeExample.Person.noConfusion hben
  have hmulti : (r₁.words : Multiset String) = (r₂.words : Multiset String) :=
    Quotient.sound role_words_perm
  have hb₁ : bagTruth (r₁.words : Multiset String) := (hbag r₁).mpr hr₁
  rw [hmulti] at hb₁
  exact hr₂ ((hbag r₂).mp hb₁)

/-- **P4 (Strict Four-Step Hierarchy: Bag `<` String `<` Syntax Tree `<` Contextuality):**
1. **Bag-of-words (precision pooling):** `Hierarchy.posterior_eq_of_perm` shows
   hierarchical precision pooling is invariant under arbitrary permutations of its
   leaves (cannot track word order, role, or scope).
2. **Bag `<` Ordered string:** Permuting the exact same five words flips clause
   truth in `roleAsymmetryModel`.
3. **Ordered string `<` Syntax derivation tree:** No surface-string truth
   assignment fits `ScopeExample.model`, yet a hidden-variable completion
   (`Λ := Reading`) resolves every derivation with exact fidelity.
4. **Syntax derivation tree `<` Quantum Kochen-Specker contextuality:** No
   hidden-variable space `Λ` of any type can realize `squareTarget`, and the
   uniform classical agreement is strictly capped at `5 / 6` (and remains capped
   at `5 / 6` under any randomized hidden-variable law). -/
theorem bag_string_tree_and_contextuality_separation :
    (∀ h k : Hierarchy, h.readings.Perm k.readings → h.posterior = k.posterior) ∧
    (∃ (M : Model Unit ScopeExample.Person) (r₁ r₂ : Reading),
        r₁.words.Perm r₂.words ∧ r₁.words ≠ r₂.words ∧
        r₁.term.eval M () ∧ ¬ r₂.term.eval M ()) ∧
    (¬ ∃ truth : List String → Prop, ∀ r : Reading,
        truth r.words = r.term.eval ScopeExample.model ()) ∧
    (∃ (Λ : Type) (surface : Λ → List String) (truth : Λ → Prop), ∀ r : Reading,
        ∃ l, surface l = r.words ∧ (truth l ↔ r.term.eval ScopeExample.model ())) ∧
    (∀ (Λ : Type) (v : Λ → SquareAssignment) (l : Λ), squareProfile (v l) ≠ squareTarget) ∧
    IsGreatest (Set.range fun v =>
      agreement (fun _ => 1 / 6) (squareProfile v) squareTarget) (5 / 6) := by
  let r₁ : Reading := ⟨everySome .person .loves .astronomer, .subjectWide⟩
  let r₂ : Reading := ⟨everySome .astronomer .loves .person, .subjectWide⟩
  have hr₁ : r₁.term.eval roleAsymmetryModel () := by
    apply (subjectWide_truth roleAsymmetryModel .person .loves .astronomer ()).mpr
    intro x hx
    exact ⟨.ben, rfl, hx, rfl⟩
  have hr₂ : ¬ r₂.term.eval roleAsymmetryModel () := by
    intro h
    obtain ⟨y, _, hben, _⟩ :=
      (subjectWide_truth roleAsymmetryModel .astronomer .loves .person ()).mp h .ben rfl
    exact ScopeExample.Person.noConfusion hben
  refine ⟨fun _ _ hp => Hierarchy.posterior_eq_of_perm hp,
    ⟨roleAsymmetryModel, r₁, r₂, role_words_perm, by decide, hr₁, hr₂⟩,
    ScopeExample.no_surface_truth_assignment,
    ⟨Reading, Reading.words, fun r => r.term.eval ScopeExample.model (),
      fun r => ⟨r, rfl, Iff.rfl⟩⟩,
    fun _ v l h => no_noncontextual_magic_square ⟨v l, h⟩,
    square_uniform_optimum⟩

end CompositionHierarchy

/-! ## Section 5: Tightened Claassen/Bodien Thresholds and Hubinger Prior Shift -/

section PrecautionaryThresholds

open DDF.Kernel.EmpiricalCalibrationFoundations (boundPoint)
open DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds
open DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer (claassenLoss)
open DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
  (claassen_bodien_joint_precautionary_regime)

/-- **Sharp Claassen and Bodien Precautionary Threshold Refinement:**
Disentangles the three distinct rational break-even thresholds previously
grouped under `L > 7` in `claassen_bodien_joint_precautionary_regime`:
1. Strict ordering `69217 / 66171 < 20 / 19 < 6 < 7`.
2. On Claassen's 100-patient cohort, `claassenLoss L` charges unit continuation
   cost to all `84` EEG-negative patients (including the `12` who recover), so
   universal continuation strictly beats every other policy iff `7 < L`.
3. Under `expectedStandingLoss L 1 (12 / 84)`, continuation charges `0` on the
   `12` recoveries and `1` only on the `72` non-recoveries, so precautionary
   continuation strictly wins iff `6 < L` (a sharp unit shift of `(84 - 72) / 12 = 1`).
4. At `L = 13 / 2 ∈ (6, 7)`, `expectedStandingLoss` at `12 / 84` already
   mandates continuation while `claassenLoss` still strictly prefers EEG-gated
   selection `id` (`94 < 100`).
5. Across Bodien's entire `0 ≤ f_N ≤ 1 / 20` admissible region (`s_CMD ≤ s_N`),
   the sharp threshold for universal strict precautionary optimality is exact
   `69217 / 66171 < L` (strictly tighter than Bodien's `20 / 19` sufficient
   condition and far below Claassen's `7`). -/
theorem claassen_bodien_sharp_threshold_refinement :
    let p_obs : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response"
    let s_N : ℝ :=
      boundPoint "SRC.EMPX.BODIEN.CMD.2024" "task_response_rate_observable_command_response"
    ((69217 / 66171 : ℚ) < 20 / 19 ∧ (20 / 19 : ℚ) < 6 ∧ (6 : ℚ) < 7) ∧
    (∀ L : ℚ,
      (∀ r : Bool → Bool, r ≠ (fun _ => true) →
        claassenLoss L (fun _ => true) < claassenLoss L r) ↔ 7 < L) ∧
    (∀ L : ℚ,
      (expectedStandingLoss (L : ℝ) 1 (12 / 84) true <
        expectedStandingLoss (L : ℝ) 1 (12 / 84) false) ↔ 6 < L) ∧
    (expectedStandingLoss ((13 / 2 : ℚ) : ℝ) 1 (12 / 84) true <
        expectedStandingLoss ((13 / 2 : ℚ) : ℝ) 1 (12 / 84) false ∧
      claassenLoss (13 / 2) id = 94 ∧
      claassenLoss (13 / 2) (fun _ => true) = 100 ∧
      claassenLoss (13 / 2) id < claassenLoss (13 / 2) (fun _ => true)) ∧
    (∀ L : ℚ, 0 < L →
      ((∀ q s_CMD f_N : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ s_CMD → s_CMD ≤ s_N →
          0 ≤ f_N → f_N ≤ 1 / 20 → p_obs = q * s_CMD + (1 - q) * f_N →
          let r_00 := doubleNegativePosterior q s_CMD p_obs
          expectedStandingLoss (L : ℝ) 1 r_00 true <
            expectedStandingLoss (L : ℝ) 1 r_00 false) ↔
        (69217 / 66171 : ℚ) < L)) ∧
    (type_of% claassen_bodien_joint_precautionary_regime) := by
  dsimp only
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_,
    claassen_bodien_joint_precautionary_regime⟩
  · intro L
    constructor
    · intro hstrict
      have hid : (id : Bool → Bool) ≠ (fun _ => true) := fun h =>
        Bool.noConfusion (congrFun h false)
      have hlt := hstrict id hid
      unfold claassenLoss at hlt
      simp only [id_eq, ite_true, Bool.false_eq_true, ite_false] at hlt
      linarith
    · intro hL r hne
      unfold claassenLoss
      cases h1 : r true <;> cases h2 : r false
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        linarith
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        linarith
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        linarith
      · exfalso
        apply hne
        funext b
        cases b <;> assumption
  · intro L
    rw [precautionary_strictly_better_iff]
    constructor
    · intro h
      have hR : (6 : ℝ) < (L : ℝ) := by linarith
      exact_mod_cast hR
    · intro h
      have hR : (6 : ℝ) < (L : ℝ) := by exact_mod_cast h
      linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [precautionary_strictly_better_iff]
      norm_num
    · norm_num [claassenLoss]
    · norm_num [claassenLoss]
    · norm_num [claassenLoss]
  · intro L hLpos
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
    have hBod := bodien2024_calibrated_double_negative_floor
    dsimp only at hBod
    have hp_val :
        (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response" : ℝ) =
          60 / 241 := hBod.1
    have hs_val :
        (boundPoint "SRC.EMPX.BODIEN.CMD.2024"
          "task_response_rate_observable_command_response" : ℝ) = 43 / 112 := hBod.2.1
    constructor
    · intro hall
      obtain ⟨q, s_CMD, hq0, hq1, hs0, hdom, _, hp_eq, _, hr_eq⟩ :=
        deattenuation_bounds_sharp (p_obs := 60 / 241) (s_N := 43 / 112) (f_N := 1 / 20)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hspec := hall q s_CMD (1 / 20) hq0 hq1 hs0 (hs_val ▸ hdom)
        (by norm_num) le_rfl (hp_val ▸ hp_eq)
      rw [hp_val, hr_eq] at hspec
      have hfloor : doubleNegativeLowerBound (60 / 241) (43 / 112) (1 / 20) =
          (66171 / 135388 : ℝ) := by
        unfold doubleNegativeLowerBound
        norm_num
      rw [hfloor, precautionary_strictly_better_iff] at hspec
      have hR : ((69217 / 66171 : ℚ) : ℝ) < (L : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    · intro hL q s_CMD f_N hq0 hq1 hs0 hdom hf0 hf5 hp_obs
      have hLR : ((69217 / 66171 : ℚ) : ℝ) < (L : ℝ) := by exact_mod_cast hL
      push_cast at hLR
      have hfloor :
          (66171 / 135388 : ℝ) ≤
            doubleNegativePosterior q s_CMD
              (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response") :=
        (hBod.2.2.2 q s_CMD f_N hq0 hq1 hs0 hdom hf0 hf5 hp_obs).2.2.1
      rw [precautionary_strictly_better_iff]
      have h1 : (1 : ℝ) * (1 - doubleNegativePosterior q s_CMD
          (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response")) ≤
          69217 / 135388 := by linarith
      have h2 : (69217 / 135388 : ℝ) < (L : ℝ) * (66171 / 135388) := by nlinarith
      have h3 : (L : ℝ) * (66171 / 135388) ≤ (L : ℝ) * doubleNegativePosterior q s_CMD
          (boundPoint "SRC.EMPX.BODIEN.CMD.2024" "cmd_rate_no_observable_command_response") :=
        mul_le_mul_of_nonneg_left hfloor hLposR.le
      exact h1.trans_lt (h2.trans_le h3)

/-- **Hubinger Behavioral Mimicry Prior-Threshold Shift (Contrast With Clinical Floor):**
1. Under a perfect behavioral pass (`s_B = 1`) with mimicry rate `α > 0` and
   loss ratio `L > 0`, precautionary standing strictly wins iff `α / (α + L) < π`.
2. At Hubinger's persistence rate `α = 99 / 100` and `L = 7`, a perfect
   behavioral pass moves the required prior only from `1 / 8` to `99 / 799`, an
   exact shift of `7 / 6392` (`< 2 / 1000`).
3. Whenever `s_B < α`, passing the behavioral probe strictly lowers the
   posterior below the prior `π`. -/
theorem hubinger_mimicry_prior_threshold_shift :
    (∀ π α L : ℝ, 0 < π → π < 1 → 0 < α → 0 < L →
      (expectedStandingLoss L 1 (aiPositivePosterior π 1 α) true <
          expectedStandingLoss L 1 (aiPositivePosterior π 1 α) false ↔
        α / (α + L) < π)) ∧
    ((1 / (1 + 7) : ℚ) = 1 / 8 ∧
      ((99 / 100) / ((99 / 100) + 7) : ℚ) = 99 / 799 ∧
      (1 / 8 - 99 / 799 : ℚ) = 7 / 6392 ∧
      (7 / 6392 : ℚ) < 2 / 1000) ∧
    (∀ π s_B α : ℝ, 0 < π → π < 1 → 0 ≤ s_B → s_B < α →
      aiPositivePosterior π s_B α < π) := by
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · intro π α L hπ0 hπ1 hα hL
    rw [precautionary_strictly_better_iff]
    unfold aiPositivePosterior
    have hden : 0 < π * 1 + (1 - π) * α := by nlinarith
    have hsum : 0 < α + L := by linarith
    rw [mul_one, one_mul, div_lt_iff₀ hsum]
    have hsub : 1 - π / (π + (1 - π) * α) = ((1 - π) * α) / (π + (1 - π) * α) := by
      field_simp [hden.ne']
      ring
    rw [hsub, mul_div_assoc', div_lt_div_iff_of_pos_right (by linarith : 0 < π + (1 - π) * α)]
    constructor <;> intro h <;> nlinarith
  · intro π s_B α hπ0 hπ1 hs0 hlt
    unfold aiPositivePosterior
    have hden : 0 < π * s_B + (1 - π) * α := by nlinarith
    rw [div_lt_iff₀ hden]
    have hdiff : 0 < π * (1 - π) * (α - s_B) :=
      mul_pos (mul_pos hπ0 (sub_pos.mpr hπ1)) (sub_pos.mpr hlt)
    linarith

end PrecautionaryThresholds

/-! ## Section 6: Verified Cross-Layer Transfers and Master Theorem -/

/-- Helper constructor resolving both theorem names at registration time. -/
private def w6MindTransfer (suffix : String) (source target : CanonicalNode)
    (law result : Lean.Name) (kind : TransferKind) (excluded : List String)
    (effect alternatives regime : String) : ConstraintTransfer :=
  { bridgeId := "XFER.W6MIND." ++ suffix
    sourceNode := source
    targetNode := target
    sourceLawName := law.toString
    targetConsequenceName := result.toString
    kind := kind
    eliminates := excluded
    pricesOrShapes := effect
    leavesOpen := alternatives
    regime := regime }

/-- Six verified cross-layer constraint transfers prefixed `"XFER.W6MIND.*"`
covering all four `TransferKind` modes. -/
def wave6MindSemanticsTransfers : List ConstraintTransfer :=
  [ w6MindTransfer "SELF" .r1_disposition .r9_ultimateTelos
      ``DDF.DeepReality.MontagueCompositionalLinguistics.knowledge_substitution_iff
      ``self_locating_transparent_iff_singleton_fiber .shapes
      ["Treating first-person self-location, present-tense KnowsNow, and post-gap qualitative return uniqueness as unrelated conditions"]
      "Under observational accessibility, epistemic transparency of id against rigid x is equivalent to a singleton observation fiber, identifying timeless ¬ KnowsNow with exact Frege opacity."
      "Which of the three post-gap continuity escapes obtains, and whether divine eternity is timeless or successive."
      "Montague intensional models with observation-fiber accessibility across moments and renewed bodies."
  , w6MindTransfer "ANCHOR" .r2_causalRole .r6_organismicGoal
      ``DDF.MindAndLanguage.SemanticsReferenceAndTruth.truth_transport
      ``reference_from_theory_and_anchors_iff .prices
      ["Recovering reference from a complete first-order theory with more than one unanchored domain object"]
      "Domain-permutation invariance of complete theory leaves every unanchored pair indistinguishable, fixing the sharp grounding budget at Kᶜ.Subsingleton."
      "Direct external grounding probes anchored to all but at most one object in the domain."
      "First-order interpretations on any nonempty domain paired with anchor probes and complete sentence theories."
  , w6MindTransfer "VALENCE" .r6_organismicGoal .r7_consciousWelfare
      ``DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality.report_resolution_changes_content_recovery
      ``grounded_content_orthogonal_to_valence .leavesOpen
      ["Inferring phenomenal moral standing from grounded intentional content and full behavioral profiles"]
      "Monitor resolution and phenomenal tone vary independently inside one carrier type, inhabiting all four cells of ExpressesContent and HasStanding."
      "Extra calibrated channels that directly track felt valence rather than behavior or propositional content alone."
      "Interactive counter subjects with selectable readout resolution and optional valence onset."
  , w6MindTransfer "CLOCK" .r2_causalRole .r7_consciousWelfare
      ``DDF.UnifiedReality.MetaphysicsAndTheology.RelativityEternityIncarnationAndRivals.countdown_needs_both_respects
      ``present_tone_mirrors_countdown_joint_factorization .shapes
      ["Reading present-tense felt tone from a public clock alone or an onset fact alone, or equating KnowsNow with experience"]
      "Present-tense tone onset ≤ t mirrors the joint factorization of countdowns day - t, while ticking and idling counters inhabit all four cells of KnowsNow and HasStanding."
      "Joint observation of both the onset state and the temporal clock coordinate."
      "Tick-driven and idling counter subjects under presence-based direct standing claims."
  , w6MindTransfer "CONTEXT" .informationalQuantumSubstrate .r6_organismicGoal
      ``DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism.no_noncontextual_magic_square
      ``bag_string_tree_and_contextuality_separation .forbids
      ["Conflating bag-of-words pooling, role order, or hidden-variable-solvable scope ambiguity with quantum Kochen-Specker contextuality"]
      "Precision pooling is permutation-invariant, word permutation flips role truth, syntax readings supply a hidden variable for scope, whereas magic-square parity forbids every hidden variable and caps uniform agreement at 5 / 6."
      "Context-dependent quantum assignments and syntax-tree derivations for natural language."
      "Hierarchical Gaussian pooling, Montague transitive clauses, and the two-qubit Mermin-Peres magic square."
  , w6MindTransfer "THRESHOLD" .r4_regulatoryTarget .r8_moralObligation
      ``DDF.FrontierDiscovery.BodienCovertConsciousnessDiagnosticBounds.bodien2024_calibrated_double_negative_floor
      ``claassen_bodien_sharp_threshold_refinement .prices
      ["Conflating the Claassen cohort threshold L > 7 with the standingLoss 12 / 84 cutoff L > 6, Bodien's sharp 69217 / 66171 floor, or Hubinger AI mimicry priors"]
      "Exact rational analysis separates 69217 / 66171 < 20 / 19 < 6 < 7 across loss conventions and shows Hubinger 99 / 100 mimicry shifts the L = 7 prior cutoff by only 7 / 6392."
      "Separate ethical valuation of clinical false-negative ratios and non-behavioral channels for artificial systems."
      "Exact rational loss inequalities on Claassen, Bodien 5% FPR, and Hubinger behavioral-probe regimes."
  ]

theorem wave6MindSemanticsTransfers_verified :
    (wave6MindSemanticsTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave6MindSemanticsTransfers.length = 6 ∧
    wave6MindSemanticsTransfers.map ConstraintTransfer.bridgeId =
      ["SELF", "ANCHOR", "VALENCE", "CLOCK", "CONTEXT", "THRESHOLD"].map ("XFER.W6MIND." ++ ·) ∧
    ∀ k : TransferKind, (wave6MindSemanticsTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

/-- **Master Theorem (Mind, Semantics, Indexical Binding, and Contextuality Frontier):**
Packages all four cross-layer syntheses, the tightened Claassen/Bodien
threshold refinement and Hubinger prior-shift separation, and the six verified
`XFER.W6MIND.*` constraint transfers. -/
theorem wave6_mind_semantics_and_contextuality_master :
    (type_of% (@self_locating_transparent_iff_singleton_fiber.{0, 0})) ∧
    (type_of% (@knowsNow_iff_now_transparent.{0, 0})) ∧
    (type_of% (@multiInstantiable_iff_self_opaque_everywhere.{0, 0})) ∧
    (type_of% (@timeless_now_opacity_is_frege_opacity.{0, 0, 0, 0})) ∧
    (type_of% (@embodied_gap_escape_ii_self_transparency_classification.{0, 0, 0, 0})) ∧
    (type_of% (@reference_from_theory_and_anchors_iff.{0})) ∧
    (type_of% (@grounding_budget_probe_and_singleton_equivalence.{0})) ∧
    (type_of% grounding_budget_fin3_and_bool_witnesses) ∧
    (type_of% no_standing_judge_from_profile_and_content) ∧
    (type_of% grounded_content_orthogonal_to_valence) ∧
    (type_of% four_cells_content_and_standing_inhabited) ∧
    (type_of% present_tone_needs_onset_and_clock) ∧
    (type_of% knowsNow_orthogonal_to_standing) ∧
    (type_of% present_tone_mirrors_countdown_joint_factorization) ∧
    (type_of% no_bag_of_words_truth_assignment) ∧
    (type_of% bag_string_tree_and_contextuality_separation) ∧
    (type_of% claassen_bodien_sharp_threshold_refinement) ∧
    (type_of% hubinger_mimicry_prior_threshold_shift) ∧
    (type_of% wave6MindSemanticsTransfers_verified) :=
  ⟨@self_locating_transparent_iff_singleton_fiber.{0, 0},
    @knowsNow_iff_now_transparent.{0, 0},
    @multiInstantiable_iff_self_opaque_everywhere.{0, 0},
    @timeless_now_opacity_is_frege_opacity.{0, 0, 0, 0},
    @embodied_gap_escape_ii_self_transparency_classification.{0, 0, 0, 0},
    @reference_from_theory_and_anchors_iff.{0},
    @grounding_budget_probe_and_singleton_equivalence.{0},
    grounding_budget_fin3_and_bool_witnesses,
    no_standing_judge_from_profile_and_content,
    grounded_content_orthogonal_to_valence,
    four_cells_content_and_standing_inhabited,
    present_tone_needs_onset_and_clock,
    knowsNow_orthogonal_to_standing,
    present_tone_mirrors_countdown_joint_factorization,
    no_bag_of_words_truth_assignment,
    bag_string_tree_and_contextuality_separation,
    claassen_bodien_sharp_threshold_refinement,
    hubinger_mimicry_prior_threshold_shift,
    wave6MindSemanticsTransfers_verified⟩

end

end DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checkedMaster := false
  for (name, info) in (← getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      if name == ``DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality.wave6_mind_semantics_and_contextuality_master then
        checkedMaster := true
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
  unless checkedMaster do
    throwError "The master theorem was missing from the dependency check"
