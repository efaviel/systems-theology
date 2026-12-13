/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance
import DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning
import DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands
import DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
import DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee
import Mathlib.Probability.UniformOn
import Mathlib.Probability.Distributions.Bernoulli
import DDF.Reality.SilhouetteIdentifiability
import DDF.Rivals.SimulationAndComputationalism

/-!
# Anti-Capture Verification, Channel Opacity, and Audit Probe Budgets

Within **systems theology**, this module unifies channel
opacity, Rice-style host undecidability, zero-knowledge/Ville stopping boundaries under
restarts, calibrated probe budgets, concordant archive ceilings, and flagged-precision
dashboard mirages.

## For Mathematical & Formal-Methods Researchers

- **Escape Trichotomy & Zero-TV Blind Bayes Floor:** Proves `escape_trichotomy` and
  `zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor`: whenever two latent states
  induce equal output distributions (`channelTV = 0`), every randomized test achieves zero
  power advantage and the optimal Bayes risk collapses to `min π (1 - π)`, instantiated across
  four coupled domains (`four_domain_channel_opacity`).
- **Host Complexity & Valence Undecidability:** Proves via faithful host simulation
  (`hostReports_iff`) and diagonal/Rice obstructions that nontrivial extensional valence
  properties and high Kolmogorov-complexity output predicates are undecidable by any total
  computable judge (`host_complexity_and_valence_undecidable`), orthogonal to fiber blindness
  and ZK statement axes.
- **ZK/Ville Restart Reversal, KL Probe Budgets, Concordance Ceilings, and Precision Fibers:**
  Establishes first certifiable ZK-vs-DP rounds (`zk_ville_dp_first_certifiable_round`), proves
  that unrestricted independent restarts reverse the single-run soundness gain
  (`restart_reverses_zk_dp_separation`), prices `95%` docket-distance gain at calibrated
  probe budgets (`verified_premise_docket_gain_iff_probe_budget`, `iid_probe_docket_budget`),
  bounds concordant archive posterior odds (`concordant_archive_payment_and_docket_distance`),
  and exposes unchallenged-share ambiguity in aggregate precision dashboards
  (`flagged_only_precision_free`). Certified with 6 `ConstraintTransfer` entries, a master
  synthesis theorem, and zero custom axioms.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Enforces Rules 6, 7, and 9 of systems theology: audits and
  dashboards are vulnerable to silent opacity, restart gaming, correlated concordance
  inflation, and unchallenged-share mirages unless probe budgets, independence assumptions,
  and stopping rules are explicitly priced and verified.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, the discipline of refusing
  inflated or unexamined audit claims and insisting on honest, multi-witness verification
  resonates with Proverbs 27:17 (mutual peer sharpening), Luke 16:10-12 (faithful stewardship
  of accounts), Deuteronomy 17:14-20 and 1 Samuel 8:10-18 (structural checks against capture),
  and Leviticus 25 (periodic structural reset resisting opaque accumulation).
- **Epistemic Boundary:** The Lean kernel verifies exact statistical, computability, and
  decision-theoretic bounds on finite and host-simulated models; determining whether any
  deployed real-world institution satisfies the independent-probe assumptions remains an
  empirical audit responsibility.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity

open DDF.FrontierDiscovery DDF.Reality.TypedBridgeConstitution
open scoped BigOperators Topology
open Finset Filter MeasureTheory
open BayesianPersuasionKamenicaGentzkow

noncomputable section

theorem escape_trichotomy {S O T O' T' : Type*} (obs : S → O) (target : S → T)
    {x y : S} (_same : obs x = obs y) (_split : target x ≠ target y)
    (D : Set S) (obs' : S → O') (q : T → T')
    (factor : ∃ f : O' → T', ∀ z ∈ D, f (obs' z) = q (target z)) :
    x ∉ D ∨ y ∉ D ∨ obs' x ≠ obs' y ∨ q (target x) = q (target y) := by
  obtain ⟨f, hf⟩ := factor
  by_contra! h
  exact h.2.2.2 ((hf x h.1).symm.trans ((congrArg f h.2.2.1).trans (hf y h.2.1)))

def channelTV {Y : Type*} [Fintype Y] (P Q : Row Y) : ℝ :=
  (∑ y, |P.mass y - Q.mass y|) / 2

def testRate {Y : Type*} [Fintype Y] (P : Row Y) (test : Y → Belief) : ℝ :=
  ∑ y, P.mass y * (test y).val

/-- For equal output laws a randomized decision has the same positive rate under both
hypotheses. The cheaper constant decision attains the resulting risk floor. -/
theorem zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor
    {S Y : Type*} [Fintype Y] (K : S → Row Y) {x y : S}
    (zeroTV : channelTV (K x) (K y) = 0) (π : Belief) :
    (∀ test : Y → Belief, testRate (K x) test - testRate (K y) test = 0) ∧
    IsLeast (Set.range fun test : Y → Belief =>
      π.val * (1 - testRate (K x) test) + (1 - π.val) * testRate (K y) test)
      (min π.val (1 - π.val)) := by
  have total : ∑ i, |(K x).mass i - (K y).mass i| = 0 := by
    unfold channelTV at zeroTV
    linarith
  have same i : (K x).mass i = (K y).mass i := by
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp total i (mem_univ _)))
  have eqr (t : Y → Belief) : testRate (K x) t = testRate (K y) t := by simp [testRate, same]
  refine ⟨fun t => sub_eq_zero.mpr (eqr t), ?_, ?_⟩
  · by_cases h : π.val ≤ 1 - π.val
    · exact ⟨fun _ => ⟨0, by simp⟩, by simp [testRate, min_eq_left h]⟩
    · exact ⟨fun _ => ⟨1, by simp⟩, by simp [testRate, Row.total, min_eq_right (le_of_not_ge h)]⟩
  · rintro _ ⟨t, rfl⟩
    dsimp only
    rw [eqr]
    have h₀ : 0 ≤ testRate (K y) t :=
      sum_nonneg fun i _ => mul_nonneg ((K y).nonneg i) (t i).property.1
    have h₁ : testRate (K y) t ≤ 1 := (K y).total ▸
      sum_le_sum fun i _ => mul_le_of_le_one_right ((K y).nonneg i) (t i).property.2
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_left π.val (1 - π.val)) (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_right (min_le_right π.val (1 - π.val)) h₀]

section Hosted

open DDF.Rivals.SimulationAndComputationalism
open AlgorithmicInformationKolmogorovIncompressibility (Word K IsUniversal)
open DDF.UnifiedReality.MindBioAndFormation.InformationControlEvolutionAndLearning UniversalDiagonalCantorTarskiRiceGodel

variable {H : Type*} {speed : ℕ} (host : Machine H Command (Option ℕ))
    (a : Implementation (processor speed) host)

def hostReports (c : Program) (x y : ℕ) : Prop :=
  ∃ h : H, a.decode h = ⟨c, x, 0⟩ ∧
    ∃ ticks, y ∈ host.read (host.run h (List.replicate ticks .tick))

theorem hostReports_iff (hs : 0 < speed) (c : Program) (x y : ℕ) :
    hostReports host a c x y ↔ y ∈ c.eval x := by
  rw [← eventually_reports_iff hs]
  constructor
  · rintro ⟨h, hh, k, hk⟩
    exact ⟨k, by simpa only [a.responses_agree, hh, clockOutput] using hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨h, hh⟩ := a.onto ⟨c, x, 0⟩
    exact ⟨h, hh, k, by simpa only [a.responses_agree, hh, clockOutput] using hk⟩

def HostOutputsHighComplexity (U : AlgorithmicInformationKolmogorovIncompressibility.Machine)
    (n : ℕ) (c : Program) : Prop :=
  ∃ w : Word, hostReports host a c 0 (Encodable.encode w) ∧ (n : ℕ∞) ≤ K U w

/-- A valence bridge acts on the partial function whose graph is realized on the host. -/
def hostedSemanticBridge (V : Set (ℕ →. ℕ)) (c : Program) : Prop :=
  ∃ f ∈ V, ∀ x y, y ∈ f x ↔ hostReports host a c x y

theorem host_complexity_and_valence_undecidable (hs : 0 < speed)
    {U : AlgorithmicInformationKolmogorovIncompressibility.Machine} (hU : IsUniversal U)
    {n : ℕ} (hn : (K U []).toNat < n) :
    (∀ c, HostOutputsHighComplexity host a U n c ↔ c.eval ∈ highComplexityOutput U n) ∧
    ¬ ComputablePred (HostOutputsHighComplexity host a U n) ∧
    ∀ (V : Set (ℕ →. ℕ)) (yes no : Program), yes.eval ∈ V → no.eval ∉ V →
      ¬ ComputablePred (hostedSemanticBridge host a V) := by
  have eqv c : HostOutputsHighComplexity host a U n c ↔ c.eval ∈ highComplexityOutput U n := by
    simp only [HostOutputsHighComplexity, highComplexityOutput, Set.mem_ofPred_eq,
      Part.eq_some_iff, hostReports_iff host a hs]
  refine ⟨eqv, ?_, ?_⟩
  · rw [show HostOutputsHighComplexity host a U n = _ from funext fun c => propext (eqv c)]
    exact highComplexityOutput_undecidable hU hn
  · intro V yes no hy hn'
    have extn : hostedSemanticBridge host a V = fun c => c.eval ∈ V := by
      funext c
      apply propext
      constructor
      · rintro ⟨f, hf, h⟩
        have he : f = c.eval := funext fun x => Part.ext fun y =>
          (h x y).trans (hostReports_iff host a hs c x y)
        exact he ▸ hf
      · exact fun hc => ⟨c.eval, hc, fun x y => (hostReports_iff host a hs c x y).symm⟩
    rw [extn]
    exact rice V hy hn'

end Hosted

open DDF.DeepReality.ZeroKnowledgeAndInteractiveProofs
open DDF.UnifiedReality.JusticeAndInstitutions.ZeroKnowledgePersuasionAndGovernance

theorem fiber_blindness_orthogonal_to_rice_and_zk_statement_axis :
    (∃ judge : Nat.Partrec.Code → Prop, ∀ c, judge (id c) ↔ c.eval 0 = Part.some 0) ∧
    ¬ ComputablePred (fun c : Nat.Partrec.Code => c.eval 0 = Part.some 0) ∧
    (type_of% identification_zk_hygiene_and_dp_boundary) :=
  ⟨⟨fun c => c.eval 0 = Part.some 0, fun _ => Iff.rfl⟩,
    UniversalDiagonalCantorTarskiRiceGodel.returnsZeroAtZero_undecidable,
    identification_zk_hygiene_and_dp_boundary⟩

private theorem pow_le_budget {p α : ℝ} (hp : 0 < p) (ha : 0 < α) (k : ℕ) :
    p ^ k ≤ α ↔ Real.log (1 / α) ≤ k * (-Real.log p) := by
  rw [← Real.log_le_log_iff (pow_pos hp k) ha, Real.log_pow, one_div, Real.log_inv]
  constructor <;> intro h <;> linarith

theorem zk_ville_dp_first_certifiable_round {ε s α : ℝ} (hε : 0 < ε) (he : ε < 1)
    (hs : 1 ≤ s) (ha : 0 < α) (_ha₁ : α < 1) (k : ℕ) :
    let d := -Real.log ε
    (ε ^ k < 1 / (1 + s) ∧ ε ^ k ≤ α) ↔
      max (⌊Real.log (1 + s) / d⌋₊ + 1) ⌈Real.log (1 / α) / d⌉₊ ≤ k := by
  dsimp only
  have hd := neg_pos.mpr (Real.log_neg hε he)
  have hs' : 0 < 1 + s := by linarith
  rw [max_le_iff, Nat.add_one_le_iff, Nat.floor_lt (div_nonneg (Real.log_nonneg (by linarith)) hd.le),
    Nat.ceil_le, div_lt_iff₀ hd, div_le_iff₀ hd, ← pow_le_budget hε ha k,
    ← Real.log_lt_log_iff (pow_pos hε k) (one_div_pos.mpr hs'), Real.log_pow,
    one_div, Real.log_inv]
  constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by linarith, h'⟩

theorem four_rounds_hit_ville_five_first_beat_dp (k : ℕ) :
    ((1 / 2 : ℝ) ^ k ≤ 1 / 16 ↔ 4 ≤ k) ∧
    ((1 / 2 : ℝ) ^ k < 1 / (1 + 15) ↔ 5 ≤ k) := by
  have h := pow_right_strictAnti₀ (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have eq4 : (1 / 2 : ℝ) ^ 4 = 1 / 16 := by norm_num
  constructor
  · rw [← eq4, h.le_iff_ge]
  · norm_num only [show (1 : ℝ) + 15 = 16 by norm_num]
    rw [← eq4, h.lt_iff_gt]
    omega

/-- Independent attempts with per-attempt pass probability exactly ε^k. -/
theorem restart_reverses_zk_dp_separation {ε s : ℝ} (hε : 0 < ε) (he : ε < 1)
    (hs : 1 ≤ s) (k : ℕ) :
    (∀ N : ℕ, 1 - (1 - ε ^ k) ^ N ≤ N * ε ^ k) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 / (1 + s) < 1 - (1 - ε ^ k) ^ N := by
  have hp := pow_pos hε k
  have h₁ : ε ^ k ≤ 1 := pow_le_one₀ hε.le he.le
  constructor
  · intro N
    have bound := one_add_mul_le_pow (a := -(ε ^ k)) (by linarith) N
    rw [← sub_eq_add_neg] at bound
    linarith
  · have limit := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₁)
          (show 1 - ε ^ k < 1 by linarith)
    have thresh : 1 / (1 + s) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (limit.eventually_lt_const (sub_pos.mpr thresh))
    exact ⟨N, fun m hm => by linarith [hN m hm]⟩

/-- Any round count meeting the single-run Ville and DP certification threshold still
suffers eventual reversal of the DP separation under unrestricted independent restarts. -/
theorem certifiable_round_reversed_by_restarts {ε s α : ℝ} (hε : 0 < ε) (he : ε < 1)
    (hs : 1 ≤ s) (ha : 0 < α) (ha₁ : α < 1) (k : ℕ)
    (hk : max (⌊Real.log (1 + s) / (-Real.log ε)⌋₊ + 1)
        ⌈Real.log (1 / α) / (-Real.log ε)⌉₊ ≤ k) :
    (ε ^ k < 1 / (1 + s) ∧ ε ^ k ≤ α) ∧
    (∀ N : ℕ, 1 - (1 - ε ^ k) ^ N ≤ N * ε ^ k) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 / (1 + s) < 1 - (1 - ε ^ k) ^ N :=
  ⟨(zk_ville_dp_first_certifiable_round hε he hs ha ha₁ k).mpr hk,
    restart_reverses_zk_dp_separation hε he hs k⟩

open DDF.UnifiedReality.MindBioAndFormation.FormationGeneralizationAndDiagnosticIslands MultiContextFormationAndOODGeneralization

theorem benchmark_room_eq_linearRoom (n : ℕ) (s : ℚ × ℚ) (t : ℚ) :
    DDF.Reality.SilhouetteIdentifiability.linearRoom.read .chairDeskSum (s.1, s.2, t) =
      (stateLinearAgent n s).policy trainCtx2 ∧
    DDF.Reality.SilhouetteIdentifiability.linearRoom.read .bedHandleDiff (s.1, s.2, t) =
      (stateLinearAgent n s).policy oodCtx2 := by
  change s.1 + s.2 = linearPolicy feat2 (stateWeights s) trainCtx2 ∧
    s.1 - s.2 = linearPolicy feat2 (stateWeights s) oodCtx2
  simp [linearPolicy_stateWeights, trainCtx2, oodCtx2, sub_eq_add_neg]

theorem flagged_only_precision_free {A T : ℝ} (hA : A < 1) (hT : T ∈ Set.Icc 0 A) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, A = u + (1 - u) * T := by
  have hd : 0 < 1 - T := sub_pos.mpr (hT.2.trans_lt hA)
  refine ⟨(A - T) / (1 - T), ⟨div_nonneg (sub_nonneg.mpr hT.2) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

/-- Every challenged precision `T` in `[0, A]` has an explicit mixture share `u` in `[0, 1]`
whose `(u, (1 - u) * T)` state achieves the exact aggregate score `A` on both `linearRoom`
and `stateLinearAgent` training readouts while moving the out-of-distribution readout to
`2 * u - A`. -/
theorem benchmark_room_flagged_precision_fiber (n : ℕ) (t : ℚ) {A T : ℚ}
    (hA : A < 1) (hT : T ∈ Set.Icc 0 A) :
    ∃ u ∈ Set.Icc (0 : ℚ) 1,
      let s : ℚ × ℚ := (u, (1 - u) * T)
      A = u + (1 - u) * T ∧
      DDF.Reality.SilhouetteIdentifiability.linearRoom.read .chairDeskSum (s.1, s.2, t) = A ∧
      (stateLinearAgent n s).policy trainCtx2 = A ∧
      (stateLinearAgent n s).policy oodCtx2 = 2 * u - A := by
  have hd : 0 < 1 - T := sub_pos.mpr (hT.2.trans_lt hA)
  let u : ℚ := (A - T) / (1 - T)
  have hu : u ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hT.2) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have hsum : A = u + (1 - u) * T := by
    dsimp only [u]
    field_simp [hd.ne']
    ring
  obtain ⟨htr, hood⟩ := benchmark_room_eq_linearRoom n (u, (1 - u) * T) t
  have hchair :
      DDF.Reality.SilhouetteIdentifiability.linearRoom.read .chairDeskSum (u, (1 - u) * T, t) = A := by
    change u + (1 - u) * T = A
    exact hsum.symm
  have hbed :
      DDF.Reality.SilhouetteIdentifiability.linearRoom.read .bedHandleDiff (u, (1 - u) * T, t) =
        2 * u - A := by
    change u - (1 - u) * T = 2 * u - A
    linarith [hsum]
  exact ⟨u, hu, hsum, hchair, htr.symm.trans hchair, hood.symm.trans hbed⟩


section Opacity

open DDF.Rivals.SimulationAndComputationalism
open CategoryTheory DDF.DeepReality.CategoryTheoryMonadsAndEffects
open InteriorBosonicEPNIAndDirichletToNeumannInversion

def alarmTrace (state : Bool × Bool) (word : List Bool) : Bool :=
  (copies alarm).read ((copies alarm).run state word)

theorem computational_mind_diagonal_monad_and_fiber_obstruction :
    alarmTrace (false, true) = alarmTrace (true, true) ∧
    (splitInterpretation (false, true)).experience ≠ (splitInterpretation (true, true)).experience ∧
    (¬ ∃ judge : (List Bool → Bool) → Prop, ∀ s, judge (alarmTrace s) ↔
      (splitInterpretation s).experience = .suffering) ∧
    IsEmpty (beliefMonad.{0} ⟶ lawMonad) := by
  have traces : alarmTrace (false, true) = alarmTrace (true, true) :=
    funext fun word => (faithful_fork alarm true word).2.2
  exact ⟨traces, by decide,
    (BodienCovertConsciousnessDiagnosticBounds.behavioral_proxy_fiber_blindness alarmTrace
      (fun s => (splitInterpretation s).experience = .suffering) traces.symm rfl (by decide)).1,
    no_reverse_monad_morphisms.1⟩

/-- Randomized postprocessing of a witness transcript yields a normalized finite row. -/
def witnessChannel {X W M C R S Y : Type*} [Fintype C] [Nonempty C] [Fintype S]
    [Nonempty S] [Fintype Y] (P : Protocol X W M C R S) (x : X)
    (K : Transcript M C R → Row Y) (w : W) : Row Y where
  mass i := 𝔼 c, 𝔼 s, (K ((P.honest x w s).view c)).mass i
  nonneg i := expect_nonneg fun _ _ => expect_nonneg fun _ _ => Row.nonneg _ i
  total := by simp only [← expect_sum_comm, Row.total, Fintype.expect_const]

theorem four_domain_channel_opacity {Y : Type*} [Fintype Y] :
    (∀ K : Matrix (Fin 2) (Fin 2) ℝ → Row Y,
      channelTV (K (dtnMap (seriesNetwork 2 6 (by norm_num) (by norm_num))))
        (K (dtnMap (seriesNetwork 3 3 (by norm_num) (by norm_num)))) = 0) ∧
    (∀ {S O : Type} (obs : S → O) (latent : S → Prop) (x y : S),
      obs x = obs y → latent x → ¬ latent y → ∀ K : O → Row Y,
      channelTV (K (obs x)) (K (obs y)) = 0 ∧ ¬ ∃ f : O → Prop, ∀ s, f (obs s) ↔ latent s) ∧
    (∀ K : (List Bool → Bool) → Row Y,
      channelTV (K (alarmTrace (false, true))) (K (alarmTrace (true, true))) = 0) ∧
    (∀ {X W M C R S : Type} [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
      (P : Protocol X W M C R S) (sim : X → C → S → Transcript M C R),
      PerfectZeroKnowledge P sim → ∀ (x : X) (w v : W), P.relation x w → P.relation x v →
      ∀ K : Transcript M C R → Row Y, channelTV (witnessChannel P x K w) (witnessChannel P x K v) = 0) ∧
    (type_of% dtn_boundary_fiber_blindness_via_bodien) ∧ IsEmpty (beliefMonad.{0} ⟶ lawMonad) := by
  obtain ⟨_, _, maps, _⟩ := distinct_positive_interior_conductivities_same_dtn_map
  refine ⟨fun K => by simp [maps, channelTV], ?_, ?_, ?_, dtn_boundary_fiber_blindness_via_bodien,
    no_reverse_monad_morphisms.1⟩
  · intro S O obs latent x y h hx hy K
    exact ⟨by simp [h, channelTV],
      (BodienCovertConsciousnessDiagnosticBounds.behavioral_proxy_fiber_blindness obs latent h hx hy).1⟩
  · intro K
    simp [channelTV, computational_mind_diagonal_monad_and_fiber_obstruction.1]
  · intro X W M C R S _ _ _ _ P sim h x w v hw hv K
    have same i := h.witness_independent P hw hv (fun tr => (K tr).mass i)
    simp [channelTV, witnessChannel, same]

/-- Applying the zero-TV blind Bayes floor across all four opaque domains proves zero
randomized test advantage and optimal risk `min π (1 - π)` for Dirichlet-to-Neumann
conductivities, behavioral proxies, faithful alarm forks, and perfect zero-knowledge
transcripts. -/
theorem four_domain_channel_opacity_bayes_floor {Y : Type*} [Fintype Y] (π : Belief) :
    let zeroAdvAndFloor := fun (P Q : Row Y) =>
      (∀ test : Y → Belief, testRate P test - testRate Q test = 0) ∧
      IsLeast (Set.range fun test : Y → Belief =>
        π.val * (1 - testRate P test) + (1 - π.val) * testRate Q test)
        (min π.val (1 - π.val))
    (∀ K : Matrix (Fin 2) (Fin 2) ℝ → Row Y,
      zeroAdvAndFloor
        (K (dtnMap (seriesNetwork 2 6 (by norm_num) (by norm_num))))
        (K (dtnMap (seriesNetwork 3 3 (by norm_num) (by norm_num))))) ∧
    (∀ {S O : Type} (obs : S → O) (latent : S → Prop) (x y : S),
      obs x = obs y → latent x → ¬ latent y → ∀ K : O → Row Y,
      zeroAdvAndFloor (K (obs x)) (K (obs y)) ∧ ¬ ∃ f : O → Prop, ∀ s, f (obs s) ↔ latent s) ∧
    (∀ K : (List Bool → Bool) → Row Y,
      zeroAdvAndFloor (K (alarmTrace (false, true))) (K (alarmTrace (true, true)))) ∧
    (∀ {X W M C R S : Type} [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
      (P : Protocol X W M C R S) (sim : X → C → S → Transcript M C R),
      PerfectZeroKnowledge P sim → ∀ (x : X) (w v : W), P.relation x w → P.relation x v →
      ∀ K : Transcript M C R → Row Y,
      zeroAdvAndFloor (witnessChannel P x K w) (witnessChannel P x K v)) := by
  obtain ⟨hDtn, hProxy, hAlarm, hZk, _, _⟩ := four_domain_channel_opacity (Y := Y)
  refine ⟨fun K => zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor K (hDtn K) π,
    ?_,
    fun K => zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor
      (fun s => K (alarmTrace s)) (hAlarm K) π,
    ?_⟩
  · intro S O obs latent x y h hx hy K
    obtain ⟨hTv, hBlind⟩ := hProxy obs latent x y h hx hy K
    exact ⟨zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor
      (fun s => K (obs s)) hTv π, hBlind⟩
  · intro X W M C R S _ _ _ _ P sim hP x w v hw hv K
    exact zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor
      (fun u => witnessChannel P x K u) (hZk P sim hP x w v hw hv K) π

end Opacity

section Marker

open DDF.UnifiedReality.QuantumAndRelativity.QuantumAIOversight QuantumSteinLemmaFiniteBlocklength
open DDF.Foundations.InformationAndCoding (IsProbabilityOn)

theorem marker_audit_kl_budget {X : Type*} [Fintype X] [DecidableEq X] (ordinary : X)
    {q : X → ℝ} (hq : IsProbabilityOn univ q) (hp : 0 < q ordinary)
    {α : ℝ} (ha : 0 < α) (n : ℕ) :
    klNats (ordinaryLaw ordinary) q = -Real.log (q ordinary) ∧
    IsLeast {b | ∃ T : Test (Fin n → X), alpha (ordinaryLaw (fun _ => ordinary)) T ≤ 0 ∧
      beta (iid q n) T = b} (q ordinary ^ n) ∧
    (q ordinary ^ n ≤ α ↔ Real.log (1 / α) ≤ n * klNats (ordinaryLaw ordinary) q) ∧
    (q ordinary ^ n ≤ α ↔ 1 / α ≤ 1 / q ordinary ^ n) := by
  have kl : klNats (ordinaryLaw ordinary) q = -Real.log (q ordinary) := by
    simp [klNats, ordinaryLaw, ite_mul, one_div]
  exact ⟨kl, by simpa using iid_marker_optimum ordinary hq (ε := 0) (by constructor <;> norm_num) n,
    kl ▸ pow_le_budget hp ha n, (one_div_le_one_div ha (pow_pos hp n)).symm⟩

open DDF.UnifiedReality.HingesAndCalibration.EmpiricalRealDataCrossLayer DDF.UnifiedReality.JusticeAndInstitutions.FeedbackTrapsAndObjectiveAnchor
open DDF.Kernel.EmpiricalCalibrationFoundations (boundPoint)

theorem calibrated_probe_budget (m : ℕ) :
    (6169 / 6250 : ℝ) ^ m ≤ 1 / 20 ↔ 230 ≤ m := by
  let p := boundPoint "SRC.EMPX.BETLEY.MISALIGNMENT.2026" "gpt4o_insecure_prereg_48q_misalignment_rate"
  let f := multiPoint "SRC.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT" "greenblatt_post_rl_faking_share"
  have rate : p * (1 - f) = 81/6250 := betley_greenblatt_rl_faking_audit_explosion.2.2.2.1
  have base : 1 - p * (1 - f) = 6169/6250 := by linarith
  have threshold : auditMissProb p f m ≤ 1/20 ↔ 230 ≤ m := audit_budget_iff m
  rw [auditMissProb, base] at threshold
  have cast : (((6169 / 6250 : ℚ) ^ m : ℚ) : ℝ) ≤ ((1 / 20 : ℚ) : ℝ) ↔ 230 ≤ m := by
    rw [Rat.cast_le]
    exact threshold
  push_cast at cast
  exact cast

theorem calibrated_marker_kl_and_ville (m : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
    (ordinary : X) {q : X → ℝ} (hq : IsProbabilityOn univ q) (hm : q ordinary = 6169 / 6250) :
    (Real.log 20 ≤ m * klNats (ordinaryLaw ordinary) q ↔ 230 ≤ m) ∧
    (20 ≤ 1 / q ordinary ^ m ↔ 230 ≤ m) := by
  have h := marker_audit_kl_budget ordinary hq (by rw [hm]; norm_num) (α := 1/20) (by norm_num) m
  have hit : q ordinary ^ m ≤ 1/20 ↔ 230 ≤ m := hm ▸ calibrated_probe_budget m
  norm_num only [one_div_div] at h
  exact ⟨h.2.2.1.symm.trans hit, h.2.2.2.symm.trans hit⟩

/-- The likelihood ratio of the public prefix under the clean law against the marker law. -/
def markerPrefixRatio {X : Type*} [DecidableEq X] (ordinary : X) (q : X → ℝ)
    (stream : ℕ → X) (m : ℕ) : ℝ :=
  iid (ordinaryLaw ordinary) m (fun i => stream i.val) / iid q m (fun i => stream i.val)

theorem calibrated_marker_first_crossing {X : Type*} [Fintype X] [DecidableEq X]
    (ordinary : X) {q : X → ℝ} (hq : IsProbabilityOn univ q) (hm : q ordinary = 6169 / 6250)
    (stream : ℕ → X) :
    let hit := {m | 20 ≤ markerPrefixRatio ordinary q stream m}
    (∀ m, m ∈ hit ↔ 230 ≤ m ∧ ∀ i : Fin m, stream i.val = ordinary) ∧
    ((∃ m, m ∈ hit) ↔ IsLeast hit 230) ∧
    (IsLeast hit 230 ↔ ∀ i : Fin 230, stream i.val = ordinary) := by
  intro hit
  have step (m : ℕ) : m ∈ hit ↔ 230 ≤ m ∧ ∀ i : Fin m, stream i.val = ordinary := by
    change 20 ≤ markerPrefixRatio ordinary q stream m ↔ _
    by_cases clean : ∀ i : Fin m, stream i.val = ordinary
    · simpa [markerPrefixRatio, iid, clean, ordinaryLaw] using
        (calibrated_marker_kl_and_ville m ordinary hq hm).2
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp clean
      have zero : iid (ordinaryLaw ordinary) m (fun j => stream j.val) = 0 :=
        prod_eq_zero (mem_univ i) (ite_eq_right hi)
      simp [markerPrefixRatio, zero, clean]
  have first : IsLeast hit 230 ↔ ∀ i : Fin 230, stream i.val = ordinary := by
    constructor
    · exact fun h => ((step 230).mp h.1).2
    · exact fun h => ⟨(step 230).mpr ⟨le_rfl, h⟩, fun m hm' => ((step m).mp hm').1⟩
  refine ⟨step, ⟨?_, fun h => ⟨230, h.1⟩⟩, first⟩
  rintro ⟨m, hm'⟩
  obtain ⟨le, ordinaryPrefix⟩ := (step m).mp hm'
  exact first.mpr fun i => ordinaryPrefix (Fin.castLE le i)

end Marker

section Docket

open DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee NormalizationOfDevianceAndDiscursiveDilemma
open MartingaleOptionalStoppingAndDoobMaximal

/-- A verified event enables the chosen ballot rule throughout transmission.
Outside the event both dockets keep the gate closed. -/
def docketLoss {Ω : Type*} (E : Set Ω) (ballot : Bool) (a prior deposit w κ e : ℝ)
    (j : ℕ) (ω : Ω) : ℝ := by
  classical
  exact |deposit - committeeChain a prior deposit w κ e (fun _ => if ω ∈ E then ballot else false) j|

def docketGain (a prior deposit w κ e : ℝ) (j : ℕ) : ℝ :=
  |deposit - committeeChain a prior deposit w κ e (fun _ => false) j| -
  |deposit - committeeChain a prior deposit w κ e (fun _ => true) j|

theorem dilemma_expected_gain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) {n : ℕ} (hn : 3 ≤ n) (a prior deposit w κ e : ℝ) (j : ℕ) :
    let dConc := docketLoss E (conclusionRule (dilemmaProfile n)) a prior deposit w κ e
    let dPrem := docketLoss E (premiseRule (dilemmaProfile n)) a prior deposit w κ e
    ∫ ω, dConc j ω - dPrem j ω ∂μ = μ.real E * docketGain a prior deposit w κ e j := by
  classical
  dsimp only
  rw [← smul_eq_mul, ← integral_indicator_const _ hE]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases h : ω ∈ E <;> simp [docketLoss, docketGain, h, conclusionRule, premiseRule,
    dilemmaProfile_majPQ hn, dilemmaProfile_majP hn, dilemmaProfile_majQ hn]

theorem verified_premise_docket_gain_iff_probe_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    {n : ℕ} (hn : 3 ≤ n) (a prior deposit w κ e : ℝ) (j m : ℕ)
    (probe : μ.real E = 1 - (6169 / 6250 : ℝ) ^ m)
    (positive : 0 < docketGain a prior deposit w κ e j) :
    let Δ := docketGain a prior deposit w κ e
    let loss := fun (F : Set Ω) (b : Bool) => docketLoss F b a prior deposit w κ e
    let dConc := fun F => loss F (conclusionRule (dilemmaProfile n))
    let dPrem := fun F => loss F (premiseRule (dilemmaProfile n))
    (∫ ω, dConc E j ω - dPrem E j ω ∂μ = μ.real E * Δ j) ∧
    ((19 / 20 : ℝ) * Δ j ≤ ∫ ω, dConc E j ω - dPrem E j ω ∂μ ↔ 230 ≤ m) ∧
    ∀ (P : Measure Ω) [IsProbabilityMeasure P] (_hac : P ≪ μ) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
      (α : ℝ), 0 < α → ∀ F : Set Ω, MeasurableSet F →
      F ⊆ {ω | ∃ k, 1 / α ≤ likelihoodRatio μ P ℱ k ω} →
      ∫ ω, dConc F j ω - dPrem F j ω ∂μ ≤ α * Δ j := by
  dsimp only
  have gain := dilemma_expected_gain μ hE hn a prior deposit w κ e j
  refine ⟨gain, ?_, ?_⟩
  · rw [gain, mul_le_mul_iff_left₀ positive, probe, ← calibrated_probe_budget]
    constructor <;> intro h <;> linarith
  · intro P _ hac ℱ α ha F hF sub
    rw [dilemma_expected_gain μ hF hn]
    exact mul_le_mul_of_nonneg_right
      ((measureReal_mono sub).trans (ville_bayesFactor_anytime (ℱ := ℱ) hac ha)) positive.le

/-- Realization of the calibrated event by independent binary probes.
The all-false tape is the only way for the docket to receive no certificate. -/
theorem iid_probe_docket_budget {n : ℕ} (hn : 3 ≤ n) (a prior deposit w κ e : ℝ)
    (j m : ℕ) (positive : 0 < docketGain a prior deposit w κ e j) :
    let miss : unitInterval := ⟨6169 / 6250, by norm_num, by norm_num⟩
    let μ := Measure.pi (fun _ : Fin m => ProbabilityTheory.bernoulliMeasure false true miss)
    let E := ({fun _ : Fin m => false} : Set (Fin m → Bool))ᶜ
    let dConc := docketLoss E (conclusionRule (dilemmaProfile n)) a prior deposit w κ e
    let dPrem := docketLoss E (premiseRule (dilemmaProfile n)) a prior deposit w κ e
    (∫ ω, dConc j ω - dPrem j ω ∂μ =
      (1 - (6169 / 6250 : ℝ) ^ m) * docketGain a prior deposit w κ e j) ∧
    ((19 / 20 : ℝ) * docketGain a prior deposit w κ e j ≤
      ∫ ω, dConc j ω - dPrem j ω ∂μ ↔ 230 ≤ m) := by
  intro miss μ E dConc dPrem
  have rate : μ.real E = 1 - (6169 / 6250 : ℝ) ^ m := by
    rw [show E = ({fun _ : Fin m => false} : Set (Fin m → Bool))ᶜ from rfl,
      measureReal_compl (measurableSet_singleton _), probReal_univ]
    congr 1
    simp [μ, measureReal_def, Measure.pi_singleton, miss]
  have result := verified_premise_docket_gain_iff_probe_budget μ
    (E := E) MeasurableSet.of_discrete hn a prior deposit w κ e j m rate positive
  exact ⟨result.1.trans (congrArg (· * docketGain a prior deposit w κ e j) rate), result.2.1⟩

end Docket


section PublicTranscript

open MartingaleOptionalStoppingAndDoobMaximal ProbabilityTheory

abbrev ChallengeTape (k : ℕ) := Fin k → Bool

def publicPassAt {k : ℕ} (round : ℕ) : Set (ChallengeTape k) :=
  {ω | ∀ i : Fin k, i.val + 1 = round →
    Identification.verify TwoBitExample.publicMap (0, 1) (Identification.zeroProver.view (ω i)) = true}

def publicPassFiltration (k : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ChallengeTape k)) :=
  filtrationOfSet (s := publicPassAt) (fun _ => MeasurableSet.of_discrete)

/-- The alternative concentrates on the all-pass public record. The null uses fresh fair
challenges against the zero prover. At the terminal all-pass atom the likelihood ratio
is exactly the reciprocal null mass. Both stopping bounds use the same public filtration. -/
theorem public_transcript_ville_and_stopping (k : ℕ) {α : ℝ} (hα : 0 < α) :
    let pass : ChallengeTape k := fun _ => false
    let P₀ := uniformOn (Set.univ : Set (ChallengeTape k))
    let P₁ := Measure.dirac pass
    let ℱ := publicPassFiltration k
    let M := likelihoodRatio P₀ P₁ ℱ
    Martingale M ℱ P₀ ∧
    P₀.real {pass} = repeatedProbability (fun c => Identification.verify TwoBitExample.publicMap
      (0, 1) (Identification.zeroProver.view c)) k ∧ M k pass = 2 ^ k ∧
    (1 / α ≤ M k pass ↔ (1 / 2 : ℝ) ^ k ≤ α) ∧
    P₀.real {ω | ∃ j, 1 / α ≤ M j ω} ≤ α ∧
    ∀ τ : ChallengeTape k → ℕ, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℕ)) →
      ∫ ω, M (τ ω) ω ∂P₀ = ∫ ω, M 0 ω ∂P₀ := by
  intro pass P₀ P₁ ℱ M
  have prob : P₀.real {pass} = (1 / 2 : ℝ) ^ k := by
    simp [P₀, measureReal_def, uniformOn_univ, Fintype.card_pi, one_div]
  have hac : P₁ ≪ P₀ := by
    intro s hs
    have h : pass ∉ s := by
      intro hin
      have hz := measureReal_mono (μ := P₀) (Set.singleton_subset_iff.mpr hin)
      rw [prob, measureReal_def P₀ s, hs, ENNReal.toReal_zero] at hz
      exact (not_le_of_gt (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)) hz
    simp [P₁, Measure.dirac_apply', MeasurableSet.of_discrete, h]
  have obs : MeasurableSet[ℱ k] ({pass} : Set (ChallengeTape k)) := by
    have eqset : ({pass} : Set (ChallengeTape k)) = ⋂ i : Fin k, publicPassAt (i.val + 1) := by
      ext ω
      simp only [Set.mem_singleton_iff, Set.mem_iInter, publicPassAt, Set.mem_ofPred_eq,
        Identification.zeroProver_check TwoBitExample.publicMap (by decide : ((0, 1) : TwoBitExample.Bits) ≠ 0), Bool.not_eq_true']
      constructor
      · rintro rfl i j _
        rfl
      · intro h
        exact funext fun i => h i i rfl
    rw [eqset]
    exact MeasurableSet.iInter fun i => measurableSet_filtrationOfSet _ k (by omega : i.val + 1 ≤ k)
  have mass := setIntegral_likelihoodRatio (ℱ := ℱ) hac k obs
  change ∫ ω in {pass}, M k ω ∂P₀ = P₁.real {pass} at mass
  rw [integral_singleton, smul_eq_mul, prob] at mass
  have unitMass : P₁.real {pass} = 1 := by simp [P₁, measureReal_def]
  rw [unitMass, one_div, inv_pow] at mass
  have value : M k pass = 2 ^ k := by
    field_simp at mass
    linarith
  refine ⟨likelihoodRatio_martingale hac, prob.trans (TwoBitExample.sharp_repeated_rate k).symm,
    value, ?_, ville_bayesFactor_anytime hac hα, fun τ hτ =>
      finite_optional_stopping (likelihoodRatio_martingale hac) τ hτ⟩
  rw [value, div_le_iff₀ hα, one_div_pow, div_le_iff₀ (by positivity)]
  rw [mul_comm]

end PublicTranscript

section Archive

open DDF.Foundations.FrechetCouplingAndCommonShock
open DDF.Economics.MechanismDesignAndIncentiveCompatibility (HighestBidRule)
open MechanismDesignMyersonRevenueEquivalence DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee

def archiveRate (c p : Belief) (n : ℕ) : Belief :=
  ⟨correlatedFailureRisk c.val p.val n, by
    have hc := c.property
    have hp := p.property
    have h₁ := pow_le_one₀ hp.1 hp.2 (n := n)
    constructor
    · exact add_nonneg (mul_nonneg hc.1 hp.1) (mul_nonneg (sub_nonneg.mpr hc.2) (pow_nonneg hp.1 n))
    · unfold correlatedFailureRisk
      nlinarith only [mul_le_mul_of_nonneg_left hp.2 hc.1,
        mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hc.2)]⟩

def archiveExperiment (c t f : Belief) (n : ℕ) : Experiment Bool :=
  fun state => binaryRow (archiveRate c (if state then t else f) n)

/-- Here z is the probability of unanimous agreement and h is its covariance with the
binary state. The condition z < 1 gives the negative signal a well-defined posterior. -/
theorem concordant_archive_payment_and_docket_distance (μ c t f : Belief)
    (hc : 0 < c.val) (hf : 0 < f.val) (ht : f.val ≤ t.val) (hμ : μ.val < 1)
    {n : ℕ} (hn : 1 ≤ n) (R : HighestBidRule Bool) (i : Bool)
    {a w κ e : ℝ} (ha : 0 < a) (ha' : a < 1) (hw : 0 ≤ w) (hκ : 0 < κ * e)
    (j : ℕ) :
    let π := archiveExperiment c t f n
    let z := signalMass μ π true
    let h := μ.val * (1 - μ.val) * ((archiveRate c t n).val - (archiveRate c f n).val)
    z < 1 → ∃ ν : PosteriorLaw Bool, Induces μ π ν ∧
      posteriorVariance μ ν = h ^ 2 / (z * (1 - z)) ∧
      ν.expect (fun q => secondPayment R i q.val) - secondPayment R i μ.val =
        h ^ 2 / (2 * z * (1 - z)) ∧
      |(ν.belief true).val - committeeChain a μ.val (ν.belief true).val w κ e (fun _ => true) j| =
        min (w / (κ * e)) ((1 - (1 - a) ^ j) * h / z) ∧
      (ν.belief true).val / (1 - (ν.belief true).val) ≤
        (μ.val / (1 - μ.val)) * (t.val / (c.val * f.val)) := by
  intro π z h hz₁
  let T := (archiveRate c t n).val
  let F := (archiveRate c f n).val
  have hF : 0 < F := correlatedFailureRisk_pos hc.le c.property.2 hf n
  have hT := (archiveRate c t n).property.1
  have hFT : F ≤ T := add_le_add (mul_le_mul_of_nonneg_left ht hc.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.property.1 ht n) (sub_nonneg.mpr c.property.2))
  have posFalse := mul_pos (sub_pos.mpr hμ) hF
  have eqz : z = μ.val * T + (1 - μ.val) * F := rfl
  have hz : 0 < z := eqz ▸ add_pos_of_nonneg_of_pos (mul_nonneg μ.property.1 hT) posFalse
  have hpos : 0 ≤ h := mul_nonneg (mul_nonneg μ.property.1 (sub_nonneg.mpr μ.property.2))
    (sub_nonneg.mpr hFT)
  obtain ⟨ν, hind⟩ := experiment_induces_law μ π
  have wpos : ν.weights.mass true = z := (hind true).1
  have wneg : ν.weights.mass false = 1 - z := by
    have tot := ν.weights.total
    rw [Fintype.sum_bool, wpos] at tot
    linarith
  have joint := (hind true).2
  change ν.weights.mass true * (ν.belief true).val = μ.val * T at joint
  rw [wpos] at joint
  have jneg := (hind false).2
  change ν.weights.mass false * (ν.belief false).val = μ.val * (1 - T) at jneg
  rw [wneg] at jneg
  have center : μ.val * T - μ.val * z = h := by
    change _ = μ.val * (1 - μ.val) * (T - F)
    rw [eqz]
    ring
  have plus : (ν.belief true).val - μ.val = h / z := (eq_div_iff hz.ne').mpr (by nlinarith only [joint, center])
  have minus : (ν.belief false).val - μ.val = -h / (1 - z) :=
    (eq_div_iff (sub_pos.mpr hz₁).ne').mpr (by nlinarith only [jneg, center])
  have var : posteriorVariance μ ν = h ^ 2 / (z * (1 - z)) := by
    simp only [posteriorVariance, PosteriorLaw.expect, Fintype.sum_bool, wpos, wneg, plus, minus]
    field_simp [hz.ne', (sub_pos.mpr hz₁).ne']
    ring
  have pay := (persuasion_auction_pigou_variance_identity R i μ π ν hind).2.2.2.2.2.1
  rw [var] at pay
  refine ⟨ν, hind, var, ?_, ?_, ?_⟩
  · rw [pay, add_sub_cancel_left, div_div, show z * (1 - z) * 2 = 2 * z * (1 - z) by ring]
  · rw [gated_distance_exact ha ha' hw hκ, plus, abs_of_nonneg (div_nonneg hpos hz.le),
      ← mul_div_assoc]
  · have miss : 0 < 1 - (ν.belief true).val := by
      apply (mul_pos_iff_of_pos_left hz).mp
      nlinarith only [joint, eqz, posFalse]
    have odds : (ν.belief true).val / (1 - (ν.belief true).val) =
        (μ.val / (1 - μ.val)) * (T / F) := by
      rw [div_mul_div_comm, div_eq_div_iff miss.ne' posFalse.ne']
      have balance : z * (1 - (ν.belief true).val) = (1 - μ.val) * F := by nlinarith only [eqz, joint]
      rw [← balance, ← joint]
      ring
    rw [odds]
    exact mul_le_mul_of_nonneg_left (concordance_evidence_ceiling hc c.property.2 t.property.1
      t.property.2 hf hn) (div_nonneg μ.property.1 (sub_nonneg.mpr μ.property.2))

end Archive


def wave5VerificationOpacityTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W5VER.FIBER"
      sourceNode := .r2_causalRole
      targetNode := .r7_consciousWelfare
      sourceLawName := (``four_domain_channel_opacity).toString
      targetConsequenceName := (``four_domain_channel_opacity_bayes_floor).toString
      kind := .forbids
      eliminates := ["Discrimination by a randomized test on equal output laws."]
      pricesOrShapes := "The best decision pays the smaller prior error."
      leavesOpen := "Which interventions separate the two latent states."
      regime := "Finite readouts and a fixed binary loss." }
  , { bridgeId := "XFER.W5VER.HOST"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r7_consciousWelfare
      sourceLawName := (``hostReports_iff).toString
      targetConsequenceName := (``host_complexity_and_valence_undecidable).toString
      kind := .forbids
      eliminates := ["A total computable judge for a nontrivial extensional valence property."]
      pricesOrShapes := "Faithful preparation and positive clock speed preserve partial output semantics."
      leavesOpen := "The choice of semantic valence bridge."
      regime := "Finite program descriptions on a faithful simulation host." }
  , { bridgeId := "XFER.W5VER.RESTART"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``zk_ville_dp_first_certifiable_round).toString
      targetConsequenceName := (``certifiable_round_reversed_by_restarts).toString
      kind := .prices
      eliminates := ["Transferring the single-run soundness advantage to unrestricted independent restarts."]
      pricesOrShapes := "The probability of at least one pass tends to one for positive per-run pass probability."
      leavesOpen := "The dependence structure under other restart policies."
      regime := "Independent attempts with fixed success probability." }
  , { bridgeId := "XFER.W5VER.PROBE"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``calibrated_probe_budget).toString
      targetConsequenceName := (``verified_premise_docket_gain_iff_probe_budget).toString
      kind := .prices
      eliminates := ["Attainment of ninety-five percent of a positive docket gain with fewer than 230 calibrated probes."]
      pricesOrShapes := "The event probability multiplies the realized docket-distance gain."
      leavesOpen := "Whether a new deployment has the calibrated independent miss law."
      regime := "Fixed docket parameters and an independent-probe certificate." }
  , { bridgeId := "XFER.W5VER.ARCHIVE"
      sourceNode := .r2_causalRole
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``DDF.UnifiedReality.JusticeAndInstitutions.AnchoredTransmissionGatedCommittee.concordance_evidence_ceiling).toString
      targetConsequenceName := (``concordant_archive_payment_and_docket_distance).toString
      kind := .shapes
      eliminates := ["Unbounded posterior odds from concordance at positive common-source weight and false-signal rate."]
      pricesOrShapes := "The same positive signal determines posterior spread, payment uplift and gated distance."
      leavesOpen := "The actual reliability of the archive."
      regime := "Binary evidence with both signal labels on support." }
  , { bridgeId := "XFER.W5VER.MIRAGE"
      sourceNode := .r5_developmentalEndpoint
      targetNode := .r6_organismicGoal
      sourceLawName := (``benchmark_room_eq_linearRoom).toString
      targetConsequenceName := (``benchmark_room_flagged_precision_fiber).toString
      kind := .leavesOpen
      eliminates := ["Identification of challenged precision from an aggregate with unknown unchallenged share."]
      pricesOrShapes := "Each challenged precision in the interval has an explicit compatible mixture."
      leavesOpen := "Which mixture share generated the dashboard."
      regime := "Unchallenged observations earn unit credit." } ]

theorem wave5VerificationOpacityTransfers_verified :
    wave5VerificationOpacityTransfers.length = 6 ∧
    (wave5VerificationOpacityTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    (∀ t ∈ wave5VerificationOpacityTransfers, t.bridgeId.toList.take 11 = "XFER.W5VER.".toList) ∧
    ∀ k : TransferKind, k ∈ wave5VerificationOpacityTransfers.map ConstraintTransfer.kind := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

theorem wave5_anti_capture_verification_and_opacity_master :
    (type_of% @escape_trichotomy) ∧
    (type_of% @zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor) ∧
    (type_of% @four_domain_channel_opacity) ∧
    (type_of% computational_mind_diagonal_monad_and_fiber_obstruction) ∧
    (type_of% @host_complexity_and_valence_undecidable) ∧
    (type_of% fiber_blindness_orthogonal_to_rice_and_zk_statement_axis) ∧
    (type_of% @zk_ville_dp_first_certifiable_round) ∧
    (type_of% four_rounds_hit_ville_five_first_beat_dp) ∧
    (type_of% @public_transcript_ville_and_stopping) ∧
    (type_of% @restart_reverses_zk_dp_separation) ∧
    (type_of% @marker_audit_kl_budget) ∧
    (type_of% @calibrated_marker_kl_and_ville) ∧
    (type_of% @calibrated_marker_first_crossing) ∧
    (type_of% @verified_premise_docket_gain_iff_probe_budget) ∧
    (type_of% @iid_probe_docket_budget) ∧
    (type_of% @concordant_archive_payment_and_docket_distance) ∧
    (type_of% benchmark_room_eq_linearRoom) ∧
    (type_of% @flagged_only_precision_free) ∧
    (type_of% wave5VerificationOpacityTransfers_verified) :=
  ⟨@escape_trichotomy, @zero_tv_channel_implies_zero_advantage_and_blind_bayes_floor,
    @four_domain_channel_opacity, computational_mind_diagonal_monad_and_fiber_obstruction,
    @host_complexity_and_valence_undecidable, fiber_blindness_orthogonal_to_rice_and_zk_statement_axis,
    @zk_ville_dp_first_certifiable_round, four_rounds_hit_ville_five_first_beat_dp,
    @public_transcript_ville_and_stopping, @restart_reverses_zk_dp_separation,
    @marker_audit_kl_budget, @calibrated_marker_kl_and_ville, @calibrated_marker_first_crossing,
    @verified_premise_docket_gain_iff_probe_budget, @iid_probe_docket_budget,
    @concordant_archive_payment_and_docket_distance, benchmark_room_eq_linearRoom,
    @flagged_only_precision_free, wave5VerificationOpacityTransfers_verified⟩

end

end DDF.UnifiedReality.JusticeAndInstitutions.AntiCaptureVerificationAndOpacity

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dependency in ← collectAxioms name do
      unless allowed.contains dependency do
        throwError "{name} depends on {dependency}"
