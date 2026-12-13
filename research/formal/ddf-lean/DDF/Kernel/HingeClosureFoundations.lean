import DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import DDF.Sources.EmpiricalExtended
import Mathlib.Tactic

/-!
# Hinge Closure and Tightening Foundations

Machine-checked formal theorems isolating the exact logical, decision-theoretic,
and statistical boundaries across all five governing Hinges of the DDF Kernel:

- **Hinge 1 (`restorer_suffix_capacity_lower_bound`,
  `causal_power_does_not_entail_pledge_ownership`):** separates suffix-code
  capacity bounds (`n <= 2 ^ k` for `n` distinct restorer implementations) from
  intentional pledge ownership (`Dialogue.Promised` / `Dialogue.Covenant`),
  proving that a concrete impersonal causal law satisfies Eleatic causal
  efficacy while still excluding ultimate source pledges and covenants.
- **Hinge 2 (`free_resolution_extension`):** proves that holding fixed mortal
  cost probabilities `g = P_G(C)` and `n = P_N(C)` admits every nonnegative
  post-death conditional resolution ratio `r >= 0` on normalized joint cells.
- **Hinge 3 (`universal_mediation_iff`, `two_report_overlap_iff`,
  `revised_model_odds_ratio`):** proves the exact formal exclusion of a created
  mediator under unrestricted mediation of all coming-to-be and irreflexive
  mediation, sharp Frechet overlap bounds for correlated reports, and the exact
  two-part specification-complexity patch-cost odds equation.
- **Hinge 4 (`guise_of_the_good_tail_settlement`,
  `pareto_incomparable_autonomy_countermodel`):** cleanly separates the strong
  convergence theorem (uniform scalar advantage `delta > 0` plus vanishing
  perceptual error and decision slack forces `stayChance -> 0` and measure-zero
  endless deliberation) from the opposing countermodel (Pareto-incomparable
  communion `(1, 0)` vs autonomous self-rule `(0, 1)` leaves every refusal
  lottery maximal and admits `stayChance = 1` forever).
- **Hinge 5 (`feedback_optimal_iff`, `crook2014_matches_acute_survivors`,
  `acute_marginals_do_not_entail_residuals`, `reserve_identifiability`):**
  proves that lethal collision damage forces hazard-discriminating feedback,
  links the `36/80 = 9/20` and `15/80 = 3/16` acute survival fractions directly
  to the registered `SRC.EMPX.CROOK.PREDATION.2014` empirical record, witnesses
  that fixed acute survival counts do not entail post-protective or mortal
  residuals, and proves the exact identifiability criterion for reserve `w`.
-/

namespace DDF.Kernel.HingeClosureFoundations

open MeasureTheory ProbabilityTheory Set
open DDF.Hinges.PersonalFidelityVsAxiarchicSelectorHinge
open DDF.Hinges.CreatorVsCommissionedAgentHinge
open DDF.Hinges.EvidentialHorrorAndHiddennessHinge
open DDF.Hinges.FreeRefusalVsRestorativeGraceHinge
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
open DDF.Sources

/-! ## Hinge 1: Suffix-Code Capacity and Causal-Law vs. Personal-Pledge Separation -/

/-- Exact finite-code capacity lower bound for distinguishing `n` restorer
specifications with a `k`-bit suffix: an injective `k`-bit suffix exists if and
only if `n <= 2 ^ k`, and whenever `2 ^ k < n` no injective `k`-bit code exists. -/
theorem restorer_suffix_capacity_lower_bound (n k : ℕ) :
    (Nonempty (Fin n ↪ Fin (2 ^ k)) ↔ n ≤ 2 ^ k) ∧
    (2 ^ k < n → ¬ Nonempty (Fin n ↪ Fin (2 ^ k))) := by
  have hiff : Nonempty (Fin n ↪ Fin (2 ^ k)) ↔ n ≤ 2 ^ k := by
    constructor
    · rintro ⟨code⟩
      simpa using Fintype.card_le_of_injective code code.injective
    · intro hle
      exact ⟨Fin.castLEEmb hle⟩
  exact ⟨hiff, fun hlt hne => Nat.not_le_of_gt hlt (hiff.mp hne)⟩

/-- Concrete impersonal causal law vs. personal pledge separation on `Dialogue`:
even when an impersonal ground is concrete and causally efficacious (ruling out
abstract-value inertness), lacking any voice owned by the ultimate source
(`∀ v, d.owner v ≠ none`) rules out ultimate-source pledges, covenants,
testimony, and owed duties across every bearer and incident. Separating an
impersonal concrete law from a personal mind therefore requires an independent
intentional-agency / pledge-ownership premise beyond Eleatic causal efficacy. -/
theorem causal_power_does_not_entail_pledge_ownership {Voice B E : Type*}
    (d : Dialogue Voice B E) (impersonalLaw : ∀ v : Voice, d.owner v ≠ none)
    (e : E) (b : B) (performed : ℕ → Option B → B → E → Prop) (now : ℕ) :
    ¬ d.Promised e none b ∧ ¬ d.Covenant e none b ∧
    ¬ d.Testified e none b ∧ ¬ d.OwesAt performed now e none b :=
  d.reciprocal_address_hinge impersonalLaw e b performed now

/-! ## Hinge 2: Mortal Marginal Invariance Under Arbitrary Final Resolution -/

/-- Exact Hinge 2 identifiability boundary: for any fixed positive mortal cost
masses `g = P_G(C)` and `n = P_N(C)` in `(0, 1]` and any nonnegative rational
conditional resolution ratio `r >= 0`, there exist valid joint cell masses
`x = P_G(C ∩ R)` and `y = P_N(C ∩ R)` preserving both mortal marginals while
realizing conditional resolution factor `r` and joint factor `(g / n) * r`. -/
theorem free_resolution_extension (g n r : ℚ)
    (hg : 0 < g) (hg' : g ≤ 1) (hn : 0 < n) (hn' : n ≤ 1) (hr : 0 ≤ r) :
    ∃ x y : ℚ, 0 ≤ x ∧ x ≤ g ∧ 0 < y ∧ y ≤ n ∧
      0 ≤ 1 - g ∧ 0 ≤ 1 - n ∧
      (x / g) / (y / n) = r ∧ x / y = (g / n) * r := by
  have hd : 0 < 1 + r := by linarith
  refine ⟨g * r / (1 + r), n / (1 + r), by positivity, ?_,
    by positivity, ?_, by linarith, by linarith, ?_, ?_⟩
  · apply (div_le_iff₀ hd).2
    nlinarith
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hn.le hr]
  · field_simp [ne_of_gt hg, ne_of_gt hn, ne_of_gt hd]
  · field_simp [ne_of_gt hn, ne_of_gt hd]

/-! ## Hinge 3: Universal Mediation Exclusion, Correlated Reports, and MDL Patch Cost -/

/-- Exact Hinge 3 deductive exclusion: if nothing mediates its own coming-to-be
(`¬ through s s`), then mediating every created being (`∀ x, made x -> through s x`)
is logically equivalent to `s` being uncreated (`¬ made s`) together with mediating
all other created beings. A created cosmic agent must restrict "all things" to
"all other things". -/
theorem universal_mediation_iff {α : Type*} (made : α → Prop)
    (through : α → α → Prop) (s : α) (noSelf : ¬ through s s) :
    (∀ x, made x → through s x) ↔
      (¬ made s ∧ ∀ x, x ≠ s → made x → through s x) := by
  constructor
  · intro h
    exact ⟨fun hs => noSelf (h s hs), fun x _ hx => h x hx⟩
  · rintro ⟨hs, rest⟩ x hx
    exact rest x (fun e => hs (e ▸ hx)) hx

/-- Sharp Frechet joint overlap theorem for two correlated reports with fixed
marginals `p` and `q`: a valid 4-cell probability distribution with joint mass `t`
exists if and only if `max 0 (p + q - 1) <= t <= min p q`. -/
theorem two_report_overlap_iff (p q t : ℝ) :
    (∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ t ∧
      c + t = p ∧ b + t = q ∧ a + b + c + t = 1) ↔
    max 0 (p + q - 1) ≤ t ∧ t ≤ min p q := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, ht, hp, hq, hsum⟩
    exact ⟨max_le ht (by linarith), le_min (by linarith) (by linarith)⟩
  · rintro ⟨lo, hi⟩
    obtain ⟨ht, hlo⟩ := max_le_iff.mp lo
    obtain ⟨hp, hq⟩ := le_min_iff.mp hi
    exact ⟨1 - p - q + t, q - t, p - t, by linarith, by linarith,
      by linarith, ht, by ring, by ring, by ring⟩

/-- Exact two-part specification-complexity patch-cost ratio on
`CreatorVsCommissionedAgentHinge`: revising inquiry `I` to `J` while adding `kc`
bits to the Creator model and `ka` bits to the Agent model multiplies the signed
posterior odds by the ratio of likelihood gains times `2^ka / 2^kc`. -/
theorem revised_model_odds_ratio {ι : Type*} (I J : Inquiry ι)
    (L : SignedCodeLengths) (D : Dossier ι) (kc ka : ℕ) :
    signedOdds J ⟨L.creatorBits + kc, L.agentBits + ka⟩ D / signedOdds I L D =
      ((likelihood J D H_creator / likelihood I D H_creator) /
       (likelihood J D H_agent / likelihood I D H_agent)) *
      ((2 : ℝ) ^ ka / (2 : ℝ) ^ kc) := by
  simp only [signedOdds_eq, ← likelihood_ratio, pow_add]
  field_simp [(likelihood_pos I D H_creator).ne', (likelihood_pos I D H_agent).ne',
    (likelihood_pos J D H_agent).ne']

/-! ## Hinge 4: Guise-of-the-Good Convergence vs. Pareto-Incomparable Countermodel -/

/-- Strong Hinge 4 convergence theorem (guise of the good): under a uniform
positive scalar continuation-value advantage `δ > 0` for assent, ongoing clear
invitations after `T₀`, and vanishing perceptual error `ε_t -> 0` and decision
slack `η_t -> 0`, every live non-assent probability obeys
`p_t * (δ - 2ε_t) <= η_t`, forcing `stayChance μ life t -> 0` and
`μ.real {ω | Unsettled (life ω)} = 0` (almost-sure settlement without coercion
and without assuming a hardcoded uniform cap). -/
theorem guise_of_the_good_tail_settlement {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (life : Ω → Life) (T₀ : ℕ)
    (meas : ∀ t, MeasurableSet (openAt life t) ∧
      MeasurableSet {ω | (life ω).answer t ≠ .assent})
    (effective : ∀ t ≥ T₀, ∀ ω ∈ openAt life t, ((life ω).invitation t).Clear)
    (δ : ℝ) (hδ : 0 < δ) (p ε η v w : ℕ → ℝ)
    (actual : ∀ t, p t = (μ[{ω | (life ω).answer t ≠ .assent} | openAt life t]).toReal)
    (gap : ∀ t ≥ T₀, δ - 2 * ε t ≤ v t - w t)
    (choice : ∀ t ≥ T₀, v t ≤ (1 - p t) * v t + p t * w t + η t)
    (clarity : ∀ a : ℝ, 0 < a → ∃ T : ℕ, ∀ t ≥ T, ε t ≤ a ∧ η t ≤ a) :
    (∀ t ≥ T₀, p t * (δ - 2 * ε t) ≤ η t) ∧
    (∀ q : ℝ, 0 < q → ∃ T : ℕ, ∀ t ≥ T, p t ≤ q ∧ stayChance μ life t ≤ q) ∧
    μ.real {ω | Unsettled (life ω)} = 0 := by
  have nonneg (t : ℕ) : 0 ≤ p t := by rw [actual]; exact ENNReal.toReal_nonneg
  have loss (t : ℕ) (ht : T₀ ≤ t) : p t * (δ - 2 * ε t) ≤ η t := calc
    _ ≤ p t * (v t - w t) := mul_le_mul_of_nonneg_left (gap t ht) (nonneg t)
    _ ≤ η t := by nlinarith [choice t ht]
  have stays (t : ℕ) (ht : T₀ ≤ t) : stayChance μ life t ≤ p t := by
    have sub : openAt life (t + 1) ⊆ {ω | (life ω).answer t ≠ .assent} := by
      intro ω later assent
      have live := openAt_succ_subset life t later
      have joined := (communion_step (life ω) t).2
        (Or.inr ⟨live, effective t ht ω live, assent⟩)
      change (life ω).state (t + 1) = .excluded at later
      rw [joined] at later
      contradiction
    rw [actual]
    exact measureReal_mono (μ := μ[|openAt life t]) sub
  have tail (q : ℝ) (hq : 0 < q) :
      ∃ T : ℕ, ∀ t ≥ T, p t ≤ q ∧ stayChance μ life t ≤ q := by
    have small : 0 < min (δ / 4) (q * (δ / 2)) := lt_min (by positivity) (by positivity)
    obtain ⟨I, hI⟩ := clarity _ small
    refine ⟨max I T₀, fun t ht => ?_⟩
    have live : T₀ ≤ t := (le_max_right _ _).trans ht
    obtain ⟨he, hη⟩ := hI t ((le_max_left _ _).trans ht)
    have half : δ / 2 ≤ δ - 2 * ε t := by linarith [he.trans (min_le_left _ _)]
    have cap : p t * (δ / 2) ≤ q * (δ / 2) := calc
      _ ≤ p t * (δ - 2 * ε t) := mul_le_mul_of_nonneg_left half (nonneg t)
      _ ≤ η t := loss t live
      _ ≤ q * (δ / 2) := hη.trans (min_le_right _ _)
    have smallP : p t ≤ q := by
      by_contra! above
      exact (not_lt_of_ge cap) (mul_lt_mul_of_pos_right above (by positivity))
    exact ⟨smallP, (stays t live).trans smallP⟩
  refine ⟨loss, tail, ?_⟩
  apply le_antisymm _ measureReal_nonneg
  by_contra! pos
  obtain ⟨T, atT⟩ := tail (μ.real {ω | Unsettled (life ω)} / 2) (by positivity)
  have sub : {ω | Unsettled (life ω)} ⊆ openAt life (T + 1) := fun ω h => h _
  have mass := measureReal_mono (μ := μ) sub
  have step : μ.real (openAt life (T + 1)) = μ.real (openAt life T) * stayChance μ life T := by
    rw [openAt_mass μ life (fun t => (meas t).1) (T + 1),
      openAt_mass μ life (fun t => (meas t).1) T, Finset.prod_range_succ]
  have unit : μ.real (openAt life T) ≤ 1 := calc
    _ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
    _ = 1 := by simp
  have bound := mul_le_mul_of_nonneg_right unit (stayChance_nonneg μ life T)
  rw [step] at mass
  linarith [(atT T le_rfl).2]

/-- Explicit Hinge 4 countermodel under Pareto-incomparable goods: when communion
has value vector `(1, 0)` and independent self-rule has value vector `(0, 1)`,
no distinct lottery `(1 - x, x)` weakly Pareto-dominates another (`x = y`), so
certain refusal (`x = 1`) is Pareto-maximal and `steadyRefuser` achieves
`stayChance = 1` at every date even under full clarity. -/
theorem pareto_incomparable_autonomy_countermodel :
    (∀ x y : ℝ, (1 - x ≤ 1 - y ∧ x ≤ y) ↔ x = y) ∧
    (∀ t, stayChance (Measure.dirac ()) (fun _ : Unit => steadyRefuser) t = 1) := by
  refine ⟨?_, uncapped_deliberation_can_be_certain.1⟩
  intro x y
  constructor
  · rintro ⟨h₁, h₂⟩
    linarith
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

/-! ## Hinge 5: Acute Survival Feedback, Crook 2014 Link, and Reserve Identifiability -/

/-- Whether an organism survives a collision hazard when wrong actions inflict
damage exceeding its finite repair budget. -/
def survivesHazard (budget damage : ℕ) (safe action : Bool) : Bool :=
  decide ((if action = safe then 0 else damage) ≤ budget)

/-- Total surviving exposures across two opposite hazard directions under `policy`. -/
def savedExposures (budget damage left right : ℕ) (policy : Bool → Bool) : ℕ :=
  (if survivesHazard budget damage false (policy false) then left else 0) +
  (if survivesHazard budget damage true (policy true) then right else 0)

/-- Conditional necessity of hazard-discriminating feedback: when wrong-action
damage exceeds the finite repair budget and both hazards occur, full survival
holds if and only if the policy discriminates both directions (`policy false = false`
and `policy true = true`). A purely informational comparator satisfies this
without introducing phenomenal valence. -/
theorem feedback_optimal_iff (budget damage left right : ℕ)
    (hd : budget < damage) (hl : 0 < left) (hr : 0 < right)
    (policy : Bool → Bool) :
    savedExposures budget damage left right policy = left + right ↔
      policy false = false ∧ policy true = true := by
  cases h₀ : policy false <;> cases h₁ : policy true <;>
    simp [savedExposures, survivesHazard, h₀, h₁, Nat.not_le_of_lt hd] <;> omega

/-- Common-denominator 80-row acute survival set matching the observed predator
trial fractions `9/20 = 36/80` (sensitized) and `3/16 = 15/80` (blocked). -/
def acuteSurvivors (signal : Bool) : Finset (Fin 80) :=
  Finset.univ.filter fun row => row.val < (if signal then 36 else 15)

/-- Lookup helper retrieving a named rational bound point from an empirical
source record in `empiricalExtendedSources`. -/
def lookupEmpiricalBoundPoint (srcId boundKey : String) : Option Rat :=
  match empiricalExtendedSources.find? (fun s => s.id == srcId) with
  | some s =>
    match s.payload with
    | .empirical e =>
      match e.quantitativeBounds.find? (fun kv => kv.1 == boundKey) with
      | some (_, iv) => iv.point
      | none => none
    | _ => none
  | none => none

/-- Direct data-to-theorem link tying `acuteSurvivors` to the registered
`SRC.EMPX.CROOK.PREDATION.2014` empirical record in `DDF.Sources.EmpiricalExtended`:
the 80-row model fractions `(36 / 80)` and `(15 / 80)` equal the exact registered
Crook et al. (2014) injured survival (`9/20`) and anesthetized-injured survival
(`3/16`) sample fractions. -/
theorem crook2014_matches_acute_survivors :
    lookupEmpiricalBoundPoint "SRC.EMPX.CROOK.PREDATION.2014" "survival_injured" =
      some (((acuteSurvivors true).card : Rat) / 80) ∧
    lookupEmpiricalBoundPoint "SRC.EMPX.CROOK.PREDATION.2014" "survival_injured_anesthesia" =
      some (((acuteSurvivors false).card : Rat) / 80) := by
  decide +kernel

/-- Pre-human pain panel coupling acute pain at date 0 with independently toggleable
post-protective incapacitating pain at parasitoid and catastrophe sites. -/
def residualPainPanel (parasite catastrophe : Bool) : PainPanel (Fin 80) Bool 3 where
  window i := ⟨decide (i = 1), 0, 0, by decide⟩
  incapacitatingPain site date :=
    ⟨{_row : Fin 80 | date = 0 ∨ (if site then catastrophe else parasite) = true},
     MeasurableSet.of_discrete⟩

/-- Belief slot encoding a capable, nonresistant subject with specified belief status. -/
def h5BeliefSlot (belief : Prop) : BeliefSlot :=
  ⟨⟨False, True, False, False⟩, True, False, belief⟩

/-- Mortal study with fixed initial capable nonbelief and toggleable terminal
belief at death. -/
def residualMortalPanel (hidden : Bool) : MortalStudy (Fin 80) :=
  ⟨fun _ => ⟨0, [h5BeliefSlot False], .death (h5BeliefSlot (hidden = false))⟩,
   measurable_const⟩

/-- Model-theoretic non-entailment witness for Hinge 5: holding the Crook et al.
(2014) acute survival counts fixed at `36/80 = 9/20` (sensitized) and
`15/80 = 3/16` (blocked) admits all eight Boolean combinations `(p, c, h)` of
post-protective parasitoid pain, post-protective catastrophic pain, and
full-lifetime willing nonbelief at death. This witnesses logical non-entailment
between acute survival marginals and post-protective / mortal endpoints; biological
feasibility of any particular stopping rule remains an empirical question. -/
theorem acute_marginals_do_not_entail_residuals (p c h : Bool) (row : Fin 80) :
    (acuteSurvivors true).card = 36 ∧ (acuteSurvivors false).card = 15 ∧
    (row ∈ ((residualPainPanel p c).episode 0).event ↔ p = true) ∧
    (row ∈ ((residualPainPanel p c).episode 1).event ↔ c = true) ∧
    (row ∈ (residualMortalPanel h).completed (fun _ _ => True) 1 ↔ h = true) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · simp [PainPanel.episode, residualPainPanel, Set.mem_iInter, Nat.add_eq_zero_iff]
  · simp [PainPanel.episode, residualPainPanel, Set.mem_iInter, Nat.add_eq_zero_iff]
  · cases h <;> simp [MortalStudy.completed, prefixEvent, MortalStudy.liveVisit,
      MortalStudy.deathVisit, residualMortalPanel, BeliefSlot.WillingNonbelief, h5BeliefSlot]

/-- Exact Hinge 5 reserve identifiability theorem: on any event `a` where the
biological law `ν` and selective policy `other` assign equal probability, every
reserve weight `w ∈ [0, 1]` yields the identical event probability (zero
identifiability); on any discriminating event `r` where `ν.real r ≠ other.real r`,
the mixture probability uniquely identifies the reserve weight `w`. -/
theorem reserve_identifiability {Ω : Type*} [MeasurableSpace Ω]
    (ν other : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure other]
    (a r : Set Ω) (ha : ν.real a = other.real a) (hr : ν.real r ≠ other.real r)
    (u v : unitInterval) :
    (reservedForecast ν other u).real a = (reservedForecast ν other v).real a ∧
    ((reservedForecast ν other u).real r = (reservedForecast ν other v).real r ↔
      u = v) := by
  constructor
  · rw [reservedForecast_mass, reservedForecast_mass, ← ha]
    ring
  · rw [reservedForecast_mass, reservedForecast_mass]
    constructor
    · intro he
      have hz : ((u : ℝ) - (v : ℝ)) * (ν.real r - other.real r) = 0 := by
        nlinarith only [he]
      exact Subtype.ext (sub_eq_zero.mp
        ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hr)))
    · rintro rfl
      rfl

end DDF.Kernel.HingeClosureFoundations
