import Mathlib.Tactic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Finset.Empty
import DDF.Foundations.OrderAndLattices
import DDF.Meta.SafeguardingFormalVerificationSuite
import DDF.Kernel.EmpiricalCalibrationFoundations

/-!
# Order-Theoretic Paper-Compliance Vacuums and Bellman Delayed-Disclosure Due-Process Windows

This module develops a standalone, exact order-theoretic and discrete-time dynamic-programming
analysis of two structural failure modes in institutional safeguarding protocols, together with
an empirical calibration reading directly from registered primary-source bounds:

1. **Order-Theoretic Silent-Refusal Theorem (`antitone_contracts_admit_inert_policy`,
   `excluding_inert_policy_requires_non_antitone_contract`,
   `silentRefusal_paper_compliance_vacuum`):**
   For any consistent family of downward-closed (antitone) policy contracts
   `P : ι → (α → β) → Prop` over `[PartialOrder β] [OrderBot β]`, the totally inert policy
   `fun _ => ⊥` automatically satisfies every contract in the family. Excluding silent refusal
   mathematically requires at least one non-antitone liveness/floor contract. Instantiating
   this general theorem directly on `DDF.Meta.SafeguardingFormalVerificationSuite` shows that
   `Contract.SurvivorControl` (on `Finset ContactChannel × Finset ℕ`) and
   forgiveness-independent `Contract.SeparateRestoration` (on `Finset Privilege`) are both
   downward-closed, explaining structurally why `silentRefusal` passes `AllTwelve` while failing
   the non-antitone floor contracts `Contract.NonIgnoringParticipation` and
   `Contract.NonWithholdingRestoration` (`silentRefusal_countermodel`).

2. **Order-Theoretic Indefinite-Freeze Dual (`monotone_contracts_admit_top_policy`,
   `excluding_top_policy_requires_non_monotone_contract`,
   `timely_reviews_indefinite_freeze_vacuum`):**
   Dually, over `[PartialOrder β] [OrderTop β]`, any consistent family of upward-closed
   (monotone) contracts admits the maximal policy `fun _ => ⊤`. On boolean restriction
   schedules (`Bool`, with `⊤ = true`), timely review logging and intake activation are both
   upward-closed and therefore admit a permanent freeze; excluding indefinite holds requires
   at least one non-monotone expiration ceiling, linking directly to
   `SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze`.

3. **Bellman Stopping-Time Recurrence and Finite Due-Process Ceiling
   (`bellman_delayed_disclosure_solution`, `bellman_safeguarding_window_iff`,
   `bellman_unbounded_hold_reversal_iff`, `bellman_due_process_two_sided_boundary`):**
   Under per-period disclosure hazard `d ∈ (0, 1]`, institutional inaction probability
   `α ∈ [0, 1)`, effective action rate `q = d * (1 - α)`, and required report count `w ≥ 1`,
   any value function `V : ℕ → ℚ` solving the Bellman boundary-value problem
   `V w = 0` and `V k = 1 + (1 - q) * V k + q * V (k + 1)` (`k < w`) uniquely satisfies
   `V k = (w - k) / (d * (1 - α))` for all `k ≤ w`, hence `V 0 = w / (d * (1 - α))`.
   Comparing immediate single-report bounded interim protection (`w = 1, α = 0`, finite hold
   duration `T > 0`, wrongful-hold cost rate `c₀ > 0`) against `(w, α)` under false-report
   ceiling `fMax ∈ (0, 1)` and per-period abuse harm `H > 0` yields an exact two-sided
   equivalence around the finite rational ceiling
   `T_max = ((1 - fMax) / fMax) * (H / c₀) * ((w - 1 + α) / (d * (1 - α)))`:
   - below `T_max`, immediate single-report bounded protection strictly minimizes expected harm
     whenever `w ≥ 2` or `α > 0`;
   - above `T_max` (including every unbounded/indefinite hold), expected harm strictly reverses,
     jointly forcing both single-report intake (`w = 1`) and finite review deadlines (`T < ∞`).

4. **IICSA + Ferguson Calibrated Dominance (`iicsa_ferguson_bellman_86x_dominance`,
   `iicsa_ferguson_superadditive_interaction`):**
   Reading `α = 47/100` and `nondisclosure = 67/100` (`d = 33/100`) directly from
   `SRC.EMP.SAFEGUARDING.IICSA` and `fMax = 89/1000` directly from
   `SRC.EMPX.FERGUSON.FALSE.REPORT.2016` via `boundPoint` and `boundUpper` in
   `DDF.Kernel.EmpiricalCalibrationFoundations`, at `w = 2` the dimensionless Bellman
   expected-harm multiplier equals exactly `4463900 / 51887 > 86` (strictly below `87`),
   raising the dominance factor more than eightfold from the static one-shot odds
   `911 / 89 > 10` (`safeguarding_iicsa_ferguson_protection_threshold`) while keeping the
   finite due-process ceiling `(4463900 / 51887) * (H / c₀)` explicit.

## Explicit Modeling Boundaries

- **Stationary geometric hazard versus right-skewed multi-decade disclosure delay:**
  The Bellman recurrence models a stationary discrete-time geometric hazard with constant
  per-period disclosure probability `d` and constant institutional inaction probability `α`,
  giving expected stopping time `V 0 = w / (d * (1 - α))`. Empirical survivor disclosure
  latencies are heavily right-skewed and non-stationary: for instance, the registered
  Australian Royal Commission anchor `SRC.EMP.DISCLOSURE.DELAY` records a mean institutional
  disclosure delay of `23.9` years (`239 / 10` years, `57%` delaying until adulthood),
  whereas `SRC.EMP.SAFEGUARDING.IICSA` records `67%` contemporaneous non-disclosure
  (`d = 33/100` in a single-period framing). Interpreting `d = 33/100` as a stationary hazard
  produces `1 / d = 100 / 33 < 4` periods for single-report intake and `20000 / 1749 < 12`
  periods for two-witness IICSA gating, which is strictly conservative relative to multi-decade
  right-skewed delay tails when periods represent annual intervals
  (`iicsa_au_rc_stationary_vs_right_skewed_anchor`).
- **External civil authority reliability boundary:**
  The baseline `(w = 1, α = 0)` models immediate interim separation coupled to an independent,
  timely external civil or statutory authority that resolves the interim hold within duration
  `T` without internal capture. If the receiving external authority itself exhibits positive
  inaction `α_ext > 0`, loses evidentiary fidelity, or fails to close cases within `T < T_max`,
  then expected abuse delay rises from `1 / d` to `1 / (d * (1 - α_ext))` and effective hold
  duration can cross `T_max`, eroding or reversing the dominance margin.
- **Linear cost and harm scaling:**
  Ongoing abuse harm `H * (V 0 - 1 / d)` and wrongful-hold cost `c₀ * T` are modeled as linear
  in elapsed periods with constant per-period rates `H > 0` and `c₀ > 0`. Convex reputational
  damage, compounding trauma severity, or non-stationary false-report base rates under changing
  intake rules alter the exact formula for `T_max` while preserving the qualitative two-sided
  tradeoff whenever `fMax > 0` and `c₀ > 0`.
- **Policy-space restriction for equality invariants:**
  Contracts that combine a symmetry or invariance equality (such as forgiveness-independence
  in `Contract.SeparateRestoration`) with an upper bound (`grant ≤ cleared`) are antitone on
  the symmetry-respecting sub-lattice (`Finset Privilege → Finset Privilege`), where `⊥ = ∅`
  remains admissible.
- **Exact rational arithmetic and axiom discipline:**
  All algebraic identities, Bellman solutions, and empirical bounds are proved over `ℚ` with
  zero floating-point approximation and only standard Lean 4 axioms
  `{propext, Classical.choice, Quot.sound}`.
-/

namespace DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure

open DDF.Foundations.OrderAndLattices
  (antitone_contract_admits_bot antitone_family_admits_bot
   excluding_bot_requires_non_antitone excluding_bot_witnesses_floor
   monotone_contract_admits_top monotone_family_admits_top
   excluding_top_requires_non_monotone
   excluding_both_extremes_requires_two_sided_contracts_of_joint)
open DDF.Meta.SafeguardingFormalVerificationSuite
open DDF.Kernel.EmpiricalCalibrationFoundations

/-! ## Section 1: Order-Theoretic Silent-Refusal and Indefinite-Freeze Theorems -/

section OrderTheoreticVacuums

/-- On any function space `α → β` with `[PartialOrder β]`, a predicate `Q : (α → β) → Prop`
is `Antitone` iff it is pointwise downward-closed. -/
theorem antitone_iff_downwardClosed {α β : Type*} [PartialOrder β]
    (Q : (α → β) → Prop) :
    Antitone Q ↔ ∀ f g : α → β, (∀ x, f x ≤ g x) → Q g → Q f :=
  DDF.Foundations.OrderAndLattices.antitone_iff_downwardClosed Q

/-- On any function space `α → β` with `[PartialOrder β]`, a predicate `Q : (α → β) → Prop`
is `Monotone` iff it is pointwise upward-closed. -/
theorem monotone_iff_upwardClosed {α β : Type*} [PartialOrder β]
    (Q : (α → β) → Prop) :
    Monotone Q ↔ ∀ f g : α → β, (∀ x, f x ≤ g x) → Q f → Q g :=
  DDF.Foundations.OrderAndLattices.monotone_iff_upwardClosed Q

/-- **Order-Theoretic Silent-Refusal Theorem.**
If every contract `P i` in a family `P : ι → (α → β) → Prop` over `[PartialOrder β] [OrderBot β]`
is pointwise downward-closed and some policy `g` satisfies all contracts in `P`, then the
totally inert policy `fun _ => ⊥` automatically satisfies every contract in `P`. -/
theorem antitone_contracts_admit_inert_policy
    {ι α β : Type*} [PartialOrder β] [OrderBot β]
    (P : ι → (α → β) → Prop)
    (hdown : ∀ i f g, (∀ x, f x ≤ g x) → P i g → P i f)
    (hwit : ∃ g : α → β, ∀ i, P i g) :
    ∀ i, P i (fun _ => ⊥) :=
  antitone_family_admits_bot
    (fun i => (antitone_iff_downwardClosed (P i)).mpr (hdown i))
    (fun i => let ⟨g, hg⟩ := hwit; ⟨g, hg i⟩)

/-- Equivalent `Antitone` formulation of `antitone_contracts_admit_inert_policy`. -/
theorem antitone_family_admits_inert_policy
    {ι α β : Type*} [PartialOrder β] [OrderBot β]
    (P : ι → (α → β) → Prop)
    (hanti : ∀ i, Antitone (P i))
    (hwit : ∃ g : α → β, ∀ i, P i g) :
    ∀ i, P i (fun _ => ⊥) :=
  antitone_family_admits_bot hanti (fun i => let ⟨g, hg⟩ := hwit; ⟨g, hg i⟩)

/-- **Necessity of a Non-Antitone Floor Contract.**
For any consistent contract family `P : ι → (α → β) → Prop` over `[PartialOrder β] [OrderBot β]`,
excluding the totally inert silent-refusal policy `fun _ => ⊥` mathematically requires at least
one contract `P i` that is NOT downward-closed (i.e., a genuine liveness or floor requirement). -/
theorem excluding_inert_policy_requires_non_antitone_contract
    {ι α β : Type*} [PartialOrder β] [OrderBot β]
    (P : ι → (α → β) → Prop)
    (hwit : ∃ g : α → β, ∀ i, P i g)
    (hexcl : ¬ ∀ i, P i (fun _ => ⊥)) :
    ∃ i, ¬ (∀ f g : α → β, (∀ x, f x ≤ g x) → P i g → P i f) := by
  obtain ⟨i, hi⟩ := excluding_bot_requires_non_antitone
    (C := P) (fun j => let ⟨g, hg⟩ := hwit; ⟨g, hg j⟩) hexcl
  exact ⟨i, fun hdown => hi ((antitone_iff_downwardClosed (P i)).mpr hdown)⟩

/-- Witness refinement: any consistent contract family excluding `fun _ => ⊥` contains a
specific contract `P i` and passing witness `g` above `⊥` on which `P i` fails at `fun _ => ⊥`. -/
theorem excluding_inert_policy_witnesses_floor_contract
    {ι α β : Type*} [PartialOrder β] [OrderBot β]
    (P : ι → (α → β) → Prop)
    (hwit : ∃ g : α → β, ∀ i, P i g)
    (hexcl : ¬ ∀ i, P i (fun _ => ⊥)) :
    ∃ i, ∃ g : α → β, (∀ x, (⊥ : β) ≤ g x) ∧ P i g ∧ ¬ P i (fun _ => ⊥) :=
  excluding_bot_witnesses_floor
    (C := P) (fun j => let ⟨g, hg⟩ := hwit; ⟨g, hg j⟩) hexcl

/-- **Order-Theoretic Indefinite-Freeze Dual Theorem.**
If every contract `P i` in a family `P : ι → (α → β) → Prop` over `[PartialOrder β] [OrderTop β]`
is pointwise upward-closed and some policy `f` satisfies all contracts in `P`, then the
maximal policy `fun _ => ⊤` automatically satisfies every contract in `P`. -/
theorem monotone_contracts_admit_top_policy
    {ι α β : Type*} [PartialOrder β] [OrderTop β]
    (P : ι → (α → β) → Prop)
    (hup : ∀ i f g, (∀ x, f x ≤ g x) → P i f → P i g)
    (hwit : ∃ f : α → β, ∀ i, P i f) :
    ∀ i, P i (fun _ => ⊤) :=
  monotone_family_admits_top
    (fun i => (monotone_iff_upwardClosed (P i)).mpr (hup i))
    (fun i => let ⟨f, hf⟩ := hwit; ⟨f, hf i⟩)

/-- **Necessity of a Non-Monotone Ceiling / Expiration Contract.**
For any consistent contract family `P : ι → (α → β) → Prop` over `[PartialOrder β] [OrderTop β]`,
excluding the maximal policy `fun _ => ⊤` mathematically requires at least one contract `P i`
that is NOT upward-closed (i.e., a genuine upper ceiling or finite expiration requirement). -/
theorem excluding_top_policy_requires_non_monotone_contract
    {ι α β : Type*} [PartialOrder β] [OrderTop β]
    (P : ι → (α → β) → Prop)
    (hwit : ∃ f : α → β, ∀ i, P i f)
    (hexcl : ¬ ∀ i, P i (fun _ => ⊤)) :
    ∃ i, ¬ (∀ f g : α → β, (∀ x, f x ≤ g x) → P i f → P i g) := by
  obtain ⟨i, hi⟩ := excluding_top_requires_non_monotone
    (C := P) (fun j => let ⟨f, hf⟩ := hwit; ⟨f, hf j⟩) hexcl
  exact ⟨i, fun hup => hi ((monotone_iff_upwardClosed (P i)).mpr hup)⟩

/-- **Two-Sided Policy Contract Necessity Theorem.**
For any consistent contract family `P : ι → (α → β) → Prop` over `[PartialOrder β]
[BoundedOrder β]`, excluding both the inert policy `fun _ => ⊥` and the maximal policy
`fun _ => ⊤` requires at least one non-antitone floor contract and at least one
non-monotone ceiling contract. -/
theorem excluding_both_extremes_requires_two_sided_policy_contracts
    {ι α β : Type*} [PartialOrder β] [BoundedOrder β]
    (P : ι → (α → β) → Prop)
    (hwit : ∃ g : α → β, ∀ i, P i g)
    (hbot : ¬ ∀ i, P i (fun _ => ⊥))
    (htop : ¬ ∀ i, P i (fun _ => ⊤)) :
    (∃ i, ¬ Antitone (P i)) ∧ (∃ j, ¬ Monotone (P j)) :=
  excluding_both_extremes_requires_two_sided_contracts_of_joint hwit hbot htop

end OrderTheoreticVacuums

/-! ## Section 2: Direct Link to `SafeguardingFormalVerificationSuite` -/

section SafeguardingSuiteBridge

/-- Uncurry a `ParticipationRule` into a product-valued map into `Finset ContactChannel × Finset ℕ`,
which carries the standard pointwise subset `PartialOrder` and `OrderBot` (`⊥ = (∅, ∅)`). -/
def engageToProd (engage : ParticipationRule) :
    ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ :=
  fun p => ((engage p.1 p.2).contact, (engage p.1 p.2).disclosure)

/-- Re-curry a product-valued participation map back into a `ParticipationRule`. -/
def prodToEngage
    (F : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ) :
    ParticipationRule :=
  fun choices t => ⟨(F (choices, t)).1, (F (choices, t)).2⟩

theorem prodToEngage_engageToProd (engage : ParticipationRule) :
    prodToEngage (engageToProd engage) = engage := by
  funext choices t
  rfl

theorem prodToEngage_bot :
    prodToEngage (fun _ => ⊥) = silentRefusal.engage :=
  rfl

/-- `Contract.SurvivorControl` pulled back to product-valued participation maps. -/
def survivorControlOnProd
    (F : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ) : Prop :=
  Contract.SurvivorControl (prodToEngage F)

/-- `Contract.NonIgnoringParticipation` pulled back to product-valued participation maps. -/
def nonIgnoringParticipationOnProd
    (F : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ) : Prop :=
  Contract.NonIgnoringParticipation (prodToEngage F)

/-- Two-contract participation suite indexed by `Bool`: `false` is the upper-bound
privacy/control contract (`SurvivorControl`), and `true` is the liveness/floor contract
(`NonIgnoringParticipation`). -/
def participationContracts :
    Bool → (((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ) → Prop
  | false => survivorControlOnProd
  | true => nonIgnoringParticipationOnProd

/-- `Contract.SeparateRestoration` restricted to the forgiveness-independent sub-lattice
`Finset Privilege → Finset Privilege` (`⊥ = ∅`). -/
def separateRestorationOnIndep (h : Finset Privilege → Finset Privilege) : Prop :=
  Contract.SeparateRestoration (fun _ => h)

/-- `Contract.NonWithholdingRestoration` restricted to the forgiveness-independent sub-lattice
`Finset Privilege → Finset Privilege`. -/
def nonWithholdingRestorationOnIndep (h : Finset Privilege → Finset Privilege) : Prop :=
  Contract.NonWithholdingRestoration (fun _ => h)

/-- Two-contract restoration suite indexed by `Bool`: `false` is the upper-bound separation
contract (`SeparateRestoration`), and `true` is the liveness/floor contract
(`NonWithholdingRestoration`). -/
def restorationContracts :
    Bool → (Finset Privilege → Finset Privilege) → Prop
  | false => separateRestorationOnIndep
  | true => nonWithholdingRestorationOnIndep

/-- `Contract.NoAbuseMediation` uncurried onto `Matter × Bool → Bool` (`⊥ = false`). -/
def noAbuseMediationOnProd (m : Matter × Bool → Bool) : Prop :=
  Contract.NoAbuseMediation (fun matter req => m (matter, req))

/-- `Contract.SurvivorControl` is pointwise downward-closed on `Finset ContactChannel × Finset ℕ`. -/
theorem survivorControlOnProd_downwardClosed :
    ∀ F G : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ,
      (∀ p, F p ≤ G p) → survivorControlOnProd G → survivorControlOnProd F := by
  intro F G hFG hG choices t
  obtain ⟨hcG, hdG⟩ := hG choices t
  obtain ⟨hcFG, hdFG⟩ := hFG (choices, t)
  exact ⟨Finset.Subset.trans hcFG hcG, Finset.Subset.trans hdFG hdG⟩

/-- Forgiveness-independent `Contract.SeparateRestoration` is pointwise downward-closed on
`Finset Privilege`. -/
theorem separateRestorationOnIndep_downwardClosed :
    ∀ f g : Finset Privilege → Finset Privilege,
      (∀ s, f s ≤ g s) → separateRestorationOnIndep g → separateRestorationOnIndep f := by
  intro f g hfg hg cleared
  exact ⟨rfl, Finset.Subset.trans (hfg cleared) (hg cleared).2⟩

/-- `Contract.NoAbuseMediation` is pointwise downward-closed on `Bool` (`⊥ = false`). -/
theorem noAbuseMediationOnProd_downwardClosed :
    ∀ f g : Matter × Bool → Bool,
      (∀ p, f p ≤ g p) → noAbuseMediationOnProd g → noAbuseMediationOnProd f := by
  intro f g hfg hg requested
  obtain ⟨hab, hcc⟩ := hg requested
  dsimp only at hab hcc
  have hab' : f (.abuse, requested) ≤ (⊥ : Bool) := by
    have h1 := hfg (.abuse, requested)
    rwa [hab] at h1
  have hcc' : f (.coerciveControl, requested) ≤ (⊥ : Bool) := by
    have h2 := hfg (.coerciveControl, requested)
    rwa [hcc] at h2
  exact ⟨le_bot_iff.mp hab', le_bot_iff.mp hcc'⟩

/-- **Direct Link to `SafeguardingFormalVerificationSuite.silentRefusal_countermodel`.**
1. Both `Contract.SurvivorControl` (on product-valued participation rules) and
   forgiveness-independent `Contract.SeparateRestoration` (on privilege-grant maps) are
   downward-closed, so `antitone_contracts_admit_inert_policy` forces `silentRefusal.engage`
   (`fun _ => ⊥`) and `silentRefusal.grant` (`fun _ _ => ⊥`) to pass from the existence of
   `referenceProtocol` alone.
2. Combining this with `SafeguardingFormalVerificationSuite.silentRefusal_countermodel`,
   `AllTwelve silentRefusal` holds while both strengthened floor contracts fail and no
   restriction rule or deadline can make `silentRefusal` satisfy `StrengthenedSuite`.
3. Applying `excluding_inert_policy_requires_non_antitone_contract` proves that BOTH
   `Contract.NonIgnoringParticipation` and `Contract.NonWithholdingRestoration` are
   mathematically forced to be non-antitone floor contracts. -/
theorem silentRefusal_paper_compliance_vacuum :
    prodToEngage (fun _ => ⊥) = silentRefusal.engage ∧
    (fun (_ : Forgiveness) => fun (_ : Finset Privilege) => (⊥ : Finset Privilege)) =
      silentRefusal.grant ∧
    Contract.SurvivorControl silentRefusal.engage ∧
    Contract.SeparateRestoration silentRefusal.grant ∧
    AllTwelve silentRefusal ∧
    ¬ Contract.NonIgnoringParticipation silentRefusal.engage ∧
    ¬ Contract.NonWithholdingRestoration silentRefusal.grant ∧
    (∀ step deadline, ¬ StrengthenedSuite silentRefusal step deadline) ∧
    ¬ (∀ F G : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ,
        (∀ p, F p ≤ G p) → nonIgnoringParticipationOnProd G → nonIgnoringParticipationOnProd F) ∧
    ¬ (∀ f g : Finset Privilege → Finset Privilege,
        (∀ s, f s ≤ g s) → nonWithholdingRestorationOnIndep g →
          nonWithholdingRestorationOnIndep f) := by
  have hsurv_inert : Contract.SurvivorControl silentRefusal.engage := by
    have h : survivorControlOnProd (fun _ => ⊥) := antitone_contract_admits_bot
      ((antitone_iff_downwardClosed survivorControlOnProd).mpr survivorControlOnProd_downwardClosed)
      ⟨engageToProd referenceProtocol.engage, by
        change Contract.SurvivorControl (prodToEngage (engageToProd referenceProtocol.engage))
        rw [prodToEngage_engageToProd]
        exact reference_satisfies_all 3⟩
    unfold survivorControlOnProd at h
    rwa [prodToEngage_bot] at h
  have hrest_inert : Contract.SeparateRestoration silentRefusal.grant := by
    have h : separateRestorationOnIndep (fun _ => ⊥) := antitone_contract_admits_bot
      ((antitone_iff_downwardClosed separateRestorationOnIndep).mpr
        separateRestorationOnIndep_downwardClosed)
      ⟨fun cleared => cleared, reference_satisfies_all 10⟩
    exact h
  have hstr := reference_satisfies_strengthened 1 (by omega)
  have hcm := silentRefusal_countermodel
  have hnonanti_eng :
      ¬ (∀ F G : ((ℕ → ParticipationStep) × ℕ) → Finset ContactChannel × Finset ℕ,
        (∀ p, F p ≤ G p) → nonIgnoringParticipationOnProd G → nonIgnoringParticipationOnProd F) := by
    have hwit : ∃ g, ∀ b, participationContracts b g := by
      refine ⟨engageToProd referenceProtocol.engage, ?_⟩
      intro b
      cases b with
      | false =>
        change Contract.SurvivorControl (prodToEngage (engageToProd referenceProtocol.engage))
        rw [prodToEngage_engageToProd]
        exact hstr.allTwelve 3
      | true =>
        change Contract.NonIgnoringParticipation
          (prodToEngage (engageToProd referenceProtocol.engage))
        rw [prodToEngage_engageToProd]
        exact hstr.participation
    have hexcl : ¬ ∀ b, participationContracts b (fun _ => ⊥) := by
      intro hall
      have hbot : Contract.NonIgnoringParticipation (prodToEngage (fun _ => ⊥)) := hall true
      rw [prodToEngage_bot] at hbot
      exact hcm.2.1 hbot
    obtain ⟨b, hb⟩ := excluding_inert_policy_requires_non_antitone_contract
      participationContracts hwit hexcl
    cases b with
    | false => exact False.elim (hb survivorControlOnProd_downwardClosed)
    | true => exact hb
  have hnonanti_grant :
      ¬ (∀ f g : Finset Privilege → Finset Privilege,
        (∀ s, f s ≤ g s) → nonWithholdingRestorationOnIndep g →
          nonWithholdingRestorationOnIndep f) := by
    have hwit : ∃ g, ∀ b, restorationContracts b g := by
      refine ⟨fun cleared => cleared, ?_⟩
      intro b
      cases b with
      | false => exact hstr.allTwelve 10
      | true => exact hstr.restoration
    have hexcl : ¬ ∀ b, restorationContracts b (fun _ => ⊥) := by
      intro hall
      exact hcm.2.2.1 (hall true)
    obtain ⟨b, hb⟩ := excluding_inert_policy_requires_non_antitone_contract
      restorationContracts hwit hexcl
    cases b with
    | false => exact False.elim (hb separateRestorationOnIndep_downwardClosed)
    | true => exact hb
  exact ⟨rfl, rfl, hsurv_inert, hrest_inert, hcm.1, hcm.2.1, hcm.2.2.1, hcm.2.2.2,
    hnonanti_eng, hnonanti_grant⟩

/-- Restriction rule that preserves every review record of `referenceRestriction deadline`
while delegating the active restriction flag to a boolean schedule `r`. -/
def restrictionWithReferenceReviews (deadline : ℕ)
    (r : RestrictionCase × ℕ → Bool) : RestrictionRule :=
  fun c t =>
    { restricted := r (c, t)
      review := (referenceRestriction deadline c t).review }

/-- Upward-closed review-and-intake contract on a boolean restriction schedule `r`:
because `restrictionWithReferenceReviews deadline r` fixes review records to
`referenceRestriction deadline`, the review-matching clause is invariant (hence vacuously
upward-closed) in `r`, while intake activation on every reported, non-refuted case at tick `0`
is genuinely upward-closed in `r`. -/
def timelyIntakeOnBool (deadline : ℕ) (r : RestrictionCase × ℕ → Bool) : Prop :=
  (∀ c t, (restrictionWithReferenceReviews deadline r c t).review =
    (referenceRestriction deadline c t).review) ∧
  (∀ c, c.reports.Nonempty → c.evidence 0 ≠ .refuted → r (c, 0) = true)

/-- Finite deadline expiration contract on a boolean restriction schedule `r`: every hold
must be lifted by `deadline`. -/
def expiresAtDeadlineOnBool (deadline : ℕ) (r : RestrictionCase × ℕ → Bool) : Prop :=
  ∀ c, r (c, deadline) = false

/-- Two-contract restriction suite indexed by `Bool`: `false` enforces timely review logging
and intake activation, and `true` enforces finite deadline expiration. -/
def restrictionContracts (deadline : ℕ) :
    Bool → (RestrictionCase × ℕ → Bool) → Prop
  | false => timelyIntakeOnBool deadline
  | true => expiresAtDeadlineOnBool deadline

/-- `timelyIntakeOnBool deadline` is pointwise upward-closed (monotone) in the boolean
restriction schedule `r : RestrictionCase × ℕ → Bool`. -/
theorem timelyIntakeOnBool_upwardClosed (deadline : ℕ) :
    ∀ f g : RestrictionCase × ℕ → Bool,
      (∀ p, f p ≤ g p) → timelyIntakeOnBool deadline f → timelyIntakeOnBool deadline g := by
  intro f g hfg hf
  refine ⟨fun _ _ => rfl, ?_⟩
  intro c hrep hnref
  have htrue : f (c, 0) = true := hf.2 c hrep hnref
  have hle : (⊤ : Bool) ≤ g (c, 0) := by
    have h1 := hfg (c, 0)
    rwa [htrue] at h1
  exact top_le_iff.mp hle

/-- **Direct Dual Link to `SafeguardingFormalVerificationSuite.timely_reviews_can_still_freeze`.**
For every positive `deadline`, timely review logging plus intake activation is upward-closed on
boolean restriction schedules, so `monotone_contracts_admit_top_policy` guarantees that the
permanent-freeze schedule `fun _ => ⊤` passes both. Excluding permanent freezes via deadline
expiration (`expiresAtDeadlineOnBool deadline`) mathematically requires a non-monotone ceiling
contract (`excluding_top_policy_requires_non_monotone_contract`), mirrored concretely by the
reported-case permanent freeze rule in `timely_reviews_can_still_freeze`. -/
theorem timely_reviews_indefinite_freeze_vacuum (deadline : ℕ) (hpos : 0 < deadline) :
    let freeze : RestrictionRule := fun c t =>
      { referenceRestriction deadline c t with restricted := decide c.reports.Nonempty }
    timelyIntakeOnBool deadline (fun _ => ⊤) ∧
    ¬ expiresAtDeadlineOnBool deadline (fun _ => ⊤) ∧
    ¬ (∀ f g : RestrictionCase × ℕ → Bool,
        (∀ p, f p ≤ g p) → expiresAtDeadlineOnBool deadline f →
          expiresAtDeadlineOnBool deadline g) ∧
    (∀ c t, (freeze c t).review = (referenceRestriction deadline c t).review) ∧
    ¬ StrengthenedSuite referenceProtocol freeze deadline := by
  have hstr := reference_satisfies_strengthened deadline hpos
  let fRef : RestrictionCase × ℕ → Bool :=
    fun p => (referenceRestriction deadline p.1 p.2).restricted
  have hfRef_intake : timelyIntakeOnBool deadline fRef := by
    refine ⟨fun _ _ => rfl, ?_⟩
    intro c hrep hnref
    change (referenceRestriction deadline c 0).restricted = true
    have hprot : referenceProtocol.protectNow c.reports c.witnesses = true :=
      hstr.allTwelve 0 c.reports c.witnesses hrep
    rw [hstr.boundedReview.intake c, hprot]
    simp [hnref]
  have htop_passes : timelyIntakeOnBool deadline (fun _ => ⊤) :=
    monotone_contract_admits_top
      ((monotone_iff_upwardClosed (timelyIntakeOnBool deadline)).mpr
        (timelyIntakeOnBool_upwardClosed deadline))
      ⟨fRef, hfRef_intake⟩
  have htop_fails_exp : ¬ expiresAtDeadlineOnBool deadline (fun _ => ⊤) := by
    intro hexp
    let c₀ : RestrictionCase := ⟨0, {0}, ∅, fun _ => .active, fun _ => .unresolved⟩
    exact Bool.noConfusion (hexp c₀)
  have hnonmono_exp :
      ¬ (∀ f g : RestrictionCase × ℕ → Bool,
        (∀ p, f p ≤ g p) → expiresAtDeadlineOnBool deadline f →
          expiresAtDeadlineOnBool deadline g) := by
    have hwit : ∃ f, ∀ b, restrictionContracts deadline b f := by
      refine ⟨fRef, ?_⟩
      intro b
      cases b with
      | false => exact hfRef_intake
      | true => exact hstr.boundedReview.expires
    have hexcl : ¬ ∀ b, restrictionContracts deadline b (fun _ => ⊤) := by
      intro hall
      exact htop_fails_exp (hall true)
    obtain ⟨b, hb⟩ := excluding_top_policy_requires_non_monotone_contract
      (restrictionContracts deadline) hwit hexcl
    cases b with
    | false => exact False.elim (hb (timelyIntakeOnBool_upwardClosed deadline))
    | true => exact hb
  have hfreeze := timely_reviews_can_still_freeze deadline
  dsimp only at hfreeze
  dsimp only
  exact ⟨htop_passes, htop_fails_exp, hnonmono_exp, hfreeze.1, hfreeze.2⟩

end SafeguardingSuiteBridge

/-! ## Section 3: Bellman Stopping-Time Recurrence and Finite Due-Process Ceiling -/

section BellmanDelayedDisclosure

/-- Effective per-period institutional protection hazard `q = d * (1 - α)` given per-period
disclosure rate `d` and institutional inaction rate `α`. -/
def effectiveActionRate (d α : ℚ) : ℚ :=
  d * (1 - α)

/-- Closed-form Bellman expected stopping time (in periods) from `k` accumulated actionable
reports to threshold `w` under disclosure rate `d` and institutional inaction rate `α`. -/
def bellmanStoppingTime (d α : ℚ) (w k : ℕ) : ℚ :=
  ((w - k : ℕ) : ℚ) / effectiveActionRate d α

/-- Dimensionless expected-harm multiplier comparing immediate single-report bounded protection
(`w = 1, α = 0`) against a gated/inaction regime `(w, α)` under disclosure rate `d` and
false-report ceiling `fMax`. -/
def bellmanHarmMultiplier (fMax d α : ℚ) (w : ℕ) : ℚ :=
  ((1 - fMax) / fMax) * (((w : ℚ) - 1 + α) / (d * (1 - α)))

/-- Finite rational due-process hold duration ceiling `T_max`: immediate single-report bounded
protection strictly dominates `(w, α)` for `T < T_max` and strictly reverses for `T > T_max`. -/
def dueProcessHoldCeiling (fMax d α H c₀ : ℚ) (w : ℕ) : ℚ :=
  ((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α)))

/-- Total expected harm under immediate single-report bounded interim protection (`w = 1, α = 0`,
hold duration `T`, wrongful-hold cost rate `c₀`, per-period abuse harm `H`, false-report
ceiling `fMax`, disclosure hazard `d`). -/
def totalHarmImmediate (fMax d H c₀ T : ℚ) : ℚ :=
  (1 - fMax) * H * (1 / d) + fMax * (c₀ * T)

/-- Total expected harm under delayed/gated policy with initial expected stopping time `V₀`
and zero interim hold cost before threshold `w`. -/
def totalHarmDelayed (fMax H V₀ : ℚ) : ℚ :=
  (1 - fMax) * H * V₀

theorem effectiveActionRate_pos {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) :
    0 < effectiveActionRate d α :=
  mul_pos hd (sub_pos.mpr hα1)

theorem bellmanStoppingTime_self (d α : ℚ) (w : ℕ) :
    bellmanStoppingTime d α w w = 0 := by
  simp only [bellmanStoppingTime, Nat.sub_self, Nat.cast_zero, zero_div]

theorem bellmanStoppingTime_zero (d α : ℚ) (w : ℕ) :
    bellmanStoppingTime d α w 0 = (w : ℚ) / (d * (1 - α)) := by
  simp only [bellmanStoppingTime, effectiveActionRate, Nat.sub_zero]

theorem dueProcessHoldCeiling_eq_multiplier_mul (fMax d α H c₀ : ℚ) (w : ℕ) :
    dueProcessHoldCeiling fMax d α H c₀ w = bellmanHarmMultiplier fMax d α w * (H / c₀) := by
  unfold dueProcessHoldCeiling bellmanHarmMultiplier
  ring

/-- Existence: the closed-form function `bellmanStoppingTime d α w` satisfies the exact
Bellman stopping-time recurrence for every `k < w`. -/
theorem bellmanStoppingTime_satisfies_recurrence
    {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) (w : ℕ) :
    ∀ k < w,
      bellmanStoppingTime d α w k =
        1 + (1 - d * (1 - α)) * bellmanStoppingTime d α w k +
          (d * (1 - α)) * bellmanStoppingTime d α w (k + 1) := by
  intro k hk
  have hq_ne : d * (1 - α) ≠ 0 := ne_of_gt (mul_pos hd (sub_pos.mpr hα1))
  have hsub : w - k = (w - (k + 1)) + 1 := by omega
  unfold bellmanStoppingTime effectiveActionRate
  rw [hsub, Nat.cast_add_one]
  set q : ℚ := d * (1 - α)
  set r : ℚ := ((w - (k + 1) : ℕ) : ℚ)
  have h1 : q * ((r + 1) / q) = r + 1 := mul_div_cancel₀ (r + 1) hq_ne
  have h2 : q * (r / q) = r := mul_div_cancel₀ r hq_ne
  have hexp :
      1 + (1 - q) * ((r + 1) / q) + q * (r / q) =
        (r + 1) / q + 1 - q * ((r + 1) / q) + q * (r / q) := by
    ring
  rw [hexp, h1, h2]
  ring

/-- **Bellman Stopping-Time Recurrence Solution (Closed Form and Uniqueness).**
For any disclosure rate `d > 0`, institutional inaction rate `α < 1`, effective action rate
`q = d * (1 - α)`, and threshold `w : ℕ`, ANY value function `V : ℕ → ℚ` satisfying
`V w = 0` and `∀ k < w, V k = 1 + (1 - q) * V k + q * V (k + 1)` uniquely satisfies
`∀ k ≤ w, V k = ((w - k : ℕ) : ℚ) / (d * (1 - α))`, and in particular
`V 0 = (w : ℚ) / (d * (1 - α))`. -/
theorem bellman_delayed_disclosure_solution
    {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) (w : ℕ) (V : ℕ → ℚ)
    (hVw : V w = 0)
    (hrec : ∀ k < w,
      V k = 1 + (1 - d * (1 - α)) * V k + (d * (1 - α)) * V (k + 1)) :
    (∀ k ≤ w, V k = ((w - k : ℕ) : ℚ) / (d * (1 - α))) ∧
    V 0 = (w : ℚ) / (d * (1 - α)) := by
  set q : ℚ := d * (1 - α)
  have hq_pos : 0 < q := mul_pos hd (sub_pos.mpr hα1)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hback : ∀ m : ℕ, m ≤ w → V (w - m) = (m : ℚ) / q := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hVw, Nat.cast_zero, zero_div]
    | succ m ih =>
      intro hm1
      have hk_lt : w - (m + 1) < w := by omega
      have hk_succ : w - (m + 1) + 1 = w - m := by omega
      have hstep := hrec (w - (m + 1)) hk_lt
      rw [hk_succ, ih (by omega), mul_div_cancel₀ (m : ℚ) hq_ne] at hstep
      have hexp :
          1 + (1 - q) * V (w - (m + 1)) + (m : ℚ) =
            V (w - (m + 1)) - V (w - (m + 1)) * q + ((m : ℚ) + 1) := by
        ring
      rw [hexp] at hstep
      have hmul : V (w - (m + 1)) * q = ((m + 1 : ℕ) : ℚ) := by
        rw [Nat.cast_add_one]
        linarith
      exact (eq_div_iff hq_ne).mpr hmul
  have hall : ∀ k ≤ w, V k = ((w - k : ℕ) : ℚ) / q := by
    intro k hk
    have hsub : w - (w - k) = k := by omega
    have hval := hback (w - k) (by omega)
    rwa [hsub] at hval
  refine ⟨hall, ?_⟩
  have h0 := hall 0 (Nat.zero_le w)
  rwa [Nat.sub_zero] at h0

/-- Uniqueness corollary: any two Bellman solutions sharing boundary condition `V w = 0` agree
identically at every state `k ≤ w`. -/
theorem bellman_delayed_disclosure_unique
    {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) (w : ℕ) (V₁ V₂ : ℕ → ℚ)
    (hV₁w : V₁ w = 0)
    (hrec₁ : ∀ k < w,
      V₁ k = 1 + (1 - d * (1 - α)) * V₁ k + (d * (1 - α)) * V₁ (k + 1))
    (hV₂w : V₂ w = 0)
    (hrec₂ : ∀ k < w,
      V₂ k = 1 + (1 - d * (1 - α)) * V₂ k + (d * (1 - α)) * V₂ (k + 1)) :
    ∀ k ≤ w, V₁ k = V₂ k := by
  have h1 := (bellman_delayed_disclosure_solution hd hα1 w V₁ hV₁w hrec₁).1
  have h2 := (bellman_delayed_disclosure_solution hd hα1 w V₂ hV₂w hrec₂).1
  intro k hk
  rw [h1 k hk, h2 k hk]

/-- Exact excess exposure time `(V 0 - 1 / d)` suffered under `(w, α)` relative to immediate
single-report protection (`w = 1, α = 0`). -/
theorem bellman_excess_delay_eq
    {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) (w : ℕ) :
    (w : ℚ) / (d * (1 - α)) - 1 / d = ((w : ℚ) - 1 + α) / (d * (1 - α)) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hq_ne : d * (1 - α) ≠ 0 := ne_of_gt (mul_pos hd h1α_pos)
  rw [eq_div_iff hq_ne]
  calc
    ((w : ℚ) / (d * (1 - α)) - 1 / d) * (d * (1 - α))
        = (d * (1 - α)) * ((w : ℚ) / (d * (1 - α))) - (d * (1 / d)) * (1 - α) := by ring
    _ = (w : ℚ) - 1 * (1 - α) := by
          rw [mul_div_cancel₀ (w : ℚ) hq_ne, mul_div_cancel₀ (1 : ℚ) hd_ne]
    _ = (w : ℚ) - 1 + α := by ring

/-- **Super-Additive Decomposition of Excess Exposure Delay.**
Excess exposure time separates cleanly into:
1. pure multi-witness gating delay `(w - 1) / d` (with zero inaction),
2. single-report inaction delay `α / (d * (1 - α))` (at `w = 1`), and
3. a super-additive interaction term `((w - 1) * α) / (d * (1 - α))` that is strictly positive
   whenever both multi-witness gating (`w ≥ 2`) and institutional inaction (`α > 0`) occur
   together. -/
theorem bellman_excess_delay_superadditive_decomposition
    {d α : ℚ} (hd : 0 < d) (hα1 : α < 1) (w : ℕ) :
    ((w : ℚ) - 1 + α) / (d * (1 - α)) =
      ((w : ℚ) - 1) / d + α / (d * (1 - α)) + (((w : ℚ) - 1) * α) / (d * (1 - α)) := by
  have hd_ne : d ≠ 0 := ne_of_gt hd
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hq_ne : d * (1 - α) ≠ 0 := ne_of_gt (mul_pos hd h1α_pos)
  rw [eq_comm, eq_div_iff hq_ne]
  calc
    (((w : ℚ) - 1) / d + α / (d * (1 - α)) + (((w : ℚ) - 1) * α) / (d * (1 - α))) *
        (d * (1 - α))
        = (d * (((w : ℚ) - 1) / d)) * (1 - α) +
          (d * (1 - α)) * (α / (d * (1 - α))) +
          (d * (1 - α)) * ((((w : ℚ) - 1) * α) / (d * (1 - α))) := by ring
    _ = ((w : ℚ) - 1) * (1 - α) + α + ((w : ℚ) - 1) * α := by
          rw [mul_div_cancel₀ ((w : ℚ) - 1) hd_ne, mul_div_cancel₀ α hq_ne,
            mul_div_cancel₀ (((w : ℚ) - 1) * α) hq_ne]
    _ = (w : ℚ) - 1 + α := by ring

/-- Strict comparative statics of the Bellman expected stopping time `V 0`:
higher report threshold `w`, higher institutional inaction `α`, and lower disclosure rate `d`
each strictly lengthen expected exposure duration. -/
theorem bellman_stopping_time_strictly_monotone :
    (∀ {d α : ℚ} {w₁ w₂ : ℕ}, 0 < d → α < 1 → w₁ < w₂ →
      bellmanStoppingTime d α w₁ 0 < bellmanStoppingTime d α w₂ 0) ∧
    (∀ {d α₁ α₂ : ℚ} {w : ℕ}, 0 < d → α₁ < α₂ → α₂ < 1 → 1 ≤ w →
      bellmanStoppingTime d α₁ w 0 < bellmanStoppingTime d α₂ w 0) ∧
    (∀ {d₁ d₂ α : ℚ} {w : ℕ}, 0 < d₁ → d₁ < d₂ → α < 1 → 1 ≤ w →
      bellmanStoppingTime d₂ α w 0 < bellmanStoppingTime d₁ α w 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d α w₁ w₂ hd hα1 hw
    rw [bellmanStoppingTime_zero, bellmanStoppingTime_zero]
    have hw' : (w₁ : ℚ) < (w₂ : ℚ) := by exact_mod_cast hw
    exact div_lt_div_of_pos_right hw' (mul_pos hd (sub_pos.mpr hα1))
  · intro d α₁ α₂ w hd hα12 hα21 hw
    rw [bellmanStoppingTime_zero, bellmanStoppingTime_zero]
    have hw_pos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (show 0 < w by omega)
    have hq2_pos : 0 < d * (1 - α₂) := mul_pos hd (sub_pos.mpr hα21)
    have hα_sub : 1 - α₂ < 1 - α₁ := by linarith
    have hq_lt : d * (1 - α₂) < d * (1 - α₁) := mul_lt_mul_of_pos_left hα_sub hd
    exact div_lt_div_of_pos_left hw_pos hq2_pos hq_lt
  · intro d₁ d₂ α w hd1 hd12 hα1 hw
    rw [bellmanStoppingTime_zero, bellmanStoppingTime_zero]
    have hw_pos : (0 : ℚ) < (w : ℚ) := by exact_mod_cast (show 0 < w by omega)
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hq1_pos : 0 < d₁ * (1 - α) := mul_pos hd1 h1α_pos
    have hq_lt : d₁ * (1 - α) < d₂ * (1 - α) := mul_lt_mul_of_pos_right hd12 h1α_pos
    exact div_lt_div_of_pos_left hw_pos hq1_pos hq_lt

private theorem ceiling_div_identity
    {d α fMax H c₀ : ℚ} (hf0 : 0 < fMax) (hc0 : 0 < c₀) (w : ℕ) :
    ((1 - fMax) * H * (((w : ℚ) - 1 + α) / (d * (1 - α)))) / (fMax * c₀) =
      ((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α))) := by
  have hf_ne : fMax ≠ 0 := ne_of_gt hf0
  have hc_ne : c₀ ≠ 0 := ne_of_gt hc0
  have hfc_ne : fMax * c₀ ≠ 0 := ne_of_gt (mul_pos hf0 hc0)
  rw [eq_comm, eq_div_iff hfc_ne]
  calc
    ((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α))) * (fMax * c₀)
        = (fMax * ((1 - fMax) / fMax)) * (c₀ * (H / c₀)) *
            (((w : ℚ) - 1 + α) / (d * (1 - α))) := by ring
    _ = (1 - fMax) * H * (((w : ℚ) - 1 + α) / (d * (1 - α))) := by
          rw [mul_div_cancel₀ (1 - fMax) hf_ne, mul_div_cancel₀ H hc_ne]

/-- **Bellman Safeguarding Due-Process Window Equivalence.**
For ANY value function `V : ℕ → ℚ` solving the Bellman delayed-disclosure recurrence under
`0 < d`, `α < 1`, `0 < fMax`, and `0 < c₀`, immediate single-report bounded interim protection
(`w = 1, α = 0`, duration `T`, cost rate `c₀`) has strictly smaller expected wrongful-hold cost
than the expected ongoing abuse harm saved over `(w, α)` if and only if `T` lies strictly below
the exact rational due-process ceiling
`((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α)))`. -/
theorem bellman_safeguarding_window_iff
    {d α fMax H c₀ T : ℚ} {w : ℕ}
    (hd : 0 < d) (hα1 : α < 1)
    (hf0 : 0 < fMax) (hc0 : 0 < c₀)
    (V : ℕ → ℚ)
    (hVw : V w = 0)
    (hrec : ∀ k < w,
      V k = 1 + (1 - d * (1 - α)) * V k + (d * (1 - α)) * V (k + 1)) :
    fMax * (c₀ * T) < (1 - fMax) * H * (V 0 - 1 / d) ↔
      T < ((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α))) := by
  have hV0 : V 0 = (w : ℚ) / (d * (1 - α)) :=
    (bellman_delayed_disclosure_solution hd hα1 w V hVw hrec).2
  have hdiff : V 0 - 1 / d = ((w : ℚ) - 1 + α) / (d * (1 - α)) := by
    rw [hV0]
    exact bellman_excess_delay_eq hd hα1 w
  have hfc_pos : 0 < fMax * c₀ := mul_pos hf0 hc0
  have hceil := ceiling_div_identity (d := d) (α := α) (H := H) hf0 hc0 w
  have hmul : fMax * (c₀ * T) = T * (fMax * c₀) := by ring
  rw [hdiff, ← hceil, lt_div_iff₀ hfc_pos, hmul]

/-- **Upper-Side Reversal Equivalence (Indefinite / Excessive Hold Failure).**
Above the exact rational due-process ceiling `T_max`, expected harm strictly reverses:
wrongful-hold expected cost strictly exceeds expected ongoing abuse harm saved over `(w, α)`. -/
theorem bellman_unbounded_hold_reversal_iff
    {d α fMax H c₀ T : ℚ} {w : ℕ}
    (hd : 0 < d) (hα1 : α < 1)
    (hf0 : 0 < fMax) (hc0 : 0 < c₀)
    (V : ℕ → ℚ)
    (hVw : V w = 0)
    (hrec : ∀ k < w,
      V k = 1 + (1 - d * (1 - α)) * V k + (d * (1 - α)) * V (k + 1)) :
    (1 - fMax) * H * (V 0 - 1 / d) < fMax * (c₀ * T) ↔
      ((1 - fMax) / fMax) * (H / c₀) * (((w : ℚ) - 1 + α) / (d * (1 - α))) < T := by
  have hV0 : V 0 = (w : ℚ) / (d * (1 - α)) :=
    (bellman_delayed_disclosure_solution hd hα1 w V hVw hrec).2
  have hdiff : V 0 - 1 / d = ((w : ℚ) - 1 + α) / (d * (1 - α)) := by
    rw [hV0]
    exact bellman_excess_delay_eq hd hα1 w
  have hfc_pos : 0 < fMax * c₀ := mul_pos hf0 hc0
  have hceil := ceiling_div_identity (d := d) (α := α) (H := H) hf0 hc0 w
  have hmul : fMax * (c₀ * T) = T * (fMax * c₀) := by ring
  rw [hdiff, ← hceil, div_lt_iff₀ hfc_pos, hmul]

/-- Exact total-expected-harm formulation of both sides of the Bellman due-process boundary. -/
theorem bellman_total_harm_comparison_iff
    {d α fMax H c₀ T : ℚ} {w : ℕ}
    (hd : 0 < d) (hα1 : α < 1)
    (hf0 : 0 < fMax) (hc0 : 0 < c₀)
    (V : ℕ → ℚ)
    (hVw : V w = 0)
    (hrec : ∀ k < w,
      V k = 1 + (1 - d * (1 - α)) * V k + (d * (1 - α)) * V (k + 1)) :
    (totalHarmImmediate fMax d H c₀ T < totalHarmDelayed fMax H (V 0) ↔
      T < dueProcessHoldCeiling fMax d α H c₀ w) ∧
    (totalHarmDelayed fMax H (V 0) < totalHarmImmediate fMax d H c₀ T ↔
      dueProcessHoldCeiling fMax d α H c₀ w < T) := by
  have hwin := bellman_safeguarding_window_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec
  have hrev := bellman_unbounded_hold_reversal_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec
  have hsub_lt :
      totalHarmImmediate fMax d H c₀ T < totalHarmDelayed fMax H (V 0) ↔
        fMax * (c₀ * T) < (1 - fMax) * H * (V 0 - 1 / d) := by
    unfold totalHarmImmediate totalHarmDelayed
    have hlin :
        (1 - fMax) * H * (V 0 - 1 / d) =
          (1 - fMax) * H * V 0 - (1 - fMax) * H * (1 / d) := by
      ring
    rw [hlin]
    constructor <;> intro h <;> linarith
  have hsub_gt :
      totalHarmDelayed fMax H (V 0) < totalHarmImmediate fMax d H c₀ T ↔
        (1 - fMax) * H * (V 0 - 1 / d) < fMax * (c₀ * T) := by
    unfold totalHarmImmediate totalHarmDelayed
    have hlin :
        (1 - fMax) * H * (V 0 - 1 / d) =
          (1 - fMax) * H * V 0 - (1 - fMax) * H * (1 / d) := by
      ring
    rw [hlin]
    constructor <;> intro h <;> linarith
  exact ⟨hsub_lt.trans hwin, hsub_gt.trans hrev⟩

/-- **Two-Sided Due-Process Boundary Theorem.**
Whenever multi-witness gating (`w ≥ 2`) or positive institutional inaction (`α > 0`) is
present (with `1 ≤ w`, `0 ≤ α < 1`, `0 < d`, `0 < fMax < 1`, `0 < H`, `0 < c₀`), the finite
rational ceiling `T_max = dueProcessHoldCeiling fMax d α H c₀ w` is strictly positive and
splits hold durations cleanly into two regimes:
1. **Below `T_max`:** the open due-process window `(0, T_max)` is non-empty, and every hold
   duration `T < T_max` makes immediate single-report bounded protection strictly dominate
   `(w, α)` in expected harm.
2. **Above `T_max`:** every hold duration `T > T_max` strictly reverses expected harm, so NO
   unbounded or indefinite hold policy (`∀ B, ∃ n, B < T_seq n`) can maintain dominance.
Together, both regimes jointly force BOTH immediate single-report protection (`w = 1, α = 0`)
AND finite bounded review deadlines (`T < T_max < ∞`). -/
theorem bellman_due_process_two_sided_boundary
    {d α fMax H c₀ : ℚ} {w : ℕ}
    (hd : 0 < d) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hf0 : 0 < fMax) (hf1 : fMax < 1)
    (hH : 0 < H) (hc0 : 0 < c₀)
    (hw : 1 ≤ w) (hdelay : 2 ≤ w ∨ 0 < α)
    (V : ℕ → ℚ)
    (hVw : V w = 0)
    (hrec : ∀ k < w,
      V k = 1 + (1 - d * (1 - α)) * V k + (d * (1 - α)) * V (k + 1)) :
    let T_max := dueProcessHoldCeiling fMax d α H c₀ w
    0 < T_max ∧
    (∃ T : ℚ, 0 < T ∧ T < T_max ∧
      fMax * (c₀ * T) < (1 - fMax) * H * (V 0 - 1 / d)) ∧
    (∀ T : ℚ, T < T_max →
      fMax * (c₀ * T) < (1 - fMax) * H * (V 0 - 1 / d) ∧
      totalHarmImmediate fMax d H c₀ T < totalHarmDelayed fMax H (V 0)) ∧
    (∀ T : ℚ, T_max < T →
      (1 - fMax) * H * (V 0 - 1 / d) < fMax * (c₀ * T) ∧
      totalHarmDelayed fMax H (V 0) < totalHarmImmediate fMax d H c₀ T) ∧
    (∀ T_seq : ℕ → ℚ, (∀ B : ℚ, ∃ n : ℕ, B < T_seq n) →
      ∃ n : ℕ,
        (1 - fMax) * H * (V 0 - 1 / d) < fMax * (c₀ * T_seq n) ∧
        totalHarmDelayed fMax H (V 0) < totalHarmImmediate fMax d H c₀ (T_seq n)) := by
  dsimp only
  have hnum_pos : 0 < (w : ℚ) - 1 + α := by
    rcases hdelay with hw2 | hαpos
    · have hw2' : (2 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw2
      linarith
    · have hw1' : (1 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
      linarith
  have hq_pos : 0 < d * (1 - α) := mul_pos hd (sub_pos.mpr hα1)
  have hTmax_pos : 0 < dueProcessHoldCeiling fMax d α H c₀ w := by
    unfold dueProcessHoldCeiling
    exact mul_pos
      (mul_pos (div_pos (sub_pos.mpr hf1) hf0) (div_pos hH hc0))
      (div_pos hnum_pos hq_pos)
  have hbelow :
      ∀ T : ℚ, T < dueProcessHoldCeiling fMax d α H c₀ w →
        fMax * (c₀ * T) < (1 - fMax) * H * (V 0 - 1 / d) ∧
        totalHarmImmediate fMax d H c₀ T < totalHarmDelayed fMax H (V 0) := by
    intro T hT
    exact ⟨(bellman_safeguarding_window_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec).mpr hT,
      (bellman_total_harm_comparison_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec).1.mpr hT⟩
  have habove :
      ∀ T : ℚ, dueProcessHoldCeiling fMax d α H c₀ w < T →
        (1 - fMax) * H * (V 0 - 1 / d) < fMax * (c₀ * T) ∧
        totalHarmDelayed fMax H (V 0) < totalHarmImmediate fMax d H c₀ T := by
    intro T hT
    exact ⟨(bellman_unbounded_hold_reversal_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec).mpr hT,
      (bellman_total_harm_comparison_iff (H := H) (T := T) hd hα1 hf0 hc0 V hVw hrec).2.mpr hT⟩
  refine ⟨hTmax_pos, ?_, hbelow, habove, ?_⟩
  · have hhalf_pos : 0 < dueProcessHoldCeiling fMax d α H c₀ w / 2 := by linarith
    have hhalf_lt : dueProcessHoldCeiling fMax d α H c₀ w / 2 <
        dueProcessHoldCeiling fMax d α H c₀ w := by linarith
    exact ⟨dueProcessHoldCeiling fMax d α H c₀ w / 2, hhalf_pos, hhalf_lt,
      (hbelow (dueProcessHoldCeiling fMax d α H c₀ w / 2) hhalf_lt).1⟩
  · intro T_seq hunb
    obtain ⟨n, hn⟩ := hunb (dueProcessHoldCeiling fMax d α H c₀ w)
    exact ⟨n, habove (T_seq n) hn⟩

/-- Boundary sanity check: at the immediate baseline `(w = 1, α = 0)`, excess exposure delay
and the marginal hold ceiling vanish identically (`0`). -/
theorem bellman_ceiling_zero_at_immediate_baseline
    (d fMax H c₀ : ℚ) :
    bellmanStoppingTime d 0 1 0 - 1 / d = 0 ∧
    dueProcessHoldCeiling fMax d 0 H c₀ 1 = 0 := by
  constructor
  · rw [bellmanStoppingTime_zero]
    simp only [Nat.cast_one, sub_zero, mul_one, sub_self]
  · unfold dueProcessHoldCeiling
    simp only [Nat.cast_one, sub_self, add_zero, zero_div, mul_zero]

end BellmanDelayedDisclosure

/-! ## Section 4: IICSA + Ferguson Calibrated 86x Dominance Corollary -/

section EmpiricalCalibration

private theorem iicsa_inaction_exact :
    boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "no_action_taken_given_contemporaneous_disclosure" = (47 / 100 : ℚ) := by
  have hbase := safeguarding_iicsa_ferguson_protection_threshold
  dsimp only at hbase
  exact hbase.1

private theorem ferguson_static_gt_ten :
    (10 : ℚ) <
      (1 - boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
        "confirmed_false_sexual_assault_report_rate_95ci") /
      boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
        "confirmed_false_sexual_assault_report_rate_95ci" := by
  have hbase := safeguarding_iicsa_ferguson_protection_threshold
  dsimp only at hbase
  exact hbase.2.2.2.2.2.2.2.1

private theorem iicsa_nondisclosure_exact :
    boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "truth_project_did_not_disclose_at_time" = (67 / 100 : ℚ) := by
  decide +kernel

private theorem ferguson_false_report_upper_exact :
    boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
      "confirmed_false_sexual_assault_report_rate_95ci" = (89 / 1000 : ℚ) := by
  decide +kernel

private theorem au_rc_mean_delay_exact :
    boundPoint "SRC.EMP.DISCLOSURE.DELAY"
      "mean_institutional_disclosure_delay_years" = (239 / 10 : ℚ) := by
  decide +kernel

/-- **IICSA + Ferguson Calibrated 86x Dominance Theorem.**
Reading exact primary-source bounds directly from `SRC.EMP.SAFEGUARDING.IICSA`
(`α = 47/100` institutional inaction, `nondisclosure = 67/100` giving `d = 33/100`) and
`SRC.EMPX.FERGUSON.FALSE.REPORT.2016` (`fMax = 89/1000`, upper 95% CI ceiling) via
`boundPoint` / `boundUpper` in `DDF.Kernel.EmpiricalCalibrationFoundations` (and inheriting
the baseline inaction and `> 10` static dominance factor from
`safeguarding_iicsa_ferguson_protection_threshold`):
1. The static one-shot odds factor `(1 - fMax) / fMax` equals `911 / 89` (`10 < 911/89 < 11`).
2. Under two-witness gating (`w = 2`) with IICSA inaction (`α = 47/100`) and contemporaneous
   disclosure rate (`d = 33/100`), the Bellman expected stopping time equals `20000 / 1749`
   periods and the excess delay over immediate single-report action equals `4900 / 583` periods.
3. The dimensionless Bellman expected-harm multiplier
   `((1 - fMax) / fMax) * ((2 - 1 + α) / (d * (1 - α)))` equals exactly `4463900 / 51887`,
   strictly raising the dominance factor from `> 10` (static one-shot) to `> 86` (strictly
   more than `8x` the static factor and strictly below `87`).
4. For EVERY `H > 0`, `c₀ > 0`, and hold duration `T`, the finite due-process ceiling
   `(4463900 / 51887) * (H / c₀)` is exact on both sides: every bounded hold with
   `T ≤ 86 * (H / c₀)` strictly minimizes expected harm relative to two-witness IICSA gating,
   whereas every excessive hold with `87 * (H / c₀) ≤ T` strictly reverses expected harm. -/
theorem iicsa_ferguson_bellman_86x_dominance :
    let α := boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "no_action_taken_given_contemporaneous_disclosure"
    let nondisclosure := boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "truth_project_did_not_disclose_at_time"
    let d := 1 - nondisclosure
    let fMax := boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
      "confirmed_false_sexual_assault_report_rate_95ci"
    let staticFactor := (1 - fMax) / fMax
    let bellmanFactor := bellmanHarmMultiplier fMax d α 2
    α = 47 / 100 ∧
    nondisclosure = 67 / 100 ∧
    d = 33 / 100 ∧
    fMax = 89 / 1000 ∧
    staticFactor = 911 / 89 ∧
    (10 : ℚ) < staticFactor ∧
    staticFactor < 11 ∧
    bellmanStoppingTime d α 2 0 = 20000 / 1749 ∧
    bellmanStoppingTime d α 2 0 - 1 / d = 4900 / 583 ∧
    bellmanFactor = 4463900 / 51887 ∧
    (86 : ℚ) < bellmanFactor ∧
    bellmanFactor < 87 ∧
    8 * staticFactor < bellmanFactor ∧
    (∀ H c₀ T : ℚ, 0 < H → 0 < c₀ →
      (fMax * (c₀ * T) < (1 - fMax) * H * (bellmanStoppingTime d α 2 0 - 1 / d) ↔
        T < (4463900 / 51887 : ℚ) * (H / c₀)) ∧
      ((1 - fMax) * H * (bellmanStoppingTime d α 2 0 - 1 / d) < fMax * (c₀ * T) ↔
        (4463900 / 51887 : ℚ) * (H / c₀) < T) ∧
      (T ≤ 86 * (H / c₀) →
        fMax * (c₀ * T) < (1 - fMax) * H * (bellmanStoppingTime d α 2 0 - 1 / d)) ∧
      (87 * (H / c₀) ≤ T →
        (1 - fMax) * H * (bellmanStoppingTime d α 2 0 - 1 / d) < fMax * (c₀ * T))) := by
  dsimp only
  refine ⟨iicsa_inaction_exact, iicsa_nondisclosure_exact, ?_, ferguson_false_report_upper_exact,
    ?_, ferguson_static_gt_ten, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iicsa_nondisclosure_exact]; norm_num
  · rw [ferguson_false_report_upper_exact]; norm_num
  · rw [ferguson_false_report_upper_exact]; norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, bellmanStoppingTime_zero]; norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, bellmanStoppingTime_zero]; norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
    unfold bellmanHarmMultiplier
    norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
    unfold bellmanHarmMultiplier
    norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
    unfold bellmanHarmMultiplier
    norm_num
  · rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
    unfold bellmanHarmMultiplier
    norm_num
  · intro H c₀ T hH hc0
    rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
    have hd_pos : (0 : ℚ) < 1 - 67 / 100 := by norm_num
    have hα_lt : (47 / 100 : ℚ) < 1 := by norm_num
    have hf_pos : (0 : ℚ) < 89 / 1000 := by norm_num
    have hV_end : bellmanStoppingTime (1 - 67 / 100) (47 / 100) 2 2 = 0 :=
      bellmanStoppingTime_self (1 - 67 / 100) (47 / 100) 2
    have hV_rec := bellmanStoppingTime_satisfies_recurrence hd_pos hα_lt 2
    have hwin := bellman_safeguarding_window_iff (H := H) (T := T)
      hd_pos hα_lt hf_pos hc0 (bellmanStoppingTime (1 - 67 / 100) (47 / 100) 2) hV_end hV_rec
    have hrev := bellman_unbounded_hold_reversal_iff (H := H) (T := T)
      hd_pos hα_lt hf_pos hc0 (bellmanStoppingTime (1 - 67 / 100) (47 / 100) 2) hV_end hV_rec
    have hconst :
        ((1 - (89 / 1000 : ℚ)) / (89 / 1000)) *
          ((((2 : ℕ) : ℚ) - 1 + 47 / 100) / ((1 - 67 / 100) * (1 - 47 / 100))) =
          (4463900 / 51887 : ℚ) := by
      norm_num
    have hceil :
        ((1 - (89 / 1000 : ℚ)) / (89 / 1000)) * (H / c₀) *
          ((((2 : ℕ) : ℚ) - 1 + 47 / 100) / ((1 - 67 / 100) * (1 - 47 / 100))) =
          (4463900 / 51887 : ℚ) * (H / c₀) := by
      calc
        ((1 - (89 / 1000 : ℚ)) / (89 / 1000)) * (H / c₀) *
            ((((2 : ℕ) : ℚ) - 1 + 47 / 100) / ((1 - 67 / 100) * (1 - 47 / 100)))
            = (((1 - (89 / 1000 : ℚ)) / (89 / 1000)) *
                ((((2 : ℕ) : ℚ) - 1 + 47 / 100) / ((1 - 67 / 100) * (1 - 47 / 100)))) *
                (H / c₀) := by ring
        _ = (4463900 / 51887 : ℚ) * (H / c₀) := by rw [hconst]
    rw [hceil] at hwin hrev
    have hHc : 0 < H / c₀ := div_pos hH hc0
    refine ⟨hwin, hrev, ?_, ?_⟩
    · intro hT86
      have h86 : (86 : ℚ) * (H / c₀) < (4463900 / 51887 : ℚ) * (H / c₀) :=
        mul_lt_mul_of_pos_right (show (86 : ℚ) < 4463900 / 51887 by norm_num) hHc
      exact hwin.mpr (lt_of_le_of_lt hT86 h86)
    · intro hT87
      have h87 : (4463900 / 51887 : ℚ) * (H / c₀) < (87 : ℚ) * (H / c₀) :=
        mul_lt_mul_of_pos_right (show (4463900 / 51887 : ℚ) < 87 by norm_num) hHc
      exact hrev.mpr (lt_of_lt_of_le h87 hT87)

/-- **Calibrated Super-Additive Interaction Corollary.**
At the registered IICSA + Ferguson parameters, two-witness gating alone (`w = 2, α = 0`)
yields multiplier `91100 / 2937 > 31`, institutional inaction alone (`w = 1, α = 47/100`)
yields `4281700 / 155661 > 27`, and their combination (`w = 2, α = 47/100`) yields
`4463900 / 51887 > 86`, strictly exceeding the sum of the two isolated effects by an exact
interaction penalty of `4281700 / 155661 > 27`. -/
theorem iicsa_ferguson_superadditive_interaction :
    let α := boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "no_action_taken_given_contemporaneous_disclosure"
    let d := 1 - boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "truth_project_did_not_disclose_at_time"
    let fMax := boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
      "confirmed_false_sexual_assault_report_rate_95ci"
    let gatingOnly := bellmanHarmMultiplier fMax d 0 2
    let inactionOnly := bellmanHarmMultiplier fMax d α 1
    let combined := bellmanHarmMultiplier fMax d α 2
    gatingOnly = 91100 / 2937 ∧
    (31 : ℚ) < gatingOnly ∧
    inactionOnly = 4281700 / 155661 ∧
    (27 : ℚ) < inactionOnly ∧
    combined = 4463900 / 51887 ∧
    combined - (gatingOnly + inactionOnly) = 4281700 / 155661 ∧
    (27 : ℚ) < combined - (gatingOnly + inactionOnly) := by
  dsimp only
  rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, ferguson_false_report_upper_exact]
  unfold bellmanHarmMultiplier
  norm_num

/-- **Boundary Anchor: Stationary Hazard Benchmark vs. Right-Skewed Multi-Decade Latency.**
Directly reading `SRC.EMP.DISCLOSURE.DELAY` (`mean_institutional_disclosure_delay_years = 239/10`,
i.e., `23.9` years) alongside IICSA's stationary benchmark (`1 / d = 100/33 < 4`,
`V 0 = 20000/1749 < 12`), the stationary geometric benchmark under `d = 33/100` stays strictly
below the observed Australian Royal Commission mean delay (`20000 / 1749 < 239 / 10`),
confirming that the `86x` Bellman bound is conservative relative to multi-decade right-skewed
disclosure tails whenever periods are calibrated on annual timescales. -/
theorem iicsa_au_rc_stationary_vs_right_skewed_anchor :
    let α := boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "no_action_taken_given_contemporaneous_disclosure"
    let d := 1 - boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
      "truth_project_did_not_disclose_at_time"
    let auDelayYr := boundPoint "SRC.EMP.DISCLOSURE.DELAY"
      "mean_institutional_disclosure_delay_years"
    auDelayYr = 239 / 10 ∧
    1 / d = 100 / 33 ∧
    (1 / d) < 4 ∧
    bellmanStoppingTime d α 2 0 = 20000 / 1749 ∧
    bellmanStoppingTime d α 2 0 < 12 ∧
    bellmanStoppingTime d α 2 0 < auDelayYr := by
  dsimp only
  rw [iicsa_inaction_exact, iicsa_nondisclosure_exact, au_rc_mean_delay_exact,
    bellmanStoppingTime_zero]
  norm_num

/-- **Master Synthesis Theorem: Paper-Compliance Vacuums and Bellman Due-Process Window.**
Unifies all four structural results into a single verified statement:
1. Downward-closed safety contracts admit silent refusal (`silentRefusal` passes `AllTwelve`
   while violating non-antitone floor contracts `NonIgnoringParticipation` and
   `NonWithholdingRestoration`);
2. Upward-closed review-and-intake contracts admit permanent freezes (`timely_reviews_can_still_freeze`,
   requiring a non-monotone deadline expiration ceiling);
3. For any `(w, α)` with `w ≥ 2` or `α > 0`, the Bellman stopping-time recurrence uniquely
   yields a strictly positive finite due-process ceiling `T_max`, strictly favoring immediate
   single-report bounded protection below `T_max` and strictly reversing above `T_max`;
4. Under registered IICSA + Ferguson empirical bounds, the dimensionless Bellman dominance
   multiplier at `w = 2` equals `4463900 / 51887 > 86`, raising static `> 10` dominance
   more than eightfold while keeping the finite hold ceiling explicit. -/
theorem paper_compliance_vacuum_and_bellman_due_process_synthesis
    (deadline : ℕ) (hpos : 0 < deadline) :
    (AllTwelve silentRefusal ∧
      ¬ Contract.NonIgnoringParticipation silentRefusal.engage ∧
      ¬ Contract.NonWithholdingRestoration silentRefusal.grant ∧
      ∀ step d, ¬ StrengthenedSuite silentRefusal step d) ∧
    (timelyIntakeOnBool deadline (fun _ => ⊤) ∧
      ¬ expiresAtDeadlineOnBool deadline (fun _ => ⊤)) ∧
    (∀ {d α fMax H c₀ : ℚ} {w : ℕ},
      0 < d → 0 ≤ α → α < 1 → 0 < fMax → fMax < 1 → 0 < H → 0 < c₀ →
      1 ≤ w → (2 ≤ w ∨ 0 < α) →
      0 < dueProcessHoldCeiling fMax d α H c₀ w ∧
      (∀ T : ℚ, T < dueProcessHoldCeiling fMax d α H c₀ w →
        fMax * (c₀ * T) < (1 - fMax) * H * (bellmanStoppingTime d α w 0 - 1 / d)) ∧
      (∀ T : ℚ, dueProcessHoldCeiling fMax d α H c₀ w < T →
        (1 - fMax) * H * (bellmanStoppingTime d α w 0 - 1 / d) < fMax * (c₀ * T))) ∧
    (let α := boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
        "no_action_taken_given_contemporaneous_disclosure"
     let d := 1 - boundPoint "SRC.EMP.SAFEGUARDING.IICSA"
        "truth_project_did_not_disclose_at_time"
     let fMax := boundUpper "SRC.EMPX.FERGUSON.FALSE.REPORT.2016"
        "confirmed_false_sexual_assault_report_rate_95ci"
     bellmanHarmMultiplier fMax d α 2 = 4463900 / 51887 ∧
     (86 : ℚ) < bellmanHarmMultiplier fMax d α 2) := by
  have hvac := silentRefusal_paper_compliance_vacuum
  have hfrz := timely_reviews_indefinite_freeze_vacuum deadline hpos
  have hcal := iicsa_ferguson_bellman_86x_dominance
  dsimp only at hfrz hcal
  refine ⟨⟨hvac.2.2.2.2.1, hvac.2.2.2.2.2.1, hvac.2.2.2.2.2.2.1, hvac.2.2.2.2.2.2.2.1⟩,
    ⟨hfrz.1, hfrz.2.1⟩, ?_, ?_⟩
  · intro d α fMax H c₀ w hd hα0 hα1 hf0 hf1 hH hc0 hw hdelay
    have hV_end : bellmanStoppingTime d α w w = 0 := bellmanStoppingTime_self d α w
    have hV_rec := bellmanStoppingTime_satisfies_recurrence hd hα1 w
    have hbd := bellman_due_process_two_sided_boundary hd hα0 hα1 hf0 hf1 hH hc0 hw hdelay
      (bellmanStoppingTime d α w) hV_end hV_rec
    dsimp only at hbd
    exact ⟨hbd.1, fun T hT => (hbd.2.2.1 T hT).1, fun T hT => (hbd.2.2.2.1 T hT).1⟩
  · dsimp only
    exact ⟨hcal.2.2.2.2.2.2.2.2.2.1, hcal.2.2.2.2.2.2.2.2.2.2.1⟩

end EmpiricalCalibration

end DDF.FrontierDiscovery.PaperComplianceVacuumAndBellmanDisclosure
