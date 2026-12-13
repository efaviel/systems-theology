/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
import DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
import DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
import DDF.Economics.DebtUsuryAndJubileeResetDynamics
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Federated Covenant Networks vs. Extractive Empires Frontier

Within **systems theology**, this module lifts
`DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay` from a single
institution to competing multi-generational regimes and a 28-community covenant
federation wired on the 9-regular Ramanujan census graph `ramanujan28`.

## For Mathematical & Formal-Methods Researchers

- **Competing Multi-Generational Ledger Dynamics:** Couples a timely-Jubilee covenant community
  (`0 < T ≤ I.tMax`) paying upkeep `jubileeResetCost > 0` against an extractive empire on the
  exact same compounding `DebtUsuryAndJubileeResetDynamics.debt` ledger without reset. Proves
  short-horizon extractive rent advantage (`g < T`) alongside unavoidable long-horizon capture
  (`SealedAt` at `G* = I.tMax`), Goodhart proxy/true-value divergence, unbounded collateral
  blowup, and strictly negative net surplus past `collapseGenerationBound`.
- **Induced Honest-Subgraph Expander Routing & Pollaczek-Khinchine Ruin Suppression:** Strictly
  separates induced honest-only paths in `(G \ E_fault).induce badᶜ` (zero corrupt relays) from
  ambient reachability, proves a general `d`-regular `h`-expander giant-core resilience theorem
  plus full induced connectivity on `ramanujan28` under `16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51`,
  derives exact shock absorption `S ≤ |Q| * r_u` and exponential `pkStrictRuin` suppression
  across pooled reserves, and proves unique honest pure Nash equilibrium with `0` realized
  escrow spend and proper-coalition deviation resistance in the cross-community coupled game.
- **Capture-Lock Anti-Mimicry & Replicator Dominance:** Separates exogenous periodic resets from
  endogenous `captureLockedRun` (where any late cadence `T' > I.tMax` locks capture permanently
  and drives collateral past every `B : ℝ`), proving permanent dominance and replicator
  convergence `covenantShare → 1` under `FederatedViable Q.card`. Certified via a universe-closed
  master theorem (`levelParams = []`), constructive `#ddf_witness`, and 6 pruned proof-body
  transfers.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Operationalizes Rules 1, 5, and 7 of systems theology:
  extractive centralization is not dismissed by sermonizing; the model honestly proves that an
  extractive empire *outperforms* honest covenant communities over short horizons (`g < T`) and
  that isolated honest communities fail under shocks above `r_u`, before proving that federated
  mutual aid plus timely Jubilee strictly dominates over multi-generational horizons while
  attempting to imitate empire's delayed reset locks irreversible capture.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, the coupling of periodic
  debt reset, federated mutual accountability, and anti-extraction safeguards resonates with
  Leviticus 25 (periodic Jubilee release preventing permanent debt-bondage spirals),
  Deuteronomy 17:14-20 and 1 Samuel 8:10-18 (structural warnings against extractive royal
  centralization vs. bounded covenant governance), Proverbs 27:17 (mutual peer sharpening and
  honest-core verification), and Luke 16:10-12 (faithful stewardship of concrete ledgers).
- **Epistemic Boundary:** The Lean kernel verifies exact conditional dynamics, graph-cut
  bounds, and equilibrium properties given explicit parameters; it explicitly leaves open
  short-horizon defection incentives prior to the first reset and real-world correlated shocks.

## Detailed Technical Inventory

1. **Competing Two-Regime Multi-Generational Arena**: couples a covenant community
   keeping timely Jubilee (`0 < T ≤ I.tMax`) and paying per-generation covenant
   upkeep/provisioning (`jubileeResetCost > 0`) against an extractive empire sharing
   the exact same `DebtUsuryAndJubileeResetDynamics.debt` ledger without Jubilee.
   Proves short-horizon extractive temptation (`g < T`, where pre-reset ledgers agree
   so the empire harvests short-run rent above covenant upkeep while shocks above `r_u`
   bankrupt isolated communities) and long-horizon extractive collapse (entering
   `SealedAt` at `G* = I.tMax`, Goodhart proxy-rise with true-value loss, unbounded
   collateral divergence, and strictly negative net surplus past an explicit computable
   sufficient upper bound `collapseGenerationBound`).
2. **Induced Honest-Subgraph Routing, Expander Mutual-Aid, and Cross-Community Coupled Escrow**:
   - Explicitly separates **induced honest-only routing** (paths inside
     `(G \ E_fault).induce badᶜ`, using zero corrupt relays) from **ambient-relay
     reachability** in `G \ E_fault`, including an explicit counterexample showing that
     9 corrupted neighbors of vertex `0` in `ramanujan28` isolate `0` in the induced
     honest subgraph even with zero link faults.
   - Proves a general `d`-regular `h`-expander induced honest-only giant-core theorem
     (`general_expander_federation_resilience`) by applying `surviving_component` to the
     quarantined fault graph `quarantineFaults G E_fault bad`, together with a strict
     non-degenerate pooling corollary (`general_expander_strict_pooling_advantage`).
   - Proves full **induced honest-subgraph connectivity** on `ramanujan28` under the
     explicit vertex-plus-link fault budget `16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51`
     (`induced_honest_subgraph_connected_ramanujan28`), plus the exact **damaged** balanced
     cut bound `45 - E_fault.edgeFinset.card ≤ edgeCount (ramanujan28 \ E_fault) split splitᶜ`.
   - Defines operational recipient-anchored honest-relay shock absorption
     `CanAbsorbShockFrom G E_fault bad Q u₀ r_u S`, proves exact absorption iff
     `S ≤ |honestDonors| * r_u`, couples `pkStrictRuin` reserve-pooling suppression
     (for a fixed localized claim-load process `(ρ, β)` scaled by `k = |Q|`), and
     constructs a genuinely **cross-community coupled** disclosure game over surviving
     links of `ramanujan28 \ E_fault` proving unique honest pure Nash equilibrium,
     `0` realized equilibrium escrow spend, uniformly bounded total collateral, and
     strict **proper-coalition deviation resistance** for every `0 < C.card < 28`.
3. **Mechanistic Capture-Lock Anti-Mimicry and Core-Coupled Replicator Dominance**:
   - Defines the step-by-step mechanistic recursion `captureLockedRun I T' g` in which
     crossing `I.xCrit` flips `captured := true` permanently and blocks subsequent
     Jubilee resets. Proves the exact separation between exogenous scheduled periodicity
     (where `T' = 4 > 3` resets at `g = 4` and stays collateral-bounded `≤ 1127/2`) and
     endogenous capture-lock (where any late `T' > I.tMax` triggers capture at `I.tMax`,
     locks `captured = true` from `I.tMax + 1` onward, and drives collateral past every
     ceiling `B : ℝ`).
   - Couples `federationPerNodeNetValue Q.card`, `crossoverGenerationBound Q.card`,
     `FederatedViable Q.card`, and exponential replicator migration `covenantShare Q.card η p₀`
     directly to the surviving honest-only core size `Q.card`, proving positive sustainable
     surplus under `FederatedViable`, permanent dominance past the explicit sufficient
     bound `crossoverGenerationBound Q.card`, strict share growth, and convergence to `1`.
4. **Constructive 28-Node Witness, 6 Pruned Proof-Body Transfers, and Master Theorem**:
   - Instantiates `exampleInstitution` (`tMax = 3`) on `ramanujan28` with genuine honest
     cross-cut link sabotage `{9, 14}` and `{10, 15}`, verifies induced honest-only
     connectivity of all 19 honest nodes `{9..27}` and damaged cut `≥ 43`, exhibits the
     tighter concrete thresholds (`g = 3` sharp crossover, `g = 6` negative empire net
     value) alongside general sufficient bounds, audits 6 load-bearing `XFER.W9FCN.*`
     transfers via `pruneDeadLetsAndElims`, checks `#ddf_check_nonvacuous` on every public
     theorem, and attaches an explicit `#ddf_witness` to the universe-closed master theorem.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.FederatedCovenantNetworksVsExtractiveEmpires

open DDF.UnifiedReality.JusticeAndInstitutions.MultiGenerationalInstitutionalAntiDecay
open DDF.UnifiedReality.CombinatoricsAndGraphs.RamanujanHalfCutExpanderRoutingAndHallLenses
open DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin
open DDF.Economics.DebtUsuryAndJubileeResetDynamics
open DDF.FrontierDiscovery.SpectralGraphExpanderMixingAndCheegerBounds
open DDF.Reality.TypedBridgeConstitution
open Set Filter
open scoped BigOperators Topology

noncomputable section

/-! ## Helper inequalities, induced honest-only routing, and recipient-anchored shock absorption -/

/-- Bernoulli lower bound on compound growth for nonnegative interest rates. -/
private lemma one_add_mul_le_pow_nonneg {r : ℝ} (hr : 0 ≤ r) (g : ℕ) :
    1 + (g : ℝ) * r ≤ (1 + r) ^ g := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (g : ℝ) * r) * (1 + r) ≤ (1 + r) ^ g * (1 + r) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (mul_nonneg hr hr)]

/-- Honest-only reachability between two honest communities `u, v ∉ bad`: there exists a path
in the induced honest subgraph `(G \ E_fault).induce (bad : Set ι)ᶜ` using zero corrupted
relays and zero severed links. -/
def HonestReachable {ι : Type*} (G E_fault : SimpleGraph ι) (bad : Finset ι)
    (u v : ι) : Prop :=
  ∃ (hu : u ∈ (bad : Set ι)ᶜ) (hv : v ∈ (bad : Set ι)ᶜ),
    ((G \ E_fault).induce (bad : Set ι)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem honestReachable_refl {ι : Type*} (G E_fault : SimpleGraph ι)
    {bad : Finset ι} {u : ι} (hu : u ∉ bad) :
    HonestReachable G E_fault bad u u :=
  ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

theorem honestReachable_symm {ι : Type*} {G E_fault : SimpleGraph ι} {bad : Finset ι}
    {u v : ι} (h : HonestReachable G E_fault bad u v) :
    HonestReachable G E_fault bad v u := by
  rcases h with ⟨hu, hv, hr⟩
  exact ⟨hv, hu, hr.symm⟩

theorem honestReachable_trans {ι : Type*} {G E_fault : SimpleGraph ι} {bad : Finset ι}
    {u v w : ι} (huv : HonestReachable G E_fault bad u v)
    (hvw : HonestReachable G E_fault bad v w) :
    HonestReachable G E_fault bad u w := by
  rcases huv with ⟨hu, hv, hr1⟩
  rcases hvw with ⟨_, hw, hr2⟩
  exact ⟨hu, hw, hr1.trans hr2⟩

theorem honestReachable_of_adj {ι : Type*} {G E_fault : SimpleGraph ι}
    {bad : Finset ι} {u v : ι} (hu : u ∉ bad) (hv : v ∉ bad)
    (hG : G.Adj u v) (hF : ¬ E_fault.Adj u v) :
    HonestReachable G E_fault bad u v :=
  ⟨hu, hv, SimpleGraph.Adj.reachable ⟨hG, hF⟩⟩

/-- Subset of coalition `Q` that can deliver mutual aid to recipient `u₀` purely via honest
relays in `(G \ E_fault).induce badᶜ`. -/
def honestDonors {ι : Type*} [DecidableEq ι] (G E_fault : SimpleGraph ι)
    (bad Q : Finset ι) (u₀ : ι) : Finset ι :=
  letI := Classical.decPred (fun u : ι => HonestReachable G E_fault bad u u₀)
  Q.filter (fun u => HonestReachable G E_fault bad u u₀)

/-- Operational recipient-anchored mutual-aid shock absorption: a coalition `Q` with
per-community liquid reserve `r_u` absorbs localized shock `S` at a named recipient `u₀ ∈ Q`
iff there exists a nonnegative disbursement `aid` supported solely on donors `u ∈ Q` that
are `HonestReachable` from `u₀` in `(G \ E_fault).induce badᶜ`, drawing at most `r_u` per
donor, whose sum equals `S`. -/
def CanAbsorbShockFrom {ι : Type*} [DecidableEq ι]
    (G E_fault : SimpleGraph ι) (bad Q : Finset ι) (u₀ : ι) (r_u S : ℝ) : Prop :=
  u₀ ∈ Q ∧
  ∃ aid : ι → ℝ,
    (∀ u ∈ Q, 0 ≤ aid u ∧ aid u ≤ r_u) ∧
    (∀ u, (u ∉ Q ∨ ¬ HonestReachable G E_fault bad u u₀) → aid u = 0) ∧
    ∑ u ∈ Q, aid u = S

/-- Exact characterization of recipient-anchored honest-relay shock absorption under
nonnegative per-community reserve `r_u ≥ 0`: a coalition `Q` containing `u₀` absorbs
`0 ≤ S` at `u₀` iff `S` is covered by the pooled reserve of donors in `Q` that are
honest-only reachable from `u₀`. -/
theorem canAbsorbShockFrom_iff_of_nonneg {ι : Type*} [DecidableEq ι]
    (G E_fault : SimpleGraph ι) (bad Q : Finset ι) {u₀ : ι} (hu₀ : u₀ ∈ Q)
    {r_u : ℝ} (hr : 0 ≤ r_u) {S : ℝ} (hS : 0 ≤ S) :
    CanAbsorbShockFrom G E_fault bad Q u₀ r_u S ↔
      S ≤ ((honestDonors G E_fault bad Q u₀).card : ℝ) * r_u := by
  classical
  let D := honestDonors G E_fault bad Q u₀
  have hDmem : ∀ u, u ∈ D ↔ u ∈ Q ∧ HonestReachable G E_fault bad u u₀ := by
    intro u
    simp [D, honestDonors]
  constructor
  · rintro ⟨_, aid, hbound, hzero, hsum⟩
    have hEqSum : ∑ u ∈ Q, aid u = ∑ u ∈ D, aid u := by
      have hsub : D ⊆ Q := fun u hu => (hDmem u).mp hu |>.1
      symm
      refine Finset.sum_subset hsub ?_
      intro u huQ huD
      have hnotR : ¬ HonestReachable G E_fault bad u u₀ := fun hR => huD ((hDmem u).mpr ⟨huQ, hR⟩)
      exact hzero u (Or.inr hnotR)
    calc
      S = ∑ u ∈ Q, aid u := hsum.symm
      _ = ∑ u ∈ D, aid u := hEqSum
      _ ≤ ∑ _u ∈ D, r_u := Finset.sum_le_sum fun u hu => (hbound u ((hDmem u).mp hu).1).2
      _ = (D.card : ℝ) * r_u := by simp
  · intro hcap
    refine ⟨hu₀, ?_⟩
    by_cases hD : D.card = 0
    · have hS0 : S = 0 := le_antisymm (by simpa [D, hD] using hcap) hS
      exact ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hr⟩, fun _ _ => rfl, by simp [hS0]⟩
    · have hpos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hD
      refine ⟨fun u => if u ∈ D then S / (D.card : ℝ) else 0, ?_, ?_, ?_⟩
      · intro u _
        by_cases huD : u ∈ D
        · simp only [huD, ite_true]
          exact ⟨div_nonneg hS hpos.le, (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hcap)⟩
        · simp only [huD, ite_false]
          exact ⟨le_rfl, hr⟩
      · intro u hbad
        have huD : u ∉ D := by
          intro hm
          rcases (hDmem u).mp hm with ⟨huQ, hR⟩
          rcases hbad with h1 | h2
          · exact h1 huQ
          · exact h2 hR
        simp [huD]
      · have hsub : D ⊆ Q := fun u hu => (hDmem u).mp hu |>.1
        calc
          ∑ u ∈ Q, (if u ∈ D then S / (D.card : ℝ) else 0)
            = ∑ u ∈ D, (if u ∈ D then S / (D.card : ℝ) else 0) := by
                symm
                refine Finset.sum_subset hsub ?_
                intro u _ huD
                simp [huD]
          _ = ∑ _u ∈ D, S / (D.card : ℝ) := Finset.sum_congr rfl fun u hu => by simp [hu]
          _ = (D.card : ℝ) * (S / (D.card : ℝ)) := by simp
          _ = S := mul_div_cancel₀ S hpos.ne'

/-- On any pairwise honest-only reachable coalition `Q`, every member `u₀ ∈ Q` can draw on
the entire pool `Q`, so `CanAbsorbShockFrom G E_fault bad Q u₀ r_u S ↔ S ≤ |Q| * r_u`. -/
theorem canAbsorbShockFrom_of_honestCore_iff {ι : Type*} [DecidableEq ι]
    (G E_fault : SimpleGraph ι) (bad Q : Finset ι)
    (hCore : ∀ u ∈ Q, ∀ v ∈ Q, HonestReachable G E_fault bad u v)
    {u₀ : ι} (hu₀ : u₀ ∈ Q) {r_u : ℝ} (hr : 0 ≤ r_u) {S : ℝ} (hS : 0 ≤ S) :
    CanAbsorbShockFrom G E_fault bad Q u₀ r_u S ↔ S ≤ (Q.card : ℝ) * r_u := by
  have hEq : honestDonors G E_fault bad Q u₀ = Q := by
    classical
    ext u
    simp only [honestDonors, Finset.mem_filter]
    exact ⟨And.left, fun hu => ⟨hu, hCore u hu u₀ hu₀⟩⟩
  rw [canAbsorbShockFrom_iff_of_nonneg G E_fault bad Q hu₀ hr hS, hEq]

/-- An isolated honest community `{u₀}` (`u₀ ∉ bad`) absorbs a nonnegative shock `S` iff `S ≤ r_u`. -/
theorem isolated_community_shock_iff {ι : Type*} [DecidableEq ι]
    (G E_fault : SimpleGraph ι) (bad : Finset ι) {u₀ : ι} (hu₀ : u₀ ∉ bad)
    {r_u : ℝ} (hr : 0 ≤ r_u) {S : ℝ} (hS : 0 ≤ S) :
    CanAbsorbShockFrom G E_fault bad ({u₀} : Finset ι) u₀ r_u S ↔ S ≤ r_u := by
  have hCore : ∀ u ∈ ({u₀} : Finset ι), ∀ v ∈ ({u₀} : Finset ι),
      HonestReachable G E_fault bad u v := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    exact honestReachable_refl G E_fault hu₀
  simpa using canAbsorbShockFrom_of_honestCore_iff G E_fault bad {u₀} hCore
    (Finset.mem_singleton_self u₀) hr hS

/-- Explicit uniform collateral ceiling for any institution keeping timely Jubilee
(matching the exact bound established in `MultiGenerationalInstitutionalAntiDecay.uniform_jubilee_collateral`). -/
def jubileeCollateralCap (I : MultiGenInstitution) : ℝ :=
  28 * (max 0 I.capacity + I.criticalPrincipal + max |I.xReset| |I.xCrit| + 2)

theorem jubileeCollateralCap_pos (I : MultiGenInstitution) : 0 < jubileeCollateralCap I := by
  have hP : 0 < I.principal := I.serviced_nonneg.trans_lt I.principal_gap
  have hcp : 0 < I.criticalPrincipal := by
    unfold MultiGenInstitution.criticalPrincipal
    have hpow : 0 < (1 + I.rate) ^ ((I.xCrit - I.xReset) / I.delta) :=
      Real.rpow_pos_of_pos (by linarith [I.rate_pos]) _
    have hmul : 0 < (1 + I.rate) ^ ((I.xCrit - I.xReset) / I.delta) * (I.principal - I.serviced) :=
      mul_pos hpow (sub_pos.mpr I.principal_gap)
    linarith [I.serviced_nonneg]
  unfold jubileeCollateralCap
  have hmax0 : 0 ≤ max 0 I.capacity := le_max_left _ _
  have hmax1 : 0 ≤ max |I.xReset| |I.xCrit| := (abs_nonneg _).trans (le_max_left _ _)
  linarith

theorem timely_collateral_le_cap (I : MultiGenInstitution) (hδ : 0 < I.delta)
    {T : ℕ} (hT : 0 < T) (ht : T ≤ I.tMax) (g : ℕ) :
    (I.state T .expander .external g).committedReserve ≤ jubileeCollateralCap I := by
  let s := I.state T .expander .external g
  have healthy : I.HealthyOpening s := I.timely_jubilee_protects hδ hT ht .expander .external g
  have floorAt : I.xReset ≤ s.drift := by
    change I.xReset ≤ I.driftWithJubilee T g
    rw [I.jubilee_pressure_by_age hT, I.unchecked_drift_formula]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ.le)
  have driftBound : |s.drift| ≤ max |I.xReset| |I.xCrit| := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans floorAt),
      healthy.below.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  change s.committedReserve ≤ jubileeCollateralCap I
  rw [s.committedReserve_eq rfl, GenerationState.gain, abs_of_pos s.debt_pos]
  change 28 * (max 0 I.capacity + s.debt + |s.drift| + 2) ≤
    28 * (max 0 I.capacity + I.criticalPrincipal + max |I.xReset| |I.xCrit| + 2)
  linarith only [healthy.principalBelow, driftBound]

/-! ## Section 1: Competing Two-Regime Multi-Generational Arena -/

/-- Competing two-regime multi-generational arena coupling a covenant community keeping
timely Jubilee (`0 < jubileePeriod ≤ inst.tMax`) and paying per-generation covenant
upkeep/provisioning (`jubileeResetCost > 0`) against an extractive empire running on the
exact same underlying debt-compounding and proxy-drift dynamics (`inst`), harvesting
short-run rent (`extractiveRent > 0`) by skipping Jubilee and imposing predatory shocks
(`predatoryShock > 0`) on neighbors. -/
structure CompetitiveArena where
  inst : MultiGenInstitution
  delta_pos : 0 < inst.delta
  jubileePeriod : ℕ
  jubilee_pos : 0 < jubileePeriod
  jubilee_timely : jubileePeriod ≤ inst.tMax
  baseOutput : ℝ
  baseOutput_pos : 0 < baseOutput
  /-- Per-generation covenant upkeep and reset-provisioning cost. -/
  jubileeResetCost : ℝ
  jubileeResetCost_pos : 0 < jubileeResetCost
  extractiveRent : ℝ
  extractiveRent_pos : 0 < extractiveRent
  carryingRate : ℝ
  carryingRate_pos : 0 < carryingRate
  reservePerCommunity : ℝ
  reserve_pos : 0 < reservePerCommunity
  predatoryShock : ℝ
  predatoryShock_pos : 0 < predatoryShock

namespace CompetitiveArena

variable (A : CompetitiveArena)

/-- Opening generation state of a covenant community keeping timely Jubilee `A.jubileePeriod`. -/
def covenantState (g : ℕ) : GenerationState :=
  A.inst.state A.jubileePeriod .expander .external g

/-- Opening generation state of the competing extractive empire (Jubilee period `0`, no relief). -/
def empireState (g : ℕ) : GenerationState :=
  A.inst.state 0 .expander .external g

/-- Unchecked compounding debt ledger of the extractive empire (`DebtUsuryAndJubileeResetDynamics.debt`). -/
def empireDebt (g : ℕ) : ℝ :=
  debt A.inst.rate A.inst.principal A.inst.pay g

/-- Proxy-pressure drift of the extractive empire read directly from its compounding ledger. -/
def empireDrift (g : ℕ) : ℝ :=
  A.inst.uncheckedDrift g

/-- Required externally committed escrow collateral for a timely covenant community at generation `g`
(proved identically equal to `(A.covenantState g).committedReserve`). -/
def covenantRequiredCollateral (g : ℕ) : ℝ :=
  28 * ((A.covenantState g).gain + 2)

/-- Required suppression/escrow collateral for the extractive empire at generation `g`
(proved identically equal to `(A.empireState g).committedReserve`). -/
def empireRequiredCollateral (g : ℕ) : ℝ :=
  28 * ((A.empireState g).gain + 2)

theorem covenantRequiredCollateral_eq_committedReserve (g : ℕ) :
    A.covenantRequiredCollateral g = (A.covenantState g).committedReserve :=
  ((A.covenantState g).committedReserve_eq rfl).symm

theorem empireRequiredCollateral_eq_committedReserve (g : ℕ) :
    A.empireRequiredCollateral g = (A.empireState g).committedReserve :=
  ((A.empireState g).committedReserve_eq rfl).symm

/-- Explicit uniform collateral cap for any covenant community in arena `A`. -/
def jubileeCap : ℝ :=
  jubileeCollateralCap A.inst

/-- Strictly positive linear lower-bound slope on the empire's carrying-cost growth per generation. -/
def collateralSlope : ℝ :=
  28 * A.carryingRate * A.inst.rate * (A.inst.principal - A.inst.serviced)

theorem collateralSlope_pos : 0 < A.collateralSlope := by
  unfold collateralSlope
  have h1 : 0 < 28 * A.carryingRate := by linarith [A.carryingRate_pos]
  have h2 : 0 < A.inst.principal - A.inst.serviced := sub_pos.mpr A.inst.principal_gap
  exact mul_pos (mul_pos h1 A.inst.rate_pos) h2

/-- Per-generation net value of an isolated covenant community (before predatory shock loss). -/
def covenantNetValue (g : ℕ) : ℝ :=
  A.baseOutput - A.jubileeResetCost - A.carryingRate * A.covenantRequiredCollateral g

/-- Per-node sustainable net value inside a surviving honest-only connected federated core
of size `k` (`k = Q.card`), explicitly pricing both per-generation covenant upkeep
`A.jubileeResetCost` and the pro-rata localized shock load `A.predatoryShock / k` across
the actual surviving reachable core. -/
def federationPerNodeNetValue (k : ℕ) (g : ℕ) : ℝ :=
  A.baseOutput - A.jubileeResetCost - A.predatoryShock / (k : ℝ) -
    A.carryingRate * A.covenantRequiredCollateral g

/-- Explicit continued-solvency / viability condition for a surviving honest core of size `k`:
honest output strictly covers per-generation covenant upkeep, pro-rata shock absorption
`A.predatoryShock / k`, and the uniform collateral carrying ceiling. -/
def FederatedViable (k : ℕ) : Prop :=
  A.jubileeResetCost + A.predatoryShock / (k : ℝ) + A.carryingRate * A.jubileeCap < A.baseOutput

/-- Per-generation net value of the extractive empire harvesting unreset rent while carrying
its escalating suppression/escrow collateral. -/
def empireNetValue (g : ℕ) : ℝ :=
  A.baseOutput + A.extractiveRent - A.carryingRate * A.empireRequiredCollateral g

/-- Explicit computable sufficient upper bound on the collapse generation: for every
`g ≥ A.collapseGenerationBound`, the empire is trapped in `SealedAt` and incurs strictly
negative net surplus (tighter concrete crossings such as `g = 6` can occur earlier). -/
def collapseGenerationBound : ℕ :=
  max A.inst.tMax ⌈(A.baseOutput + A.extractiveRent) / A.collateralSlope⌉₊

/-- Explicit computable sufficient upper bound on the crossover generation for a surviving
honest core of size `k`: for every `g ≥ A.crossoverGenerationBound k`, the federation
permanently outperforms the empire on per-node net surplus (tighter concrete crossings such
as `g = 3` can occur earlier). -/
def crossoverGenerationBound (k : ℕ) : ℕ :=
  max A.inst.tMax
    ⌈(A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap) / A.collateralSlope⌉₊

/-- Explicit computable sufficient upper bound on the generation past which a surviving
honest core of size `k` leads the extractive empire by strictly more than `+1` per node
every generation. -/
def dominanceGenerationBound (k : ℕ) : ℕ :=
  max A.inst.tMax
    ⌈(A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap + 1) / A.collateralSlope⌉₊

theorem empireState_debt_eq (g : ℕ) : (A.empireState g).debt = A.empireDebt g :=
  A.inst.zero_period_unchecked g

theorem empireState_drift_eq (g : ℕ) : (A.empireState g).drift = A.empireDrift g :=
  congrArg A.inst.pressureOfDebt (A.inst.zero_period_unchecked g)

/-- Before the first Jubilee date (`g < A.jubileePeriod`), both regimes hold identical debt
and identical proxy drift on the shared `DebtUsuryAndJubileeResetDynamics` ledger. -/
theorem early_ledgers_agree {g : ℕ} (hg : g < A.jubileePeriod) :
    (A.covenantState g).debt = A.empireDebt g ∧
    (A.covenantState g).drift = A.empireDrift g := by
  have hsched : resetSchedule A.jubileePeriod A.inst.pay A.inst.pay = A.inst.pay := by
    funext t
    simp [resetSchedule, MultiGenInstitution.pay]
  have hjb := jubilee_before_first (r := A.inst.rate) (initial := A.inst.principal)
    (cap := A.inst.principal) A.inst.pay A.inst.pay hg
  rw [hsched] at hjb
  exact ⟨hjb, congrArg A.inst.pressureOfDebt hjb⟩

/-- Before the first Jubilee date, both regimes face identical required escrow collateral. -/
theorem early_collateral_eq {g : ℕ} (hg : g < A.jubileePeriod) :
    A.covenantRequiredCollateral g = A.empireRequiredCollateral g := by
  obtain ⟨hd, hdrift⟩ := A.early_ledgers_agree hg
  unfold covenantRequiredCollateral empireRequiredCollateral GenerationState.gain
  change 28 * (max 0 A.inst.capacity + |(A.covenantState g).debt| + |(A.covenantState g).drift| + 2) =
    28 * (max 0 A.inst.capacity + |(A.empireState g).debt| + |(A.empireState g).drift| + 2)
  rw [hd, hdrift, A.empireState_debt_eq, A.empireState_drift_eq]

/-- Timely Jubilee bounds every covenant community's required collateral uniformly by `A.jubileeCap`. -/
theorem covenantRequiredCollateral_le_cap (g : ℕ) :
    A.covenantRequiredCollateral g ≤ A.jubileeCap := by
  rw [A.covenantRequiredCollateral_eq_committedReserve]
  exact timely_collateral_le_cap A.inst A.delta_pos A.jubilee_pos A.jubilee_timely g

/-- Under `A.FederatedViable k`, per-node sustainable surplus remains strictly positive at
every generation `g : ℕ`. -/
theorem federationPerNodeNetValue_pos_of_viable {k : ℕ} (hV : A.FederatedViable k) (g : ℕ) :
    0 < A.federationPerNodeNetValue k g := by
  have hcov := mul_le_mul_of_nonneg_left (A.covenantRequiredCollateral_le_cap g) A.carryingRate_pos.le
  unfold FederatedViable at hV
  unfold federationPerNodeNetValue
  linarith

/-- Larger surviving honest cores strictly raise per-node sustainable net value by spreading
the localized predatory shock across more honest reachable donors. -/
theorem federationPerNodeNetValue_strictMono_quorum {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hlt : k₁ < k₂) (g : ℕ) :
    A.federationPerNodeNetValue k₁ g < A.federationPerNodeNetValue k₂ g := by
  have h1 : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hltR : (k₁ : ℝ) < (k₂ : ℝ) := by exact_mod_cast hlt
  have hdiv : A.predatoryShock / (k₂ : ℝ) < A.predatoryShock / (k₁ : ℝ) :=
    div_lt_div_of_pos_left A.predatoryShock_pos h1 hltR
  unfold federationPerNodeNetValue
  linarith

/-- Monotonicity of viability: if a core of size `k₁ > 0` is viable, every larger core
`k₂ ≥ k₁` is also viable. -/
theorem federatedViable_mono {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂)
    (hV : A.FederatedViable k₁) : A.FederatedViable k₂ := by
  have h1 : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hleR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
  have hdiv : A.predatoryShock / (k₂ : ℝ) ≤ A.predatoryShock / (k₁ : ℝ) :=
    div_le_div_of_nonneg_left A.predatoryShock_pos.le h1 hleR
  unfold FederatedViable at hV ⊢
  linarith

/-- Exact Bernoulli linear lower bound on the extractive empire's escalating collateral. -/
theorem empireRequiredCollateral_linear_lower (g : ℕ) :
    28 * (A.inst.principal + 2 + (g : ℝ) * (A.inst.rate * (A.inst.principal - A.inst.serviced))) ≤
      A.empireRequiredCollateral g := by
  have hdebt : A.empireDebt g =
      A.inst.serviced + (1 + A.inst.rate) ^ g * (A.inst.principal - A.inst.serviced) :=
    debt_fixed_payment A.inst.rate A.inst.principal A.inst.serviced g
  have hbern : 1 + (g : ℝ) * A.inst.rate ≤ (1 + A.inst.rate) ^ g :=
    one_add_mul_le_pow_nonneg A.inst.rate_pos.le g
  have hgap : 0 < A.inst.principal - A.inst.serviced := sub_pos.mpr A.inst.principal_gap
  have hdebt_lb : A.inst.principal + (g : ℝ) * (A.inst.rate * (A.inst.principal - A.inst.serviced)) ≤
      A.empireDebt g := by
    rw [hdebt]
    have hmul := mul_le_mul_of_nonneg_right hbern hgap.le
    linarith
  unfold empireRequiredCollateral
  rw [GenerationState.gain, abs_of_pos (A.empireState g).debt_pos, A.empireState_debt_eq]
  have hcap0 : 0 ≤ max 0 (A.empireState g).budget := le_max_left _ _
  have hdrift0 : 0 ≤ |(A.empireState g).drift| := abs_nonneg _
  linarith

theorem carrying_empireCollateral_gt_linear (g : ℕ) :
    A.collateralSlope * (g : ℝ) < A.carryingRate * A.empireRequiredCollateral g := by
  have hlb := A.empireRequiredCollateral_linear_lower g
  have hP : 0 < A.inst.principal := A.inst.serviced_nonneg.trans_lt A.inst.principal_gap
  have hmul := mul_le_mul_of_nonneg_left hlb A.carryingRate_pos.le
  have hpos : 0 < A.carryingRate * (28 * (A.inst.principal + 2)) :=
    mul_pos A.carryingRate_pos (by linarith)
  unfold collateralSlope
  linarith

end CompetitiveArena

/-- **Short-Horizon Extractive Temptation (Gresham / Race-to-the-Bottom Theorem)**:
for every early generation `g < A.jubileePeriod` (hence `g < A.inst.tMax`, before the
extractive empire crosses its self-sealing Conley trap), both ledgers still agree, the
empire remains outside the corrupt basin, and harvesting unreset extractive rent gives the
empire strictly higher raw short-term surplus than both an isolated covenant community and
a federated covenant node of any positive surviving core size `k > 0`; simultaneously, any
predatory shock above `A.reservePerCommunity` bankrupts every isolated (`k = 1`) honest
community `u₀ ∉ bad`. -/
theorem short_horizon_extractive_temptation (A : CompetitiveArena) {g : ℕ}
    (hg : g < A.jubileePeriod) {k : ℕ} (hk : 0 < k)
    (G E_fault : SimpleGraph Office) (bad : Finset Office) {u₀ : Office} (hu₀ : u₀ ∉ bad)
    (hShock : A.reservePerCommunity < A.predatoryShock) :
    g < A.inst.tMax ∧
    ¬ A.inst.Basin (A.inst.formationAt (A.empireDrift g)) ∧
    A.covenantNetValue g < A.empireNetValue g ∧
    A.federationPerNodeNetValue k g < A.empireNetValue g ∧
    ¬ CanAbsorbShockFrom G E_fault bad ({u₀} : Finset Office) u₀
        A.reservePerCommunity A.predatoryShock := by
  have hltMax : g < A.inst.tMax := lt_of_lt_of_le hg A.jubilee_timely
  have hdriftLt : A.empireDrift g < A.inst.xCrit :=
    (A.inst.before_first_breach_iff A.delta_pos g).2 hltMax
  have hNotBasin : ¬ A.inst.Basin (A.inst.formationAt (A.empireDrift g)) :=
    A.inst.healthy_outside_corrupt_basins hdriftLt le_rfl
  have hCollEq : A.covenantRequiredCollateral g = A.empireRequiredCollateral g :=
    A.early_collateral_eq hg
  have hCovLt : A.covenantNetValue g < A.empireNetValue g := by
    unfold CompetitiveArena.covenantNetValue CompetitiveArena.empireNetValue
    rw [hCollEq]
    linarith [A.jubileeResetCost_pos, A.extractiveRent_pos]
  have hFedLt : A.federationPerNodeNetValue k g < A.empireNetValue g := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdivPos : 0 < A.predatoryShock / (k : ℝ) := div_pos A.predatoryShock_pos hkR
    unfold CompetitiveArena.federationPerNodeNetValue CompetitiveArena.empireNetValue
    rw [hCollEq]
    linarith [A.jubileeResetCost_pos, A.extractiveRent_pos]
  have hBankrupt : ¬ CanAbsorbShockFrom G E_fault bad ({u₀} : Finset Office) u₀
      A.reservePerCommunity A.predatoryShock := by
    rw [isolated_community_shock_iff G E_fault bad hu₀ A.reserve_pos.le A.predatoryShock_pos.le]
    exact not_le_of_gt hShock
  exact ⟨hltMax, hNotBasin, hCovLt, hFedLt, hBankrupt⟩

/-- **Long-Horizon Extractive Collapse and Collateral Divergence**:
directly invoking `MultiGenerationalInstitutionalAntiDecay`'s
`finite_generation_decay_inevitability`, `ledger_to_escrow_coupling`,
and `proxy_rises_while_true_value_falls`, proves that every extractive empire crosses into its
self-sealing Conley capture basin at exact generation `G* = A.inst.tMax`, enters Goodhart
true-value loss from `G*` onward, drives its required suppression/escrow collateral past every
finite ceiling `B : ℝ`, and suffers strictly negative net surplus for all generations beyond
the explicit computable sufficient upper bound `A.collapseGenerationBound`. -/
theorem extractive_empire_eventual_collapse_and_ruin (A : CompetitiveArena) :
    IsLeast {g | A.inst.xCrit ≤ A.empireDrift g} A.inst.tMax ∧
    (∀ g ≥ A.inst.tMax, A.inst.SealedAt (A.empireDrift g)) ∧
    (∀ g ≥ A.inst.tMax,
      A.inst.proxyScore (A.empireDrift g) < A.inst.proxyScore (A.empireDrift (g + 1)) ∧
      A.inst.trueValue (A.empireDrift (g + 1)) < A.inst.trueValue (A.empireDrift g)) ∧
    (∀ B : ℝ, ∃ g, B < A.empireRequiredCollateral g) ∧
    (A.inst.tMax ≤ A.collapseGenerationBound ∧
      ∀ g ≥ A.collapseGenerationBound, A.empireNetValue g < 0) := by
  obtain ⟨hLeast, hSealed⟩ := A.inst.finite_generation_decay_inevitability A.delta_pos
  have hDiv : ∀ B : ℝ, ∃ g, B < A.empireRequiredCollateral g := fun B =>
    ((A.inst.ledger_to_escrow_coupling A.delta_pos A.jubilee_pos A.jubilee_timely).2 B).imp
      (fun g => (lt_of_lt_of_eq · ((A.inst.state 0 .expander .external g).committedReserve_eq rfl)))
  refine ⟨hLeast, hSealed, fun g hg => A.inst.proxy_rises_while_true_value_falls A.delta_pos hg,
    hDiv, le_max_left _ _, ?_⟩
  intro g hg
  have hceil : ⌈(A.baseOutput + A.extractiveRent) / A.collateralSlope⌉₊ ≤ g :=
    (le_max_right _ _).trans hg
  have hdivLe : (A.baseOutput + A.extractiveRent) / A.collateralSlope ≤ (g : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hmul : A.baseOutput + A.extractiveRent ≤ A.collateralSlope * (g : ℝ) := by
    have h := (div_le_iff₀ A.collateralSlope_pos).mp hdivLe
    linarith
  have hcost := A.carrying_empireCollateral_gt_linear g
  unfold CompetitiveArena.empireNetValue
  linarith

/-! ## Section 2: Induced Honest-Subgraph Routing, Expander Mutual-Aid, and Coupled Escrow -/

/-- Quarantine fault graph augmenting link sabotage `F_fault` with every edge of `G`
incident to a corrupted community in `bad`. Deleting `quarantineFaults G F_fault bad` from
`G` isolates every vertex in `bad` so that every component of size `≥ 2` lies strictly
inside the induced honest subgraph `(G \ F_fault).induce badᶜ` with zero corrupt relays. -/
def quarantineFaults {ι : Type*} (G F_fault : SimpleGraph ι) (bad : Finset ι) : SimpleGraph ι where
  Adj u v := F_fault.Adj u v ∨ (G.Adj u v ∧ (u ∈ bad ∨ v ∈ bad))
  symm := ⟨fun _ _ h => by
    rcases h with hF | ⟨hG, hB⟩
    · exact Or.inl hF.symm
    · exact Or.inr ⟨hG.symm, hB.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with hF | ⟨hG, _⟩
    · exact F_fault.loopless.irrefl u hF
    · exact G.loopless.irrefl u hG⟩

private theorem quarantineFaults_edge_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G F_fault : SimpleGraph ι) [DecidableRel G.Adj] [DecidableRel F_fault.Adj]
    (bad : Finset ι) [DecidableRel (quarantineFaults G F_fault bad).Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (quarantineFaults G F_fault bad).edgeFinset.card ≤ F_fault.edgeFinset.card + d * bad.card := by
  classical
  let Q := quarantineFaults G F_fault bad
  have hsub : Q.edgeFinset ⊆ F_fault.edgeFinset ∪ bad.biUnion (fun b => G.incidenceFinset b) := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : Q.Adj u v := he
      rcases hadj with hF | ⟨hG, hu | hv⟩
      · exact Finset.mem_union_left _ (SimpleGraph.mem_edgeFinset.mpr hF)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩)
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨hG, Sym2.mem_mk_left u v⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩)
        rw [SimpleGraph.mem_incidenceFinset]
        exact ⟨hG, Sym2.mem_mk_right u v⟩
  calc
    Q.edgeFinset.card
      ≤ (F_fault.edgeFinset ∪ bad.biUnion (fun b => G.incidenceFinset b)).card :=
        Finset.card_le_card hsub
    _ ≤ F_fault.edgeFinset.card + (bad.biUnion (fun b => G.incidenceFinset b)).card :=
        Finset.card_union_le _ _
    _ ≤ F_fault.edgeFinset.card + ∑ b ∈ bad, (G.incidenceFinset b).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ = F_fault.edgeFinset.card + ∑ b ∈ bad, G.degree b := by
        congr 1
        exact Finset.sum_congr rfl fun b _ => G.card_incidenceFinset_eq_degree b
    _ = F_fault.edgeFinset.card + ∑ _b ∈ bad, d := by
        congr 1
        exact Finset.sum_congr rfl fun b _ => hreg b
    _ = F_fault.edgeFinset.card + d * bad.card := by
        simp [Nat.mul_comm]

/-- Any walk in `G \ quarantineFaults G F_fault bad` starting from an honest vertex `u ∉ bad`
never enters `bad` and never traverses `F_fault`, hence projects directly to a walk inside
the induced honest subgraph `(G \ F_fault).induce badᶜ`. -/
private theorem walk_quarantine_to_honest_induce {ι : Type*} [DecidableEq ι]
    {G F_fault : SimpleGraph ι} {bad : Finset ι} {u v : ι}
    (hu : u ∉ bad) (p : (G \ quarantineFaults G F_fault bad).Walk u v) :
    HonestReachable G F_fault bad u v := by
  induction p with
  | nil => exact honestReachable_refl G F_fault hu
  | @cons a b c hab _ ih =>
    have hG : G.Adj a b := hab.1
    have hNotQ : ¬ (quarantineFaults G F_fault bad).Adj a b := hab.2
    have hNotF : ¬ F_fault.Adj a b := fun hF => hNotQ (Or.inl hF)
    have hb : b ∉ bad := fun hB => hNotQ (Or.inr ⟨hG, Or.inr hB⟩)
    exact honestReachable_trans (honestReachable_of_adj hu hb hG hNotF) (ih hb)

/-- Every corrupted vertex `b ∈ bad` is completely isolated in `G \ quarantineFaults G F_fault bad`,
so any connected component containing at least 2 vertices is completely disjoint from `bad`. -/
private theorem quarantine_component_disjoint_bad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G F_fault : SimpleGraph ι} {bad : Finset ι}
    (c : (G \ quarantineFaults G F_fault bad).ConnectedComponent)
    (hge2 : 2 ≤ c.supp.ncard) :
    ∀ b ∈ c.supp, b ∉ bad := by
  classical
  intro b hbC hbBad
  have hcard : 2 ≤ c.supp.toFinset.card := by rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨w, hwC, hwb⟩ := Finset.exists_mem_ne hcard b
  have hEq : (G \ quarantineFaults G F_fault bad).connectedComponentMk b =
      (G \ quarantineFaults G F_fault bad).connectedComponentMk w :=
    ((c.mem_supp_iff b).mp hbC).trans
      ((c.mem_supp_iff w).mp (Set.mem_toFinset.mp hwC)).symm
  have hReach : (G \ quarantineFaults G F_fault bad).Reachable b w :=
    SimpleGraph.ConnectedComponent.exact hEq
  obtain ⟨p⟩ := hReach
  cases p with
  | nil => exact hwb rfl
  | @cons _ next _ hadj _ =>
    exact hadj.2 (Or.inr ⟨hadj.1, Or.inl hbBad⟩)

/-- **General `d`-Regular `h`-Expander Honest-Only Induced Federation Resilience Theorem**:
for any `d`-regular `h`-expander network `G` over a finite nonempty set of communities `ι`,
under adversarial subversion of `bad` (`bad.card ≤ f`) and link sabotage `F_fault`, directly
invoking `surviving_component` on the quarantined fault graph `quarantineFaults G F_fault bad`
proves:
1. Regularity fixes total federation link capacity `2 * |E(G)| = d * |ι|` and bounds the
   corrupted boundary by `cutBoundary G bad ≤ d * f`;
2. Whenever `2 * (|F_fault| + d * f) / h ≤ |ι| - 2`, there exists a **purely honest**
   coalition `Q : Finset ι` (`Disjoint Q bad`, `2 ≤ Q.card`) of size
   `(|ι| : ℝ) - 2 * ((|F_fault| + d * f : ℕ) : ℝ) / h ≤ Q.card` such that EVERY pair
   `u, v ∈ Q` is **honest-only reachable** inside `(G \ F_fault).induce badᶜ` (zero
   corrupted relays!), and EVERY recipient `u₀ ∈ Q` absorbs any localized shock `0 ≤ S`
   strictly iff `S ≤ |Q| * r_u`. -/
theorem general_expander_federation_resilience {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (G F_fault : SimpleGraph ι) [DecidableRel G.Adj] [DecidableRel F_fault.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {h : ℝ} (hp : 0 < h)
    (expand : ∀ S : Finset ι, 0 < S.card → 2 * S.card ≤ Fintype.card ι →
      h * S.card ≤ cutBoundary G S)
    (bad : Finset ι) (f : ℕ) (hb : bad.card ≤ f)
    (hQuarantine : 2 * (((F_fault.edgeFinset.card + d * f : ℕ) : ℝ)) / h ≤
      (Fintype.card ι : ℝ) - 2)
    {r_u : ℝ} (hr : 0 ≤ r_u) :
    (2 * G.edgeFinset.card = d * Fintype.card ι ∧ cutBoundary G bad ≤ d * f) ∧
    ∃ Q : Finset ι,
      Disjoint Q bad ∧
      2 ≤ Q.card ∧
      (Fintype.card ι : ℝ) - 2 * (((F_fault.edgeFinset.card + d * f : ℕ) : ℝ)) / h ≤
        (Q.card : ℝ) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, HonestReachable G F_fault bad u v) ∧
      (∀ u₀ ∈ Q, ∀ S : ℝ, 0 ≤ S →
        (CanAbsorbShockFrom G F_fault bad Q u₀ r_u S ↔ S ≤ (Q.card : ℝ) * r_u)) := by
  classical
  have hEdges : 2 * G.edgeFinset.card = d * Fintype.card ι := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ v : ι, G.degree v = ∑ _v : ι, d := Finset.sum_congr rfl fun v _ => hreg v
      _ = Fintype.card ι * d := by simp
      _ = d * Fintype.card ι := Nat.mul_comm _ _
  have hBadCut : cutBoundary G bad ≤ d * f := by
    unfold cutBoundary
    calc
      ∑ i ∈ bad, (G.neighborFinset i ∩ badᶜ).card
        ≤ ∑ i ∈ bad, (G.neighborFinset i).card :=
          Finset.sum_le_sum fun i _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ i ∈ bad, G.degree i :=
          Finset.sum_congr rfl fun i _ => G.card_neighborFinset_eq_degree i
      _ = ∑ _i ∈ bad, d := Finset.sum_congr rfl fun i _ => hreg i
      _ = bad.card * d := by simp
      _ ≤ f * d := Nat.mul_le_mul_right d hb
      _ = d * f := Nat.mul_comm _ _
  let QF := quarantineFaults G F_fault bad
  obtain ⟨c, hc⟩ := surviving_component G QF hp expand
  have hQFcard : QF.edgeFinset.card ≤ F_fault.edgeFinset.card + d * f :=
    (quarantineFaults_edge_card_le G F_fault bad hreg).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left d hb) _)
  have hQFR : (QF.edgeFinset.card : ℝ) ≤ ((F_fault.edgeFinset.card + d * f : ℕ) : ℝ) := by
    exact_mod_cast hQFcard
  have hdivLe : 2 * (QF.edgeFinset.card : ℝ) / h ≤
      2 * (((F_fault.edgeFinset.card + d * f : ℕ) : ℝ)) / h :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  let Q : Finset ι := c.supp.toFinset
  have hQcardEq : (Q.card : ℝ) = (c.supp.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_eq_toFinset_card' c.supp).symm
  have hQlb : (Fintype.card ι : ℝ) -
      2 * (((F_fault.edgeFinset.card + d * f : ℕ) : ℝ)) / h ≤ (Q.card : ℝ) := by
    rw [hQcardEq]
    linarith
  have hQge2R : (2 : ℝ) ≤ (Q.card : ℝ) := by linarith
  have hQge2 : 2 ≤ Q.card := by exact_mod_cast hQge2R
  have hNcardGe2 : 2 ≤ c.supp.ncard := by rwa [Set.ncard_eq_toFinset_card']
  have hDisj : Disjoint Q bad := Finset.disjoint_left.mpr fun b hb =>
    quarantine_component_disjoint_bad c hNcardGe2 b (Set.mem_toFinset.mp hb)
  have hReach : ∀ u ∈ Q, ∀ v ∈ Q, HonestReachable G F_fault bad u v := by
    intro u hu v hv
    have huNotBad : u ∉ bad := Finset.disjoint_left.mp hDisj hu
    have hEq : (G \ QF).connectedComponentMk u = (G \ QF).connectedComponentMk v :=
      ((c.mem_supp_iff u).mp (Set.mem_toFinset.mp hu)).trans
        ((c.mem_supp_iff v).mp (Set.mem_toFinset.mp hv)).symm
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
    exact walk_quarantine_to_honest_induce huNotBad p
  refine ⟨⟨hEdges, hBadCut⟩, Q, hDisj, hQge2, hQlb, hReach, fun u₀ hu₀ S hS => ?_⟩
  exact canAbsorbShockFrom_of_honestCore_iff G F_fault bad Q hReach hu₀ hr hS

/-- **Exponential Pollaczek-Khinchine Ruin Suppression Under Reserve Pooling**:
directly invoking `DDF.UnifiedReality.JusticeAndInstitutions.ContingentKImplementationAndStochasticRuin`'s
`pkStrictRuin_eq_closed_form`, proves that for a fixed localized subcritical exponential
claim-load process `(ρ, β)`, scaling the accessible reserve pool from a single community's
`r_u` to a connected honest core's `k * r_u` (`k ≥ 2`) multiplies the Pollaczek-Khinchine
strict ruin probability by the exact exponential suppression factor
`Real.exp (-(1 - ρ) * β * (k - 1) * r_u) < 1`. -/
theorem federated_pooled_ruin_suppression {ρ β r_u : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hload : ρ < 1) (hβ : 0 < β) (hr : 0 < r_u) (hk : 2 ≤ k) :
    pkStrictRuin ρ β ((k : ℝ) * r_u) =
      pkStrictRuin ρ β r_u * Real.exp (-(1 - ρ) * β * ((k : ℝ) - 1) * r_u) ∧
    pkStrictRuin ρ β ((k : ℝ) * r_u) < pkStrictRuin ρ β r_u := by
  have hkPos : (0 : ℝ) ≤ (k : ℝ) * r_u := mul_nonneg (Nat.cast_nonneg k) hr.le
  rw [pkStrictRuin_eq_closed_form hρ hload hβ hkPos,
    pkStrictRuin_eq_closed_form hρ hload hβ hr.le]
  have hEq : ρ * Real.exp (-(1 - ρ) * β * ((k : ℝ) * r_u)) =
      ρ * Real.exp (-(1 - ρ) * β * r_u) *
        Real.exp (-(1 - ρ) * β * ((k : ℝ) - 1) * r_u) := by
    rw [mul_assoc ρ (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  refine ⟨hEq, ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hneg : -(1 - ρ) * β * ((k : ℝ) - 1) * r_u < 0 := by
    have hpos : 0 < (1 - ρ) * β * ((k : ℝ) - 1) * r_u :=
      mul_pos (mul_pos (mul_pos (sub_pos.mpr hload) hβ) hk1) hr
    linarith
  have hexpLt : Real.exp (-(1 - ρ) * β * ((k : ℝ) - 1) * r_u) < 1 :=
    Real.exp_lt_one_iff.mpr hneg
  have hbasePos : 0 < ρ * Real.exp (-(1 - ρ) * β * r_u) := mul_pos hρ (Real.exp_pos _)
  rw [hEq]
  exact mul_lt_of_lt_one_right hbasePos hexpLt

/-- **Non-Degenerate Strict Pooling Advantage Corollary**:
whenever `0 < r_u` and the quarantined expander budget leaves `2 ≤ |Q|` honest-only
connected communities, the shock-survival gap `(r_u, |Q| * r_u]` is strictly nonempty:
every shock `S ∈ (r_u, |Q| * r_u]` bankrupts every isolated honest community `{u₀}` while
the surviving honest-only core `Q` absorbs `S` from every recipient `u₀ ∈ Q`, and for any
fixed subcritical claim load `(ρ, β)`, pooled reserve `|Q| * r_u` strictly reduces
`pkStrictRuin` exponentially. -/
theorem general_expander_strict_pooling_advantage {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (G F_fault : SimpleGraph ι) [DecidableRel G.Adj] [DecidableRel F_fault.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {h : ℝ} (hp : 0 < h)
    (expand : ∀ S : Finset ι, 0 < S.card → 2 * S.card ≤ Fintype.card ι →
      h * S.card ≤ cutBoundary G S)
    (bad : Finset ι) (f : ℕ) (hb : bad.card ≤ f)
    (hQuarantine : 2 * (((F_fault.edgeFinset.card + d * f : ℕ) : ℝ)) / h ≤
      (Fintype.card ι : ℝ) - 2)
    {r_u : ℝ} (hr : 0 < r_u) :
    ∃ Q : Finset ι,
      Disjoint Q bad ∧
      2 ≤ Q.card ∧
      r_u < (Q.card : ℝ) * r_u ∧
      (∀ u₀ ∈ Q, ∀ S : ℝ, r_u < S → S ≤ (Q.card : ℝ) * r_u →
        ¬ CanAbsorbShockFrom G F_fault bad ({u₀} : Finset ι) u₀ r_u S ∧
        CanAbsorbShockFrom G F_fault bad Q u₀ r_u S) ∧
      (∀ {ρ β : ℝ}, 0 < ρ → ρ < 1 → 0 < β →
        pkStrictRuin ρ β ((Q.card : ℝ) * r_u) < pkStrictRuin ρ β r_u) := by
  obtain ⟨_, Q, hDisj, hge2, _, _, hAbsorb⟩ :=
    general_expander_federation_resilience G F_fault hreg hp expand bad f hb hQuarantine hr.le
  have hQgt1 : (1 : ℝ) < (Q.card : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hge2
    linarith
  have hGap : r_u < (Q.card : ℝ) * r_u := by nlinarith
  refine ⟨Q, hDisj, hge2, hGap, ?_, fun hρ hload hβ =>
    (federated_pooled_ruin_suppression hρ hload hβ hr hge2).2⟩
  intro u₀ hu₀ S hGt hLe
  have hu₀NotBad : u₀ ∉ bad := Finset.disjoint_left.mp hDisj hu₀
  have hSpos : 0 ≤ S := (hr.trans hGt).le
  refine ⟨?_, (hAbsorb u₀ hu₀ S hSpos).2 hLe⟩
  rw [isolated_community_shock_iff G F_fault bad hu₀NotBad hr.le hSpos]
  exact not_le_of_gt hGt

/-! ### Exact Induced Honest-Subgraph Connectivity and Damaged Cuts on `ramanujan28` -/

/-- Exact edge-cut accounting helper: the number of edges of `E_fault` crossing from any
subset `S` to `Sᶜ` is at most the total number of undirected edges `E_fault.edgeFinset.card`. -/
private theorem edgeCount_le_edgeFinset_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E_fault : SimpleGraph ι) [DecidableRel E_fault.Adj] (S : Finset ι) :
    cutBoundary E_fault S ≤ E_fault.edgeFinset.card := by
  classical
  let pairs := S.sigma (fun u => E_fault.neighborFinset u ∩ Sᶜ)
  have hcard : pairs.card = cutBoundary E_fault S := by
    simp [pairs, cutBoundary]
  let toEdge : (Σ _ : ι, ι) → Sym2 ι := fun p => s(p.1, p.2)
  have hMaps : Set.MapsTo toEdge (pairs : Set (Σ _ : ι, ι)) (E_fault.edgeFinset : Set (Sym2 ι)) := by
    intro p hp
    simp only [Finset.mem_coe, pairs, Finset.mem_sigma, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Finset.mem_compl] at hp
    exact Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr hp.2.1)
  have hInj : Set.InjOn toEdge (pairs : Set (Σ _ : ι, ι)) := by
    intro p hp q hq heq
    simp only [Finset.mem_coe, pairs, Finset.mem_sigma, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, Finset.mem_compl] at hp hq
    simp only [toEdge, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exfalso
      exact hq.2.2 (h1 ▸ hp.1)
  have hle := Finset.card_le_card_of_injOn toEdge hMaps hInj
  simpa only [hcard] using hle

/-- **Damaged Balanced Cut Lower Bound on `ramanujan28`**:
severing `E_fault` reduces the cross-cut of any balanced split (`split.card = 14`) by at
most `E_fault.edgeFinset.card`, guaranteeing at least `45 - E_fault.edgeFinset.card`
surviving cross-cut links (hence `≥ 43` whenever `E_fault.edgeFinset.card ≤ 2`). -/
theorem damaged_balanced_cut_lower (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (split : Finset Office) (hSplit : split.card = 14) :
    letI : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
    45 - E_fault.edgeFinset.card ≤ edgeCount (ramanujan28 \ E_fault) split splitᶜ := by
  let d₀ : DecidableRel ramanujan28.Adj := fun u v =>
    inferInstanceAs (Decidable (v.val ∈ EH.nb u.val))
  let : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
    inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
  have hIntact : 45 ≤ edgeCount ramanujan28 split splitᶜ := balanced_cut_lower split hSplit
  have hSub : edgeCount ramanujan28 split splitᶜ ≤
      edgeCount (ramanujan28 \ E_fault) split splitᶜ + cutBoundary E_fault split := by
    unfold edgeCount cutBoundary
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hUnion : ramanujan28.neighborFinset u ∩ splitᶜ ⊆
        ((ramanujan28 \ E_fault).neighborFinset u ∩ splitᶜ) ∪
          (E_fault.neighborFinset u ∩ splitᶜ) := by
      intro v hv
      obtain ⟨hAdj, hvC⟩ := Finset.mem_inter.mp hv
      have hR : ramanujan28.Adj u v := (ramanujan28.mem_neighborFinset u v).mp hAdj
      by_cases hF : E_fault.Adj u v
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(E_fault.mem_neighborFinset u v).mpr hF, hvC⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨((ramanujan28 \ E_fault).mem_neighborFinset u v).mpr ⟨hR, hF⟩, hvC⟩)
    exact (Finset.card_le_card hUnion).trans (Finset.card_union_le _ _)
  have hFaultBound : cutBoundary E_fault split ≤ E_fault.edgeFinset.card :=
    edgeCount_le_edgeFinset_card E_fault split
  omega

/-- **Full Induced Honest-Subgraph Connectivity on `ramanujan28`**:
under ANY corrupted set `bad` and link-sabotage graph `E_fault` satisfying the explicit
spectral fault budget `16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51` (covering, for
instance, `bad.card ≤ 2, |E_fault| ≤ 2` with `26` honest nodes; `bad.card ≤ 3, |E_fault| = 0`
with `25` honest nodes; or `bad.card = 0, |E_fault| ≤ 6` with all `28` nodes), the **entire**
induced honest subgraph `(ramanujan28 \ E_fault).induce badᶜ` is connected! Every pair of
honest communities routes mutual aid purely through honest relays with zero corrupt relays
and zero isolated honest nodes. -/
theorem induced_honest_subgraph_connected_ramanujan28
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (bad : Finset Office)
    (hBudget : 16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51) :
    ((ramanujan28 \ E_fault).induce (bad : Set Office)ᶜ).Connected ∧
    25 ≤ (badᶜ : Finset Office).card ∧
    (∀ u ∈ (badᶜ : Finset Office), ∀ v ∈ (badᶜ : Finset Office),
      HonestReachable ramanujan28 E_fault bad u v) := by
  classical
  let H := (ramanujan28 \ E_fault).induce (bad : Set Office)ᶜ
  have hfLe3 : bad.card ≤ 3 := by omega
  have hfeLe6 : bad.card + E_fault.edgeFinset.card ≤ 6 := by omega
  have hHonestCard : 25 ≤ (badᶜ : Finset Office).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hNe : Nonempty ↥((bad : Set Office)ᶜ) := by
    have hpos : 0 < (badᶜ : Finset Office).card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨x, Finset.mem_compl.mp hx⟩⟩
  have hLarge : ∀ c : H.ConnectedComponent,
      (badᶜ : Finset Office).card < 2 * c.supp.toFinset.card := by
    intro c
    by_contra! hSmall
    let Sc : Finset ↥((bad : Set Office)ᶜ) := c.supp.toFinset
    let S : Finset Office := Sc.image Subtype.val
    have hScard : S.card = c.supp.toFinset.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hSpos : 0 < S.card := by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      rw [hScard]
      exact Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
    have hShalf : 2 * S.card ≤ 28 := by
      have hcompl : (badᶜ : Finset Office).card ≤ 28 := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      omega
    -- Every `ramanujan28` edge leaving `S` goes either to `bad` or across `E_fault`.
    have hCutSplit : edgeCount ramanujan28 S Sᶜ ≤ S.card * bad.card + cutBoundary E_fault S := by
      let d₀ : DecidableRel ramanujan28.Adj := fun u v =>
        inferInstanceAs (Decidable (v.val ∈ EH.nb u.val))
      have hterm : ∀ u ∈ S,
          (ramanujan28.neighborFinset u ∩ Sᶜ).card ≤
            bad.card + (E_fault.neighborFinset u ∩ Sᶜ).card := by
        intro u hu
        obtain ⟨u', hu'Sc, rfl⟩ := Finset.mem_image.mp hu
        have hsub : ramanujan28.neighborFinset u'.val ∩ Sᶜ ⊆
            bad ∪ (E_fault.neighborFinset u'.val ∩ Sᶜ) := by
          intro v hv
          obtain ⟨hAdj, hvNotS⟩ := Finset.mem_inter.mp hv
          have hR : ramanujan28.Adj u'.val v := (ramanujan28.mem_neighborFinset u'.val v).mp hAdj
          by_cases hvBad : v ∈ bad
          · exact Finset.mem_union_left _ hvBad
          · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hvNotS⟩)
            rw [E_fault.mem_neighborFinset]
            by_contra hNotF
            have hvHon : v ∈ (bad : Set Office)ᶜ := hvBad
            have hHadj : H.Adj u' ⟨v, hvHon⟩ := ⟨hR, hNotF⟩
            have hvInC : ⟨v, hvHon⟩ ∈ c.supp :=
              (c.mem_supp_congr_adj hHadj).mp (Set.mem_toFinset.mp hu'Sc)
            have hvInS : v ∈ S := Finset.mem_image.mpr ⟨⟨v, hvHon⟩, Set.mem_toFinset.mpr hvInC, rfl⟩
            exact (Finset.mem_compl.mp hvNotS) hvInS
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      unfold edgeCount cutBoundary
      calc
        ∑ u ∈ S, (ramanujan28.neighborFinset u ∩ Sᶜ).card
          ≤ ∑ u ∈ S, (bad.card + (E_fault.neighborFinset u ∩ Sᶜ).card) :=
            Finset.sum_le_sum hterm
        _ = (∑ _u ∈ S, bad.card) + ∑ u ∈ S, (E_fault.neighborFinset u ∩ Sᶜ).card :=
            Finset.sum_add_distrib
        _ = S.card * bad.card + ∑ u ∈ S, (E_fault.neighborFinset u ∩ Sᶜ).card := by simp
    have hCutBound : edgeCount ramanujan28 S Sᶜ ≤ S.card * bad.card + E_fault.edgeFinset.card :=
      hCutSplit.trans (Nat.add_le_add_left (edgeCount_le_edgeFinset_card E_fault S) _)
    by_cases hOne : S.card = 1
    · obtain ⟨v, hSv⟩ := Finset.card_eq_one.mp hOne
      rw [hSv] at hCutBound
      have hSub : ramanujan28.neighborFinset v ⊆ ({v} : Finset Office)ᶜ := by
        intro x hx
        simpa only [Finset.mem_compl, Finset.mem_singleton] using
          fun he : x = v => ramanujan28.notMem_neighborFinset_self v (he ▸ hx)
      have hDeg9 : edgeCount ramanujan28 {v} ({v} : Finset Office)ᶜ = 9 := by
        let d₀ : DecidableRel ramanujan28.Adj := fun a b =>
          inferInstanceAs (Decidable (b.val ∈ EH.nb a.val))
        have hEq := ramanujan_regular v
        simp only [edgeCount, Finset.sum_singleton, Finset.inter_eq_left.mpr hSub,
          SimpleGraph.card_neighborFinset_eq_degree]
        exact hEq
      rw [hDeg9, Finset.card_singleton, one_mul] at hCutBound
      omega
    · have hGe2 : 2 ≤ S.card := by omega
      have hExp := ramanujan_expansion S hSpos hShalf
      have hCutR : (edgeCount ramanujan28 S Sᶜ : ℝ) ≤
          (S.card : ℝ) * (bad.card : ℝ) + (E_fault.edgeFinset.card : ℝ) := by
        exact_mod_cast hCutBound
      have hAlg : 16 * (S.card * bad.card + E_fault.edgeFinset.card) ≤ 51 * S.card := by
        have h1 : 16 * bad.card * (S.card - 2) ≤ 51 * (S.card - 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 32 * bad.card + 16 * E_fault.edgeFinset.card ≤ 102 := by omega
        have hsplit : 16 * (S.card * bad.card + E_fault.edgeFinset.card) =
            16 * bad.card * (S.card - 2) + (32 * bad.card + 16 * E_fault.edgeFinset.card) := by
          have : S.card = (S.card - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring
        have htarget : 51 * S.card = 51 * (S.card - 2) + 102 := by
          have : S.card = (S.card - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hAlgR : (S.card : ℝ) * (bad.card : ℝ) + (E_fault.edgeFinset.card : ℝ) ≤
          (51 / 16 : ℝ) * (S.card : ℝ) := by
        have hCast : (16 : ℝ) * ((S.card : ℝ) * (bad.card : ℝ) + (E_fault.edgeFinset.card : ℝ)) ≤
            51 * (S.card : ℝ) := by exact_mod_cast hAlg
        linarith
      linarith
  have hConn : H.Connected := by
    have : Nonempty ↥((bad : Set Office)ᶜ) := hNe
    apply SimpleGraph.Connected.mk
    apply SimpleGraph.subsingleton_connectedComponent_iff.mp
    constructor
    intro c d
    by_contra hne
    have hDisj : Disjoint c.supp.toFinset d.supp.toFinset :=
      Finset.disjoint_left.mpr fun x hx hy =>
        hne (((c.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)).symm.trans
          ((d.mem_supp_iff x).mp (Set.mem_toFinset.mp hy)))
    have hTot : (c.supp.toFinset ∪ d.supp.toFinset).card ≤ (badᶜ : Finset Office).card := by
      have hU := Finset.card_le_univ (c.supp.toFinset ∪ d.supp.toFinset)
      have hCardEq : Fintype.card ↥((bad : Set Office)ᶜ) = (badᶜ : Finset Office).card :=
        Fintype.card_of_subtype (badᶜ : Finset Office) (fun _ => Finset.mem_compl)
      exact hU.trans_eq hCardEq
    rw [Finset.card_union_of_disjoint hDisj] at hTot
    have h1 := hLarge c
    have h2 := hLarge d
    omega
  refine ⟨hConn, hHonestCard, ?_⟩
  intro u hu v hv
  have hu' : u ∈ (bad : Set Office)ᶜ := Finset.mem_compl.mp hu
  have hv' : v ∈ (bad : Set Office)ᶜ := Finset.mem_compl.mp hv
  exact ⟨hu', hv', hConn ⟨u, hu'⟩ ⟨v, hv'⟩⟩

/-- **Explicit Counterexample Separating Ambient Reachability from Induced Honest Connectivity**:
on `ramanujan28` with zero link faults (`⊥`), corrupting the 9 neighbors `{1,2,3,4,5,6,7,8,9}`
of vertex `0` completely isolates honest vertex `0` in the induced honest subgraph
`(ramanujan28 \ ⊥).induce badᶜ` (so `¬ HonestReachable ramanujan28 ⊥ bad 0 10`), even though
`quorum_nineteen` still certifies ambient reachability in `ramanujan28 \ ⊥` through corrupt
relays. This demonstrates why honest-only routing strictly requires either the induced-subgraph
budget (`16 * |bad| + 8 * |E_fault| ≤ 51`) or an explicit induced honest-core certificate. -/
def zeroNeighborsBad : Finset Office :=
  Finset.univ.filter fun u : Office => 1 ≤ u.val ∧ u.val ≤ 9

theorem bad_nine_isolates_honest_vertex_counterexample :
    zeroNeighborsBad.card = 9 ∧
    (0 : Office) ∉ zeroNeighborsBad ∧
    (10 : Office) ∉ zeroNeighborsBad ∧
    ¬ HonestReachable ramanujan28 ⊥ zeroNeighborsBad 0 10 := by
  have hCard : zeroNeighborsBad.card = 9 := by decide
  have h0 : (0 : Office) ∉ zeroNeighborsBad := by decide
  have h10 : (10 : Office) ∉ zeroNeighborsBad := by decide
  refine ⟨hCard, h0, h10, ?_⟩
  rintro ⟨_, _, ⟨p⟩⟩
  cases p with
  | @cons _ w _ hadj _ =>
    have hnb : w.val.val ∈ EH.nb 0 := hadj.1
    have hwBad : w.val ∈ zeroNeighborsBad := by
      have hrange : ∀ x ∈ EH.nb 0, 1 ≤ x ∧ x ≤ 9 := by decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange w.val.val hnb⟩
    exact w.property hwBad

/-- **Ambient-Relay 19-Honest-Endpoint Theorem on `ramanujan28`** (honestly distinguished from
induced honest-only routing): for arbitrary `bad.card ≤ 9` and `E_fault.edgeFinset.card ≤ 2`,
`quorum_nineteen` guarantees 19 honest endpoints mutually reachable in the **ambient** graph
`ramanujan28 \ E_fault` (possibly relaying through vertices in `bad`), pairwise `≥ 10` quorum
overlap, and `≥ 45 - |E_fault| ≥ 43` surviving balanced witness cuts. -/
theorem ambient_relay_quorum_nineteen_ramanujan28
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (hFault : E_fault.edgeFinset.card ≤ 2)
    (bad : Finset Office) (hBad : bad.card ≤ 9)
    (split : Finset Office) (hSplit : split.card = 14) :
    letI : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
    (∃ Q : Finset Office,
      Disjoint Q bad ∧
      19 ≤ Q.card ∧
      (∀ u ∈ Q, ∀ v ∈ Q, (ramanujan28 \ E_fault).Reachable u v)) ∧
    (∀ A B : Finset Office, 19 ≤ A.card → 19 ≤ B.card → 10 ≤ (A ∩ B).card) ∧
    43 ≤ edgeCount (ramanujan28 \ E_fault) split splitᶜ := by
  let : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
    inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
  obtain ⟨hQ, hOverlap⟩ := quorum_nineteen E_fault hFault bad hBad
  have hDamaged := damaged_balanced_cut_lower E_fault split hSplit
  exact ⟨hQ, hOverlap, by omega⟩

/-! ### 28-Community `CovenantFederation` and Cross-Community Coupled Contingent Escrow -/

/-- A 28-community covenant federation wired on the 9-regular Ramanujan expander
`ramanujan28`, where every member community maintains timely Jubilee (`0 < T_u ≤ tMax_u`),
cross-cut oversight, external contingent escrow, and pooled liquid shock reserves. -/
structure CovenantFederation where
  member : Office → MultiGenInstitution
  memberDelta_pos : ∀ u : Office, 0 < (member u).delta
  jubileePeriod : Office → ℕ
  jubilee_pos : ∀ u : Office, 0 < jubileePeriod u
  jubilee_timely : ∀ u : Office, jubileePeriod u ≤ (member u).tMax
  reservePerCommunity : ℝ
  reserve_pos : 0 < reservePerCommunity

namespace CovenantFederation

/-- Uniform 28-community covenant federation built from a `CompetitiveArena`. -/
def ofArena (A : CompetitiveArena) : CovenantFederation where
  member := fun _ => A.inst
  memberDelta_pos := fun _ => A.delta_pos
  jubileePeriod := fun _ => A.jubileePeriod
  jubilee_pos := fun _ => A.jubilee_pos
  jubilee_timely := fun _ => A.jubilee_timely
  reservePerCommunity := A.reservePerCommunity
  reserve_pos := A.reserve_pos

/-- Opening generation state of every member community `u : Fin 28` at generation `g`. -/
def memberState (F : CovenantFederation) (g : ℕ) : Office → GenerationState :=
  fun u => (F.member u).state (F.jubileePeriod u) .expander .external g

/-- Total locally committed contingent escrow collateral across all 28 communities at generation `g`. -/
def totalCommittedCollateral (F : CovenantFederation) (g : ℕ) : ℝ :=
  ∑ u : Office, (F.memberState g u).committedReserve

/-- Total locally realized contingent escrow payment across all 28 communities under
local officer profile vector `profiles : Office → Profile`. -/
def totalRealizedEscrow (F : CovenantFederation) (g : ℕ) (profiles : Office → Profile) : ℝ :=
  ∑ u : Office, realizedPayment (F.memberState g u).escrow (profiles u)

/-- Surviving inter-community mutual-aid neighbors of `u` in `ramanujan28 \ E_fault`. -/
def survivingNeighbors (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (u : Office) : Finset Office :=
  letI : DecidableRel (ramanujan28 \ E_fault).Adj := fun a b =>
    inferInstanceAs (Decidable (ramanujan28.Adj a b ∧ ¬ E_fault.Adj a b))
  (ramanujan28 \ E_fault).neighborFinset u

/-- Count of surviving neighbors of community `u` that disclose honestly under inter-community
stance profile `σ : Office → Bool`. -/
def disclosingNeighborCount (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (σ : Profile) (u : Office) : ℕ :=
  ((survivingNeighbors E_fault u).filter (fun w => σ w = true)).card

/-- **Cross-Community Coupled Base Payoff** over surviving links of `ramanujan28 \ E_fault`:
each community `u` chooses transparent federated disclosure (`true`) or opaque concealment
(`false`). Concealment attempts to extract `tempt u = (F.memberState g u).gain` from `u`'s
ledger, but each disclosing surviving neighbor `w` across `ramanujan28 \ E_fault` enforces
a reciprocal mutual-aid exclusion slash of `+1`, while a disclosing community whose surviving
neighbor conceals suffers uncompensated exposure `-(tempt u + 1)`. Without cross-community
contingent escrow, universal silence (`silent`) is a Nash trap; with `crossEscrow`, universal
honesty becomes the unique pure Nash equilibrium at `0` realized spend and resists every
proper coalition deviation! -/
def crossBasePayoff (F : CovenantFederation) (E_fault : SimpleGraph Office)
    [DecidableRel E_fault.Adj] (g : ℕ) (u : Office) (σ : Profile) : ℝ :=
  let tempt := (F.memberState g u).gain
  if σ u = true then
    if ∃ w ∈ survivingNeighbors E_fault u, σ w = false then -(tempt + 1) else 0
  else
    -(disclosingNeighborCount E_fault σ u : ℝ)

/-- Cross-community optimal contingent escrow schedule implementing universal federated honesty. -/
def crossEscrow (F : CovenantFederation) (E_fault : SimpleGraph Office)
    [DecidableRel E_fault.Adj] (g : ℕ) : TransferSchedule 28 Bool :=
  optimalSingletonTransfer (F.crossBasePayoff E_fault g) honest

/-- Cross-community coupled federated disclosure game augmented by `crossEscrow`. -/
def crossDisclosureGame (F : CovenantFederation) (E_fault : SimpleGraph Office)
    [DecidableRel E_fault.Adj] (g : ℕ) : Office → Profile → ℝ :=
  transferPayoff (F.crossBasePayoff E_fault g) (F.crossEscrow E_fault g)

theorem survivingNeighbors_card_ge (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (u : Office) :
    9 - E_fault.edgeFinset.card ≤ (survivingNeighbors E_fault u).card := by
  let d₀ : DecidableRel ramanujan28.Adj := fun a b =>
    inferInstanceAs (Decidable (b.val ∈ EH.nb a.val))
  let : DecidableRel (ramanujan28 \ E_fault).Adj := fun a b =>
    inferInstanceAs (Decidable (ramanujan28.Adj a b ∧ ¬ E_fault.Adj a b))
  have hSub : ramanujan28.neighborFinset u ⊆
      survivingNeighbors E_fault u ∪ E_fault.neighborFinset u := by
    intro v hv
    have hR : ramanujan28.Adj u v := (ramanujan28.mem_neighborFinset u v).mp hv
    by_cases hF : E_fault.Adj u v
    · exact Finset.mem_union_right _ ((E_fault.mem_neighborFinset u v).mpr hF)
    · exact Finset.mem_union_left _ (((ramanujan28 \ E_fault).mem_neighborFinset u v).mpr ⟨hR, hF⟩)
  have hDeg9 : (ramanujan28.neighborFinset u).card = 9 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact ramanujan_regular u
  have hFdeg : (E_fault.neighborFinset u).card ≤ E_fault.edgeFinset.card := by
    have h1 := edgeCount_le_edgeFinset_card E_fault ({u} : Finset Office)
    have h2 : E_fault.neighborFinset u ⊆ ({u} : Finset Office)ᶜ := by
      intro x hx
      simpa only [Finset.mem_compl, Finset.mem_singleton] using
        fun he : x = u => E_fault.notMem_neighborFinset_self u (he ▸ hx)
    simpa only [cutBoundary, Finset.sum_singleton, Finset.inter_eq_left.mpr h2] using h1
  have hLe := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  omega

theorem crossBasePayoff_honest_nash (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj] (g : ℕ) :
    IsNormalFormNash (F.crossBasePayoff E_fault g) honest := by
  intro u a
  cases a with
  | true =>
    have he : Function.update honest u true = honest := Function.update_eq_self u honest
    rw [he]
  | false =>
    simp only [crossBasePayoff, honest, Function.update_self, Bool.false_eq_true, Bool.true_eq_false,
      ite_false, ite_true, and_false, exists_false]
    have h0 : (0 : ℝ) ≤ (disclosingNeighborCount E_fault (Function.update honest u false) u : ℝ) :=
      Nat.cast_nonneg _
    linarith

theorem crossBasePayoff_silent_nash (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj] (g : ℕ) :
    IsNormalFormNash (F.crossBasePayoff E_fault g) silent := by
  intro u a
  cases a with
  | false =>
    have he : Function.update silent u false = silent := Function.update_eq_self u silent
    rw [he]
  | true =>
    simp only [crossBasePayoff, silent, Function.update_self, ite_true, Bool.false_eq_true,
      ite_false]
    have hcnt : disclosingNeighborCount E_fault silent u = 0 := by
      simp [disclosingNeighborCount, silent]
    rw [hcnt, Nat.cast_zero, neg_zero]
    split
    · linarith [(F.memberState g u).gain_pos]
    · exact le_rfl

/-- Uniqueness of universal federated honesty in the cross-community coupled game whenever
every community retains at least one surviving neighbor (`E_fault.edgeFinset.card ≤ 8`). -/
theorem crossDisclosureGame_unique_nash (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (hFault : E_fault.edgeFinset.card ≤ 8) (g : ℕ) (σ : Profile)
    (hNash : IsNormalFormNash (F.crossDisclosureGame E_fault g) σ) :
    σ = honest := by
  funext u
  change σ u = true
  cases hu : σ u with
  | true => rfl
  | false =>
    exfalso
    let τ := Function.update σ u true
    have hzero : (F.crossEscrow E_fault g σ u : ℝ) = 0 := by
      unfold crossEscrow
      exact optimalSingletonTransfer_apply_ne _ honest (by simp [hu, honest])
    have hbest := hNash u true
    change F.crossBasePayoff E_fault g u τ + (F.crossEscrow E_fault g τ u : ℝ) ≤
      F.crossBasePayoff E_fault g u σ + (F.crossEscrow E_fault g σ u : ℝ) at hbest
    rw [hzero, add_zero] at hbest
    by_cases hτ : τ = honest
    · have hDegPos : 0 < (survivingNeighbors E_fault u).card := by
        have h9 := survivingNeighbors_card_ge E_fault u
        omega
      have hAllTrue : ∀ w ∈ survivingNeighbors E_fault u, σ w = true := by
        intro w hw
        have hwu : w ≠ u := by
          intro hEq
          subst hEq
          have hSelf : (ramanujan28 \ E_fault).Adj w w := by
            let : DecidableRel (ramanujan28 \ E_fault).Adj := fun a b =>
              inferInstanceAs (Decidable (ramanujan28.Adj a b ∧ ¬ E_fault.Adj a b))
            exact ((ramanujan28 \ E_fault).mem_neighborFinset w w).mp hw
          exact (ramanujan28 \ E_fault).loopless.irrefl w hSelf
        have hτw := congrFun hτ w
        simpa [τ, Function.update_of_ne hwu, honest] using hτw
      have hCntEq : disclosingNeighborCount E_fault σ u = (survivingNeighbors E_fault u).card := by
        unfold disclosingNeighborCount
        rw [Finset.filter_true_of_mem hAllTrue]
      have hSilentPay : F.crossBasePayoff E_fault g u σ =
          -((survivingNeighbors E_fault u).card : ℝ) := by
        simp [crossBasePayoff, hu, hCntEq]
      have hHonPay : F.crossBasePayoff E_fault g u honest = 0 := by
        simp [crossBasePayoff, honest]
      have hHonEscrow : (F.crossEscrow E_fault g honest u : ℝ) = 0 := by
        have h0 := (zero_realized_cost_kImplementation_of_nash (by decide : 2 ≤ 28)
          (F.crossBasePayoff_honest_nash E_fault g)).2.2 u
        exact h0
      rw [hτ, hHonPay, hHonEscrow, hSilentPay] at hbest
      have hPosR : (0 : ℝ) < ((survivingNeighbors E_fault u).card : ℝ) := by exact_mod_cast hDegPos
      linarith
    · have hUndo : Function.update τ u false = σ := by
        dsimp only [τ]
        rw [Function.update_idem, ← hu, Function.update_eq_self]
      have hGain := deviation_gain_le_playerRegret (F.crossBasePayoff E_fault g) u τ false
      rw [hUndo] at hGain
      have hRep : τ u = honest u := Function.update_self u true σ
      have hEscrowVal : (F.crossEscrow E_fault g τ u : ℝ) =
          playerRegret (F.crossBasePayoff E_fault g) u τ + 1 := by
        unfold crossEscrow
        exact optimalSingletonTransfer_apply_eq_of_ne _ honest hRep hτ
      rw [hEscrowVal] at hbest
      linarith

/-- Uniform off-equilibrium collateral ceiling on `crossEscrow`: for every profile `σ`,
the cross-community contingent transfer paid to each community `u` is bounded by
`(F.memberState g u).gain + 2`, so aggregate cross-community collateral is bounded by
`∑ u, ((F.memberState g u).gain + 2) ≤ ∑ u, jubileeCollateralCap (F.member u)` uniformly
across all generations `g : ℕ`. -/
theorem crossEscrow_realized_le_cap (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj] (g : ℕ) (σ : Profile) :
    realizedPayment (F.crossEscrow E_fault g) σ ≤
      ∑ u : Office, jubileeCollateralCap (F.member u) := by
  have hper : ∀ u : Office,
      (F.crossEscrow E_fault g σ u : ℝ) ≤ (F.memberState g u).gain + 2 := by
    intro u
    by_cases hu : σ u = true
    · by_cases hσ : σ = honest
      · subst hσ
        have h0 := (zero_realized_cost_kImplementation_of_nash (by decide : 2 ≤ 28)
          (F.crossBasePayoff_honest_nash E_fault g)).2.2 u
        unfold crossEscrow
        rw [h0]
        linarith [(F.memberState g u).gain_pos]
      · have hEq : (F.crossEscrow E_fault g σ u : ℝ) =
            playerRegret (F.crossBasePayoff E_fault g) u σ + 1 := by
          unfold crossEscrow
          exact optimalSingletonTransfer_apply_eq_of_ne _ honest hu hσ
        rw [hEq]
        have hRegLe : playerRegret (F.crossBasePayoff E_fault g) u σ ≤
            (F.memberState g u).gain + 1 := by
          unfold playerRegret
          refine Finset.sup'_le _ _ fun b _ => ?_
          cases b with
          | true =>
            have hSame : Function.update σ u true = σ := by rw [← hu, Function.update_eq_self]
            rw [hSame, sub_self]
            linarith [(F.memberState g u).gain_pos]
          | false =>
            have hFpay : F.crossBasePayoff E_fault g u (Function.update σ u false) ≤ 0 := by
              simp only [crossBasePayoff, Function.update_self, Bool.false_eq_true, ite_false]
              have hnn : (0 : ℝ) ≤
                  (disclosingNeighborCount E_fault (Function.update σ u false) u : ℝ) :=
                Nat.cast_nonneg _
              linarith
            have hTpay : -((F.memberState g u).gain + 1) ≤ F.crossBasePayoff E_fault g u σ := by
              simp only [crossBasePayoff, hu, ite_true]
              split
              · exact le_rfl
              · linarith [(F.memberState g u).gain_pos]
            linarith
        linarith
    · have h0 : (F.crossEscrow E_fault g σ u : ℝ) = 0 := by
        unfold crossEscrow
        exact optimalSingletonTransfer_apply_ne _ honest hu
      rw [h0]
      linarith [(F.memberState g u).gain_pos]
  unfold realizedPayment
  calc
    ∑ u : Office, (F.crossEscrow E_fault g σ u : ℝ)
      ≤ ∑ u : Office, ((F.memberState g u).gain + 2) :=
        Finset.sum_le_sum fun u _ => hper u
    _ ≤ ∑ u : Office, 28 * ((F.memberState g u).gain + 2) :=
        Finset.sum_le_sum fun u _ => by linarith [(F.memberState g u).gain_pos]
    _ = ∑ u : Office, (F.memberState g u).committedReserve :=
        Finset.sum_congr rfl fun u _ => ((F.memberState g u).committedReserve_eq rfl).symm
    _ ≤ ∑ u : Office, jubileeCollateralCap (F.member u) :=
        Finset.sum_le_sum fun u _ =>
          timely_collateral_le_cap (F.member u) (F.memberDelta_pos u)
            (F.jubilee_pos u) (F.jubilee_timely u) g

/-- **Strict Proper-Coalition Deviation Resistance**:
whenever `ramanujan28 \ E_fault` is connected (guaranteed whenever `E_fault.edgeFinset.card ≤ 6`
by `induced_honest_subgraph_connected_ramanujan28`), EVERY nonempty proper coalition
`C : Finset Office` (`C.Nonempty ∧ C ≠ Finset.univ`) that attempts a joint concealing
deviation `σ_C u := if u ∈ C then false else true` has a boundary member `u ∈ C` adjacent
to an honest neighbor `w ∉ C`, so `u` suffers a strict net payoff loss (`≤ -1 < 0`) relative
to universal federated honesty! -/
theorem crossDisclosureGame_coalition_resistant (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (hConn : (ramanujan28 \ E_fault).Connected) (g : ℕ)
    (C : Finset Office) (hCne : C.Nonempty) (hCprop : C ≠ Finset.univ) :
    let σC : Profile := fun u => if u ∈ C then false else true
    ∃ u ∈ C,
      F.crossDisclosureGame E_fault g u σC ≤ -1 ∧
      F.crossDisclosureGame E_fault g u σC < F.crossDisclosureGame E_fault g u honest := by
  intro σC
  obtain ⟨u0, hu0⟩ := hCne
  have hOut : ∃ v0 : Office, v0 ∉ C := by
    by_contra! hall
    exact hCprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨v0, hv0⟩ := hOut
  obtain ⟨p⟩ := hConn u0 v0
  -- Walk from `u0 ∈ C` to `v0 ∉ C` must cross from some `u ∈ C` to some `w ∉ C`.
  have hCross : ∀ {a b : Office}, a ∈ C → b ∉ C → (ramanujan28 \ E_fault).Walk a b →
      ∃ u ∈ C, ∃ w, w ∉ C ∧ (ramanujan28 \ E_fault).Adj u w := by
    intro a b ha hb q
    induction q with
    | nil => exact (hb ha).elim
    | @cons x y z hxy q' ih =>
      by_cases hy : y ∈ C
      · exact ih hy hb
      · exact ⟨x, ha, y, hy, hxy⟩
  obtain ⟨u, huC, w, hwNotC, huw⟩ := hCross hu0 hv0 p
  have hwSurv : w ∈ survivingNeighbors E_fault u := by
    let : DecidableRel (ramanujan28 \ E_fault).Adj := fun a b =>
      inferInstanceAs (Decidable (ramanujan28.Adj a b ∧ ¬ E_fault.Adj a b))
    exact ((ramanujan28 \ E_fault).mem_neighborFinset u w).mpr huw
  have hwTrue : σC w = true := by simp [σC, hwNotC]
  have huFalse : σC u = false := by simp [σC, huC]
  have hCntGe1 : 1 ≤ disclosingNeighborCount E_fault σC u := by
    unfold disclosingNeighborCount
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwSurv, hwTrue⟩⟩
  have hEsc0 : (F.crossEscrow E_fault g σC u : ℝ) = 0 := by
    unfold crossEscrow
    exact optimalSingletonTransfer_apply_ne _ honest (by simp [huFalse, honest])
  have hHonEsc0 : (F.crossEscrow E_fault g honest u : ℝ) = 0 :=
    (zero_realized_cost_kImplementation_of_nash (by decide : 2 ≤ 28)
      (F.crossBasePayoff_honest_nash E_fault g)).2.2 u
  have hPayσC : F.crossDisclosureGame E_fault g u σC =
      -(disclosingNeighborCount E_fault σC u : ℝ) := by
    unfold crossDisclosureGame transferPayoff
    rw [hEsc0, add_zero]
    simp [crossBasePayoff, huFalse]
  have hPayHon : F.crossDisclosureGame E_fault g u honest = 0 := by
    unfold crossDisclosureGame transferPayoff
    rw [hHonEsc0, add_zero]
    simp [crossBasePayoff, honest]
  have hGe1R : (1 : ℝ) ≤ (disclosingNeighborCount E_fault σC u : ℝ) := by exact_mod_cast hCntGe1
  refine ⟨u, huC, ?_, ?_⟩
  · rw [hPayσC]; linarith
  · rw [hPayσC, hPayHon]; linarith

end CovenantFederation

/-- **Exact Federation Induced-Honest-Core Resilience Characterization on `ramanujan28`**:
under the sharp vertex+link fault budget `16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51`,
the entire honest set `Q := badᶜ` (`25 ≤ Q.card`) is connected inside the **induced honest
subgraph** `(ramanujan28 \ E_fault).induce badᶜ` (zero corrupt relays!), retains at least
`45 - E_fault.edgeFinset.card` surviving balanced witness cuts across any split `split.card = 14`,
absorbs any nonnegative localized shock `S` at ANY honest recipient `u₀ ∈ Q` strictly iff
`S ≤ |Q| * F.reservePerCommunity`, and strictly suppresses Pollaczek-Khinchine strict ruin
probability exponentially when pooling across `Q`. -/
theorem federated_covenant_resilience_iff (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (bad : Finset Office)
    (hBudget : 16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51)
    (split : Finset Office) (hSplit : split.card = 14) :
    letI : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
    let Q : Finset Office := badᶜ
    Disjoint Q bad ∧
    25 ≤ Q.card ∧
    ((ramanujan28 \ E_fault).induce (bad : Set Office)ᶜ).Connected ∧
    (∀ u ∈ Q, ∀ v ∈ Q, HonestReachable ramanujan28 E_fault bad u v) ∧
    45 - E_fault.edgeFinset.card ≤ edgeCount (ramanujan28 \ E_fault) split splitᶜ ∧
    (∀ u₀ ∈ Q, ∀ S : ℝ, 0 ≤ S →
      (CanAbsorbShockFrom ramanujan28 E_fault bad Q u₀ F.reservePerCommunity S ↔
        S ≤ (Q.card : ℝ) * F.reservePerCommunity)) ∧
    (∀ {ρ β : ℝ}, 0 < ρ → ρ < 1 → 0 < β →
      pkStrictRuin ρ β ((Q.card : ℝ) * F.reservePerCommunity) =
        pkStrictRuin ρ β F.reservePerCommunity *
          Real.exp (-(1 - ρ) * β * ((Q.card : ℝ) - 1) * F.reservePerCommunity) ∧
      pkStrictRuin ρ β ((Q.card : ℝ) * F.reservePerCommunity) <
        pkStrictRuin ρ β F.reservePerCommunity) := by
  let : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
    inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
  intro Q
  obtain ⟨hConn, hCard, hReach⟩ :=
    induced_honest_subgraph_connected_ramanujan28 E_fault bad hBudget
  have hCut := damaged_balanced_cut_lower E_fault split hSplit
  have hQge2 : 2 ≤ Q.card := Nat.le_trans (by decide) hCard
  refine ⟨disjoint_compl_left, hCard, hConn, hReach, hCut, ?_, ?_⟩
  · intro u₀ hu₀ S hS
    exact canAbsorbShockFrom_of_honestCore_iff ramanujan28 E_fault bad Q hReach hu₀ F.reserve_pos.le hS
  · intro ρ β hρ hload hβ
    exact federated_pooled_ruin_suppression hρ hload hβ F.reserve_pos hQge2

/-- **Zero-Realized-Cost Cross-Community Coupled Contingent Escrow**:
directly invoking `zero_realized_cost_kImplementation_of_nash`, `all_generation_stability`,
and `ledger_to_escrow_coupling`, proves that across the 28-community `ramanujan28`
federation under any link sabotage `E_fault.edgeFinset.card ≤ 6`:
1. **Local level**: every member community `u` is `StableAt` every generation `g`, universal
   honesty is the unique local Nash equilibrium at `0` realized local escrow spend, and total
   local committed collateral is uniformly bounded (`≤ ∑ u, jubileeCollateralCap (F.member u)`).
2. **Cross-community coupled level**: in `F.crossDisclosureGame E_fault g` coupled directly
   over surviving links of `ramanujan28 \ E_fault`, `crossEscrow` weakly dominantly implements
   `honest` at exact `0` realized cross-community escrow spend, `honest` is the unique pure
   Nash equilibrium, off-equilibrium cross-community escrow calls stay uniformly bounded by
   `∑ u, jubileeCollateralCap (F.member u)` for ALL `g` and ALL `σ`, AND every nonempty proper
   coalition `0 < C.card < 28` suffers a strict boundary loss (`≤ -1 < 0`) upon joint defection.
3. **Unchecked divergence contrast**: dropping Jubilee (`T = 0`) at any community drives
   required collateral past every finite ceiling `B : ℝ`. -/
theorem federated_zero_realized_escrow (F : CovenantFederation)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (hFault : E_fault.edgeFinset.card ≤ 6) :
    (∀ g u, (F.member u).StableAt (F.memberState g u)) ∧
    (∀ g (profiles : Office → Profile),
      (∀ u, IsNormalFormNash (F.memberState g u).disclosureGame (profiles u)) ↔
        profiles = fun _ => honest) ∧
    (∀ g, F.totalRealizedEscrow g (fun _ => honest) = 0) ∧
    (∀ g, F.totalCommittedCollateral g ≤ ∑ u : Office, jubileeCollateralCap (F.member u)) ∧
    (∀ g,
      IsSingletonKImplementation (F.crossBasePayoff E_fault g) honest (F.crossEscrow E_fault g) ∧
      realizedPayment (F.crossEscrow E_fault g) honest = 0 ∧
      (∀ σ : Profile, IsNormalFormNash (F.crossDisclosureGame E_fault g) σ ↔ σ = honest) ∧
      (∀ σ : Profile, realizedPayment (F.crossEscrow E_fault g) σ ≤
        ∑ u : Office, jubileeCollateralCap (F.member u)) ∧
      (∀ C : Finset Office, C.Nonempty → C ≠ Finset.univ →
        ∃ u ∈ C,
          F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) ≤ -1 ∧
          F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) <
            F.crossDisclosureGame E_fault g u honest)) ∧
    (∀ u : Office, ∀ B : ℝ, ∃ g, B < ((F.member u).state 0 .expander .external g).committedReserve) := by
  have hStab : ∀ g u, (F.member u).StableAt (F.memberState g u) := fun g u =>
    (F.member u).all_generation_stability (F.memberDelta_pos u)
      (F.jubilee_pos u) (F.jubilee_timely u) g
  have hCoupling : ∀ u : Office,
      (∃ M : ℝ, ∀ g, (F.memberState g u).committedReserve ≤ M) ∧
      (∀ B : ℝ, ∃ g, B < ((F.member u).state 0 .expander .external g).committedReserve) :=
    fun u => (F.member u).ledger_to_escrow_coupling (F.memberDelta_pos u)
      (F.jubilee_pos u) (F.jubilee_timely u)
  -- Connectivity of `ramanujan28 \ E_fault` directly from `induced_honest_subgraph_connected_ramanujan28` at `bad = ∅`.
  have hAmbConn : (ramanujan28 \ E_fault).Connected := by
    have hInd := (induced_honest_subgraph_connected_ramanujan28 E_fault ∅
      (by simp; omega)).1
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : u ∈ ((∅ : Finset Office) : Set Office)ᶜ := by simp
    have hv : v ∈ ((∅ : Finset Office) : Set Office)ᶜ := by simp
    obtain ⟨p⟩ := hInd ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩
  refine ⟨hStab, ?_, ?_, ?_, ?_, fun u => (hCoupling u).2⟩
  · intro g profiles
    constructor
    · intro hNash
      funext u
      exact (hStab g u).equilibriumReports (profiles u) (hNash u)
    · rintro rfl u
      exact (hStab g u).disclosure.nash
  · intro g
    unfold CovenantFederation.totalRealizedEscrow
    exact Finset.sum_eq_zero fun u _ => (hStab g u).disclosure.zeroSpend
  · intro g
    unfold CovenantFederation.totalCommittedCollateral
    exact Finset.sum_le_sum fun u _ =>
      timely_collateral_le_cap (F.member u) (F.memberDelta_pos u)
        (F.jubilee_pos u) (F.jubilee_timely u) g
  · intro g
    obtain ⟨hKImpl, hZero, _⟩ := zero_realized_cost_kImplementation_of_nash (by decide : 2 ≤ 28)
      (F.crossBasePayoff_honest_nash E_fault g)
    refine ⟨hKImpl, hZero, ?_, F.crossEscrow_realized_le_cap E_fault g,
      fun C hCne hCprop => F.crossDisclosureGame_coalition_resistant E_fault hAmbConn g C hCne hCprop⟩
    intro σ
    constructor
    · exact F.crossDisclosureGame_unique_nash E_fault (by omega) g σ
    · rintro rfl
      exact hKImpl.isNormalFormNash

/-! ## Section 3: Mechanistic Capture-Lock Anti-Mimicry and Replicator Dominance -/

/-- **Mechanistic Capture-Locked Ledger Recursion**:
starting at `(I.principal, false)`, each generation checks whether current proxy pressure
`I.pressureOfDebt bal` has reached or crossed `I.xCrit`. Once `captured` flips to `true`
(entering the self-sealing Conley trap `SealedAt`), captured leadership permanently blocks
subsequent Jubilee write-downs; while `captured = false`, relief executes on every positive
multiple of the attempted cadence `T'`. -/
def captureLockedRun (I : MultiGenInstitution) (T' : ℕ) : ℕ → ℝ × Bool
  | 0 => (I.principal, false)
  | g + 1 =>
    let (bal, cap) := captureLockedRun I T' g
    let cap' := cap || decide (I.xCrit ≤ I.pressureOfDebt bal)
    let closing := (1 + I.rate) * bal - I.pay g
    let nextBal := if !cap' && T' ∣ (g + 1) then min closing I.principal else closing
    (nextBal, cap')

/-- Opening balance of the mechanistic capture-locked ledger at generation `g`. -/
def captureLockedDebt (I : MultiGenInstitution) (T' g : ℕ) : ℝ :=
  (captureLockedRun I T' g).1

/-- Capture-lock flag at the opening of generation `g`. -/
def captureLockedFlag (I : MultiGenInstitution) (T' g : ℕ) : Bool :=
  (captureLockedRun I T' g).2

/-- Required suppression/escrow collateral priced on the capture-locked ledger at generation `g`. -/
def captureLockedCollateral (I : MultiGenInstitution) (T' g : ℕ) : ℝ :=
  28 * (max 0 I.capacity + |captureLockedDebt I T' g| +
    |I.pressureOfDebt (captureLockedDebt I T' g)| + 2)

/-- Under timely Jubilee (`0 < T' ≤ I.tMax`), capture never triggers and `captureLockedRun`
reproduces the exact periodic Jubilee ledger forever. -/
theorem captureLockedRun_timely (I : MultiGenInstitution) (hδ : 0 < I.delta)
    {T' : ℕ} (hT : 0 < T') (ht : T' ≤ I.tMax) (g : ℕ) :
    captureLockedRun I T' g = (I.debtWithJubilee T' g, false) := by
  induction g with
  | zero => rfl
  | succ g ih =>
    have hlt : I.driftWithJubilee T' g < I.xCrit :=
      (I.sharp_jubilee_cadence_iff hδ hT).2 ht g
    have hNotCross : ¬ (I.xCrit ≤ I.pressureOfDebt (I.debtWithJubilee T' g)) :=
      not_le_of_gt hlt
    simp only [captureLockedRun, ih, Bool.false_or, decide_eq_false hNotCross, Bool.not_false,
      Bool.true_and, decide_eq_true_eq]
    rfl

/-- Under ANY late cadence (`I.tMax < T'`), before `I.tMax` the ledger compounds unchecked
with `captured = false`; at `I.tMax` it hits `I.xCrit` (`SealedAt`), permanently flips
`captured = true` from `I.tMax + 1` onward, blocks the attempted Jubilee at `T'`, and
forces `captureLockedDebt I T' g = I.uncheckedDebt g` for EVERY `g : ℕ`! -/
theorem captureLockedRun_late_locks_unchecked (I : MultiGenInstitution) (hδ : 0 < I.delta)
    {T' : ℕ} (hLate : I.tMax < T') (g : ℕ) :
    captureLockedDebt I T' g = I.uncheckedDebt g ∧
    captureLockedFlag I T' g = decide (I.tMax < g) := by
  unfold captureLockedDebt captureLockedFlag
  induction g with
  | zero =>
    have hPos := I.tMax_pos hδ
    have hNot : ¬ I.tMax < 0 := by omega
    simp [captureLockedRun, MultiGenInstitution.uncheckedDebt, debt, hNot]
  | succ g ih =>
    rcases ih with ⟨hBal, hFlag⟩
    have hPair : captureLockedRun I T' g = (I.uncheckedDebt g, decide (I.tMax < g)) :=
      Prod.ext hBal hFlag
    simp only [captureLockedRun, hPair]
    by_cases hlt : g < I.tMax
    · have hNotGt : ¬ I.tMax < g := by omega
      have hNotCross : ¬ I.xCrit ≤ I.pressureOfDebt (I.uncheckedDebt g) :=
        not_le_of_gt ((I.before_first_breach_iff hδ g).2 hlt)
      have hNotDvd : ¬ T' ∣ g + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos g) (by omega)
      have hNotGtSucc : ¬ I.tMax < g + 1 := by omega
      simp only [decide_eq_false hNotGt, decide_eq_false hNotCross, Bool.false_or, Bool.not_false,
        Bool.true_and, decide_eq_false hNotDvd, Bool.false_eq_true, ite_false,
        decide_eq_false hNotGtSucc]
      exact ⟨rfl, trivial⟩
    · have hGe : I.tMax ≤ g := Nat.le_of_not_lt hlt
      have hCross : I.xCrit ≤ I.pressureOfDebt (I.uncheckedDebt g) :=
        (I.reaches_separatrix_iff hδ g).2 hGe
      have hGtSucc : I.tMax < g + 1 := by omega
      simp only [decide_eq_true hCross, Bool.or_true, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_false, decide_eq_true hGtSucc]
      exact ⟨rfl, trivial⟩

/-- Every late cadence `T' > I.tMax` under endogenous capture-lock drives collateral past
every finite ceiling `B : ℝ` (matching the unchecked `T = 0` divergence). -/
theorem captureLocked_late_collateral_diverges (I : MultiGenInstitution) (hδ : 0 < I.delta)
    {T' : ℕ} (hLate : I.tMax < T') (B : ℝ) :
    ∃ g, B < captureLockedCollateral I T' g := by
  have hDiv := (I.unchecked_collateral_diverges.eventually_gt_atTop B).exists
  exact hDiv.imp fun g =>
    (lt_of_lt_of_eq · (by
      rw [(I.state 0 .expander .external g).committedReserve_eq rfl, GenerationState.gain]
      have hDebtEq := (captureLockedRun_late_locks_unchecked I hδ hLate g).1
      have hZero := I.zero_period_unchecked g
      unfold captureLockedCollateral
      change 28 * (max 0 I.capacity + |I.debtWithJubilee 0 g| +
        |I.pressureOfDebt (I.debtWithJubilee 0 g)| + 2) = _
      rw [hDebtEq, hZero]))

/-- **Explicit Separation Between Exogenous Scheduled Periodicity and Endogenous Capture-Lock**:
on `exampleInstitution` (`tMax = 3`) with late period `T' = 4`:
1. Exogenous periodic scheduling breaches at `g = 3` (`drift = 6 ≥ 23/4`, `SealedAt`), yet
   resets at `g = 4` (`drift = 0`) and keeps scheduled collateral `≤ 1127 / 2` forever;
2. Endogenous capture-lock (`captureLockedRun`) breaches at `g = 3`, flips `captureLockedFlag`
   permanently to `true` at `g = 4`, blocks the reset (`captureLockedDebt = 259 / 16` instead
   of `4`), and diverges past every finite collateral ceiling `B : ℝ`. -/
theorem scheduled_periodic_vs_captureLocked_separation :
    (exampleInstitution.driftWithJubilee 4 3 = 6 ∧
      exampleInstitution.driftWithJubilee 4 4 = 0 ∧
      ∀ g, 28 * ((exampleInstitution.state 4 .expander .external g).gain + 2) ≤ 1127 / 2) ∧
    (captureLockedFlag exampleInstitution 4 3 = false ∧
      captureLockedFlag exampleInstitution 4 4 = true ∧
      captureLockedDebt exampleInstitution 4 4 = 259 / 16 ∧
      ∀ B : ℝ, ∃ g, B < captureLockedCollateral exampleInstitution 4 g) := by
  have hδ : exampleInstitution.delta = 2 := by norm_num [MultiGenInstitution.delta, exampleInstitution]
  have hδPos : 0 < exampleInstitution.delta := by rw [hδ]; norm_num
  have htMax : exampleInstitution.tMax = 3 :=
    (exampleInstitution.tMax_of_rational 0 (23 / 4) 2
      (by norm_num [exampleInstitution]) (by norm_num [exampleInstitution])
      (by simpa only [Rat.cast_ofNat] using hδ)).trans (by norm_num [rationalBreach])
  have hLate : exampleInstitution.tMax < 4 := by rw [htMax]; decide
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, captureLocked_late_collateral_diverges exampleInstitution hδPos hLate⟩
  · rw [exampleInstitution.jubilee_pressure_by_age (by decide),
      exampleInstitution.unchecked_drift_formula, hδ]
    norm_num [exampleInstitution]
  · rw [exampleInstitution.jubilee_pressure_by_age (by decide),
      exampleInstitution.unchecked_drift_formula, hδ]
    norm_num [exampleInstitution]
  · intro g
    have hage := exampleInstitution.jubilee_ledger_by_age (T := 4) (by decide) g
    have hdrift := exampleInstitution.jubilee_pressure_by_age (T := 4) (by decide) g
    have hmod : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
    rw [GenerationState.gain, abs_of_pos (exampleInstitution.state 4 .expander .external g).debt_pos]
    change 28 * (max 0 exampleInstitution.capacity + exampleInstitution.debtWithJubilee 4 g +
      |exampleInstitution.driftWithJubilee 4 g| + 2) ≤ 1127 / 2
    rw [hage, hdrift, exampleInstitution.unchecked_debt_formula,
      exampleInstitution.unchecked_drift_formula, hδ]
    rcases hmod with h0 | h1 | h2 | h3
    · rw [h0]; norm_num [exampleInstitution]
    · rw [h1]; norm_num [exampleInstitution]
    · rw [h2]; norm_num [exampleInstitution]
    · rw [h3]; norm_num [exampleInstitution]
  · rw [(captureLockedRun_late_locks_unchecked exampleInstitution hδPos hLate 3).2, htMax]
    decide
  · rw [(captureLockedRun_late_locks_unchecked exampleInstitution hδPos hLate 4).2, htMax]
    decide
  · rw [(captureLockedRun_late_locks_unchecked exampleInstitution hδPos hLate 4).1,
      exampleInstitution.unchecked_debt_formula]
    norm_num [exampleInstitution]

/-- Discrete-time exponential replicator update mapping current covenant population share `p`
in `(0, 1)` under selection intensity `η > 0` and per-generation regime payoffs `payC`, `payE`. -/
def replicatorStep (η p payC payE : ℝ) : ℝ :=
  (p * Real.exp (η * payC)) /
    (p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE))

theorem replicatorStep_mem_Ioo {η p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (payC payE : ℝ) :
    replicatorStep η p payC payE ∈ Ioo (0 : ℝ) 1 := by
  have ha : 0 < p * Real.exp (η * payC) := mul_pos hp.1 (Real.exp_pos _)
  have hb : 0 < (1 - p) * Real.exp (η * payE) := mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _)
  unfold replicatorStep
  exact ⟨div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- Exact strict-growth characterization of the replicator share update: the covenant share
strictly increases iff covenant per-node net payoff strictly exceeds empire net payoff. -/
theorem replicatorStep_gt_iff {η p : ℝ} (hη : 0 < η) (hp : p ∈ Ioo (0 : ℝ) 1)
    (payC payE : ℝ) :
    p < replicatorStep η p payC payE ↔ payE < payC := by
  have ha : 0 < p * Real.exp (η * payC) := mul_pos hp.1 (Real.exp_pos _)
  have hb : 0 < (1 - p) * Real.exp (η * payE) := mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _)
  have hden : 0 < p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE) := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  unfold replicatorStep
  rw [lt_div_iff₀ hden]
  calc
    p * (p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE)) < p * Real.exp (η * payC)
      ↔ p * (1 - p) * Real.exp (η * payE) < p * (1 - p) * Real.exp (η * payC) := by
          constructor <;> intro h <;> linarith
    _ ↔ Real.exp (η * payE) < Real.exp (η * payC) := mul_lt_mul_iff_right₀ hpq
    _ ↔ η * payE < η * payC := Real.exp_lt_exp
    _ ↔ payE < payC := mul_lt_mul_iff_right₀ hη

/-- Exact strict-shrinkage characterization: during short-horizon empire temptation, the
covenant population share strictly shrinks. -/
theorem replicatorStep_lt_iff {η p : ℝ} (hη : 0 < η) (hp : p ∈ Ioo (0 : ℝ) 1)
    (payC payE : ℝ) :
    replicatorStep η p payC payE < p ↔ payC < payE := by
  have ha : 0 < p * Real.exp (η * payC) := mul_pos hp.1 (Real.exp_pos _)
  have hb : 0 < (1 - p) * Real.exp (η * payE) := mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _)
  have hden : 0 < p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE) := by linarith
  have hpq : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  unfold replicatorStep
  rw [div_lt_iff₀ hden]
  calc
    p * Real.exp (η * payC) < p * (p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE))
      ↔ p * (1 - p) * Real.exp (η * payC) < p * (1 - p) * Real.exp (η * payE) := by
          constructor <;> intro h <;> linarith
    _ ↔ Real.exp (η * payC) < Real.exp (η * payE) := mul_lt_mul_iff_right₀ hpq
    _ ↔ η * payC < η * payE := Real.exp_lt_exp
    _ ↔ payC < payE := mul_lt_mul_iff_right₀ hη

/-- Exact multiplicative odds-ratio law for one step of the exponential replicator. -/
theorem replicatorStep_odds {η p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (payC payE : ℝ) :
    replicatorStep η p payC payE / (1 - replicatorStep η p payC payE) =
      (p / (1 - p)) * Real.exp (η * (payC - payE)) := by
  have ha : 0 < p * Real.exp (η * payC) := mul_pos hp.1 (Real.exp_pos _)
  have hb : 0 < (1 - p) * Real.exp (η * payE) := mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _)
  have hden : p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE) ≠ 0 := (add_pos ha hb).ne'
  have h1mp : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hexpE : Real.exp (η * payE) ≠ 0 := (Real.exp_pos _).ne'
  unfold replicatorStep
  have hcomp : 1 - p * Real.exp (η * payC) /
      (p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE)) =
      ((1 - p) * Real.exp (η * payE)) /
        (p * Real.exp (η * payC) + (1 - p) * Real.exp (η * payE)) := by
    field_simp [hden]
    ring
  rw [hcomp, div_div_div_cancel_right₀ hden, mul_sub, Real.exp_sub]
  field_simp [h1mp, hexpE]

namespace CompetitiveArena

/-- Multi-generational replicator population share `covenantShare A k η p₀ g ∈ (0, 1)` of
federated covenant networks with surviving honest core size `k` competing against
extractive empires in arena `A`. -/
def covenantShare (A : CompetitiveArena) (k : ℕ) (η p₀ : ℝ) : ℕ → ℝ
  | 0 => p₀
  | g + 1 =>
    replicatorStep η (covenantShare A k η p₀ g)
      (A.federationPerNodeNetValue k g) (A.empireNetValue g)

theorem covenantShare_mem_Ioo (A : CompetitiveArena) (k : ℕ) {η p₀ : ℝ}
    (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) (g : ℕ) :
    A.covenantShare k η p₀ g ∈ Ioo (0 : ℝ) 1 := by
  induction g with
  | zero => exact hp₀
  | succ g ih => exact replicatorStep_mem_Ioo ih _ _

/-- Covenant share shrinks during early extractive temptation (`g < A.jubileePeriod`) for
any positive surviving core size `k > 0`. -/
theorem covenantShare_shrinks_early (A : CompetitiveArena) {k : ℕ} (hk : 0 < k)
    {η p₀ : ℝ} (hη : 0 < η) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) {g : ℕ} (hg : g < A.jubileePeriod) :
    A.covenantShare k η p₀ (g + 1) < A.covenantShare k η p₀ g := by
  rw [covenantShare, replicatorStep_lt_iff hη (A.covenantShare_mem_Ioo k hp₀ g)]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdivPos : 0 < A.predatoryShock / (k : ℝ) := div_pos A.predatoryShock_pos hkR
  unfold federationPerNodeNetValue empireNetValue
  rw [A.early_collateral_eq hg]
  linarith [A.jubileeResetCost_pos, A.extractiveRent_pos]

end CompetitiveArena

/-- **Anti-Mimicry Impossibility (with Mechanistic Capture-Lock) and Core-Coupled Long-Run
Covenant Dominance**:
for any surviving honest core size `k > 0` satisfying `A.FederatedViable k`, positive
selection intensity `η > 0`, and initial share `p₀ ∈ (0, 1)`:
1. **Anti-Mimicry Impossibility**: any community mimicking empire by delaying Jubilee past
   `A.inst.tMax` (`T' > A.inst.tMax`) crosses into `SealedAt` at exact generation `A.inst.tMax`
   and loses `StableAt`; under endogenous capture-lock (`captureLockedRun`), leadership
   permanently blocks subsequent resets (`captureLockedFlag = true` for all `g > A.inst.tMax`)
   and drives capture-locked collateral past every finite ceiling `B : ℝ` (matching `T' = 0`);
2. **Continued Positive Viability**: `0 < A.federationPerNodeNetValue k g` at EVERY generation `g`;
3. **Explicit Computable Sufficient Crossover Bound (`A.crossoverGenerationBound k`)**:
   for every `g ≥ A.crossoverGenerationBound k`, `A.empireNetValue g < A.federationPerNodeNetValue k g`
   and `A.covenantShare k η p₀ g < A.covenantShare k η p₀ (g + 1)`;
4. **Asymptotic Evolutionary Victory**: `Tendsto (A.covenantShare k η p₀) atTop (𝓝 1)`. -/
theorem anti_mimicry_and_long_run_covenant_dominance (A : CompetitiveArena)
    {k : ℕ} (hViable : A.FederatedViable k)
    {η p₀ : ℝ} (hη : 0 < η) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) :
    (∀ {T' : ℕ}, A.inst.tMax < T' →
      IsLeast {g | A.inst.xCrit ≤ A.inst.driftWithJubilee T' g} A.inst.tMax ∧
      A.inst.SealedAt (A.inst.driftWithJubilee T' A.inst.tMax) ∧
      ¬ A.inst.StableAt (A.inst.state T' .expander .external A.inst.tMax) ∧
      (∀ g > A.inst.tMax, captureLockedFlag A.inst T' g = true) ∧
      (∀ B : ℝ, ∃ g, B < captureLockedCollateral A.inst T' g)) ∧
    (∀ g, 0 < A.federationPerNodeNetValue k g) ∧
    (A.inst.tMax ≤ A.crossoverGenerationBound k ∧
      ∀ g ≥ A.crossoverGenerationBound k,
        A.empireNetValue g < A.federationPerNodeNetValue k g ∧
        A.covenantShare k η p₀ g < A.covenantShare k η p₀ (g + 1)) ∧
    Tendsto (A.covenantShare k η p₀) atTop (𝓝 1) := by
  have hAnti : ∀ {T' : ℕ}, A.inst.tMax < T' →
      IsLeast {g | A.inst.xCrit ≤ A.inst.driftWithJubilee T' g} A.inst.tMax ∧
      A.inst.SealedAt (A.inst.driftWithJubilee T' A.inst.tMax) ∧
      ¬ A.inst.StableAt (A.inst.state T' .expander .external A.inst.tMax) ∧
      (∀ g > A.inst.tMax, captureLockedFlag A.inst T' g = true) ∧
      (∀ B : ℝ, ∃ g, B < captureLockedCollateral A.inst T' g) := by
    intro T' hLate
    obtain ⟨hFirst, hTrap⟩ := A.inst.supercritical_period_collapse A.delta_pos hLate
    have hUnhealthy : ¬ A.inst.StableAt (A.inst.state T' .expander .external A.inst.tMax) := by
      intro hS
      exact hS.opening.below.not_ge hFirst.1
    have hLocked : ∀ g > A.inst.tMax, captureLockedFlag A.inst T' g = true := by
      intro g hg
      rw [(captureLockedRun_late_locks_unchecked A.inst A.delta_pos hLate g).2]
      exact decide_eq_true hg
    exact ⟨hFirst, hTrap, hUnhealthy, hLocked,
      captureLocked_late_collateral_diverges A.inst A.delta_pos hLate⟩
  have hCross : ∀ g ≥ A.crossoverGenerationBound k,
      A.empireNetValue g < A.federationPerNodeNetValue k g := by
    intro g hg
    have hceil : ⌈(A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap) / A.collateralSlope⌉₊ ≤ g :=
      (le_max_right _ _).trans hg
    have hdivLe : (A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap) / A.collateralSlope ≤ (g : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap ≤ A.collateralSlope * (g : ℝ) := by
      have h := (div_le_iff₀ A.collateralSlope_pos).mp hdivLe
      linarith
    have hcost := A.carrying_empireCollateral_gt_linear g
    have hcov := mul_le_mul_of_nonneg_left (A.covenantRequiredCollateral_le_cap g) A.carryingRate_pos.le
    unfold CompetitiveArena.empireNetValue CompetitiveArena.federationPerNodeNetValue
    linarith
  have hGrow : ∀ g ≥ A.crossoverGenerationBound k,
      A.covenantShare k η p₀ g < A.covenantShare k η p₀ (g + 1) := by
    intro g hg
    rw [CompetitiveArena.covenantShare,
      replicatorStep_gt_iff hη (A.covenantShare_mem_Ioo k hp₀ g)]
    exact hCross g hg
  have hMargin : ∀ g ≥ A.dominanceGenerationBound k,
      1 ≤ A.federationPerNodeNetValue k g - A.empireNetValue g := by
    intro g hg
    have hceil : ⌈(A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap + 1) / A.collateralSlope⌉₊ ≤ g :=
      (le_max_right _ _).trans hg
    have hdivLe : (A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap + 1) / A.collateralSlope ≤ (g : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hmul : A.extractiveRent + A.jubileeResetCost + A.predatoryShock / (k : ℝ) +
        A.carryingRate * A.jubileeCap + 1 ≤ A.collateralSlope * (g : ℝ) := by
      have h := (div_le_iff₀ A.collateralSlope_pos).mp hdivLe
      linarith
    have hcost := A.carrying_empireCollateral_gt_linear g
    have hcov := mul_le_mul_of_nonneg_left (A.covenantRequiredCollateral_le_cap g) A.carryingRate_pos.le
    unfold CompetitiveArena.empireNetValue CompetitiveArena.federationPerNodeNetValue
    linarith
  have hTendsto : Tendsto (A.covenantShare k η p₀) atTop (𝓝 1) := by
    let p : ℕ → ℝ := A.covenantShare k η p₀
    let odds : ℕ → ℝ := fun g => p g / (1 - p g)
    let G := A.dominanceGenerationBound k
    have hpMem : ∀ g, p g ∈ Ioo (0 : ℝ) 1 := A.covenantShare_mem_Ioo k hp₀
    have hoddsPos : ∀ g, 0 < odds g := fun g =>
      div_pos (hpMem g).1 (sub_pos.mpr (hpMem g).2)
    have hoddsStep : ∀ g, odds (g + 1) =
        odds g * Real.exp (η * (A.federationPerNodeNetValue k g - A.empireNetValue g)) :=
      fun g => replicatorStep_odds (hpMem g) _ _
    have hExpLB : ∀ n : ℕ, odds G * (Real.exp η) ^ n ≤ odds (G + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show G + (n + 1) = (G + n) + 1 by omega, hoddsStep (G + n), pow_succ, ← mul_assoc]
        have hm : 1 ≤ A.federationPerNodeNetValue k (G + n) - A.empireNetValue (G + n) :=
          hMargin (G + n) (Nat.le_add_right G n)
        have hexp : Real.exp η ≤
            Real.exp (η * (A.federationPerNodeNetValue k (G + n) - A.empireNetValue (G + n))) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos η).le).trans
          (mul_le_mul_of_nonneg_left hexp (hoddsPos (G + n)).le)
    have hPowTop : Tendsto (fun n : ℕ => odds G * (Real.exp η) ^ n) atTop atTop := by
      have h1lt : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hη
      simpa only [mul_comm] using
        (tendsto_pow_atTop_atTop_of_one_lt h1lt).atTop_mul_const (hoddsPos G)
    have hShiftTop : Tendsto (fun n : ℕ => odds (G + n)) atTop atTop :=
      tendsto_atTop_mono hExpLB hPowTop
    have hOddsTop : Tendsto odds atTop atTop := by
      rw [← tendsto_add_atTop_iff_nat G]
      simpa only [Nat.add_comm] using hShiftTop
    have hDenTop : Tendsto (fun g => 1 + odds g) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hOddsTop
    have hInvZero : Tendsto (fun g => (1 + odds g)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hDenTop
    have hOneSub : Tendsto (fun g => 1 - (1 + odds g)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hInvZero
    have hEq : ∀ g, p g = 1 - (1 + odds g)⁻¹ := by
      intro g
      have h1mp : 1 - p g ≠ 0 := (sub_pos.mpr (hpMem g).2).ne'
      have h1po : 1 + odds g = (1 - p g)⁻¹ := by
        dsimp only [odds]
        field_simp [h1mp]
        ring
      rw [h1po, inv_inv]
      ring
    change Tendsto p atTop (𝓝 1)
    rw [funext hEq]
    exact hOneSub
  exact ⟨hAnti, A.federationPerNodeNetValue_pos_of_viable hViable,
    ⟨le_max_left _ _, fun g hg => ⟨hCross g hg, hGrow g hg⟩⟩, hTendsto⟩

/-! ## Section 4: Constructive 28-Node Witness, 6 Pruned Transfers, and Master Theorem -/

/-- Exact rational parameters for the canonical 28-node witness reusing
`MultiGenerationalInstitutionalAntiDecay.exampleInstitution` (`rate = 1/2`, `capacity = 1`,
`principal = 4`, `serviced = 1`, `delta = 2`, `tMax = 3`) on `ramanujan28`. -/
theorem exampleInstitution_delta_eq : exampleInstitution.delta = 2 := by
  norm_num [MultiGenInstitution.delta, exampleInstitution]

theorem exampleInstitution_tMax_eq : exampleInstitution.tMax = 3 := by
  exact (exampleInstitution.tMax_of_rational 0 (23 / 4) 2
    (by norm_num [exampleInstitution]) (by norm_num [exampleInstitution])
    (by simpa only [Rat.cast_ofNat] using exampleInstitution_delta_eq)).trans
    (by norm_num [rationalBreach])

/-- Canonical competing arena pairing `exampleInstitution` (`tMax = 3`) with timely Jubilee
`T = 3`, baseline output `10`, per-generation covenant upkeep `1`, extractive rent `2`,
carrying rate `1 / 100`, single-community reserve `1`, and predatory shock `19 / 2`. -/
def concreteArena : CompetitiveArena where
  inst := exampleInstitution
  delta_pos := by rw [exampleInstitution_delta_eq]; norm_num
  jubileePeriod := 3
  jubilee_pos := by decide
  jubilee_timely := by rw [exampleInstitution_tMax_eq]
  baseOutput := 10
  baseOutput_pos := by norm_num
  jubileeResetCost := 1
  jubileeResetCost_pos := by norm_num
  extractiveRent := 2
  extractiveRent_pos := by norm_num
  carryingRate := 1 / 100
  carryingRate_pos := by norm_num
  reservePerCommunity := 1
  reserve_pos := by norm_num
  predatoryShock := 19 / 2
  predatoryShock_pos := by norm_num

/-- Canonical 28-community `ramanujan28` covenant federation instantiated from `concreteArena`. -/
def concreteFederation : CovenantFederation :=
  CovenantFederation.ofArena concreteArena

/-- Concrete 2-link adversarial sabotage subgraph severing genuine honest cross-cut edges
`{9, 14}` and `{10, 15}` (both endpoints are honest in `{9..27}` and cross `{0..13}` vs `{14..27}`). -/
def concreteLinkFault : SimpleGraph Office where
  Adj u v := (u = 9 ∧ v = 14) ∨ (u = 14 ∧ v = 9) ∨ (u = 10 ∧ v = 15) ∨ (u = 15 ∧ v = 10)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

instance : DecidableRel concreteLinkFault.Adj := fun u v =>
  inferInstanceAs
    (Decidable ((u = 9 ∧ v = 14) ∨ (u = 14 ∧ v = 9) ∨ (u = 10 ∧ v = 15) ∨ (u = 15 ∧ v = 10)))

theorem concreteLinkFault_card : concreteLinkFault.edgeFinset.card = 2 := by decide

theorem concreteLinkFault_sub_ramanujan :
    ramanujan28.Adj 9 14 ∧ ramanujan28.Adj 10 15 := by decide

/-- Concrete 9-community corrupted cohort `{0..8}` (leaving the 19 honest communities `{9..27}`). -/
def concreteCorruptSet : Finset Office :=
  Finset.univ.filter fun u : Office => u.val < 9

theorem concreteCorruptSet_card : concreteCorruptSet.card = 9 := by decide

/-- Concrete 19-community honest set `{9..27}` disjoint from `concreteCorruptSet`. -/
def concreteHonestCore : Finset Office :=
  concreteCorruptSetᶜ

theorem concreteHonestCore_card : concreteHonestCore.card = 19 := by decide

/-- Concrete 2-community corrupted cohort `{0, 1}` satisfying the universal induced-connectivity
budget `16 * 2 + 8 * 2 = 48 ≤ 51` together with `concreteLinkFault` (26 honest communities). -/
def concreteSmallCorruptSet : Finset Office :=
  Finset.univ.filter fun u : Office => u.val < 2

theorem concreteSmallCorruptSet_card : concreteSmallCorruptSet.card = 2 := by decide

/-- Concrete balanced 14-vs-14 faction split `{0..13}` vs `{14..27}` at generation `0`. -/
def concreteBalancedSplit : Finset Office :=
  (exampleInstitution.faction 0).val

theorem concreteBalancedSplit_card : concreteBalancedSplit.card = 14 :=
  (exampleInstitution.faction 0).property

/-- Explicit parent step toward root `27` inside the induced honest subgraph
`(ramanujan28 \ concreteLinkFault).induce concreteHonestCore`, certifying honest-only
connectivity of all 19 honest nodes `{9..27}` in at most 3 honest hops. -/
private def honestParent27 (u : Office) : Office :=
  match u.val with
  | 9 | 10 | 13 | 15 | 22 | 24 | 27 => 27
  | 11 | 12 | 19 | 25 => 10
  | 14 => 15
  | 16 | 17 | 21 => 13
  | 18 | 20 | 23 => 9
  | 26 => 16
  | _ => 27

private theorem honestParent27_step :
    ∀ u : Office, u ∈ concreteHonestCore → u ≠ 27 →
      honestParent27 u ∈ concreteHonestCore ∧
      ramanujan28.Adj u (honestParent27 u) ∧
      ¬ concreteLinkFault.Adj u (honestParent27 u) := by
  decide

private theorem honestParent27_reaches_27 :
    ∀ u : Office, u ∈ concreteHonestCore →
      honestParent27 (honestParent27 (honestParent27 u)) = 27 := by
  decide

/-- Direct proof that all 19 honest communities `{9..27}` remain connected inside the
**induced honest subgraph** `(ramanujan28 \ concreteLinkFault).induce concreteHonestCore`
even after severing the two honest cross-cut edges `{9, 14}` and `{10, 15}`! -/
theorem concreteHonestCore_induced_connected :
    ∀ u ∈ concreteHonestCore, ∀ v ∈ concreteHonestCore,
      HonestReachable ramanujan28 concreteLinkFault concreteCorruptSet u v := by
  have hStep : ∀ x : Office, x ∈ concreteHonestCore →
      HonestReachable ramanujan28 concreteLinkFault concreteCorruptSet x (honestParent27 x) := by
    intro x hx
    have hxNB : x ∉ concreteCorruptSet := Finset.mem_compl.mp hx
    by_cases h27 : x = 27
    · subst h27
      exact honestReachable_refl ramanujan28 concreteLinkFault hxNB
    · obtain ⟨hpMem, hAdj, hNotF⟩ := honestParent27_step x hx h27
      exact honestReachable_of_adj hxNB (Finset.mem_compl.mp hpMem) hAdj hNotF
  have hTo27 : ∀ x : Office, x ∈ concreteHonestCore →
      HonestReachable ramanujan28 concreteLinkFault concreteCorruptSet x 27 := by
    intro x hx
    have h1 := hStep x hx
    have hp1 : honestParent27 x ∈ concreteHonestCore := by
      by_cases h27 : x = 27
      · subst h27; exact hx
      · exact (honestParent27_step x hx h27).1
    have h2 := hStep (honestParent27 x) hp1
    have hp2 : honestParent27 (honestParent27 x) ∈ concreteHonestCore := by
      by_cases h27 : honestParent27 x = 27
      · rw [h27]; exact (by decide : (27 : Office) ∈ concreteHonestCore)
      · exact (honestParent27_step _ hp1 h27).1
    have h3 := hStep (honestParent27 (honestParent27 x)) hp2
    rw [honestParent27_reaches_27 x hx] at h3
    exact honestReachable_trans h1 (honestReachable_trans h2 h3)
  intro u hu v hv
  exact honestReachable_trans (hTo27 u hu) (honestReachable_symm (hTo27 v hv))

theorem concreteArena_cap_lt : concreteArena.jubileeCap < 1113 / 2 := by
  have hcrit : exampleInstitution.criticalPrincipal < 89 / 8 := by
    unfold MultiGenInstitution.criticalPrincipal
    rw [exampleInstitution_delta_eq]
    have hbase : (1 : ℝ) < 1 + exampleInstitution.rate := by
      norm_num [exampleInstitution]
    have hexp : ((exampleInstitution.xCrit - exampleInstitution.xReset) / 2 : ℝ) < (3 : ℝ) := by
      norm_num [exampleInstitution]
    have hrpow : (1 + exampleInstitution.rate) ^
        ((exampleInstitution.xCrit - exampleInstitution.xReset) / 2) <
        (1 + exampleInstitution.rate) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hbase hexp
    have hpow3 : (1 + exampleInstitution.rate) ^ (3 : ℝ) = (27 / 8 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num [exampleInstitution]
    rw [hpow3] at hrpow
    have hgap : exampleInstitution.principal - exampleInstitution.serviced = 3 := by
      norm_num [exampleInstitution]
    have hserv : exampleInstitution.serviced = 1 := by norm_num [exampleInstitution]
    rw [hgap, hserv]
    linarith
  unfold CompetitiveArena.jubileeCap jubileeCollateralCap
  change 28 * (max 0 exampleInstitution.capacity + exampleInstitution.criticalPrincipal +
    max |exampleInstitution.xReset| |exampleInstitution.xCrit| + 2) < 1113 / 2
  have hmax0 : max (0 : ℝ) exampleInstitution.capacity = 1 := by
    norm_num [exampleInstitution]
  have hmax1 : max |exampleInstitution.xReset| |exampleInstitution.xCrit| = 23 / 4 := by
    norm_num [exampleInstitution]
  rw [hmax0, hmax1]
  linarith

theorem concreteArena_viable_19 : concreteArena.FederatedViable 19 := by
  have hcap := concreteArena_cap_lt
  unfold CompetitiveArena.FederatedViable
  change (1 : ℝ) + (19 / 2) / (19 : ℝ) + (1 / 100) * concreteArena.jubileeCap < 10
  linarith

private theorem concreteArena_covenant_collateral_vals (g : ℕ) :
    concreteArena.covenantRequiredCollateral g ≤ 413 := by
  have hage := exampleInstitution.jubilee_ledger_by_age (T := 3) (by decide) g
  have hdrift := exampleInstitution.jubilee_pressure_by_age (T := 3) (by decide) g
  have hlt : g % 3 < 3 := Nat.mod_lt g (by decide)
  have hcase : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  unfold CompetitiveArena.covenantRequiredCollateral
  rw [GenerationState.gain, abs_of_pos (concreteArena.covenantState g).debt_pos]
  change 28 * (max 0 exampleInstitution.capacity + exampleInstitution.debtWithJubilee 3 g +
    |exampleInstitution.driftWithJubilee 3 g| + 2) ≤ 413
  rw [hage, hdrift, exampleInstitution.unchecked_debt_formula,
    exampleInstitution.unchecked_drift_formula, exampleInstitution_delta_eq]
  rcases hcase with h0 | h1 | h2
  · rw [h0]; norm_num [exampleInstitution]
  · rw [h1]; norm_num [exampleInstitution]
  · rw [h2]; norm_num [exampleInstitution]

private theorem concreteArena_empire_collateral_exact (g : ℕ) :
    concreteArena.empireRequiredCollateral g =
      28 * (4 + (3 / 2 : ℝ) ^ g * 3 + 2 * (g : ℝ)) := by
  unfold CompetitiveArena.empireRequiredCollateral
  rw [GenerationState.gain, abs_of_pos (concreteArena.empireState g).debt_pos,
    concreteArena.empireState_debt_eq, concreteArena.empireState_drift_eq]
  change 28 * (max 0 exampleInstitution.capacity + concreteArena.empireDebt g +
    |concreteArena.empireDrift g| + 2) = _
  have hdebt : concreteArena.empireDebt g = 1 + (3 / 2 : ℝ) ^ g * 3 := by
    change exampleInstitution.uncheckedDebt g = 1 + (3 / 2 : ℝ) ^ g * 3
    rw [exampleInstitution.unchecked_debt_formula]
    norm_num [exampleInstitution]
  have hdrift : concreteArena.empireDrift g = 2 * (g : ℝ) := by
    change exampleInstitution.uncheckedDrift g = 2 * (g : ℝ)
    rw [exampleInstitution.unchecked_drift_formula, exampleInstitution_delta_eq]
    norm_num [exampleInstitution]
    ring
  have hmax : max (0 : ℝ) exampleInstitution.capacity = 1 := by norm_num [exampleInstitution]
  have habs : |(2 : ℝ) * (g : ℝ)| = 2 * (g : ℝ) := abs_of_nonneg (by positivity)
  rw [hdebt, hdrift, hmax, habs]
  ring

private theorem concreteArena_sharp_crossover_19 (g : ℕ) (hg : 3 ≤ g) :
    concreteArena.empireNetValue g < concreteArena.federationPerNodeNetValue 19 g := by
  have hemp := concreteArena_empire_collateral_exact g
  have hcov := concreteArena_covenant_collateral_vals g
  unfold CompetitiveArena.empireNetValue CompetitiveArena.federationPerNodeNetValue
  change (10 : ℝ) + 2 - (1 / 100) * concreteArena.empireRequiredCollateral g <
    (10 : ℝ) - 1 - (19 / 2) / (19 : ℝ) - (1 / 100) * concreteArena.covenantRequiredCollateral g
  rw [hemp]
  by_cases h3 : g = 3
  · subst h3
    have hcov3 : concreteArena.covenantRequiredCollateral 3 = 196 := by
      unfold CompetitiveArena.covenantRequiredCollateral
      rw [GenerationState.gain, abs_of_pos (concreteArena.covenantState 3).debt_pos]
      change 28 * (max 0 exampleInstitution.capacity + exampleInstitution.debtWithJubilee 3 3 +
        |exampleInstitution.driftWithJubilee 3 3| + 2) = 196
      rw [exampleInstitution.jubilee_ledger_by_age (T := 3) (by decide),
        exampleInstitution.jubilee_pressure_by_age (T := 3) (by decide),
        exampleInstitution.unchecked_debt_formula, exampleInstitution.unchecked_drift_formula,
        exampleInstitution_delta_eq]
      norm_num [exampleInstitution]
    rw [hcov3]
    norm_num
  · by_cases h4 : g = 4
    · subst h4
      have hcov4 : concreteArena.covenantRequiredCollateral 4 = 294 := by
        unfold CompetitiveArena.covenantRequiredCollateral
        rw [GenerationState.gain, abs_of_pos (concreteArena.covenantState 4).debt_pos]
        change 28 * (max 0 exampleInstitution.capacity + exampleInstitution.debtWithJubilee 3 4 +
          |exampleInstitution.driftWithJubilee 3 4| + 2) = 294
        rw [exampleInstitution.jubilee_ledger_by_age (T := 3) (by decide),
          exampleInstitution.jubilee_pressure_by_age (T := 3) (by decide),
          exampleInstitution.unchecked_debt_formula, exampleInstitution.unchecked_drift_formula,
          exampleInstitution_delta_eq]
        norm_num [exampleInstitution]
      rw [hcov4]
      norm_num
    · have h5 : 5 ≤ g := by omega
      have hpow5 : (3 / 2 : ℝ) ^ 5 ≤ (3 / 2 : ℝ) ^ g :=
        pow_le_pow_right₀ (by norm_num) h5
      have hgR : (5 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h5
      norm_num at hpow5
      linarith

/-- **Constructive 28-Node Witness (`concrete_federation_vs_empire_witness`)**:
reusing `MultiGenerationalInstitutionalAntiDecay.exampleInstitution` (`tMax = 3`) over
`ramanujan28` with genuine honest cross-cut link sabotage `{9, 14}` and `{10, 15}`
(`concreteLinkFault`) and 9 corrupted communities `{0..8}` (`concreteCorruptSet`), proves
simultaneously:
- `(a)` Every isolated honest community `{u₀}` (`u₀ ∈ concreteHonestCore`) is bankrupted by
  `predatoryShock = 19/2`, while all 19 honest communities `{9..27}` remain connected inside
  the **induced honest subgraph** (zero corrupt relays!), preserve `≥ 43` damaged balanced
  witness cuts across `concreteBalancedSplit`, absorb `19/2` from every recipient
  `u₀ ∈ concreteHonestCore`, and suppress `pkStrictRuin` exponentially (`k = 19`);
- `(b)` The extractive empire leads at `g = 1, 2` (shrinking covenant share), crosses into
  `SealedAt` Conley capture at `g = 3` (`drift = 6`), turns strictly net-negative by the
  tighter concrete date `g = 6` (earlier than the general sufficient upper bound
  `collapseGenerationBound`), and diverges past every finite collateral ceiling `B : ℝ`;
- `(c)` Both the local games and the cross-community coupled game over `ramanujan28 \ concreteLinkFault`
  have `honest` as unique pure Nash equilibrium at `0` realized escrow spend with uniformly
  bounded total collateral (`jubileeCap < 1113/2`), strict proper-coalition deviation
  resistance, strictly positive per-node surplus at every `g`, sharp crossover victory for
  all `g ≥ 3` (tighter than the general sufficient bound `crossoverGenerationBound 19`), and
  asymptotic share convergence to `1`. -/
theorem concrete_federation_vs_empire_witness :
    letI : DecidableRel (ramanujan28 \ concreteLinkFault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ concreteLinkFault.Adj u v))
    (∀ u₀ ∈ concreteHonestCore,
      ¬ CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteCorruptSet ({u₀} : Finset Office)
          u₀ 1 (19 / 2) ∧
      CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteCorruptSet concreteHonestCore
        u₀ 1 (19 / 2)) ∧
    (Disjoint concreteHonestCore concreteCorruptSet ∧
      concreteHonestCore.card = 19 ∧
      (∀ u ∈ concreteHonestCore, ∀ v ∈ concreteHonestCore,
        HonestReachable ramanujan28 concreteLinkFault concreteCorruptSet u v) ∧
      43 ≤ edgeCount (ramanujan28 \ concreteLinkFault)
        concreteBalancedSplit concreteBalancedSplitᶜ) ∧
    (concreteArena.federationPerNodeNetValue 19 1 < concreteArena.empireNetValue 1 ∧
      concreteArena.federationPerNodeNetValue 19 2 < concreteArena.empireNetValue 2 ∧
      concreteArena.covenantShare 19 1 (1 / 2) 2 < concreteArena.covenantShare 19 1 (1 / 2) 1 ∧
      concreteArena.empireDrift 3 = 6 ∧
      exampleInstitution.SealedAt (concreteArena.empireDrift 3) ∧
      concreteArena.empireNetValue 6 < 0 ∧
      (∀ B : ℝ, ∃ g, B < concreteArena.empireRequiredCollateral g)) ∧
    ((∀ g, 0 < concreteArena.federationPerNodeNetValue 19 g) ∧
      (∀ g, concreteFederation.totalRealizedEscrow g (fun _ => honest) = 0) ∧
      (∀ g, realizedPayment (concreteFederation.crossEscrow concreteLinkFault g) honest = 0) ∧
      (∀ g, concreteFederation.totalCommittedCollateral g ≤ 28 * concreteArena.jubileeCap) ∧
      concreteArena.jubileeCap < 1113 / 2 ∧
      (∀ g ≥ 3, concreteArena.empireNetValue g < concreteArena.federationPerNodeNetValue 19 g) ∧
      (∀ g ≥ concreteArena.crossoverGenerationBound 19,
        concreteArena.empireNetValue g < concreteArena.federationPerNodeNetValue 19 g ∧
        concreteArena.covenantShare 19 1 (1 / 2) g <
          concreteArena.covenantShare 19 1 (1 / 2) (g + 1)) ∧
      Tendsto (concreteArena.covenantShare 19 1 (1 / 2)) atTop (𝓝 1)) := by
  let : DecidableRel (ramanujan28 \ concreteLinkFault).Adj := fun u v =>
    inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ concreteLinkFault.Adj u v))
  have hDamaged : 43 ≤ edgeCount (ramanujan28 \ concreteLinkFault)
      concreteBalancedSplit concreteBalancedSplitᶜ := by
    have hD := damaged_balanced_cut_lower concreteLinkFault concreteBalancedSplit
      concreteBalancedSplit_card
    rw [concreteLinkFault_card] at hD
    omega
  have hShockCore : ∀ u₀ ∈ concreteHonestCore,
      ¬ CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteCorruptSet ({u₀} : Finset Office)
          u₀ 1 (19 / 2) ∧
      CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteCorruptSet concreteHonestCore
        u₀ 1 (19 / 2) := by
    intro u₀ hu₀
    have hu₀NB : u₀ ∉ concreteCorruptSet := Finset.mem_compl.mp hu₀
    refine ⟨?_, ?_⟩
    · rw [isolated_community_shock_iff ramanujan28 concreteLinkFault concreteCorruptSet
        hu₀NB (by norm_num) (by norm_num)]
      norm_num
    · rw [canAbsorbShockFrom_of_honestCore_iff ramanujan28 concreteLinkFault concreteCorruptSet
        concreteHonestCore concreteHonestCore_induced_connected hu₀ (by norm_num) (by norm_num),
        concreteHonestCore_card]
      norm_num
  have h9NB : (9 : Office) ∉ concreteCorruptSet := by decide
  have hTempt1 := short_horizon_extractive_temptation concreteArena (g := 1) (by decide)
    (k := 19) (by decide) ramanujan28 concreteLinkFault concreteCorruptSet h9NB
    (by norm_num [concreteArena])
  have hTempt2 := short_horizon_extractive_temptation concreteArena (g := 2) (by decide)
    (k := 19) (by decide) ramanujan28 concreteLinkFault concreteCorruptSet h9NB
    (by norm_num [concreteArena])
  have hShrink1 : concreteArena.covenantShare 19 1 (1 / 2) 2 <
      concreteArena.covenantShare 19 1 (1 / 2) 1 :=
    concreteArena.covenantShare_shrinks_early (by decide) (by norm_num)
      ⟨by norm_num, by norm_num⟩ (g := 1) (by decide)
  have hCollapse := extractive_empire_eventual_collapse_and_ruin concreteArena
  have hDrift3 : concreteArena.empireDrift 3 = 6 := by
    change exampleInstitution.uncheckedDrift 3 = 6
    rw [exampleInstitution.unchecked_drift_formula, exampleInstitution_delta_eq]
    norm_num [exampleInstitution]
  have hSealed3 : exampleInstitution.SealedAt (concreteArena.empireDrift 3) :=
    hCollapse.2.1 3 (by change exampleInstitution.tMax ≤ 3; rw [exampleInstitution_tMax_eq])
  have hNeg6 : concreteArena.empireNetValue 6 < 0 := by
    unfold CompetitiveArena.empireNetValue
    rw [concreteArena_empire_collateral_exact 6]
    norm_num [concreteArena]
  have hEscrow := federated_zero_realized_escrow concreteFederation concreteLinkFault
    (by rw [concreteLinkFault_card]; decide)
  have hDom := anti_mimicry_and_long_run_covenant_dominance concreteArena
    concreteArena_viable_19 (η := 1) (p₀ := 1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩
  have hTotalBound : ∀ g, concreteFederation.totalCommittedCollateral g ≤
      28 * concreteArena.jubileeCap := by
    intro g
    calc
      concreteFederation.totalCommittedCollateral g
        ≤ ∑ u : Office, jubileeCollateralCap (concreteFederation.member u) := hEscrow.2.2.2.1 g
      _ = 28 * concreteArena.jubileeCap := by
          simp [concreteFederation, CovenantFederation.ofArena, CompetitiveArena.jubileeCap]
  exact ⟨hShockCore,
    ⟨disjoint_compl_left, concreteHonestCore_card, concreteHonestCore_induced_connected, hDamaged⟩,
    ⟨hTempt1.2.2.2.1, hTempt2.2.2.2.1, hShrink1, hDrift3, hSealed3, hNeg6, hCollapse.2.2.2.1⟩,
    ⟨hDom.2.1, hEscrow.2.2.1, fun g => (hEscrow.2.2.2.2.1 g).2.1, hTotalBound, concreteArena_cap_lt,
      concreteArena_sharp_crossover_19, hDom.2.2.1.2, hDom.2.2.2⟩⟩

/-! ## Universe-Closed Master Theorem (`levelParams = []`) -/

/-- **Federated Covenant Networks vs. Extractive Empires Master Theorem** (`levelParams = []`):
for any `CompetitiveArena` `A`, positive selection intensity `η > 0`, initial covenant share
`p₀ ∈ (0, 1)`, link-sabotage graph `E_fault` and corrupted set `bad` satisfying the induced
honest-subgraph connectivity budget `16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51`,
balanced split `split.card = 14`, localized predatory shock inside `(r_u, |Q| * r_u]` where
`Q := badᶜ` (`25 ≤ Q.card`), and continued viability `A.FederatedViable Q.card`, couples ALL
strata on ONE shared ledger, induced honest subgraph `Q`, shock, escrow, ruin process, and
core-coupled replicator trajectory (`F := CovenantFederation.ofArena A`):
1. **Short-horizon temptation and isolated bankruptcy**: for every `g < A.jubileePeriod`,
   the empire beats both isolated and `Q.card`-federated net surplus and shrinks
   `A.covenantShare Q.card η p₀`, while every isolated honest community `{u₀}` (`u₀ ∈ Q`)
   is bankrupted by `A.predatoryShock`;
2. **Long-horizon extractive collapse**: Conley `SealedAt` capture at `G* = A.inst.tMax`,
   Goodhart proxy-growth with true-value decline for all `g ≥ G*`, unbounded collateral
   divergence, and strictly negative empire net surplus past `A.collapseGenerationBound`;
3. **Induced honest-only subgraph connectivity, damaged cut, pooled shock absorption, and
   Pollaczek-Khinchine ruin suppression**: `Q = badᶜ` (`25 ≤ Q.card`) is connected inside
   `(ramanujan28 \ E_fault).induce Q` (zero corrupt relays!), retains `≥ 45 - |E_fault|`
   damaged balanced witness cuts, absorbs `A.predatoryShock` at EVERY recipient `u₀ ∈ Q`,
   and exponentially suppresses `pkStrictRuin` (for a fixed localized subcritical claim-load
   process `(ρ, β)` scaled to pooled reserve `Q.card * r_u`);
4. **Cross-community coupled zero-realized-cost contingent escrow**: both local 28-officer
   games and the inter-community coupled game `F.crossDisclosureGame E_fault g` have
   `honest` as unique pure Nash equilibrium at exact `0` realized spend with uniformly
   bounded total collateral (`≤ 28 * A.jubileeCap`) and strict proper-coalition deviation
   resistance for every `0 < C.card < 28`;
5. **Mechanistic capture-lock anti-mimicry and core-coupled evolutionary dominance**: any
   mimicking late cadence `T' > A.inst.tMax` enters `SealedAt` at `A.inst.tMax`, flips
   `captureLockedFlag = true` permanently for all `g > A.inst.tMax`, and diverges in
   capture-locked collateral past every `B : ℝ`; meanwhile `A.federationPerNodeNetValue Q.card g > 0`
   at every `g`, dominates the empire and grows `A.covenantShare Q.card η p₀` past the
   explicit sufficient bound `A.crossoverGenerationBound Q.card`, and converges to `1`. -/
theorem wave9_federated_covenant_networks_master
    (A : CompetitiveArena)
    {η p₀ : ℝ} (hη : 0 < η) (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (E_fault : SimpleGraph Office) [DecidableRel E_fault.Adj]
    (bad : Finset Office)
    (hBudget : 16 * bad.card + 8 * E_fault.edgeFinset.card ≤ 51)
    (split : Finset Office) (hSplit : split.card = 14)
    (hShockLow : A.reservePerCommunity < A.predatoryShock)
    (hShockHigh : A.predatoryShock ≤ ((badᶜ : Finset Office).card : ℝ) * A.reservePerCommunity)
    (hViable : A.FederatedViable (badᶜ : Finset Office).card) :
    letI : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
    let F := CovenantFederation.ofArena A
    let Q : Finset Office := badᶜ
    (∀ g < A.jubileePeriod,
      ¬ A.inst.Basin (A.inst.formationAt (A.empireDrift g)) ∧
      A.covenantNetValue g < A.empireNetValue g ∧
      A.federationPerNodeNetValue Q.card g < A.empireNetValue g ∧
      A.covenantShare Q.card η p₀ (g + 1) < A.covenantShare Q.card η p₀ g) ∧
    (∀ u₀ ∈ Q,
      ¬ CanAbsorbShockFrom ramanujan28 E_fault bad ({u₀} : Finset Office) u₀
          A.reservePerCommunity A.predatoryShock ∧
      CanAbsorbShockFrom ramanujan28 E_fault bad Q u₀
          A.reservePerCommunity A.predatoryShock) ∧
    (IsLeast {g | A.inst.xCrit ≤ A.empireDrift g} A.inst.tMax ∧
      (∀ g ≥ A.inst.tMax, A.inst.SealedAt (A.empireDrift g)) ∧
      (∀ g ≥ A.inst.tMax,
        A.inst.proxyScore (A.empireDrift g) < A.inst.proxyScore (A.empireDrift (g + 1)) ∧
        A.inst.trueValue (A.empireDrift (g + 1)) < A.inst.trueValue (A.empireDrift g)) ∧
      (∀ B : ℝ, ∃ g, B < A.empireRequiredCollateral g) ∧
      (∀ g ≥ A.collapseGenerationBound, A.empireNetValue g < 0)) ∧
    (Disjoint Q bad ∧
      25 ≤ Q.card ∧
      ((ramanujan28 \ E_fault).induce (bad : Set Office)ᶜ).Connected ∧
      (∀ u ∈ Q, ∀ v ∈ Q, HonestReachable ramanujan28 E_fault bad u v) ∧
      45 - E_fault.edgeFinset.card ≤ edgeCount (ramanujan28 \ E_fault) split splitᶜ ∧
      (∀ {ρ β : ℝ}, 0 < ρ → ρ < 1 → 0 < β →
        pkStrictRuin ρ β ((Q.card : ℝ) * A.reservePerCommunity) =
          pkStrictRuin ρ β A.reservePerCommunity *
            Real.exp (-(1 - ρ) * β * ((Q.card : ℝ) - 1) * A.reservePerCommunity) ∧
        pkStrictRuin ρ β ((Q.card : ℝ) * A.reservePerCommunity) <
          pkStrictRuin ρ β A.reservePerCommunity)) ∧
    ((∀ g profiles,
        (∀ u, IsNormalFormNash (F.memberState g u).disclosureGame (profiles u)) ↔
          profiles = fun _ => honest) ∧
      (∀ g, F.totalRealizedEscrow g (fun _ => honest) = 0) ∧
      (∀ g, F.totalCommittedCollateral g ≤ 28 * A.jubileeCap) ∧
      (∀ g,
        IsSingletonKImplementation (F.crossBasePayoff E_fault g) honest (F.crossEscrow E_fault g) ∧
        realizedPayment (F.crossEscrow E_fault g) honest = 0 ∧
        (∀ σ : Profile, IsNormalFormNash (F.crossDisclosureGame E_fault g) σ ↔ σ = honest) ∧
        (∀ σ : Profile, realizedPayment (F.crossEscrow E_fault g) σ ≤ 28 * A.jubileeCap) ∧
        (∀ C : Finset Office, C.Nonempty → C ≠ Finset.univ →
          ∃ u ∈ C,
            F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) ≤ -1 ∧
            F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) <
              F.crossDisclosureGame E_fault g u honest))) ∧
    ((∀ {T' : ℕ}, A.inst.tMax < T' →
        IsLeast {g | A.inst.xCrit ≤ A.inst.driftWithJubilee T' g} A.inst.tMax ∧
        A.inst.SealedAt (A.inst.driftWithJubilee T' A.inst.tMax) ∧
        ¬ A.inst.StableAt (A.inst.state T' .expander .external A.inst.tMax) ∧
        (∀ g > A.inst.tMax, captureLockedFlag A.inst T' g = true) ∧
        (∀ B : ℝ, ∃ g, B < captureLockedCollateral A.inst T' g)) ∧
      (∀ g, 0 < A.federationPerNodeNetValue Q.card g) ∧
      (∀ g ≥ A.crossoverGenerationBound Q.card,
        A.empireNetValue g < A.federationPerNodeNetValue Q.card g ∧
        A.covenantShare Q.card η p₀ g < A.covenantShare Q.card η p₀ (g + 1)) ∧
      Tendsto (A.covenantShare Q.card η p₀) atTop (𝓝 1)) := by
  let : DecidableRel (ramanujan28 \ E_fault).Adj := fun u v =>
    inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ E_fault.Adj u v))
  intro F Q
  obtain ⟨hDisj, hCard25, hIndConn, hHonReach, hDamCut, hAbsorbIff, hRuin⟩ :=
    federated_covenant_resilience_iff F E_fault bad hBudget split hSplit
  have hQpos : 0 < Q.card := Nat.lt_of_lt_of_le (by decide) hCard25
  obtain ⟨uWit, huWit⟩ := Finset.card_pos.mp hQpos
  have huWitNB : uWit ∉ bad := Finset.mem_compl.mp huWit
  have hEarly : ∀ g < A.jubileePeriod,
      ¬ A.inst.Basin (A.inst.formationAt (A.empireDrift g)) ∧
      A.covenantNetValue g < A.empireNetValue g ∧
      A.federationPerNodeNetValue Q.card g < A.empireNetValue g ∧
      A.covenantShare Q.card η p₀ (g + 1) < A.covenantShare Q.card η p₀ g := by
    intro g hg
    have hT := short_horizon_extractive_temptation A hg hQpos ramanujan28 E_fault bad huWitNB hShockLow
    exact ⟨hT.2.1, hT.2.2.1, hT.2.2.2.1, A.covenantShare_shrinks_early hQpos hη hp₀ hg⟩
  have hShockBoth : ∀ u₀ ∈ Q,
      ¬ CanAbsorbShockFrom ramanujan28 E_fault bad ({u₀} : Finset Office) u₀
          A.reservePerCommunity A.predatoryShock ∧
      CanAbsorbShockFrom ramanujan28 E_fault bad Q u₀
          A.reservePerCommunity A.predatoryShock := by
    intro u₀ hu₀
    have hu₀NB : u₀ ∉ bad := Finset.mem_compl.mp hu₀
    refine ⟨(short_horizon_extractive_temptation A A.jubilee_pos hQpos ramanujan28 E_fault bad
      hu₀NB hShockLow).2.2.2.2, ?_⟩
    change CanAbsorbShockFrom ramanujan28 E_fault bad Q u₀ F.reservePerCommunity A.predatoryShock
    exact (hAbsorbIff u₀ hu₀ A.predatoryShock A.predatoryShock_pos.le).2 hShockHigh
  have hCollapse := extractive_empire_eventual_collapse_and_ruin A
  have hFaultLe6 : E_fault.edgeFinset.card ≤ 6 := by omega
  have hEscrow := federated_zero_realized_escrow F E_fault hFaultLe6
  have hSumCap : ∑ u : Office, jubileeCollateralCap (F.member u) = 28 * A.jubileeCap := by
    simp [F, CovenantFederation.ofArena, CompetitiveArena.jubileeCap]
  have hTotalCap : ∀ g, F.totalCommittedCollateral g ≤ 28 * A.jubileeCap := by
    intro g
    calc
      F.totalCommittedCollateral g
        ≤ ∑ u : Office, jubileeCollateralCap (F.member u) := hEscrow.2.2.2.1 g
      _ = 28 * A.jubileeCap := hSumCap
  have hCrossEscrow : ∀ g,
      IsSingletonKImplementation (F.crossBasePayoff E_fault g) honest (F.crossEscrow E_fault g) ∧
      realizedPayment (F.crossEscrow E_fault g) honest = 0 ∧
      (∀ σ : Profile, IsNormalFormNash (F.crossDisclosureGame E_fault g) σ ↔ σ = honest) ∧
      (∀ σ : Profile, realizedPayment (F.crossEscrow E_fault g) σ ≤ 28 * A.jubileeCap) ∧
      (∀ C : Finset Office, C.Nonempty → C ≠ Finset.univ →
        ∃ u ∈ C,
          F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) ≤ -1 ∧
          F.crossDisclosureGame E_fault g u (fun w => if w ∈ C then false else true) <
            F.crossDisclosureGame E_fault g u honest) := by
    intro g
    obtain ⟨h1, h2, h3, h4, h5⟩ := hEscrow.2.2.2.2.1 g
    exact ⟨h1, h2, h3, fun σ => (h4 σ).trans_eq hSumCap, h5⟩
  have hDom := anti_mimicry_and_long_run_covenant_dominance A hViable hη hp₀
  exact ⟨hEarly, hShockBoth,
    ⟨hCollapse.1, hCollapse.2.1, hCollapse.2.2.1, hCollapse.2.2.2.1, hCollapse.2.2.2.2.2⟩,
    ⟨hDisj, hCard25, hIndConn, hHonReach, hDamCut, hRuin⟩,
    ⟨hEscrow.2.1, hEscrow.2.2.1, hTotalCap, hCrossEscrow⟩,
    ⟨hDom.1, hDom.2.1, hDom.2.2.1.2, hDom.2.2.2⟩⟩

/-! ## Verified Cross-Layer Constraint Transfers (`XFER.W9FCN.*`) -/

def wave9FederatedCovenantTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W9FCN.TEMPTATION"
      sourceNode := .r2_causalRole
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``jubilee_before_first).toString
      targetConsequenceName := (``short_horizon_extractive_temptation).toString
      kind := .leavesOpen
      eliminates := ["Claiming honest covenant communities automatically lead on short horizons before the first Jubilee reset"]
      pricesOrShapes := "Before the first Jubilee date, identical compounding ledgers let an extractive empire harvest unreset rent above covenant upkeep while isolated honest communities remain vulnerable to shocks above r_u."
      leavesOpen := "Short-horizon defection incentives prior to the first reset."
      regime := "Competing regimes sharing a compounding ledger before the first Jubilee date." },
    { bridgeId := "XFER.W9FCN.COLLAPSE"
      sourceNode := .r1_disposition
      targetNode := .r5_developmentalEndpoint
      sourceLawName := (``MultiGenInstitution.finite_generation_decay_inevitability).toString
      targetConsequenceName := (``extractive_empire_eventual_collapse_and_ruin).toString
      kind := .forbids
      eliminates := ["Perpetual solvency or bounded suppression cost for an extractive empire without Jubilee"]
      pricesOrShapes := "Every unchecked empire crosses into SealedAt capture at G* = I.tMax, enters Goodhart true-value decline, exceeds every finite collateral ceiling, and turns strictly net-negative beyond collapseGenerationBound."
      leavesOpen := "Tighter first-collapse dates prior to the general linear sufficient bound."
      regime := "Positive proxy drift and compounding principal above interest-serviced capacity." },
    { bridgeId := "XFER.W9FCN.EXPANDER"
      sourceNode := .informationalQuantumSubstrate
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``surviving_component).toString
      targetConsequenceName := (``general_expander_federation_resilience).toString
      kind := .shapes
      eliminates := ["Relying on corrupted relays for mutual-aid routing inside a d-regular h-expander federation"]
      pricesOrShapes := "Applying surviving_component to the quarantined fault graph yields a purely honest induced-connected core Q of size at least |V| - 2*(|E_fault| + d*f)/h absorbing any localized shock S <= |Q|*r_u at every recipient u0 in Q."
      leavesOpen := "Sharper graph-specific honest-core bounds such as the 16*|bad| + 8*|E_fault| <= 51 theorem on ramanujan28."
      regime := "Any finite d-regular h-expander network with quarantined vertex and link faults." },
    { bridgeId := "XFER.W9FCN.ESCROW"
      sourceNode := .r2_causalRole
      targetNode := .r8_moralObligation
      sourceLawName := (``zero_realized_cost_kImplementation_of_nash).toString
      targetConsequenceName := (``federated_zero_realized_escrow).toString
      kind := .prices
      eliminates := ["Positive equilibrium escrow drain across timely cross-community coupled covenant federations"]
      pricesOrShapes := "Timely Jubilee plus surviving-link reciprocity makes universal honest disclosure the unique pure Nash equilibrium of both local and cross-community coupled games at exact 0 realized spend, uniformly bounded off-equilibrium collateral, and strict proper-coalition deviation resistance."
      leavesOpen := "Off-equilibrium collateral calls if a member breaches disclosure."
      regime := "Cross-community coupled contingent k-implementation over ramanujan28 with up to 6 severed links." },
    { bridgeId := "XFER.W9FCN.RUIN"
      sourceNode := .r1_disposition
      targetNode := .r4_regulatoryTarget
      sourceLawName := (``pkStrictRuin_eq_closed_form).toString
      targetConsequenceName := (``federated_pooled_ruin_suppression).toString
      kind := .prices
      eliminates := ["Assuming pooled mutual aid yields only linear risk reduction under a fixed exponential claim process"]
      pricesOrShapes := "For a fixed localized subcritical exponential claim-load process (rho, beta), scaling reserve from r_u to k * r_u across k >= 2 connected honest communities multiplies Pollaczek-Khinchine strict ruin probability by exp(-(1 - rho) * beta * (k - 1) * r_u)."
      leavesOpen := "Simultaneous correlated claim processes scaling with k across all communities."
      regime := "Subcritical exponential claim load (0 < rho < 1, 0 < beta) and positive per-node reserve." },
    { bridgeId := "XFER.W9FCN.ANTIMIMIC"
      sourceNode := .r4_regulatoryTarget
      targetNode := .r9_ultimateTelos
      sourceLawName := (``MultiGenInstitution.supercritical_period_collapse).toString
      targetConsequenceName := (``anti_mimicry_and_long_run_covenant_dominance).toString
      kind := .forbids
      eliminates := ["Beating an extractive empire by imitating its delay or abandonment of Jubilee under endogenous capture-lock"]
      pricesOrShapes := "Any mimicking cadence T' > I.tMax enters SealedAt at I.tMax and permanently locks captureLockedFlag = true under captureLockedRun with unbounded collateral blowup, whereas viable federated cores surpass empires past crossoverGenerationBound and converge to share 1."
      leavesOpen := "Exogenous periodic reset enforcement despite internal capture, which is explicitly separated in scheduled_periodic_vs_captureLocked_separation."
      regime := "Multi-generational replicator migration coupled to surviving honest-core net surplus." } ]

theorem wave9FederatedCovenantTransfers_verified :
    wave9FederatedCovenantTransfers.length = 6 ∧
    (wave9FederatedCovenantTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave9FederatedCovenantTransfers.map ConstraintTransfer.bridgeId =
      ["TEMPTATION", "COLLAPSE", "EXPANDER", "ESCROW", "RUIN", "ANTIMIMIC"].map
        ("XFER.W9FCN." ++ ·) ∧
    (∀ k : TransferKind, k ∈ wave9FederatedCovenantTransfers.map ConstraintTransfer.kind) := by
  refine ⟨rfl, by decide, rfl, ?_⟩
  intro k
  cases k <;> decide

/-! ## Explicit Constructive Witness on the Master Theorem -/

private theorem concreteSmallCorrupt_budget :
    16 * concreteSmallCorruptSet.card + 8 * concreteLinkFault.edgeFinset.card ≤ 51 := by
  rw [concreteSmallCorruptSet_card, concreteLinkFault_card]
  decide

private theorem concreteSmallCorrupt_honest_card :
    (concreteSmallCorruptSetᶜ : Finset Office).card = 26 := by
  decide

#ddf_witness wave9_federated_covenant_networks_master :
    letI : DecidableRel (ramanujan28 \ concreteLinkFault).Adj := fun u v =>
      inferInstanceAs (Decidable (ramanujan28.Adj u v ∧ ¬ concreteLinkFault.Adj u v))
    let F := CovenantFederation.ofArena concreteArena
    let Q : Finset Office := concreteSmallCorruptSetᶜ
    (∀ g < concreteArena.jubileePeriod,
      ¬ concreteArena.inst.Basin (concreteArena.inst.formationAt (concreteArena.empireDrift g)) ∧
      concreteArena.covenantNetValue g < concreteArena.empireNetValue g ∧
      concreteArena.federationPerNodeNetValue Q.card g < concreteArena.empireNetValue g ∧
      concreteArena.covenantShare Q.card 1 (1 / 2) (g + 1) <
        concreteArena.covenantShare Q.card 1 (1 / 2) g) ∧
    (∀ u₀ ∈ Q,
      ¬ CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteSmallCorruptSet
          ({u₀} : Finset Office) u₀ concreteArena.reservePerCommunity concreteArena.predatoryShock ∧
      CanAbsorbShockFrom ramanujan28 concreteLinkFault concreteSmallCorruptSet
          Q u₀ concreteArena.reservePerCommunity concreteArena.predatoryShock) ∧
    (IsLeast {g | concreteArena.inst.xCrit ≤ concreteArena.empireDrift g}
        concreteArena.inst.tMax ∧
      (∀ g ≥ concreteArena.inst.tMax,
        concreteArena.inst.SealedAt (concreteArena.empireDrift g)) ∧
      (∀ g ≥ concreteArena.inst.tMax,
        concreteArena.inst.proxyScore (concreteArena.empireDrift g) <
          concreteArena.inst.proxyScore (concreteArena.empireDrift (g + 1)) ∧
        concreteArena.inst.trueValue (concreteArena.empireDrift (g + 1)) <
          concreteArena.inst.trueValue (concreteArena.empireDrift g)) ∧
      (∀ B : ℝ, ∃ g, B < concreteArena.empireRequiredCollateral g) ∧
      (∀ g ≥ concreteArena.collapseGenerationBound, concreteArena.empireNetValue g < 0)) ∧
    (Disjoint Q concreteSmallCorruptSet ∧
      25 ≤ Q.card ∧
      ((ramanujan28 \ concreteLinkFault).induce (concreteSmallCorruptSet : Set Office)ᶜ).Connected ∧
      (∀ u ∈ Q, ∀ v ∈ Q, HonestReachable ramanujan28 concreteLinkFault concreteSmallCorruptSet u v) ∧
      45 - concreteLinkFault.edgeFinset.card ≤
        edgeCount (ramanujan28 \ concreteLinkFault) concreteBalancedSplit concreteBalancedSplitᶜ ∧
      (∀ {ρ β : ℝ}, 0 < ρ → ρ < 1 → 0 < β →
        pkStrictRuin ρ β ((Q.card : ℝ) * concreteArena.reservePerCommunity) =
          pkStrictRuin ρ β concreteArena.reservePerCommunity *
            Real.exp (-(1 - ρ) * β * ((Q.card : ℝ) - 1) * concreteArena.reservePerCommunity) ∧
        pkStrictRuin ρ β ((Q.card : ℝ) * concreteArena.reservePerCommunity) <
          pkStrictRuin ρ β concreteArena.reservePerCommunity)) ∧
    ((∀ g profiles,
        (∀ u, IsNormalFormNash (F.memberState g u).disclosureGame (profiles u)) ↔
          profiles = fun _ => honest) ∧
      (∀ g, F.totalRealizedEscrow g (fun _ => honest) = 0) ∧
      (∀ g, F.totalCommittedCollateral g ≤ 28 * concreteArena.jubileeCap) ∧
      (∀ g,
        IsSingletonKImplementation (F.crossBasePayoff concreteLinkFault g) honest
          (F.crossEscrow concreteLinkFault g) ∧
        realizedPayment (F.crossEscrow concreteLinkFault g) honest = 0 ∧
        (∀ σ : Profile,
          IsNormalFormNash (F.crossDisclosureGame concreteLinkFault g) σ ↔ σ = honest) ∧
        (∀ σ : Profile,
          realizedPayment (F.crossEscrow concreteLinkFault g) σ ≤ 28 * concreteArena.jubileeCap) ∧
        (∀ C : Finset Office, C.Nonempty → C ≠ Finset.univ →
          ∃ u ∈ C,
            F.crossDisclosureGame concreteLinkFault g u (fun w => if w ∈ C then false else true) ≤ -1 ∧
            F.crossDisclosureGame concreteLinkFault g u (fun w => if w ∈ C then false else true) <
              F.crossDisclosureGame concreteLinkFault g u honest))) ∧
    ((∀ {T' : ℕ}, concreteArena.inst.tMax < T' →
        IsLeast {g | concreteArena.inst.xCrit ≤ concreteArena.inst.driftWithJubilee T' g}
          concreteArena.inst.tMax ∧
        concreteArena.inst.SealedAt
          (concreteArena.inst.driftWithJubilee T' concreteArena.inst.tMax) ∧
        ¬ concreteArena.inst.StableAt
          (concreteArena.inst.state T' .expander .external concreteArena.inst.tMax) ∧
        (∀ g > concreteArena.inst.tMax, captureLockedFlag concreteArena.inst T' g = true) ∧
        (∀ B : ℝ, ∃ g, B < captureLockedCollateral concreteArena.inst T' g)) ∧
      (∀ g, 0 < concreteArena.federationPerNodeNetValue Q.card g) ∧
      (∀ g ≥ concreteArena.crossoverGenerationBound Q.card,
        concreteArena.empireNetValue g < concreteArena.federationPerNodeNetValue Q.card g ∧
        concreteArena.covenantShare Q.card 1 (1 / 2) g <
          concreteArena.covenantShare Q.card 1 (1 / 2) (g + 1)) ∧
      Tendsto (concreteArena.covenantShare Q.card 1 (1 / 2)) atTop (𝓝 1)) :=
  wave9_federated_covenant_networks_master concreteArena
    (η := 1) (p₀ := 1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩
    concreteLinkFault concreteSmallCorruptSet concreteSmallCorrupt_budget
    concreteBalancedSplit concreteBalancedSplit_card
    (by norm_num [concreteArena])
    (by rw [concreteSmallCorrupt_honest_card]; norm_num [concreteArena])
    (concreteArena.federatedViable_mono (by decide : 0 < 19)
      (by rw [concreteSmallCorrupt_honest_card]; decide) concreteArena_viable_19)

end

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Federated Covenant Networks vs. Extractive Empires"
  master := some ``wave9_federated_covenant_networks_master
  requireMasterWitness := true
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave9FederatedCovenantTransfers
  reachabilityMode := .transitiveLocalThmPruned
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.JusticeAndInstitutions.FederatedCovenantNetworksVsExtractiveEmpires
