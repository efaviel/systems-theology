import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Foundations.DynamicalSystemsAndControl
import DDF.Reality.MindModelAndArtificialAgency
import DDF.Reality.TimeCausationAndPersistence
import DDF.Biology.SymbiosisMutualismAndParasitism
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Living Organization and Origins

- **Purpose:** Formal models of material turnover (`WellMixed` vs. selective removal), replication fidelity thresholds (`M = R(1-d)q^L`), origin-of-life autonomy handoff, and genetic vs. genealogical vs. covenantal ancestry.
- **Claims and Loci Covered:** Chapters 8 and 9 (`c08-turnover`, `c09-origins`, `c09-ancestry`); Appendix B Claims `20`, `21`, `22`.
- **Formal Boundaries:** Physical histories, probability laws, and theological interpretations occupy separate typed domains; display references use semantic chapter labels rather than layout indices.
- **Connected Hinges and Frontier Modules:** Forward-linked to `DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness` (`PainPanel.selective_prevention_tends_to_zero`, `PainPanel.reserve_blocks_collapse`, `reserved_weight_floor`) for pre-human evolutionary pain.
-/

namespace DDF.BiologyAndOrigins

open DDF.Foundations DDF.Reality

namespace Turnover

/-- A token identifies a physical constituent. Core roles are pump and conduit.
Mobility records present function. Each unit of reserve can restore it once. -/
structure Body where
  pump : ℕ
  conduit : ℕ
  mobile : Bool
  repairReserve : ℕ := 1
  deriving DecidableEq

def Body.matter (b : Body) : Finset ℕ := {b.pump, b.conduit}
/-- Tokens in the same group of four have compatible physical ports.
The two roles require different tokens and a working connection. -/
abbrev Body.viable (b : Body) : Prop :=
  b.pump ≠ b.conduit ∧ b.pump / 4 = b.conduit / 4

/-- Each event operates on an existing body. During replacement the other
core component stays in service. Injury and repair affect the mobile activity. -/
inductive Event where
  | renewPump (token : ℕ)
  | renewConduit (token : ℕ)
  | injure
  | attemptRepair

def Event.apply (e : Event) (b : Body) : Body :=
  match e with
  | .renewPump n => { b with pump := n }
  | .renewConduit n => { b with conduit := n }
  | .injure => { b with mobile := false }
  | .attemptRepair =>
    if b.mobile then b
    else { b with mobile := decide (0 < b.repairReserve), repairReserve := b.repairReserve - 1 }

/-- A replacement brings a fresh token with the port of the outgoing token.
The partner must remain in service. Nonreplacement events leave the core intact. -/
def Event.Permitted (e : Event) (b : Body) : Prop :=
  match e with
  | .renewPump n => n ≠ b.pump ∧ n ≠ b.conduit ∧ n / 4 = b.pump / 4
  | .renewConduit n => n ≠ b.conduit ∧ n ≠ b.pump ∧ n / 4 = b.conduit / 4
  | .injure | .attemptRepair => True

theorem Event.preserves_core {b : Body} (e : Event) (ok : e.Permitted b) (live : b.viable) :
    (e.apply b).viable ∧ (e.apply b).pump / 4 = b.pump / 4 := by
  cases e with
  | renewPump n => exact ⟨⟨ok.2.1, ok.2.2.trans live.2⟩, ok.2.2⟩
  | renewConduit n => exact ⟨⟨Ne.symm ok.2.1, live.2.trans ok.2.2.symm⟩, rfl⟩
  | injure => exact ⟨live, rfl⟩
  | attemptRepair =>
    cases hm : b.mobile <;> simp [Event.apply, hm] <;> exact live

/-- A history records the embodied source and the actual interventions.
Distinct founders may realize exactly the same arrangement. -/
structure History where
  founder : ℕ
  initial : Body
  events : List Event

def History.now (h : History) : Body :=
  h.events.foldl (fun b e => e.apply b) h.initial

def History.extend (h : History) (e : Event) : History :=
  { h with events := h.events ++ [e] }

@[simp] theorem History.now_extend (h : History) (e : Event) :
    (h.extend e).now = e.apply h.now := by simp [History.extend, History.now]

/-- The event log orders actual interventions. Compatibility is checked before each step. -/
def interventions : CausalGraphsAndProvenance.RankedDAG History where
  edges a b := ∃ e : Event, e.Permitted a.now ∧ b = a.extend e
  rank h := h.events.length
  rank_lt := by rintro a _ ⟨e, _, rfl⟩; simp [History.extend]

structure Continues (a b : History) : Prop where
  startedViable : a.now.viable
  path : interventions.Reach a b

theorem Continues.start (a : History) (live : a.now.viable) : Continues a a :=
  ⟨live, .refl⟩

theorem Continues.step {a b : History} (h : Continues a b) (e : Event) (ok : e.Permitted b.now) :
    Continues a (b.extend e) := ⟨h.startedViable, h.path.tail ⟨e, ok, rfl⟩⟩

/-- The last recorded intervention has a unique predecessor and must itself
be permitted. Removing it recovers a continuous path to that predecessor. -/
theorem continues_extend_iff {a b : History} (e : Event)
    (ordered : a.events.length ≤ b.events.length) :
    Continues a (b.extend e) ↔ Continues a b ∧ e.Permitted b.now := by
  refine ⟨fun h => ?_, fun ⟨prior, ok⟩ => prior.step e ok⟩
  obtain same | ⟨c, prior, f, ok, eq⟩ := h.path.cases_tail
  · have lengths := congrArg (fun x : History => x.events.length) same
    simp [History.extend] at lengths
    omega
  · have logs : b.events ++ [e] = c.events ++ [f] := congrArg History.events eq
    obtain ⟨events, last⟩ := List.append_inj' logs rfl
    have previous : b = c := by
      cases b
      cases c
      rw [History.mk.injEq]
      exact ⟨congrArg History.founder eq, congrArg History.initial eq, events⟩
    obtain rfl := previous
    obtain rfl := List.singleton_injective last
    exact ⟨⟨h.startedViable, prior⟩, ok⟩

/-- Viability and the core port class follow from local replacement rules throughout the path. -/
theorem continuity_preserves_core {a b : History} (h : Continues a b) :
    b.now.viable ∧ b.now.pump / 4 = a.now.pump / 4 := by
  have closed : CausalGraphsAndProvenance.ForwardClosed interventions.edges
      (fun x => x.now.viable ∧ x.now.pump / 4 = a.now.pump / 4) := by
    rintro x _ ⟨live, port⟩ ⟨e, ok, rfl⟩
    obtain ⟨nextLive, portEq⟩ := e.preserves_core ok live
    simpa only [History.now_extend] using And.intro nextLive (portEq.trans port)
  exact closed.mem_of_path ⟨h.startedViable, rfl⟩ h.path

theorem continuity_preserves_individual {a b : History} (path : Continues a b) :
    a.founder = b.founder ∧ a.initial = b.initial ∧ b.now.viable := by
  have closed : CausalGraphsAndProvenance.ForwardClosed interventions.edges
      (fun x => a.founder = x.founder ∧ a.initial = x.initial) := by
    rintro x _ keep ⟨e, _, rfl⟩
    exact keep
  exact ⟨(closed.mem_of_path ⟨rfl, rfl⟩ path.path).1,
    (closed.mem_of_path ⟨rfl, rfl⟩ path.path).2, (continuity_preserves_core path).1⟩

theorem continuity_advances {a b : History} (h : Continues a b) (distinct : a ≠ b) :
    a.events.length < b.events.length :=
  interventions.toCausalHistory.earlier_of_ancestry
    ((interventions.pos_iff_reach_ne a b).mpr ⟨h.path, distinct⟩)

def baseline : History := ⟨0, ⟨0, 1, true, 1⟩, []⟩
def injured := baseline.extend .injure
def pumpRenewed := injured.extend (.renewPump 2)
def coreRenewed := pumpRenewed.extend (.renewConduit 3)
def recovered := coreRenewed.extend .attemptRepair

/-- Both core tokens change, one at a time, during the life of the same individual.
The injury persists through turnover and the final repair restores mobility. -/
theorem turnover_and_repair :
    Continues baseline recovered ∧
    baseline.now.matter ∩ recovered.now.matter = ∅ ∧
    baseline.now.matter.card = 2 ∧ recovered.now.matter.card = 2 ∧
    baseline.now.mobile = true ∧ coreRenewed.now.mobile = false ∧
    recovered.now.mobile = true ∧ baseline.founder = recovered.founder := by
  have h₀ := Continues.start baseline (by decide)
  have h₁ := h₀.step .injure trivial
  have h₂ := h₁.step (.renewPump 2) (by unfold Event.Permitted; decide)
  have h₃ := h₂.step (.renewConduit 3) (by unfold Event.Permitted; decide)
  have h₄ := h₃.step .attemptRepair trivial
  exact ⟨h₄, by decide, by decide, by decide, rfl, rfl, rfl,
    (continuity_preserves_individual h₄).1⟩

theorem identical_snapshots_do_not_identify_organisms :
    ∃ a b : History, a.now = b.now ∧ ¬ Continues a b := by
  refine ⟨baseline, { baseline with founder := 1 }, rfl, ?_⟩
  intro path
  exact Nat.zero_ne_one (continuity_preserves_individual path).1

/-- Replacing the conduit with an incompatible one retains the amount of
material but breaks the connection required for organizational continuity. -/
theorem incompatible_replacement :
    let bad := baseline.extend (.renewConduit 4)
    bad.now.matter.card = baseline.now.matter.card ∧ ¬ Continues baseline bad := by
  intro bad
  refine ⟨by decide, fun h => ?_⟩
  exact (by decide : ¬ bad.now.viable) (continuity_preserves_individual h).2.2

/-- Even a viable final core with the recorded founder can require a broken handoff. -/
theorem viable_reassembly_after_incompatible_replacement :
    let rebuilt := (baseline.extend (.renewPump 4)).extend (.renewConduit 5)
    rebuilt.founder = baseline.founder ∧ rebuilt.now.viable ∧ ¬ Continues baseline rebuilt := by
  intro rebuilt
  exact ⟨rfl, by decide, fun h =>
    (by decide : rebuilt.now.pump / 4 ≠ baseline.now.pump / 4) (continuity_preserves_core h).2⟩

/-- Even with identical founder, initial body, elapsed time and final body,
a prior interruption of the connection rules out continuous turnover. -/
theorem matched_endpoints_different_handoffs :
    let intact := (baseline.extend (.renewPump 2)).extend (.renewPump 3)
    let broken := (baseline.extend (.renewPump 4)).extend (.renewPump 3)
    intact.founder = broken.founder ∧ intact.initial = broken.initial ∧
      intact.events.length = broken.events.length ∧ intact.now = broken.now ∧
      Continues baseline intact ∧ ¬ Continues baseline broken := by
  intro intact broken
  have start := Continues.start baseline (by decide)
  have first := start.step (.renewPump 2) (by unfold Event.Permitted; decide)
  refine ⟨rfl, rfl, rfl, rfl, first.step (.renewPump 3) (by unfold Event.Permitted; decide), ?_⟩
  intro h
  have prior := ((continues_extend_iff (b := baseline.extend (.renewPump 4)) _ (by decide)).mp h).1
  exact (by decide : ¬ (baseline.extend (.renewPump 4)).now.viable) (continuity_preserves_core prior).1

/-- Once an impaired body exhausts its reserve, none of the modeled
interventions can restore mobility in any continuation of that history. -/
theorem exhausted_impairment_persists {a b : History} (h : Continues a b)
    (impaired : a.now.mobile = false) (spent : a.now.repairReserve = 0) :
    b.now.mobile = false ∧ b.now.repairReserve = 0 := by
  have closed : CausalGraphsAndProvenance.ForwardClosed interventions.edges
      (fun x => x.now.mobile = false ∧ x.now.repairReserve = 0) := by
    rintro x _ ⟨immobile, empty⟩ ⟨e, _, rfl⟩
    rw [History.now_extend]
    cases e <;> simp [Event.apply, immobile, empty]
  exact closed.mem_of_path ⟨impaired, spent⟩ h.path

/-- Two injuries and one repair attempt in different orders leave the same
visible impairment at the same time. One history still permits recovery.
Even the recovered stage in that history cannot restore the other body. -/
theorem recovery_across_alternative_histories :
    ∃ a b : History, Continues baseline a ∧ Continues baseline b ∧
      a.events.length = b.events.length ∧
      a.now.pump = b.now.pump ∧ a.now.conduit = b.now.conduit ∧
      a.now.mobile = false ∧ b.now.mobile = false ∧
      Continues a (a.extend .attemptRepair) ∧ (a.extend .attemptRepair).now.mobile = true ∧
      (∀ c, Continues b c → c.now.mobile = false) ∧ ¬ Continues b (a.extend .attemptRepair) := by
  let ready := ((baseline.extend .attemptRepair).extend .injure).extend .injure
  let spent := (injured.extend .attemptRepair).extend .injure
  have start := Continues.start baseline (by decide)
  have hr : Continues baseline ready :=
    ((start.step .attemptRepair trivial).step .injure trivial).step .injure trivial
  have hs : Continues baseline spent :=
    ((start.step .injure trivial).step .attemptRepair trivial).step .injure trivial
  have stays (c : History) (h : Continues spent c) : c.now.mobile = false :=
    (exhausted_impairment_persists h rfl rfl).1
  have moves : (ready.extend .attemptRepair).now.mobile = true := rfl
  exact ⟨ready, spent, hr, hs, rfl, rfl, rfl, rfl, rfl,
    (Continues.start ready (continuity_preserves_core hr).1).step _ trivial, moves,
    stays, fun path => Bool.false_ne_true ((stays _ path).symm.trans moves)⟩

/-- The same attempted intervention on two equally impaired viable bodies
restores their common activity in exactly one of them. -/
theorem equal_impairment_different_recovery :
    ∃ a b : History, Continues baseline a ∧ Continues baseline b ∧
      a.now.pump = b.now.pump ∧ a.now.conduit = b.now.conduit ∧
      a.now.mobile = false ∧ b.now.mobile = false ∧
      Continues a (a.extend .attemptRepair) ∧ Continues b (b.extend .attemptRepair) ∧
      (a.extend .attemptRepair).now.mobile = true ∧ (b.extend .attemptRepair).now.mobile = false := by
  obtain ⟨a, b, ha, hb, _, pump, conduit, ia, ib, attemptA, moves, stays, _⟩ :=
    recovery_across_alternative_histories
  have attemptB := (Continues.start b (continuity_preserves_core hb).1).step .attemptRepair trivial
  exact ⟨a, b, ha, hb, pump, conduit, ia, ib, attemptA, attemptB, moves, stays _ attemptB⟩

end Turnover

namespace Dynamics

open DynamicalSystemsAndControl

/-- Chapter 8, display 1. The constant solution balances inflow and removal. -/
theorem pool_equilibrium (I k m : ℝ) (removal : 0 < k) :
    I - k * m = 0 ↔ m = I / k := by
  rw [eq_div_iff removal.ne']
  constructor <;> intro h <;> linarith

/-- Constant coefficients give an explicit trajectory about an equilibrium. -/
noncomputable def relaxation (rate equilibrium initial t : ℝ) : ℝ :=
  relax rate equilibrium initial t

theorem pool_trajectory (I k initial : ℝ) (removal : 0 < k) :
    let M := relaxation k (I / k) initial
    M 0 = initial ∧ ∀ t, HasDerivAt M (I - k * M t) t := by
  intro M
  refine ⟨by simp [M, relaxation], fun t => ?_⟩
  exact hasDerivAt_turnover I initial t removal.ne'

/-- For label-free inflow without recycling, per-capita loss is the only
term in the tracer equation. The integrating factor also gives uniqueness. -/
theorem tracer_law (Q : ℝ → ℝ) (k : ℝ)
    (lossOnly : ∀ t, HasDerivAt Q (-k * Q t) t) (t : ℝ) :
    Q t = Q 0 * Real.exp (-k * t) := by
  exact decay_unique_on_convex (s := Set.univ) (convex_univ) (Set.mem_univ 0)
    (fun x _ => (lossOnly x).hasDerivWithinAt) (Set.mem_univ t)

/-- With unlabeled inflow, total stock follows the pool balance. Proportional
sampling of the outgoing material also determines the labeled trajectory. -/
theorem pool_and_tracer_from_fluxes {I k : ℝ} (f : PoolFlux I k) (removal : 0 < k)
    (mixed : f.WellMixed) (stock : ∀ t ∈ Set.Ici 0, 0 < f.Q t + f.U t) :
    ∀ t ∈ Set.Ici 0, f.Q t + f.U t = relaxation k (I / k) (f.Q 0 + f.U 0) t ∧
      HasDerivWithinAt f.Q (-k * f.Q t) (Set.Ici 0) t ∧
      f.Q t = f.Q 0 * Real.exp (-k * t) := by
  intro t ht
  have shares := mixed t ht
  rw [f.removal t ht, mul_right_comm] at shares
  have out := mul_right_cancel₀ (stock t ht).ne' shares
  exact ⟨f.total_eq_relax removal.ne' ht, by simpa only [out, neg_mul] using f.labeled t ht,
    tracer_of_wellMixed f mixed stock ht⟩

/-- At equal total stock and initial labeling, the selective flow keeps all
its label and the mixed flow has lost label by time one. -/
theorem selective_removal_counterexample :
    ∃ s m : PoolFlux 1 1, s.Nonnegative ∧ m.Nonnegative ∧ ¬ s.WellMixed ∧ m.WellMixed ∧
      (∀ t ∈ Set.Ici 0, s.Q t + s.U t = 1 ∧ m.Q t + m.U t = 1 ∧ s.Q t = 1 / 2) ∧
      m.Q 0 = s.Q 0 ∧ m.Q 1 < s.Q 1 :=
  selective_vs_wellMixed

/-- At the same unit input and total stock, the selective pool removes only
unlabeled material. The mixed pool starts with the same amount of label and
follows exponential decay. Recover the selective outflows from the balances. -/
theorem selective_and_mixed_tracer_fluxes :
    ∃ s m : PoolFlux 1 1, s.Nonnegative ∧ m.Nonnegative ∧ ¬ s.WellMixed ∧ m.WellMixed ∧
      (∀ t ∈ Set.Ici 0, s.Q t = 1 / 2 ∧ s.U t = 1 / 2 ∧ s.outQ t = 0 ∧ s.outU t = 1 ∧
        m.Q t + m.U t = 1 ∧ m.Q t = decay (1 / 2) 1 t) ∧ m.Q 1 < s.Q 1 := by
  obtain ⟨s, m, sn, mn, selective, mixed, stocks, sameLabel, lost⟩ := selective_removal_counterexample
  have label : ∀ t ∈ Set.Ici 0, s.Q t = 1 / 2 := fun t ht => (stocks t ht).2.2
  have initial := sameLabel.trans (label 0 (by simp))
  have trajectory := tracer_of_wellMixed m mixed (fun t ht => by
    rw [(stocks t ht).2.1]
    exact zero_lt_one)
  refine ⟨s, m, sn, mn, selective, mixed, ?_, lost⟩
  intro t ht
  obtain ⟨total, mixedTotal, half⟩ := stocks t ht
  have stationary : HasDerivWithinAt s.Q 0 (Set.Ici 0) t :=
    (hasDerivAt_const t (1 / 2 : ℝ)).hasDerivWithinAt.congr_of_mem label ht
  have unique := uniqueDiffOn_Ici (0 : ℝ) t ht
  have rate := (stationary.derivWithin unique).symm.trans ((s.labeled t ht).derivWithin unique)
  have out : s.outQ t = 0 := by linarith
  have flux := s.removal t ht
  rw [total, out, zero_add, one_mul] at flux
  exact ⟨half, by linarith, out, flux, mixedTotal, by simpa only [initial] using trajectory ht⟩

theorem tracer_positive_at_finite_time (q₀ k t : ℝ) (labeled : 0 < q₀) :
    0 < q₀ * Real.exp (-k * t) := decay_pos labeled k t

/-- Chapter 8, display 2. A nonzero constant disturbance forces an offset. -/
theorem feedback_equilibrium (a r d x : ℝ) (gain : 0 < a) :
    (-a * (x - r) + d = 0 ↔ x = r + d / a) ∧
    (d ≠ 0 → r + d / a ≠ r) := by
  constructor
  · rw [← sub_eq_iff_eq_add', eq_div_iff gain.ne']
    constructor <;> intro h <;> linarith
  · intro hd h
    exact hd ((div_eq_zero_iff.mp (by linarith : d / a = 0)).resolve_right gain.ne')

theorem feedback_trajectory (a r d initial : ℝ) (gain : 0 < a) :
    let x := relaxation a (r + d / a) initial
    x 0 = initial ∧ ∀ t, HasDerivAt x (-a * (x t - r) + d) t := by
  intro x
  refine ⟨by simp [x, relaxation], fun t => ?_⟩
  have h := ((feedback_equilibrium a r d _ gain).1).2 rfl
  apply (hasDerivAt_relax a (r + d / a) initial t).congr_deriv
  dsimp only [x, relaxation]
  linarith

/-- Chapter 8, display 6. Log strain is additive across consecutive changes
of reference length. All three lengths represent physical segments. -/
theorem strain_composes (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.log (b / a) + Real.log (c / b) = Real.log (c / a) := by
  simp only [Real.log_div hb.ne' ha.ne',
    Real.log_div hc.ne' hb.ne', Real.log_div hc.ne' ha.ne']
  ring

end Dynamics

namespace Demography

open DDF.Biology.SymbiosisMutualismAndParasitism (ObligateDynamics)

/-- For a closed census, the same recruitment is bounded both by host resources
and by the reproductive capacity of the parents present at the previous census.
The host bound and the adult carryover term come from the demographic model. -/
structure ClosedObligateDynamics (host parasite : ℕ → ℝ) (hostRate carryover yield brood : ℝ) :
    Prop extends ObligateDynamics host parasite hostRate carryover yield where
  brood_nonneg : 0 ≤ brood
  parent_step : ∀ n, parasite (n + 1) ≤ carryover * parasite n + brood * parasite n

variable {H P : ℕ → ℝ} {R s k brood : ℝ}

/-- Even with live hosts, an empty parasite census has neither survivors nor parents. -/
theorem ClosedObligateDynamics.zero_next (d : ClosedObligateDynamics H P R s k brood)
    {n : ℕ} (empty : P n = 0) : P (n + 1) = 0 := by
  exact le_antisymm (by simpa [empty] using d.parent_step n) (d.parasite_nonneg _)

theorem ClosedObligateDynamics.zero_from (d : ClosedObligateDynamics H P R s k brood)
    {n : ℕ} (empty : P n = 0) (later : ℕ) : P (n + later) = 0 := by
  induction later with
  | zero => exact empty
  | succ later ih => exact d.zero_next ih

/-- With a living parent and a host at every census, recruitment alone can
replace the parasite generation even when adult carryover is zero. -/
theorem replacement_with_living_parents :
    ClosedObligateDynamics (fun _ => 1) (fun _ => 1) 1 0 1 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  constructor <;> norm_num

/-- At constant unit host density, both the hardened obligate dynamics and the
closed brood-limited model forbid spontaneous recruitment from a zero census. -/
theorem spontaneous_recruitment_excluded :
    let host := fun _ : ℕ => (1 : ℝ)
    let parasite := fun n : ℕ => if n = 0 then (0 : ℝ) else 1
    ¬ ObligateDynamics host parasite 1 0 1 ∧
      ∀ brood, ¬ ClosedObligateDynamics host parasite 1 0 1 brood := by
  intro host parasite
  have hnot : ¬ ObligateDynamics host parasite 1 0 1 := by
    intro d
    have hstep := d.closed_parasite_step 0
    simp [host, parasite] at hstep
    norm_num at hstep
  exact ⟨hnot, fun _ d => hnot d.toObligateDynamics⟩

end Demography

namespace Sequence

inductive Base where
  | A | C | G | T
  deriving DecidableEq

inductive RNA where
  | A | C | G | U
  deriving DecidableEq

instance : Fintype RNA := ⟨{.A, .C, .G, .U}, fun x => by cases x <;> decide⟩

def complement : Base → Base
  | .A => .T | .C => .G | .G => .C | .T => .A

/-- Read the template in its displayed 3' to 5' direction. -/
def transcribe : Base → RNA
  | .A => .U | .C => .G | .G => .C | .T => .A

abbrev Triplet (α : Type) := α × α × α

def mapTriplet {α β : Type} (f : α → β) (c : Triplet α) : Triplet β :=
  (f c.1, f c.2.1, f c.2.2)

def coding : List (Triplet Base) :=
  [(.A,.T,.G), (.G,.A,.A), (.T,.T,.T), (.T,.G,.A)]

def template := coding.map (mapTriplet complement)
def message := template.map (mapTriplet transcribe)

inductive Product where
  | met | glu | phe | stop
  deriving DecidableEq

/-- Standard code restricted to the four example codons, in the given frame. -/
def decodeExample : Triplet RNA → Option Product
  | (.A,.U,.G) => some .met
  | (.G,.A,.A) => some .glu
  | (.U,.U,.U) => some .phe
  | (.U,.G,.A) => some .stop
  | _ => none

theorem molecular_display :
    template = [(.T,.A,.C), (.C,.T,.T), (.A,.A,.A), (.A,.C,.T)] ∧
    message = [(.A,.U,.G), (.G,.A,.A), (.U,.U,.U), (.U,.G,.A)] ∧
    message.map decodeExample = [some .met, some .glu, some .phe, some .stop] := by decide

def standardStop (c : Triplet RNA) : Bool :=
  c == (.U,.A,.A) || c == (.U,.A,.G) || c == (.U,.G,.A)

theorem standard_code_counts :
    Fintype.card (Triplet RNA) = 64 ∧
    (Finset.univ.filter (fun c => standardStop c = true)).card = 3 ∧
    (Finset.univ.filter (fun c => !standardStop c)).card = 61 := by decide

end Sequence

namespace Quantitative

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Chapter 8, display 4. Each probability is conditional on all previous
filters. Nested survivor events give the conditional probabilities as ratios. -/
theorem conditional_fidelity {first proofread final : Set Ω}
    (nest₁ : proofread ⊆ first) (nest₂ : final ⊆ proofread)
    (initial : P.real first = 1 / 10 ^ 5)
    (escape₁ : P.real (proofread ∩ first) / P.real first = 1 / 10 ^ 2)
    (escape₂ : P.real (final ∩ proofread) / P.real proofread = 1 / 10 ^ 3) :
    P.real final = 1 / 10 ^ 10 := by
  rw [Set.inter_eq_left.mpr nest₁, initial] at escape₁
  rw [Set.inter_eq_left.mpr nest₂] at escape₂
  have h : P.real proofread = 1 / 10 ^ 7 := by linarith
  rw [h] at escape₂
  linarith

/-- Product rule for mutually independent correct-position events. -/
theorem exact_sites {L : ℕ} (correct : Fin L → Set Ω) (q : ℝ)
    (independent : iIndepSet correct P) (uniform : ∀ i, P.real (correct i) = q) :
    P.real (⋂ i, correct i) = q ^ L := by
  have h := congrArg ENNReal.toReal (independent.meas_biInter Finset.univ)
  simpa [ENNReal.toReal_prod, ← measureReal_def, uniform] using h

/-- Independent sites and a chain with the same conditional success rate on
reachable prefixes give the same probability of an entirely correct result. -/
theorem chain_and_copy_share_power {L : ℕ} (c : MindModelAndArtificialAgency.ReasoningChain)
    (correct : Fin L → Set Ω) (q : ℝ) (rates : ∀ n, c.conditionalSuccess n = q)
    (independent : iIndepSet correct P) (uniform : ∀ i, P.real (correct i) = q) :
    c.jointReliability L = P.real (⋂ i, correct i) :=
  (c.jointReliability_of_conditionalSuccess rates L).trans (exact_sites _ _ independent uniform).symm

variable [IsProbabilityMeasure P]

/-- Chapter 8, display 5. The complement includes every chain with an error. -/
theorem at_least_one_error {L : ℕ} (correct : Fin L → Set Ω) (e : ℝ)
    (meas : ∀ i, MeasurableSet (correct i)) (independent : iIndepSet correct P)
    (uniform : ∀ i, P.real (correct i) = 1 - e) :
    P.real (⋂ i, correct i)ᶜ = 1 - (1 - e) ^ L := by
  rw [probReal_compl_eq_one_sub (MeasurableSet.iInter meas), exact_sites _ _ independent uniform]

set_option exponentiation.threshold 300 in
theorem chain_error_example :
    (0.02955 : ℚ) < 1 - (1 - 0.0001) ^ 300 ∧
    1 - (1 - 0.0001 : ℚ) ^ 300 < 0.02956 := by norm_num

/-- Chapter 9, display 1. Normalize weighted output. The second equality
isolates the sign of selection when total reproductive output is positive. -/
theorem haploid_selection (p s : ℝ) (positiveOutput : 0 < 1 + s * p) :
    p * (1 + s) / (p * (1 + s) + (1 - p)) = p * (1 + s) / (1 + s * p) ∧
    p * (1 + s) / (1 + s * p) - p = s * p * (1 - p) / (1 + s * p) := by
  constructor
  · congr 1
    ring
  · rw [div_sub' positiveOutput.ne']
    congr 1
    ring

theorem selection_example :
    (0.10885 : ℚ) < 0.1 * (1 + 0.1) / (1 + 0.1 * 0.1) ∧
    0.1 * (1 + 0.1) / (1 + 0.1 * 0.1 : ℚ) < 0.10895 := by norm_num

/-- Chapter 9, display 2. The sample proportion is the normalized sum of
offspring indicators. Pairwise independence suffices for its variance. -/
theorem offspring_frequency {N : ℕ} (nonempty : 0 < N) (p : ℝ) (carrier : Fin N → Set Ω)
    (meas : ∀ i, MeasurableSet (carrier i)) (rate : ∀ i, P.real (carrier i) = p)
    (independent : Pairwise fun i j =>
      IndepFun ((carrier i).indicator (1 : Ω → ℝ)) ((carrier j).indicator (1 : Ω → ℝ)) P) :
    let X := fun i => (carrier i).indicator (1 : Ω → ℝ)
    let freq := fun ω => (∑ i, X i ω) / N
    (∫ ω, freq ω ∂P) = p ∧ variance freq P = p * (1 - p) / N := by
  classical
  intro X freq
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast nonempty.ne'
  have hLp (i) : MemLp (X i) 2 P :=
    (memLp_const (1 : ℝ)).indicator (meas i).nullMeasurableSet
  have mean (i) : (∫ ω, X i ω ∂P) = p := (integral_indicator_one (meas i)).trans (rate i)
  have var (i) : variance (X i) P = p * (1 - p) := by
    have sq : X i ^ 2 = X i := by
      funext ω
      by_cases h : ω ∈ carrier i <;> simp [X, Set.indicator, h]
    rw [variance_eq_sub (hLp i), sq, mean]
    ring
  constructor
  · dsimp only [freq]
    rw [integral_div, integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    simp [mean, hN]
  · dsimp only [freq]
    simp_rw [← Finset.sum_apply]
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, IndepFun.variance_sum (fun i _ => hLp i)
      (fun _ _ _ _ hij => independent hij)]
    simp [var]
    field_simp

theorem sample_standard_deviations :
    Real.sqrt ((1/2 : ℝ) * (1 - 1/2) / 100) = 0.05 ∧
    Real.sqrt ((1/2 : ℝ) * (1 - 1/2) / 10000) = 0.005 := by
  constructor <;> apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 <;> norm_num

/-- Even after positive selection, an interior offspring frequency permits
a sample with zero carriers. This is a possibility, not a likely outcome. -/
theorem loss_possible_after_selection (N : ℕ) (p : Set.Icc (0 : ℝ) 1) (interior : p.val < 1) :
    0 < (binomial N p).real {0} := by
  rw [binomial_real_zero]
  exact pow_pos (sub_pos.mpr interior) _

/-- Apply the two Chapter 9 population models in sequence. A positive
selection coefficient raises the expected frequency, yet zero sampled carriers
has positive probability for every positive finite sample size. -/
theorem beneficial_variant_can_decline (p s : ℝ) (present : 0 < p) (polymorphic : p < 1)
    (beneficial : 0 < s) (N : ℕ) (sampled : 0 < N) :
    ∃ next : Set.Icc (0 : ℝ) 1, next.val = p * (1 + s) / (1 + s * p) ∧
      p < next.val ∧ 0 < (binomial N next).real {0} ∧ (0 : ℝ) / N < p := by
  have den : 0 < 1 + s * p := by positivity
  let x := p * (1 + s) / (1 + s * p)
  have rises : p < x := by
    apply sub_pos.mp
    rw [show x - p = _ from (haploid_selection p s den).2]
    exact div_pos (mul_pos (mul_pos beneficial present) (sub_pos.mpr polymorphic)) den
  have interior : x < 1 := by
    apply (div_lt_iff₀ den).2
    linarith
  refine ⟨⟨x, (present.trans rises).le, interior.le⟩, rfl, rises,
    loss_possible_after_selection _ _ interior, ?_⟩
  exact (div_lt_iff₀ (by exact_mod_cast sampled : (0 : ℝ) < N)).2 (by positivity)

private theorem conditional_survival_mul {E S : Set Ω} (meas : MeasurableSet E) :
    (P[S | E]).toReal * P.real E = P.real (S ∩ E) := by
  simpa only [ENNReal.toReal_mul, ← measureReal_def, Set.inter_comm E S] using
    congrArg ENNReal.toReal (cond_mul_eq_inter meas S P)

/-- Chapter 9, display 3. Only survival among exact copies enters the first
moment. A null exact-copy event contributes zero for every survival law. -/
theorem surviving_exact_expectation_conditional {R L : ℕ} (q d : ℝ)
    (correct : Fin R → Fin L → Set Ω)
    (survives : Fin R → Set Ω) (meas : ∀ j i, MeasurableSet (correct j i))
    (measSurv : ∀ j, MeasurableSet (survives j))
    (sitesIndependent : ∀ j, iIndepSet (correct j) P)
    (fidelity : ∀ j i, P.real (correct j i) = q)
    (survivalGivenExact : ∀ j, P.real (⋂ i, correct j i) ≠ 0 →
      (P[survives j | ⋂ i, correct j i]).toReal = 1 - d) :
    (∫ ω, ∑ j, ((survives j) ∩ (⋂ i, correct j i)).indicator (1 : Ω → ℝ) ω ∂P)
      = R * (1 - d) * q ^ L := by
  classical
  have hm j := (measSurv j).inter (MeasurableSet.iInter (meas j))
  rw [integral_finsetSum (f := fun j => (survives j ∩ ⋂ i, correct j i).indicator (1 : Ω → ℝ))
    Finset.univ (fun j _ => (integrable_const (1 : ℝ)).indicator (hm j))]
  have each (j) : P.real (survives j ∩ ⋂ i, correct j i) = (1 - d) * q ^ L := by
    have mass := exact_sites _ _ (sitesIndependent j) (fidelity j)
    rw [← conditional_survival_mul (MeasurableSet.iInter (meas j)), ← mass]
    by_cases zero : P.real (⋂ i, correct j i) = 0
    · simp [zero]
    · rw [survivalGivenExact j zero]
  simp_rw [integral_indicator_one (hm _), each]
  simp [mul_assoc]

/-- The marginal survival rate supplies the conditional rate when survival
and exactness are independent within each offspring. -/
theorem surviving_exact_expectation {R L : ℕ} (q d : ℝ) (correct : Fin R → Fin L → Set Ω)
    (survives : Fin R → Set Ω) (meas : ∀ j i, MeasurableSet (correct j i))
    (measSurv : ∀ j, MeasurableSet (survives j))
    (sitesIndependent : ∀ j, iIndepSet (correct j) P)
    (fidelity : ∀ j i, P.real (correct j i) = q)
    (survivalRate : ∀ j, P.real (survives j) = 1 - d)
    (survivalUnbiased : ∀ j, IndepSet (survives j) (⋂ i, correct j i) P) :
    (∫ ω, ∑ j, ((survives j) ∩ (⋂ i, correct j i)).indicator (1 : Ω → ℝ) ω ∂P)
      = R * (1 - d) * q ^ L := by
  apply surviving_exact_expectation_conditional q d correct survives meas measSurv sitesIndependent fidelity
  intro j positiveMass
  rw [← survivalRate j]
  apply mul_right_cancel₀ positiveMass
  rw [conditional_survival_mul (MeasurableSet.iInter (meas j))]
  simp only [measureReal_def, (survivalUnbiased j).measure_inter_eq_mul, ENNReal.toReal_mul]

open Filter Topology in
theorem eventual_exact_output_below_replacement (R : ℕ) (d : ℝ) {q : ℝ}
    (nonnegative : 0 ≤ q) (imperfect : q < 1) :
    ∀ᶠ L : ℕ in atTop, R * (1 - d) * q ^ L < 1 := by
  have limit : Tendsto (fun L : ℕ => R * (1 - d) * q ^ L) atTop (𝓝 0) := by
    simpa using (DynamicalSystemsAndControl.tendsto_reliability_zero nonnegative imperfect).const_mul
      ((R : ℝ) * (1 - d))
  exact limit.eventually_lt_const zero_lt_one

/-- Equal marginal probabilities allow incompatible joint behavior. With one
fair binary trial, correctness and survival can each have probability one half
and never occur together. -/
theorem marginal_survival_counterexample :
    ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P) (exactCopy survives : Set ℕ),
      P.real exactCopy = 1 / 2 ∧ P.real survives = 1 / 2 ∧
      P.real (exactCopy ∩ survives) = 0 := by
  let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨binomial 1 half, inferInstance, {1}, {0}, ?_, ?_, ?_⟩
  · rw [binomial_real_self]
    simp [half]
  · rw [binomial_real_zero]
    norm_num [half]
  · have disj : ({1} : Set ℕ) ∩ {0} = ∅ := by
      ext n
      simp
    rw [disj]
    simp

/-- A one-generation mean above one is compatible with immediate extinction. -/
theorem above_replacement_with_extinction_risk :
    ∃ (P : Measure ℕ) (_ : IsProbabilityMeasure P),
      (∫ n, (n : ℝ) ∂P) = 3 / 2 ∧ P.real {0} = 1 / 4 := by
  let loss : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
  refine ⟨bernoulliMeasure 0 2 loss, inferInstance, ?_, ?_⟩
  · rw [integral_bernoulliMeasure]
    norm_num [loss]
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem loss (measurableSet_singleton 0)
      (by simp) (by simp)

theorem exact_copy_examples :
    (0.6585 : ℚ) < 2 * (1 - 0.1) * 0.99 ^ 100 ∧
    2 * (1 - 0.1 : ℚ) * 0.99 ^ 100 < 0.6595 ∧
    (1.6285 : ℚ) < 2 * (1 - 0.1) * 0.999 ^ 100 ∧
    2 * (1 - 0.1 : ℚ) * 0.999 ^ 100 < 1.6295 := by norm_num

end Quantitative

namespace Origins

inductive Subsystem where
  | energy | metabolism | heredity | translation | sustainedEvolution
  deriving DecidableEq

/-- Each edge names one required handoff in this illustrative target.
A history may include successive environments and shared catalysts. -/
inductive Handoff : Subsystem → Subsystem → Prop where
  | drives : Handoff .energy .metabolism
  | supplies : Handoff .metabolism .heredity
  | templates : Handoff .heredity .translation
  | affectsPropagation : Handoff .translation .sustainedEvolution
  | transmits : Handoff .heredity .sustainedEvolution

structure Scenario (Run : Type) where
  assisted : Run → Bool
  operates : Run → Subsystem → Prop
  transfers : Run → Subsystem → Subsystem → Prop
  evolvesWithHeredity : ∀ r, operates r .sustainedEvolution →
    operates r .heredity ∧ transfers r .heredity .sustainedEvolution

def Scenario.Coupled {R} (s : Scenario R) (r : R) : Prop :=
  (∀ part, s.operates r part) ∧ (∀ a b, Handoff a b → s.transfers r a b)

def Scenario.Autonomous {R} (s : Scenario R) : Prop :=
  ∃ r, s.assisted r = false ∧ s.Coupled r

inductive Run where
  | isolated (part : Subsystem)
  | engineered
  | basin

/-- Each isolated assay exhibits the named activity and its required heredity, if any. -/
private def activity : Run → Subsystem → Prop
  | .isolated part, target => part = target ∨ (part = .sustainedEvolution ∧ target = .heredity)
  | _, _ => True

/-- Per lineage and generation, a translation product supplies a fixed number
of copying slots. Each attempt consumes resources. The deterministic fidelity
rule retains the indicated fraction of attempts, rounded down to whole copies. -/
structure PropagationBudget where
  slots : ℕ
  resource : ℕ
  cost : ℕ
  faithfulUnits : ℕ
  scale : ℕ
  cost_pos : 0 < cost
  scale_pos : 0 < scale
  fidelity_le : faithfulUnits ≤ scale

namespace PropagationBudget

def attempts (b : PropagationBudget) : ℕ := min b.slots (b.resource / b.cost)

def faithfulCopies (b : PropagationBudget) : ℕ := b.attempts * b.faithfulUnits / b.scale

/-- Paying for each attempt leaves exactly the unused resources. Faithful and
discarded copies partition the attempts made with the translation product. -/
theorem conservation (b : PropagationBudget) :
    b.attempts * b.cost + (b.resource - b.attempts * b.cost) = b.resource ∧
    b.faithfulCopies + (b.attempts - b.faithfulCopies) = b.attempts := by
  have funded : b.attempts * b.cost ≤ b.resource :=
    (Nat.le_div_iff_mul_le b.cost_pos).mp (min_le_right _ _)
  have counted : b.faithfulCopies ≤ b.attempts := by
    apply Nat.div_le_of_le_mul
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left b.attempts b.fidelity_le
  exact ⟨Nat.add_sub_of_le funded, Nat.add_sub_of_le counted⟩

/-- Only faithful descendants inherit the product's copying capacity. Each
receives the same resource budget next generation. The initial lineage is one. -/
def descendants (b : PropagationBudget) : ℕ → ℕ
  | 0 => 1
  | n + 1 => b.descendants n * b.faithfulCopies

private theorem descendants_positive_iff_output (b : PropagationBudget) :
    (∀ n, 0 < b.descendants n) ↔ b.scale ≤ b.attempts * b.faithfulUnits := by
  have first : (∀ n, 0 < b.descendants n) ↔ 1 ≤ b.faithfulCopies := by
    constructor
    · intro h
      exact Nat.succ_le_of_lt (by simpa [descendants] using h 1 : 0 < b.faithfulCopies)
    · intro copies n
      induction n with
      | zero => exact Nat.zero_lt_one
      | succ n ih => exact Nat.mul_pos ih copies
  rw [first, faithfulCopies, Nat.le_div_iff_mul_le b.scale_pos, one_mul]

/-- Perpetuation requires enough faithful output from both the translated slots
and the affordable attempts. Either shortage already empties the first cohort. -/
theorem descendants_positive_iff (b : PropagationBudget) :
    (∀ n, 0 < b.descendants n) ↔
      b.scale ≤ b.slots * b.faithfulUnits ∧
      b.scale ≤ (b.resource / b.cost) * b.faithfulUnits := by
  rw [descendants_positive_iff_output]
  by_cases bottleneck : b.slots ≤ b.resource / b.cost
  · rw [attempts, min_eq_left bottleneck]
    exact ⟨fun h => ⟨h, h.trans (Nat.mul_le_mul_right _ bottleneck)⟩, And.left⟩
  · have fuel := le_of_lt (lt_of_not_ge bottleneck)
    rw [attempts, min_eq_right fuel]
    exact ⟨fun h => ⟨h.trans (Nat.mul_le_mul_right _ fuel), h⟩, And.right⟩

end PropagationBudget

private def transfer (b : PropagationBudget) : Run → Subsystem → Subsystem → Prop
  | .isolated part, a, b => part = .sustainedEvolution ∧ a = .heredity ∧ b = .sustainedEvolution
  | .engineered, _, _ => True
  | .basin, .translation, .sustainedEvolution => ∀ n, 0 < b.descendants n
  | .basin, _, _ => True

/-- In the basin, transfer of the translation product's effect requires an
inheriting lineage at every census. The assays keep their original activity. -/
def basinScenario (b : PropagationBudget) : Scenario Run where
  assisted
    | .engineered => true
    | _ => false
  operates := activity
  transfers := transfer b
  evolvesWithHeredity := by
    intro r evolves
    cases r with
    | isolated p => cases p <;> simp_all [activity, transfer]
    | engineered | basin => exact ⟨trivial, trivial⟩

/-- A handoff succeeds exactly when some batch fits both the translated slots
and the resource supply and yields at least one faithful copy. -/
theorem basin_handoff_iff_feasible_batch (b : PropagationBudget) :
    (basinScenario b).transfers .basin .translation .sustainedEvolution ↔
      ∃ batch, batch ≤ b.slots ∧ batch * b.cost ≤ b.resource ∧
        b.scale ≤ batch * b.faithfulUnits := by
  change (∀ n, 0 < b.descendants n) ↔ _
  rw [PropagationBudget.descendants_positive_iff_output]
  constructor
  · intro faithful
    exact ⟨b.attempts, min_le_left _ _, Nat.le.intro b.conservation.1, faithful⟩
  · rintro ⟨batch, slots, fuel, faithful⟩
    have fits : batch ≤ b.attempts := le_min slots ((Nat.le_div_iff_mul_le b.cost_pos).mpr fuel)
    exact faithful.trans (Nat.mul_le_mul_right _ fits)

/-- Only the basin can supply every required edge without assistance. -/
theorem basin_autonomous_iff_handoff (b : PropagationBudget) :
    (basinScenario b).Autonomous ↔
      (basinScenario b).transfers .basin .translation .sustainedEvolution := by
  constructor
  · rintro ⟨r, unaided, _, links⟩
    cases r with
    | isolated _ => exact Subsystem.noConfusion (links _ _ .drives).2.1
    | engineered => contradiction
    | basin => exact links _ _ .affectsPropagation
  · refine fun handoff => ⟨.basin, rfl, fun _ => trivial, ?_⟩
    intro a c edge
    cases edge <;> first | exact handoff | trivial

theorem basin_autonomous_iff_thresholds (b : PropagationBudget) :
    (basinScenario b).Autonomous ↔
      b.scale ≤ b.slots * b.faithfulUnits ∧
      b.scale ≤ (b.resource / b.cost) * b.faithfulUnits :=
  (basin_autonomous_iff_handoff b).trans b.descendants_positive_iff

/-- With two translated slots, each costing two units, fidelity of one half
replaces the founder on four resource units. Three units support just one
attempt, which leaves no faithful copy under the same fidelity rule. -/
theorem basin_resource_boundary :
    let b : PropagationBudget := ⟨2, 4, 2, 2, 4, by decide, by decide, by decide⟩
    (basinScenario b).Autonomous ∧ ¬ (basinScenario { b with resource := 3 }).Autonomous := by
  dsimp only
  rw [basin_autonomous_iff_thresholds, basin_autonomous_iff_thresholds]
  decide

private def comparisonBudget (inheritedBenefit : Bool) : PropagationBudget where
  slots := 2
  resource := 8
  cost := 2
  faithfulUnits := if inheritedBenefit then 2 else 1
  scale := 4
  cost_pos := by decide
  scale_pos := by decide
  fidelity_le := by cases inheritedBenefit <;> decide

/-- The Boolean comparison selects two illustrative fidelity fractions for the
same resource supply and translation capacity. Transfer follows from the census. -/
def comparison (inheritedBenefit : Bool) : Scenario Run :=
  basinScenario (comparisonBudget inheritedBenefit)

theorem comparison_handoff_iff (inheritedBenefit : Bool) :
    (comparison inheritedBenefit).transfers .basin .translation .sustainedEvolution ↔
      inheritedBenefit = true := by
  change (∀ n, 0 < (comparisonBudget inheritedBenefit).descendants n) ↔ _
  rw [PropagationBudget.descendants_positive_iff]
  cases inheritedBenefit <;> decide

/-- The isolated evolution assay exercises heredity and transmits its effect.
It supplies no evidence for a transfer from translation. -/
theorem isolated_evolution_profile (inheritedBenefit : Bool) :
    let s := comparison inheritedBenefit
    let r := Run.isolated .sustainedEvolution
    (∀ p, s.operates r p ↔ p = .sustainedEvolution ∨ p = .heredity) ∧
      (∀ a b, s.transfers r a b ↔ a = .heredity ∧ b = .sustainedEvolution) := by
  constructor
  · intro p
    simp [comparison, basinScenario, activity, eq_comm]
  · intro a b
    exact ⟨And.right, fun edge => ⟨rfl, edge⟩⟩

theorem separate_pathways_and_assisted_coupling_insufficient :
    (∀ part, ∃ r, (comparison false).assisted r = false ∧ (comparison false).operates r part) ∧
    (∃ r, (comparison false).assisted r = true ∧ (comparison false).Coupled r) ∧
    (∀ part, (comparison false).operates .basin part) ∧
    ¬ (comparison false).Autonomous := by
  refine ⟨fun part => ⟨.isolated part, rfl, Or.inl rfl⟩,
    ⟨.engineered, rfl, fun _ => trivial, fun _ _ _ => trivial⟩, fun _ => trivial, ?_⟩
  intro h
  exact (by decide : ¬ 4 ≤ 2 * 1) ((basin_autonomous_iff_thresholds _).mp h).1

/-- The same isolated and assisted results also permit an integrated basin.
The absence of a deduction of integration gives no deduction of impossibility. -/
theorem compatible_integrated_origin :
    (∀ r p, (comparison true).operates r p ↔ (comparison false).operates r p) ∧
    (comparison true).Autonomous := by
  exact ⟨fun _ _ => Iff.rfl, (basin_autonomous_iff_thresholds _).mpr (by decide)⟩

/-- The two scenarios match on assistance, activity, and every transfer
except the effect of the translation product on propagation in the basin. -/
theorem basin_handoff_controls_autonomy :
    (∀ r, (comparison false).assisted r = (comparison true).assisted r) ∧
    (∀ r p, (comparison false).operates r p ↔ (comparison true).operates r p) ∧
    (∀ r a b, ¬ (r = .basin ∧ a = .translation ∧ b = .sustainedEvolution) →
      ((comparison false).transfers r a b ↔ (comparison true).transfers r a b)) ∧
    ¬ (comparison false).transfers .basin .translation .sustainedEvolution ∧
    (comparison true).transfers .basin .translation .sustainedEvolution ∧
    ¬ (comparison false).Autonomous ∧ (comparison true).Autonomous := by
  have fails := separate_pathways_and_assisted_coupling_insufficient.2.2.2
  have succeeds := compatible_integrated_origin.2
  refine ⟨fun _ => rfl, fun _ _ => Iff.rfl, ?_,
    fun h => Bool.false_ne_true ((comparison_handoff_iff false).mp h),
    (comparison_handoff_iff true).mpr rfl, fails, succeeds⟩
  intro r a b other
  cases r with
  | isolated | engineered => rfl
  | basin => cases a <;> cases b <;> first | rfl | exact (other ⟨rfl, rfl, rfl⟩).elim

end Origins

namespace Pedigree

open CausalGraphsAndProvenance (PedigreeGraph RankedDAG)

/-- Four founders, their two children, and two siblings in the present cohort. -/
inductive Person where
  | founder (family homologSource : Bool)
  | middle (family : Bool)
  | present (sibling : Bool)
  deriving DecidableEq

/-- An enumeration makes the closed population and its cardinality explicit. -/
private def personIndex : Person ≃ ((Bool × Bool) ⊕ (Bool ⊕ Bool)) where
  toFun
    | .founder f s => .inl (f, s)
    | .middle f => .inr (.inl f)
    | .present s => .inr (.inr s)
  invFun
    | .inl (f, s) => .founder f s
    | .inr (.inl f) => .middle f
    | .inr (.inr s) => .present s
  left_inv p := by cases p <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | (_ | _) <;> rfl

instance : Fintype Person := Fintype.ofEquiv _ personIndex.symm

theorem pedigree_size : Fintype.card Person = 8 := by
  rw [Fintype.card_congr personIndex]
  decide

def generation : Person → ℕ
  | .founder _ _ => 0
  | .middle _ => 1
  | .present _ => 2

/-- A slot is a parental side. Founders have no parents inside this graph. -/
def parent : Person → Bool → Option Person
  | .founder _ _, _ => none
  | .middle f, side => some (.founder f side)
  | .present _, side => some (.middle side)

def Edge (a b : Person) : Prop := ∃ side, parent b side = some a
abbrev Ancestor := Relation.TransGen Edge

theorem distinct_parents (p : Person) (nonfounder : 0 < generation p) :
    ∃ a b, parent p false = some a ∧ parent p true = some b ∧ a ≠ b := by
  cases p with
  | founder _ _ => cases nonfounder
  | middle f => exact ⟨_, _, rfl, rfl, by simp⟩
  | present s => exact ⟨_, _, rfl, rfl, by simp⟩

theorem edge_increases_generation {a b : Person} (h : Edge a b) :
    generation a < generation b := by
  obtain ⟨side, hp⟩ := h
  cases b <;> simp [parent] at hp <;> subst a <;> decide +revert

def pedigreeDAG : RankedDAG Person where
  edges := Edge
  rank := generation
  rank_lt _ _ := edge_increases_generation

theorem ancestor_older {a b : Person} (path : Ancestor a b) :
    generation a < generation b := pedigreeDAG.rank_lt_of_path path

theorem acyclic (p : Person) : ¬ Ancestor p p :=
  pedigreeDAG.acyclic p

/-- The complete model genome is one diploid chromosome pair. A chromosome
has two blocks. Each block records its founder, founder homolog and position. -/
structure Block where
  owner : Person
  homolog : Bool
  position : Bool
  deriving DecidableEq

abbrev Genome := Bool → Bool → Block

/-- For each child homolog and position, the segregation map selects the
homolog copied from the corresponding parent. A switch is a crossover. -/
def inheritGenome (parentGenomes : Bool → Genome) (segregation : Bool → Bool → Bool) : Genome :=
  fun side pos => parentGenomes side (segregation side pos) pos

def founderGenome (f s : Bool) : Genome :=
  fun h pos => ⟨.founder f s, h, pos⟩

def middleGenome (f : Bool) : Genome :=
  inheritGenome (founderGenome f) (fun _ pos => pos)

def presentGenome (s : Bool) : Genome :=
  inheritGenome middleGenome (fun _ pos => if s then pos else true)

def genome : Person → Genome
  | .founder f s => founderGenome f s
  | .middle f => middleGenome f
  | .present s => presentGenome s

/-- Every transmitted block is at its parental position on one of the two
homologs of the actual graph parent. Provenance cannot be fabricated. -/
theorem transmission_follows_pedigree {child par : Person} {side : Bool}
    (edge : parent child side = some par) (pos : Bool) :
    ∃ h, genome child side pos = genome par h pos := by
  cases child with
  | founder _ _ => contradiction
  | middle f =>
    cases edge
    exact ⟨pos, rfl⟩
  | present s =>
    cases edge
    exact ⟨if s then pos else true, rfl⟩

/-- Copy ancestry follows the selected homolog at a fixed block position. -/
def selectedHomolog : Person → Bool → Bool
  | .founder _ _, pos => pos
  | .middle _, pos => pos
  | .present s, pos => if s then pos else true

abbrev Cohort (n : ℕ) := {p : Person // generation p = n}

private def cohortParent {n : ℕ} (x : Cohort (n + 1)) (side : Bool) : Cohort n :=
  match x with
  | ⟨.founder _ _, h⟩ => nomatch h
  | ⟨.middle f, h⟩ => ⟨.founder f side, Nat.succ.inj h⟩
  | ⟨.present _, h⟩ => ⟨.middle side, Nat.succ.inj h⟩

def cohortPedigree : PedigreeGraph Cohort Bool where
  parent := cohortParent
  distinct := by
    rintro n ⟨p, date⟩ i j eq
    cases p with
    | founder _ _ => cases date
    | middle f => exact (Person.founder.inj (congrArg Subtype.val eq)).2
    | present s => exact Person.middle.inj (congrArg Subtype.val eq)
  homolog x _ pos := selectedHomolog x.val pos

private def cohortStage (p : Person) : Σ n, Cohort n := ⟨generation p, p, rfl⟩

private theorem forget_parent_edge {x y : Σ n, Cohort n} (h : cohortPedigree.ParentEdge x y) :
    Edge x.2.val y.2.val := by
  obtain ⟨⟨p, date⟩, side⟩ := h
  refine ⟨side, ?_⟩
  cases p with
  | founder _ _ => cases date
  | middle | present => rfl

/-- Indexing the eight people by generation preserves and reflects parenthood. -/
theorem cohort_parent_edge_iff (a b : Person) :
    cohortPedigree.ParentEdge (cohortStage a) (cohortStage b) ↔ Edge a b := by
  refine ⟨forget_parent_edge, ?_⟩
  rintro ⟨side, edge⟩
  cases b with
  | founder _ _ => contradiction
  | middle f =>
    cases edge
    exact .ofParent (P := cohortPedigree) (n := 0) ⟨.middle f, rfl⟩ side
  | present s =>
    cases edge
    exact .ofParent (P := cohortPedigree) (n := 1) ⟨.present s, rfl⟩ side

def CopyEdge (pos : Bool) (a b : Person × Bool) : Prop :=
  parent b.1 b.2 = some a.1 ∧ a.2 = selectedHomolog b.1 pos

theorem copy_edge_preserves_block {pos : Bool} {a b : Person × Bool} (h : CopyEdge pos a b) :
    genome a.1 a.2 pos = genome b.1 b.2 pos := by
  obtain ⟨par, homolog⟩ := a
  obtain ⟨child, side⟩ := b
  obtain ⟨hp, hh⟩ := h
  change homolog = selectedHomolog child pos at hh
  subst homolog
  cases child <;> simp [parent] at hp <;> subst par <;> rfl

theorem copy_path_preserves_block {pos : Bool} {a b : Person × Bool}
    (path : Relation.TransGen (CopyEdge pos) a b) : genome a.1 a.2 pos = genome b.1 b.2 pos := by
  induction path with
  | single h => exact copy_edge_preserves_block h
  | tail _ h ih => exact ih.trans (copy_edge_preserves_block h)

def GeneticContributor (a d : Person) : Prop :=
  ∃ pos ah dh, Relation.TransGen (CopyEdge pos) (a, ah) (d, dh)

/-- A selected homolog follows the very same parental side in the indexed copy graph. -/
private theorem index_copy_edge {pos : Bool} {a b : Person × Bool} (h : CopyEdge pos a b) :
    cohortPedigree.CopyEdge pos (cohortStage a.1, a.2) (cohortStage b.1, b.2) := by
  rcases a with ⟨par, homolog⟩
  rcases b with ⟨child, side⟩
  obtain ⟨edge, rfl⟩ := h
  cases child with
  | founder _ _ => contradiction
  | middle f =>
    cases edge
    exact .inherited (P := cohortPedigree) (n := 0) ⟨.middle f, rfl⟩ side
  | present s =>
    cases edge
    exact .inherited (P := cohortPedigree) (n := 1) ⟨.present s, rfl⟩ side

theorem geneticContributor_is_ancestor {a d : Person} (contributes : GeneticContributor a d) :
    Ancestor a d := by
  obtain ⟨pos, ah, dh, path⟩ := contributes
  have copies := Relation.TransGen.lift (fun x : Person × Bool => (cohortStage x.1, x.2))
    (fun _ _ => index_copy_edge (pos := pos)) _ _ path
  exact Relation.TransGen.lift (fun x : Σ n, Cohort n => x.2.val)
    (fun _ _ => forget_parent_edge) _ _ (cohortPedigree.parentPath_of_copyPath copies)

/-- Each direct parent contributes at both positions of this nonempty panel. -/
theorem direct_parent_all_loci {n : ℕ} (child : Cohort (n + 1)) (side : Bool) :
    cohortPedigree.inheritedBlocks 1 child (cohortPedigree.parent child side) = Finset.univ :=
  cohortPedigree.directParent_inheritedBlocks_eq_univ child side

theorem direct_parent_contributes {child par : Person} {side : Bool}
    (edge : parent child side = some par) : GeneticContributor par child :=
  ⟨false, selectedHomolog child false, side, .single ⟨edge, rfl⟩⟩

def target := Person.founder false false

/-- The founder occupies a genealogical slot for each present sibling. Its
tracked blocks reach one named sibling, with a crossover, and skip the other. -/
theorem universal_ancestor_zero_genetic_material :
    (∀ sibling, Ancestor target (.present sibling)) ∧
    ¬ GeneticContributor target (.present false) ∧
    GeneticContributor target (.present true) ∧
    (genome (.present true) false false).owner ≠ (genome (.present true) false true).owner := by
  constructor
  · intro sibling
    exact (Relation.TransGen.single (b := Person.middle false) (show Edge target _ from
      ⟨false, rfl⟩)).tail ⟨false, rfl⟩
  · refine ⟨?_, ?_, by decide⟩
    · rintro ⟨pos, ah, dh, path⟩
      have h := congrArg Block.owner (copy_path_preserves_block path)
      change Person.founder false false = Person.founder dh true at h
      cases h
    · exact ⟨false, false, false,
        (Relation.TransGen.single (show CopyEdge false (target, false) (.middle false, false)
          from ⟨rfl, rfl⟩)).tail ⟨rfl, rfl⟩⟩

/-- Tracing both homologs on the two-locus panel identifies precisely which
of the founder's loci each sibling received in the eight-person pedigree. -/
theorem sibling_inherited_blocks (sibling : Bool) :
    cohortPedigree.inheritedBlocks (n := 0) 2 ⟨.present sibling, rfl⟩ ⟨target, rfl⟩ =
      (if sibling then {false} else ∅) := by
  cases sibling <;> decide

/-- A phenotype model for Chapter 9. At one locus the two inherited copies
contribute units of reserve according to the same trait law in both histories. -/
def injuredOffspring (bearer : ℕ) (trait : Block → ℕ) (inherited : Genome) : Turnover.History :=
  let reserve := trait (inherited false false) + trait (inherited true false)
  let birth : Turnover.History := ⟨bearer, { Turnover.baseline.initial with repairReserve := reserve }, []⟩
  birth.extend .injure

/-- Assign a functional allele to the target founder at the tracked locus.
Two possible segregations from the same parents give the same injury different
recovery prospects. The bearer identifiers may agree or differ across histories. -/
theorem alternative_inheritance_changes_recovery (firstBearer secondBearer : ℕ) :
    let trait := fun b : Block => if b.owner = target then 1 else 0
    let a := injuredOffspring firstBearer trait (presentGenome true)
    let b := injuredOffspring secondBearer trait (presentGenome false)
    a.now.viable ∧ b.now.viable ∧ a.now.mobile = false ∧ b.now.mobile = false ∧
      a.now.repairReserve = 1 ∧ b.now.repairReserve = 0 ∧
      Turnover.Continues a (a.extend .attemptRepair) ∧ (a.extend .attemptRepair).now.mobile = true ∧
      (∀ c, Turnover.Continues b c → c.now.mobile = false) ∧
      ¬ Turnover.Continues b (a.extend .attemptRepair) := by
  intro trait a b
  have liveA : a.now.viable := by change Turnover.baseline.now.viable; decide
  have liveB : b.now.viable := by change Turnover.baseline.now.viable; decide
  have stays (c : Turnover.History) (h : Turnover.Continues b c) : c.now.mobile = false :=
    (Turnover.exhausted_impairment_persists h rfl rfl).1
  have moves : (a.extend .attemptRepair).now.mobile = true := rfl
  exact ⟨liveA, liveB, rfl, rfl, rfl, rfl, (Turnover.Continues.start a liveA).step _ trivial,
    moves, stays, fun h => Bool.false_ne_true ((stays _ h).symm.trans moves)⟩

/-- In the shared four-person-per-generation example, fix a particular
descendant. A universal ancestor can supply it zero loci on the nonempty
panel precisely from depth two onward. -/
theorem zero_blocks_for_descendant_iff (g : ℕ) (child : Bool × Bool) :
    let P := PedigreeGraph.fourPerson Bool
    (P.UniversalAncestor (n := 0) g (false, false) ∧
      P.inheritedBlocks (n := 0) g child (false, false) = ∅) ↔ 2 ≤ g := by
  intro P
  constructor
  · rintro ⟨every, zero⟩
    obtain ⟨slot, hit⟩ := every.2 child
    exact P.two_le_of_slot_zero_blocks child slot (hit ▸ zero)
  · intro depth
    obtain ⟨every, absent⟩ := PedigreeGraph.universalAncestor_zero_blocks Bool g depth
    exact ⟨every, absent child⟩

/-- Slots are binary paths, whether or not the people at their ends repeat. -/
abbrev Slot (g : ℕ) := Fin g → Bool

theorem slot_count (g : ℕ) : Fintype.card (Slot g) = 2 ^ g :=
  PedigreeGraph.card_slots g

theorem pedigree_collapse {g : ℕ} (occupant : Slot g → Person)
    (repeatSlot : ¬ Function.Injective occupant) :
    (Finset.univ.image occupant).card < 2 ^ g := by
  rw [← slot_count, ← Finset.card_univ]
  apply lt_of_le_of_ne Finset.card_image_le
  intro eq
  exact repeatSlot (Set.injOn_univ.mp (by simpa using Finset.card_image_iff.mp eq))

/-- Along one path under fair segregation, each meiosis halves expected
autosomal share. This recurrence is about an expectation. -/
theorem fair_path_share (share : ℕ → ℝ) (founder : share 0 = 1)
    (fair : ∀ g, share (g + 1) = share g / 2) (g : ℕ) :
    share g = (1 / 2 : ℝ) ^ g :=
  DynamicalSystemsAndControl.prefix_eq_pow g founder (fun i _ => by rw [fair, mul_one_div])

/-- For a uniform draw of a parental slot, count the slots leading to this
ancestor in the actual pedigree. A single occupied slot has mass 2⁻ᵍ. -/
theorem fair_share_of_unique_ancestor_slot {n g : ℕ} (child : Cohort (n + g))
    (ancestor : Cohort n) (oneSlot : ∃! s, cohortPedigree.ancestorAt g child s = ancestor) :
    (cohortPedigree.slotsOf g child ancestor).dens = ((2 : ℚ≥0) ^ g)⁻¹ :=
  cohortPedigree.uniformShare_of_unique_slot g child ancestor oneSlot

/-- The allele values at a single ordinary autosomal locus in a sole diploid
founding pair come from four copy slots, even if some alleles coincide. -/
theorem founding_pair_locus_bound {α : Type*} [DecidableEq α] (allele : Bool × Bool → α) :
    (Finset.univ.image allele).card ≤ 4 := by
  calc
    _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_image_le
    _ = 4 := by decide

/-- If the whole founding cohort consists of two individuals and the allele
at this locus is copied unchanged at each meiosis, every later sample draws
its allele values from the four original copies. -/
theorem founding_pair_bound_after_transmission {Pop : ℕ → Type*} {Locus α : Type*}
    [DecidableEq α] (P : PedigreeGraph Pop Locus) (founders : Bool ≃ Pop 0)
    (locus : Locus) (allele : (n : ℕ) → Pop n → Bool → α)
    (copied : ∀ n (x : Pop (n + 1)) side, allele (n + 1) x side =
      allele n (P.parent x side) (P.homolog x side locus))
    (g : ℕ) (sample : Finset (Pop g × Bool)) :
    (sample.image (fun h => allele g h.1 h.2)).card ≤ 4 := by
  let initial (h : Bool × Bool) := allele 0 (founders h.1) h.2
  have traced (n : ℕ) (x : Pop n) (side : Bool) : allele n x side ∈ Finset.univ.image initial := by
    induction n generalizing side with
    | zero =>
      exact Finset.mem_image.mpr ⟨(founders.symm x, side), Finset.mem_univ _, by simp [initial]⟩
    | succ n ih =>
      rw [copied]
      exact ih _ _
  exact (Finset.card_le_card (Finset.image_subset_iff.mpr (fun h _ => traced g h.1 h.2))).trans
    (founding_pair_locus_bound initial)

/-- Interpretations add a functional phenotype, divine image-bearing, and
appointment as a covenantal head. The pedigree itself fixes none of these. -/
structure Interpretation where
  capacity : Person → Bool
  image : Person → Bool
  appointed : Person → Bool

/-- In the bare pedigree language all sixteen profiles occur across expansions.
Even after descent is fixed, the three additional judgments can vary freely.
A theological bridge can restrict these interpretations. -/
theorem descent_capacity_image_appointment_distinct (d c i a : Bool) :
    ∃ w : Interpretation, ∃ p : Person,
      (Ancestor target p ↔ d = true) ∧ w.capacity p = c ∧ w.image p = i ∧ w.appointed p = a := by
  let w : Interpretation := ⟨fun _ => c, fun _ => i, fun _ => a⟩
  cases d with
  | false =>
    exact ⟨w, target, ⟨fun h => (acyclic target h).elim, fun h => by cases h⟩, rfl, rfl, rfl⟩
  | true =>
    exact ⟨w, .present false, ⟨fun _ => rfl,
      fun _ => universal_ancestor_zero_genetic_material.1 false⟩, rfl, rfl, rfl⟩

/-- A more restricted comparison retains full standing for every subject and
appoints one head in each expansion. The biology and standing agree even at
the universal ancestor whose appointment differs between the two expansions. -/
theorem appointment_underdetermined_with_full_standing :
    ∃ u v : Interpretation,
      (∀ p, u.capacity p = v.capacity p ∧ u.image p = true ∧ v.image p = true) ∧
      (∃! p, u.appointed p = true) ∧ (∃! p, v.appointed p = true) ∧
      u.appointed target = true ∧ v.appointed target = false := by
  let w (head : Person) : Interpretation :=
    ⟨fun p => decide (generation p = 2), fun _ => true, fun p => decide (p = head)⟩
  have uniqueHead (head : Person) : ∃! p, (w head).appointed p = true := by
    exact ⟨head, by simp [w], fun p h => by simpa [w] using h⟩
  exact ⟨w target, w (.middle true), fun _ => ⟨rfl, rfl, rfl⟩,
    uniqueHead _, uniqueHead _, by decide, by decide⟩

end Pedigree

#ddf_audit_axioms

end DDF.BiologyAndOrigins
