import DDF.Kernel.TextLogicBridge
import Lean
import Plausible
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import DDF.Kernel.LogicEngine
import DDF.Kernel.ForwardPremiseCompiler
import DDF.Meta.TarjanAxiomAudit
import DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor
import DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy
import DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery
import DDF.Foundations.ModalAndOntology
import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.WorldviewComparisonEngine
import DDF.Extensions.EschatologicalConvergenceModels

/-!
# Randomized Property, Regression & Mutation Stress Suite (`lake exe ddf_stress`)

While Lean's proof kernel verifies deductive validity, this executable tests the
computable side of the DDF kernel against thousands of randomly generated edge
cases and deliberate bug mutations using the `Plausible` property-testing library.

## What This Suite Runs (Three Layers of Testing)

1. **44 Fixed Regression Checks (41 pure entries in `regressions` plus 3 live IO Tarjan environment checks):**
   Deterministically exercises critical end-to-end kernel paths, including:
   - Two-pass `compileProfileFromReadings` compilation (same-passage conflict
     rejection, copy-discounted Synoptic streams, independent Roman/worship
     streams, Colossians 1 primary flip, and four-way Hinge 4 reading routing).
   - Boundary cases (empty counts, universal Kripke frame, cycle rejection,
     Byzantine witness equivocation, retaliation after recusal).
2. **25 Randomized Plausible Properties (`properties`, 256 trials x 2 seeds):**
   Generates random finite graphs, odds tables, masks, and populations (including
   ties, empty rosters, zero mass, and mixed groups) and verifies that every
   executable evaluator matches its proved mathematical invariant.
3. **8 Deliberate Mutation Counterexamples (`mutations`, per seed):**
   Each mutation deliberately BREAKS a true theorem into a false claim (for
   example, claiming "recusal alone suffices" or "duplicate evidence never
   changes preference") and asserts that the random generator FINDS a concrete
   counterexample. When you see `Detected ... issue: false does not hold` in the
   output, that is a GOOD sign: it means the stress harness caught the planted
   falsehood!
-/
/-- Verify that the executable imports the actual proved Chapter 4 results.
This complements the rational word enumeration and the whole-library audit. -/
private def chapterFourProofs : List Lean.Name :=
  [ ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.canonical_zero_cue_without_shock_enters_corrupt_basin
  , ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.constant_cue_phase_classification
  , ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.threshold_limit_need_not_be_fixed_point
  , ``DDF.FrontierDiscovery.BrokenFormationPipelineAndSelfSealingAttractor.canonical_critical_shock_seals_by_second_step
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.adjacent_curriculum_swap_exact
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.foundation_first_minimizes_signed_excess
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.foundation_last_maximizes_signed_excess
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.unique_curriculum_extremizers
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.curriculum_l1_order_classification
  , ``DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.curriculum_l1_reversal_witness
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.plasticity_decay_trap
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.factory_reset_changes_bearer
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.same_bearer_renewal_converges
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.preserving_repair_exists_iff_mem_image_kernel
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.preserving_repair_solution_affine_space
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.full_preservation_impossible_of_incompatible_target
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.selective_observation_sharp_identified_interval
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.minimax_absolute_error_eq_half_missing_mass
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.telescoping_survival_eq_reciprocal
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.almost_sure_recovery_without_uniform_hazard
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.uniform_hazard_implies_geometric_tail
  , ``DDF.FrontierDiscovery.EdenPlasticityRepairAndRecovery.incomplete_witness_certain_vs_compatible ]

run_cmd do
  let env ← Lean.getEnv
  for name in chapterFourProofs do
    unless (env.find? name).any (fun info => info matches .thmInfo _) do
      throwError "Missing Chapter 4 theorem {name}"

namespace DDF.Stress

open Foundations.ModalAndOntology Foundations.CausalGraphsAndProvenance
open Reality.WorldviewComparisonEngine Reality.JusticeRedressAndFinality
open Reality.InstitutionsPowerAndAccountability
open Extensions.EschatologicalConvergenceModels

/-- Draw the entire bit mask even at size zero. Shrinking removes one set bit. -/
private structure Mask (width : Nat) where
  bits : BitVec width
  deriving Repr

private instance {n} : Plausible.Arbitrary (Mask n) where
  arbitrary := do
    let x ← Plausible.Gen.choose Nat 0 (2 ^ n - 1) (Nat.zero_le _)
    return ⟨BitVec.ofNat n x⟩

private instance {n} : Plausible.Shrinkable (Mask n) where
  shrink m := ((List.range n).filter m.bits.toNat.testBit).map fun i =>
    ⟨BitVec.ofNat n (m.bits.toNat - 2 ^ i)⟩

private def frame (mask : Nat) : KripkeFrame (Fin 2) :=
  ⟨fun w v => mask.testBit (2 * w.val + v.val)⟩

private def boxAt (mask val : Nat) (w : Fin 2) : Bool :=
  let p : Set (Fin 2) := {v | val.testBit v.val = true}
  @decide (w ∈ (frame mask).box p)
    (inferInstanceAs (Decidable (∀ v : Fin 2, mask.testBit (2 * w.val + v.val) →
      val.testBit v.val)))

private def collapses (mask : Nat) : Bool :=
  (List.range 4).all fun val => (List.finRange 2).all fun w =>
    !val.testBit w.val || boxAt mask val w

private def exactBox (mask : Nat) : Bool :=
  (List.range 4).all fun val => (List.finRange 2).all fun w =>
    boxAt mask val w == val.testBit w.val

private def modalCollapse (m : Nat) := collapses m == (!(m.testBit 1) && !(m.testBit 2))
private def modalIdentity (m : Nat) := exactBox m == ((m &&& 15) == 9)

private abbrev OddsSample := Nat × Nat × Nat × Nat

private def oddsVerdict (s : OddsSample) : Bool :=
  let (a, b, c, d) := s
  let prior := ((a + 1 : Nat) : Rat) / (b + 1)
  let factor := ((c + 1 : Nat) : Rat) / (d + 1)
  let odds := prior * factor
  compare odds 1 == compare ((a+1)*(c+1)) ((b+1)*(d+1))

private def oddsMonotone (s : OddsSample) : Bool :=
  let (a, b, c, d) := s
  let prior := ((a + 1 : Nat) : Rat) / (b + 1)
  let old := ((c : Nat) : Rat) / (d + 1)
  let newFactor := ((d : Nat) : Rat) / (c + 1)
  compare (prior * newFactor) (prior * old) == compare newFactor old

private def register (cited adverse : List (Fin 4)) : EvidenceRegister Unit (Fin 4) Unit :=
  ⟨fun _ => (), fun _ => (), cited, adverse.toFinset⟩

/-- Calculate on the production source register, including sources present only
in the adverse docket. Compare with a membership scan over all four keys. -/
private def sourceOdds (r : EvidenceRegister Unit (Fin 4) Unit) : Rat :=
  r.sources.prod fun k => ((k.val + 1 : Nat) : Rat) / 2

private def recitation (s : List (Fin 4) × List (Fin 4) × Fin 4 × Bool) : Bool :=
  let (cited, adverse, key, mandatory) := s
  let r := if mandatory then register cited (key :: adverse) else register (key :: cited) adverse
  let oracle := ((List.finRange 4).filter fun k =>
    k == key || cited.contains k || adverse.contains k).foldl (fun acc k =>
      acc * (((k.val + 1 : Nat) : Rat) / 2)) 1
  sourceOdds r == oracle && sourceOdds { r with citations := key :: r.citations } == oracle

private def normalizeBinary (a b : Nat) : Option (Float × Float) :=
  if a + b == 0 then none
  else
    let n := (a + b).toFloat
    some (a.toFloat / n, b.toFloat / n)

/-- Zero total has no normalized law. At positive total, compare entropy in
bits against the count formula, including atoms of mass zero. -/
private def shannon (s : Nat × Nat) : Bool :=
  let (a, b) := s
  match normalizeBinary a b with
  | none => a == 0 && b == 0
  | some (p, q) =>
    let xlog (x : Float) := if x == 0 then 0 else x * x.log2
    let n := (a + b).toFloat
    let bits := -xlog p - xlog q
    let fromCounts := n.log2 - (xlog a.toFloat + xlog b.toFloat) / n
    n > 0 && (p + q - 1).abs ≤ 0.000000000001 &&
      0 ≤ bits && bits ≤ 1.000000000001 && (bits - fromCounts).abs ≤ 0.000000000001

private def landau (s : Int × Int × Int × Int) : Bool :=
  let (r, u, h, x) := s
  -- Four times the potential keeps every coefficient integral.
  let energy (field y : Int) := 2*r*y^2 + u*y^4 - 4*field*y
  energy 0 x == energy 0 (-x) && energy h (-x) - energy h x == 8*h*x &&
    energy h x == energy (-h) (-x)

private def ranked (mask : Nat) : RankedDAG (Fin 5) where
  edges a b := a.val < b.val ∧ mask.testBit (b.val * (b.val - 1) / 2 + a.val)
  rank := Fin.val
  rank_lt _ _ h := h.1

private instance (mask : Nat) : DecidableRel (ranked mask).edges :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val ∧
    mask.testBit (b.val * (b.val - 1) / 2 + a.val)))

private def rankedEdge (mask : Nat) (u v : Fin 5) := decide ((ranked mask).edges u v)

/-- Expand only the current frontier. Five steps suffice for a shortest
positive cycle on five vertices. The root is reached only by following an edge. -/
private def descendants (edge : Fin 5 → Fin 5 → Bool) (root : Fin 5) : List (Fin 5) := Id.run do
  let mut front := [root]
  let mut reached := []
  for _ in [:5] do
    front := (List.finRange 5).filter fun v => front.any fun u => edge u v
    reached := front ++ reached
  return reached

private def dagReach (s : Mask 10 × Fin 5) : Bool :=
  let (m, root) := s
  let mask := m.bits.toNat
  let reachable := descendants (rankedEdge mask) root
  reachable.all (fun v => root < v) && (List.finRange 5).all fun v =>
    (ranked mask).inConeB root v == (v == root || reachable.contains v)

private def dagClosure (s : Mask 10 × Mask 5) : Bool :=
  let (m, subset) := s
  let graph := ranked m.bits.toNat
  let inside (v : Fin 5) := subset.bits.toNat.testBit v.val
  let closed := graph.closedB inside
  let vertices := List.finRange 5
  let crossing := vertices.any fun a => inside a && vertices.any fun b =>
    !inside b && decide (graph.edges a b)
  closed == !crossing && (!closed || vertices.all fun a =>
    !inside a || (descendants (rankedEdge m.bits.toNat) a).all inside)

private def rejectsCycleMutation : Bool :=
  let chain (u v : Fin 5) := v.val == u.val + 1
  let acyclic (edge : Fin 5 → Fin 5 → Bool) :=
    (List.finRange 5).all fun root => !(descendants edge root).contains root
  acyclic chain && !acyclic (fun u v => chain u v || (u == 4 && v == 0))

private def budget (s : Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, feeA, feeB, cash) := s
  -- Allocate cash between two claims. Every feasible plan can spend its slack.
  let feasible := (List.range (cash + 1)).any fun x => x ≥ a + feeA && cash - x ≥ b + feeB
  feasible == decide (a + b + feeA + feeB ≤ cash)

private def pipeline (s : Nat × Nat × Nat × Nat) : Bool :=
  let (a, b, capA, capB) := s
  let channel (due cap : Nat) := Foundations.ResourceAllocationAndFairness.Pipeline.capped
    due due cap (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _)
  let p (i : Bool) := if i then channel a capA else channel b capB
  let batch := Foundations.ResourceAllocationAndFairness.Pipeline.aggregate Finset.univ p
  batch.delivered == min a capA + min b capB &&
    (batch.delivered == batch.entitled) == (capA ≥ a && capB ≥ b)

/-- Actor zero is the investigated principal. Each of three routes has a roster
bit, an eligibility bit, and three independently exercisable exposure bits. -/
private abbrev ReviewSample := Mask 3 × Mask 3 × Mask 9

private def leverBit : ReviewLever → Nat
  | .budget => 0
  | .evidence => 1
  | .retaliation => 2

private def institution (s : ReviewSample) : EntrustedInstitution (Fin 3) Unit where
  commissioned _ _ := Finset.univ.filter fun i => s.1.bits.toNat.testBit i.val = true
  eligible _ _ i := s.2.1.bits.toNat.testBit i.val = true
  exposure _ _ i := {l | s.2.2.bits.toNat.testBit (3*i.val + leverBit l) = true}

private def routeAvailable (s : ReviewSample) (independent : Bool) (closed : Nat) : Bool :=
  (List.finRange 3).any fun i =>
    let onRoute := if independent then
      @decide (i ∈ ((institution s).independentRoutes 0 ()).eligible)
        (inferInstanceAs (Decidable (i ∈ (institution s).commissioned 0 () ∧
          s.2.1.bits.toNat.testBit i.val = true ∧ (0 : Fin 3) ≠ i)))
      else decide (i ∈ (institution s).commissioned 0 ())
    onRoute && [ReviewLever.budget, .evidence, .retaliation].all fun l =>
      let exposed := @decide (l ∈ (institution s).exposure 0 () i)
        (inferInstanceAs (Decidable (s.2.2.bits.toNat.testBit (3*i.val + leverBit l) = true)))
      !(closed.testBit (leverBit l) && exposed)

private def protectedRoute (s : ReviewSample) (independent : Bool) : Bool :=
  let (roster, eligible, exposures) := s
  (List.range 3).any fun i => roster.bits.toNat.testBit i &&
    (!independent || (i != 0 && eligible.bits.toNat.testBit i)) &&
    ((exposures.bits.toNat >>> (3*i)) &&& 7) == 0

private def robustReview (s : ReviewSample) : Bool :=
  [false, true].all fun independent =>
    (List.range 8).all (routeAvailable s independent) == protectedRoute s independent

private def selfPolicing (s : ReviewSample) : Bool :=
  let observable := routeAvailable s false 0 && (List.range 8).any fun c => !routeAvailable s false c
  observable == (s.1.bits.toNat != 0 && !protectedRoute s false)

private def redressFloor (s : Int × Int × Int × Int) : Bool :=
  let (a, b, x, y) := s
  let floors := decide (a ≤ x ∧ b ≤ y)
  floors == (max 0 (a-x) + max 0 (b-y) == 0)

private def displacedRepair (s : Int × Int × Nat × Nat) : Bool :=
  let (a, b, shortfall, extra) := s
  let loss : Int := shortfall + 1
  let before := (a - loss, b)
  let pay (other : Bool) : Int × Int :=
    if other then (before.1, before.2 + loss + extra) else (before.1 + loss, before.2 + extra)
  let direct := pay false
  let displaced := pay true
  direct.1 + direct.2 == displaced.1 + displaced.2 && direct.1 ≥ a && displaced.1 < a

private def sacrifice (s : Int × Nat × Nat) : Bool :=
  let (floor, loss, gain) := s
  let after := (floor - (loss : Int), floor + (gain : Int))
  let strictChoice := decide (floor + floor < after.1 + after.2)
  let veto := decide (after.1 < floor ∨ after.2 < floor)
  (strictChoice && veto) == decide (0 < loss ∧ loss < gain)

private def states := [PersonalState.excluded, .ceased, .communion]

private def premiseBit : FinalityAxiom → Nat
  | .proportionality => 0
  | .unboundedLiability => 1
  | .irrevocableRefusal => 2
  | .effectivePersuasion => 3
  | .goodEnd => 4
  | .unendingSustenance => 5

private def profile (mask : Nat) : Set FinalityAxiom := {k | mask.testBit (premiseBit k) = true}

private instance (m : Nat) (k : FinalityAxiom) : Decidable (k ∈ profile m) :=
  inferInstanceAs (Decidable (m.testBit (premiseBit k) = true))

private def compatible (m : Nat) (s : PersonalState) : Bool :=
  @decide (CompatibleProfile (profile m) s) (by cases s <;> unfold CompatibleProfile <;> infer_instance)

private def openBranch (m : Nat) (s : PersonalState) : Bool :=
  @decide (OpenDestiny (profile m) s) (by cases s <;> unfold OpenDestiny <;> infer_instance)

/-- Observe a history with its sole decision at date zero. During permanent
exclusion, annual renewal must eventually cover every epoch and the initial
balance must cover its lag. In the other branches only epoch zero is charged. -/
private def observedProfile (s : PersonalState) (reply : PersonalResponse)
    (gravity : Bool) (base : Nat) (renew : Bool) (lag : Nat) : Nat := Id.run do
  let excluded := s == .excluded
  let recurring := excluded && renew
  let proportional := gravity || (if excluded then recurring && base ≥ lag else base ≥ 1)
  let declined := reply == .freelyDeclines && s != .communion
  let accepted := reply == .freelyAcceptsInvitation && s == .communion
  let observations := [proportional, gravity || recurring, declined, accepted, !excluded, s != .ceased]
  return observations.foldr (fun b tail => b.toNat + 2*tail) 0

private def profilesFor (s : PersonalState) : List Nat := Id.run do
  let mut masks := []
  for reply in [PersonalResponse.unrecorded, .freelyDeclines, .freelyAcceptsInvitation] do
    for gravity in [false, true] do
      for base in [0, 1] do
        for renew in [false, true] do
          for lag in [0, 1] do
            masks := observedProfile s reply gravity base renew lag :: masks
  return masks.eraseDups

private def exactProfiles := states.map fun s => (s, profilesFor s)

private def exactFinality (m : Nat) := exactProfiles.all fun (s, masks) =>
  compatible m s == masks.contains m

private def positiveFinality (m : Nat) := exactProfiles.all fun (s, masks) =>
  openBranch m s == masks.any (fun realized => (realized &&& m) == m)

private def stateOf : Fin 3 → PersonalState
  | 0 => .excluded
  | 1 => .ceased
  | 2 => .communion

/-- Inspect both sides of the decision date in the actual decision record, then
count how many of the three terminal classifications persist at a later date. -/
private def partition (s : Fin 3 × Nat × Nat) : Bool :=
  let (branch, delay, extra) := s
  let target := stateOf branch
  let h := decisionRecord target delay
  let next := h.state (delay + 1)
  let later := h.state (delay + extra + 1)
  h.state delay == .excluded && next == target &&
    (states.filter (fun x => next == x && later == x)).length == 1

private structure Switches where
  rigid : Bool
  expands : Bool
  shrinks : Bool
  distinct : Bool
  deriving DecidableEq, Repr

private def Switches.Admissible (s : Switches) : Prop :=
  s.rigid = !s.distinct ∧ (s.distinct = false → s.expands = true ∧ s.shrinks = true)

private instance (s : Switches) : Decidable s.Admissible := by
  unfold Switches.Admissible
  infer_instance

private def switchCell (m : Nat) : Switches :=
  ⟨m.testBit 0, m.testBit 1, m.testBit 2, m.testBit 3⟩

/-- A common resident and two optional residents at each world suffice to
observe every profile. Only the forward edge can change a domain. -/
private def witnessedSwitches : List Switches := Id.run do
  let mut cells := []
  for forward in [false, true] do
    let rigid := collapses (if forward then 11 else 9)
    for here in [:4] do
      for there in [:4] do
        let common := here &&& there
        cells := ⟨rigid, !forward || common == here, !forward || common == there, forward⟩ :: cells
  return cells.eraseDups

private def homlClassification (sample : Mask 4) : Bool :=
  let cell := switchCell sample.bits.toNat
  let admitted := ((List.range 16).map switchCell).filter fun c => decide c.Admissible
  decide cell.Admissible == witnessedSwitches.contains cell &&
    admitted.length == 5 && (admitted.filter (·.rigid)).length == 1 &&
    (admitted.filter (·.expands)).length == 3 && (admitted.filter (!·.expands)).length == 2

private def positiveRat (p : Nat × Nat) : Rat := (p.1 + 1 : Nat) / (p.2 + 1 : Rat)

/-- On the rational grid x = exp β and y = exp γ, the pressure sum is
below 2 log a exactly when x*y < a². Reflection sends x to a²/x. -/
private def goodhartReversal (s : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)) : Bool :=
  let (aGrid, bGrid, xGrid, yGrid) := s
  let a := positiveRat aGrid
  let b := positiveRat bGrid
  let x := positiveRat xGrid
  let y := positiveRat yGrid
  let value (t : Rat) := b*t / (a^2 + b*t + t^2)
  let lo := min x y
  let hi := max x y
  let expected := if lo == hi then Ordering.eq else compare (a^2) (lo*hi)
  compare (value hi) (value lo) == expected && value x == value (a^2 / x)

/-- Compare strict reporting incentives with the open award interval. At
perfect verification the upper endpoint disappears and optimal awards form a ray. -/
private def escrowInterval (s : Fin 8 × Nat × Nat × (Nat × Nat)) : Bool :=
  let (accuracy, retaliation, fine, probe) := s
  let q := (9 + accuracy.val : Rat) / 16
  let r : Rat := retaliation + 1
  let f : Rat := fine + 1
  let genuine (award : Rat) := q*award - r
  let clean (award : Rat) := q*f - (1-q)*award
  let margin (award : Rat) := min (genuine award) (clean award)
  let star := r + q*f
  let lower := r / q
  let candidates := [positiveRat probe, 0, lower, star, star + 1]
  let checkAward (award : Rat) :=
    let inInterval := lower < award && (q == 1 || award < q*f / (1-q))
    (decide (0 < margin award) == inInterval) && margin award ≤ margin star &&
      ((margin award == margin star) == (award == star || (q == 1 && star ≤ award)))
  genuine star == clean star && margin star == q^2*f - (1-q)*r &&
    (if q == 1 then candidates else q*f / (1-q) :: candidates).all checkAward

/-- Compare per-bearer linear settlement counts against total-count equality.
Redirecting one payment preserves total length while breaking per-bearer balance. -/
private def moralDebtBalance (s : List Bool × List Bool × Bool) : Bool :=
  let (rest, proposed, bearer) := s
  let owed := bearer :: rest
  let swapped := (!bearer) :: rest
  let accepts (pays : List Bool) :=
    [false, true].all fun v => pays.count v == owed.count v
  let balanced :=
    proposed.count false == owed.count false && proposed.count true == owed.count true
  accepts owed && (accepts proposed == balanced) &&
    (accepts (owed.map Bool.not) == (owed.count false == owed.count true)) &&
    swapped.length == owed.length && !accepts swapped

/-- The first and last q signers minimize intersection. Put the first f
available faults at the start of the right block to minimize honest overlap. -/
private def honestBlockOverlap (n f q : Nat) : Nat :=
  let shared := Finset.range q ∩ Finset.Ico (n - q) n
  let faults := Finset.Ico (n - q) (min n (n - q + f))
  (shared \ faults).card

private def byzantineThreshold (s : Nat × Nat × Nat) : Bool :=
  let (f, size, width) := s
  let n := 3*f + 1
  let q := width % (size + 1)
  (decide (0 < honestBlockOverlap size f q) == decide (size + f < 2*q)) &&
    honestBlockOverlap n f (n-f) == 1 && honestBlockOverlap (3*f) f (2*f) == 0

/-- Complete the four cells from the marginals and a proposed joint mass.
The closed interval is sharp, including when both endpoints coincide. -/
private def frechetBounds (s : Fin 17 × Fin 17 × Fin 17) : Bool :=
  let (testimony, vacancy, candidate) := s
  let t := (testimony.val : Rat) / 16
  let v := (vacancy.val : Rat) / 16
  let lower := max 0 (t + v - 1)
  let upper := min t v
  let isLaw (joint : Rat) :=
    let onlyT := t - joint
    let onlyV := v - joint
    let neither := 1 - joint - onlyT - onlyV
    show Bool from [joint, onlyT, onlyV, neither].all (0 ≤ ·)
  let joint := (candidate.val : Rat) / 16
  isLaw lower && isLaw upper && !isLaw (lower - 1/16) && !isLaw (upper + 1/16) &&
    (isLaw joint == (lower ≤ joint && joint ≤ upper))

/-! Deliberately false claims exercise the counterexample path. Each has a fixed
replay below and must also be falsified by each random seed. -/
private def equivalenceCollapses (universal : Bool) := collapses (if universal then 15 else 9)

private def duplicatePreservesVerdict (s : OddsSample) : Bool :=
  let (a, b, c, d) := s
  let prior := ((a + 1 : Nat) : Rat) / (b + 1)
  let factor := ((c + 1 : Nat) : Rat) / (d + 1)
  compare (prior * factor) 1 == compare (prior * factor * factor) 1

private def recusalSuffices (m : Mask 3) : Bool :=
  -- The only investigator is actor one, recused from the principal's own role.
  let review : ReviewSample := (⟨2⟩, ⟨2⟩, ⟨BitVec.ofNat 9 (8*m.bits.toNat)⟩)
  (List.range 8).all (routeAvailable review true)

private def totalDecidesRedress (s : Nat × Nat) : Bool :=
  let (x, y) := s
  let alternative := (x + min 1 y, y - min 1 y)
  -- Move at most one unit from the second bearer to the first at equal total.
  (x + y != alternative.1 + alternative.2) || (decide (x ≥ 1) == decide (alternative.1 ≥ 1))

private def closureForcesOneRival (s : Fin 3 × Fin 3) : Bool :=
  let lives := [stateOf s.1, stateOf s.2]
  let ur := lives.all (· == .communion)
  let ect := lives.contains .excluded && !lives.contains .ceased
  let ci := lives.contains .ceased && !lives.contains .excluded
  ur || ect || ci

private def acyclicConeOmitsRoot (s : Mask 10 × Fin 5) : Bool :=
  !(ranked s.1.bits.toNat).inConeB s.2 s.2

private def allSixteenSwitchesAdmissible (m : Mask 4) : Bool :=
  let cell := switchCell m.bits.toNat
  let opposite := { cell with rigid := !cell.rigid }
  decide cell.Admissible && decide opposite.Admissible

private def twoFPlusOneSufficesForByzantineHonestOverlap (s : Nat × Bool) : Bool :=
  let (sample, smallCommittee) := s
  let f := sample + 1
  -- With 2f+1 members the withholding-compatible quorum is f+1.
  -- With 3f+2 members a fixed quorum of 2f+1 can also overlap only on faults.
  let (n, q) := if smallCommittee then (2*f + 1, f + 1) else (3*f + 2, 2*f + 1)
  0 < honestBlockOverlap n f q

private structure Case where
  label : String
  run : Nat → IO Bool

private def trials := 256

/-- Fail at the trial boundary. In the library's multi-trial loop a later
success can replace an earlier discard before the final result is returned. -/
@[instance_reducible] private def requireVerdict {p : Prop} (tester : Plausible.Testable p) :
    Plausible.Testable p where
  run cfg minimize := do
    let verdict ← tester.run cfg minimize
    if let .gaveUp count := verdict then
      throw (.genError s!"trial gave up after {count} discarded samples")
    return verdict

private def check {X : Type} [Plausible.SampleableExt X] (label : String)
    (property : X → Bool) (expectCounterexample := false) : Case := ⟨label, fun seed => do
  let result ← @Plausible.Testable.checkIO
    (Plausible.NamedBinder "sample" (∀ x : X, property x = true))
    (requireVerdict inferInstance)
    { randomSeed := some seed, numInst := trials, maxSize := 32, numRetries := 1 }
  match result with
  | .success _ =>
    if expectCounterexample then IO.eprintln s!"Surviving mutant {label}, seed {seed}"
    return !expectCounterexample
  | .gaveUp count =>
    IO.eprintln s!"Gave up on {label}, seed {seed}, count {count}"
    return false
  | .failure _ witness shrinks =>
    let details := s!"{label}, seed {seed}, {shrinks} shrinks, {String.intercalate ", " witness}"
    if expectCounterexample then IO.println s!"Detected {details}"
    else IO.eprintln s!"Unexpected counterexample for {details}"
    return expectCounterexample⟩

private def properties : List Case := [
  check "modal collapse" (fun m : Mask 4 => modalCollapse m.bits.toNat),
  check "modal identity" (fun m : Mask 8 => modalIdentity m.bits.toNat),
  check "Bayesian threshold" oddsVerdict, check "Bayesian monotonicity" oddsMonotone,
  check "source recitation" recitation, check "Shannon bounds and count formula" shannon,
  check "Landau reflection" landau, check "ranked paths and reflexive cone" dagReach,
  check "forward closure" dagClosure, check "budget conservation" budget,
  check "pipeline delivery" pipeline, check "independent review" robustReview,
  check "self-policing" selfPolicing, check "individual deficits" redressFloor,
  check "displaced repair" displacedRepair, check "utilitarian sacrifice" sacrifice,
  check "signed finality profiles" (fun m : Mask 6 => exactFinality m.bits.toNat),
  check "positive finality theories" (fun m : Mask 6 => positiveFinality m.bits.toNat),
  check "terminal partition" partition,
  check "16-cell HOML switch classification" homlClassification,
  check "three-policy Goodhart reversal symmetry" goodhartReversal,
  check "whistleblowing escrow interval and optimal award" escrowInterval,
  check "linear debt per-bearer balance" moralDebtBalance,
  check "Byzantine honest overlap threshold" byzantineThreshold,
  check "Fréchet historical dependence bounds" frechetBounds]

private def mutations : List Case := [
  check "equivalence forces collapse" equivalenceCollapses true,
  check "duplicate evidence preserves preference" duplicatePreservesVerdict true,
  check "recusal suffices" recusalSuffices true,
  check "total receipts decide redress" totalDecidesRedress true,
  check "individual closure forces one population rival" closureForcesOneRival true,
  check "acyclic cone omits root" acyclicConeOmitsRoot true,
  check "all sixteen switches admissible" allSixteenSwitchesAdmissible true,
  check "2f+1 suffices for honest overlap" twoFPlusOneSufficesForByzantineHonestOverlap true]

open DDF.Kernel in
private def matchesHinge3 (readings : List String) (status : VerdictStatus) (odds : Rat) : Bool :=
  match compileProfileFromReadings "stress_h3" "" readings DDF.Kernel.standardPhilologyDossiers
      neutralCalibrationBase .standard false with
  | .ok p => (evalHinge3 p).status == status && hinge3PosteriorOdds p == odds
  | .error _ => false

open DDF.Kernel DDF.Kernel.Hinge3EmpiricalAndMDLCalibration in
private def regressions : List (String × Bool) :=
  let masks := List.range 64
  let signed := masks.foldl (fun n m => n + (states.filter (compatible m)).length) 0
  let consistent := (masks.filter fun m => states.any (openBranch m)).length
  let offsetReading := ["R.PREM.H2.RESOLUTION_OFFSETS_COST"]
  let adverseReading := ["R.PREM.H2.ADVERSE_RESOLVED_COST"]
  let creator := empiricalClassLR .soleCosmicCreator
  let transfer := empiricalClassLR .yhwhExclusiveTextTransfer
  let heir := empiricalClassLR .sharedTitleOrThroneAgentReading
  let worship := empiricalClassLR .corporateCulticLatreia
  let cross := defaultCrossStreamCommonSourceRate
  let twoCreators := singleAuthorJointLR cross [creator, creator]
  let john := singleAuthorJointLR (empiricalIntraStreamCopyRate "johannine") [creator, transfer]
  let pauline := discountedStreamLR (empiricalIntraStreamCopyRate "pauline") [creator, heir]
  let mixedThree := discountedStreamLR cross [pauline, creator]
  let mixedFour := discountedStreamLR cross [pauline, creator, heir]
  let col1 := "R.ER.COL1.CREATOR_SUPREMACY"
  let john1 := "R.GA.JOHN1.CREATOR_LOGOS"
  let phil2 := "R.ER.PHIL2.ADAM_EXALTATION"
  let synopticReadings := ["R.GA.MARK2.DIVINE_PREROGATIVE", "R.GA.MARK14.62.DIVINE_ENTHRONEMENT"]
  let synoptic := singleAuthorJointLR (empiricalIntraStreamCopyRate "synoptic")
    [transfer, empiricalClassLR .exaltedThroneOrJudge]
  let patristic := singleAuthorJointLR (empiricalIntraStreamCopyRate "patristic")
    [empiricalClassLR .divineTitlePredication, creator]
  let cap := ResistanceDynamics.uniformCap 1 2
  let hardening := ResistanceDynamics.hardeningAfter 3
  show List (String × Bool) from [("all two-world frames", (List.range 16).all fun m => modalCollapse m && modalIdentity m),
   ("all finality profiles", masks.all exactFinality && signed == 18),
   ("all positive theories", masks.all positiveFinality && consistent == 44),
   ("posterior below, at, above one", [(0,2,0,0), (0,2,2,0), (0,2,3,0)].all oddsVerdict),
   ("point masses and fair bit", [(1,0), (0,1), (1,1)].all shannon),
   ("fee-inclusive funding boundary", [(2,3,1,2,7), (2,3,1,2,8), (2,3,1,2,9)].all budget),
   ("empty and captured rosters, independent bypass",
    ([(⟨0⟩, ⟨7⟩, ⟨0⟩), (⟨6⟩, ⟨6⟩, ⟨136⟩), (⟨6⟩, ⟨6⟩, ⟨8⟩)] : List ReviewSample).all
      fun s => robustReview s && selfPolicing s),
   ("kernel logic engine domain guards and disabled seals",
    (DDF.Kernel.evalHinge2 { DDF.Kernel.baselineRestorativeDDF with hinge2ObservedCostRatio := 0 }).status == .invalidLikelihoodRatio &&
    DDF.Kernel.conditionalistHardeningDDF.profileLabel == "DDF Conditionalist Voluntary-Cessation Profile" &&
    (DDF.Kernel.evalHinge4 DDF.Kernel.conditionalistHardeningDDF).status == .voluntaryConditionalCessationPossible &&
    (DDF.Kernel.evalHinge4 { DDF.Kernel.conditionalistHardeningDDF with hinge4PermitsSeal := false, hinge4SealPolicy := .unrestrictedSeals }).status == .almostSureReconciliation &&
    (DDF.Kernel.evalHinge4 { DDF.Kernel.baselineRestorativeDDF with hinge4Dynamics := hardening, hinge4PermitsSeal := false, hinge4SealPolicy := .unrestrictedSeals }).status == .hardeningBreaksOpenFuture &&
    (DDF.Kernel.evalHinge4 { DDF.Kernel.baselineRestorativeDDF with hinge4Dynamics := .singleDisclosureTwoOutcome }).status == .singleDisclosureTwoOutcome &&
    (DDF.Kernel.evalHinge4 { DDF.Kernel.baselineRestorativeDDF with hinge4Dynamics := .singleDisclosureThreeOutcome }).status == .singleDisclosureThreeOutcome),
   ("neutral calibration base leaves qualitative/calibrated axes undetermined, Hinge 3 tied, and Signs ForecastMissing",
    match DDF.Kernel.compileProfileFromReadings "stress_neutral" "" [] [] with
    | .ok p =>
      (DDF.Kernel.evalHinge1 p).status == .undetermined &&
      (DDF.Kernel.evalHinge2 p).status == .undetermined &&
      (DDF.Kernel.evalHinge2 p).witnessTheorem.isNone &&
      (DDF.Kernel.evalHinge3 p).status == .tied &&
      DDF.Kernel.hinge3PosteriorOdds p == 1 &&
      (DDF.Kernel.evalHinge4 p).status == .undetermined &&
      (DDF.Kernel.evalHinge5 p).status == .undetermined &&
      (DDF.Kernel.evalHinge5 p).witnessTheorem.isNone &&
      (DDF.Kernel.evalSafeguarding p).status == .undetermined &&
      (DDF.Kernel.evalAllocation p).status == .undetermined &&
      (DDF.Kernel.evalOntologyGround p).status == .undetermined &&
      (DDF.Kernel.evalModalCreation p).status == .undetermined &&
      (DDF.Kernel.evalPersonalIdentity p).status == .undetermined &&
      (DDF.Kernel.evalTestimonyDependence p).status == .undetermined &&
      (DDF.Kernel.evalAIStanding p).status == .undetermined &&
      (DDF.Kernel.evalSignsAndCosmology p).status == .forecastMissing &&
      (DDF.Kernel.evalSignsAndCosmology p).witnessTheorem.isNone
    | .error _ => false),
   ("Hinge 2 mortal marginalization default, observed-resolution query, and Hinge 5 symbolic reserve",
    (match compileProfileFromReadings "stress_h2_mortal_default" ""
        ("R.PREM.H2.SENSITIVE_NOSEEUM" :: offsetReading) [] with
     | .ok p =>
       p.hinge2Mode == .mortalMarginal &&
       p.hinge2SightingRatio == 2 &&
       (evalHinge2 p).status == .forecastMissing
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h2_mortal_preserved" "" offsetReading []
        { neutralCalibrationBase with hinge2ObservedCostRatio := 1 / 3 } with
     | .ok p => (evalHinge2 p).status == .mortalMarginPreserved
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h2_observed_query" "" offsetReading []
        { neutralCalibrationBase with
          hinge2Mode := .observedResolutionQuery
          hinge2ObservedCostRatio := 1 / 2
          hinge2ResolutionFactor := 2 } with
     | .ok p => hinge2CombinedFactor p == 1 &&
       (evalHinge2 p).status == .resolutionOffsetsCost &&
       (evalHinge2 { p with hinge2ObservedCostRatio := 1 / 4 }).status == .resolvedHistoryPenaltyPersists
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h2_insufficient" "" offsetReading []
        { neutralCalibrationBase with
          hinge2Mode := .observedResolutionQuery
          hinge2ObservedCostRatio := 1 / 4
          hinge2ResolutionFactor := 2 } with
     | .ok _ => false
     | .error _ => true) &&
    (match compileProfileFromReadings "stress_h2_adverse" "" adverseReading [] with
     | .ok p => p.hinge2Mode == .adverseMortal &&
       p.hinge2ObservedCostRatio == 1 / 2 &&
       (evalHinge2 p).status == .resolvedHistoryPenaltyPersists
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h2_adverse_boundary" "" adverseReading []
        { neutralCalibrationBase with hinge2ObservedCostRatio := 5 } with
     | .ok _ => false
     | .error _ => true) &&
    (match compileProfileFromReadings "stress_h5_pos" "" ["R.PREM.H5.POSITIVE_RESERVE"] [] with
     | .ok p => p.hinge5ReserveWeight == 1 / 2 &&
       p.hinge5SelectiveCap == 1 / 2 && p.hinge5AnimalEpisodes == 10 &&
       (evalHinge5 p).status == .symbolicReserveInterval
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h5_zero" "" ["R.PREM.H5.ZERO_RESERVE"] [] with
     | .ok p => p.hinge5ReserveWeight == 0 && (evalHinge5 p).status == .selectivePreventionCollapsesTowardZero
     | .error _ => false) &&
    (match compileProfileFromReadings "stress_h5_conflict" "" ["R.PREM.H5.POSITIVE_RESERVE", "R.PREM.H5.ZERO_RESERVE"] [] with
     | .ok _ => false
     | .error _ => true)),
   ("Hinge 3 empirical weights, signed MDL costs and conflicting readings",
    cross == empiricalCrossStreamRate_4gramExcess &&
    matchesHinge3 ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"] .commissionedAgentFavored
      (empiricalClassLR .subordinationOrLimitation) &&
    (match compileProfileFromReadings "stress_h3_penalty" ""
        ["R.PREM.H3.INCARNATION_PENALTY_BITS", "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"] [] with
     | .ok p => p.hinge3ExtraBits == mdlExtraBits_creatorTwoNatures_vs_agentStrict &&
       p.hinge3PrerogativeBF == creator && hinge3PosteriorOdds p == creator / strictMDLThreshold &&
       (evalHinge3 p).status == .creatorFavored &&
       (evalHinge3 { p with hinge3ExtraBits := p.hinge3ExtraBits + 1 }).status == .commissionedAgentFavored
     | .error _ => false) &&
    matchesHinge3 ["R.PREM.H3.CREATOR_SHORTER_BITS"] .creatorFavored
      (signedTwoPow (-mdlExtraBits_creatorTwoNatures_vs_agentSuperAngelicCulticException)) &&
    matchesHinge3 ["R.ER.COL1.WISDOM_FIRST_AGENT"] .commissionedAgentFavored (empiricalClassLR .instrumentalAgentReading) &&
    matchesHinge3 [col1] .creatorFavored creator &&
    matchesHinge3 [col1, john1] .creatorFavored twoCreators &&
    matchesHinge3 [john1, "R.GA.JOHN5.DIVINE_PREROGATIVE"] .creatorFavored john &&
    decide (creator < john ∧ john < twoCreators ∧ twoCreators < creator * creator) &&
    matchesHinge3 [col1, john1, phil2] .creatorFavored mixedThree &&
    matchesHinge3 [col1, john1, phil2, "R.ER.HEB1.APPOINTED_EXALTED_HEIR"] .creatorFavored mixedFour &&
    decide (1 < mixedFour ∧ mixedFour < mixedThree ∧ mixedThree < twoCreators) &&
    (match compileProfileFromReadings "stress_col1_conflict" "" [col1, "R.ER.COL1.WISDOM_FIRST_AGENT"]
        DDF.Kernel.standardPhilologyDossiers neutralCalibrationBase .standard false with
     | .ok _ => false
     | .error _ => true) &&
    (match compileProfileFromReadings "stress_h3_silent_rejected" "" [col1]
        DDF.Kernel.standardPhilologyDossiers with
     | .ok _ => false
     | .error _ => true) &&
    (match compileProfileFromReadings "stress_h3_double_charge_rejected" ""
        ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: commissionedAgentRivalReadings)
        DDF.Kernel.standardPhilologyDossiers with
     | .ok _ => false
     | .error _ => true)),
   ("Distinct stream rates and compatible Honore and Tacitus readings",
    matchesHinge3 synopticReadings .creatorFavored synoptic &&
    matchesHinge3 (synopticReadings ++ ["R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"]) .creatorFavored synoptic &&
    matchesHinge3 ["R.HIS.PLINY.DIVINE_WORSHIP", "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS"]
      .creatorFavored (worship * worship) &&
    matchesHinge3 ["R.HIS.IGNATIUS_EPH.INCARNATE_GOD", "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"]
      .creatorFavored patristic &&
    (match DDF.Kernel.compileProfileFromReadings "stress_honore_both" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.EMPX.HONORE.JOHANNINE_SEPARATE_STREAM"] [] with
      | .ok p => (DDF.Kernel.evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_honore_tacitus" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE", "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"]
        DDF.Kernel.standardPhilologyDossiers with
      | .ok p => (DDF.Kernel.evalTestimonyDependence p).status == .latentCopyReducesJointLR
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_honore_tacitus_conflict" ""
        ["R.EMPX.HONORE.TRIPLE_TRADITION_COPY_DEPENDENCE",
         "R.HIS.TACITUS.SECONDARY_CHRISTIAN_HEARSAY",
         "R.HIS.TACITUS.INDEPENDENT_ROMAN_WITNESS"]
        DDF.Kernel.standardPhilologyDossiers with
      | .ok _ => false
      | .error _ => true)),
   ("Romans 5 leaves the quantitative Hinge 4 policy open",
    ["R.ER.ROM5.UNIVERSAL_SYMMETRY", "R.ER.ROM5.FAITH_RECEPTION"].all fun rid =>
      match compileProfileFromReadings "stress_rom5_scope" "" [rid] standardPhilologyDossiers with
      | .ok p => (evalHinge4 p).status == .undetermined &&
          !p.activeReadings.contains "R.PREM.H4.UNIFORM_CAP" && p.activeReadings.contains rid
      | .error _ => false),
   ("Romans 5 provenance and verse coverage",
    let sid := "SRC.NT.ROM.5.18-19"
    let corpus := ForwardPremiseCompiler.canonicalSemanticCorpus
    ForwardPremiseCompiler.romansFiveProvenance [(sid, 0)] corpus == ["R.ER.ROM5.UNIVERSAL_SYMMETRY"] &&
    ForwardPremiseCompiler.romansFiveProvenance [(sid, 1)] corpus == ["R.ER.ROM5.FAITH_RECEPTION"] &&
    ["CAUSAL_EPH_HO", "CONSECUTIVE_EPH_HO", "DEATH_ANTECEDENT_EPH_HO",
      "DISTANT_ADAM_ANTECEDENT"].all fun suffix =>
        DDF.Sources.allReadings.any fun r => r.readingId == "R.ER.ROM5." ++ suffix &&
          r.sourceId == "SRC.NT.ROM.5.12-21"),
   ("Signed curriculum bounds on all words through length six",
    let p : DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.Curriculum :=
      ⟨(1, 1), 1, 3/4, 1/4, 1, 1/2, 1/2, 1/4⟩
    (List.range 7).all fun n => (List.range (2^n)).all fun mask =>
      let w := (List.range n).map fun i => if mask.testBit i then
        DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.Lesson.F else .H
      let low := DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.foundationFirst w
      let high := DDF.FrontierDiscovery.CurriculumOrderingAndPrematureAutonomy.foundationLast w
      show Bool from [(0, 0), (0, 1)].all fun s =>
        let u := p.excess s
        decide (u low ≤ u w) && decide (u w ≤ u high) &&
        ((u low == u w) == (low == w)) && ((u w == u high) == (w == high))),
   ("unified Hinge 4 four-way reading projection and contradiction rejection",
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_univ" ""
        ["R.ER.ROM5.UNIVERSAL_SYMMETRY", "R.PREM.H4.UNIFORM_CAP"] DDF.Kernel.standardPhilologyDossiers with
      | .ok p => p.hinge4Dynamics == cap && (DDF.Kernel.evalHinge4 p).status == .almostSureReconciliation
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_cond" ""
        ["R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"] DDF.Kernel.standardPhilologyDossiers with
      | .ok p => p.hinge4Dynamics == cap && (DDF.Kernel.evalHinge4 p).status == .voluntaryConditionalCessationPossible
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_ect" ""
        ["R.GA.MATT25.46.ECT"] DDF.Kernel.standardPhilologyDossiers with
      | .ok p => p.hinge4Dynamics == hardening && (DDF.Kernel.evalHinge4 p).status == .hardeningBreaksOpenFuture
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_heb6" ""
        ["R.CR.HEB6.IRREVERSIBLE_HARDENING_SEAL"] DDF.Kernel.standardPhilologyDossiers with
      | .ok p => p.hinge4Dynamics == hardening && (DDF.Kernel.evalHinge4 p).status == .hardeningBreaksOpenFuture
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_osc" "" ["R.PREMX.H4.AUTONOMY_MAXIMAL"] [] with
      | .ok p => (DDF.Kernel.evalHinge4 p).status == .endlessDeliberationPossible
      | .error _ => false) &&
    (match DDF.Kernel.compileProfileFromReadings "stress_h4_conflict" ""
        ["R.PREM.H4.UNIFORM_CAP", "R.GA.MATT10.28.ONTOLOGICAL_DESTRUCTION"]
        DDF.Kernel.standardPhilologyDossiers with
      | .ok _ => false
      | .error _ => true)),
   ("Wave 17 fail-closed guards (empty dossiers, numerical attestation, UNSAT forward compiler, kenotic stacking)",
    (match compileProfileFromReadings "stress_w17_empty_doss_text" "" ["R.ER.ROM5.UNIVERSAL_SYMMETRY"] [] with
      | .ok _ => false
      | .error _ => true) &&
    (match compileCertifiedProfileFromReadings "stress_w17_h4_only" "H4 Only" ["R.ER.ROM5.UNIVERSAL_SYMMETRY"] with
      | .ok p =>
        let ev := evaluateProfile { p with hinge3PrerogativeBF := 2 } standardPhilologyDossiers
        !ev.isReadingConsistent && ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile]
      | .error _ => false) &&
    (let pUnsat := ForwardPremiseCompiler.compileTextToLogicProfile
       [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 1)]
       ForwardPremiseCompiler.canonicalSemanticCorpus
     let ev := evaluateProfile pUnsat standardPhilologyDossiers
     !ev.isReadingConsistent && ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile]) &&
    !(compileCertifiedProfileFromReadings "stress_w17_kenotic_stack" ""
      ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS",
       "R.JA.JOHN14.ECONOMIC_SUBORDINATION", "R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]).isOk),
   ("Astra Wave 1 P0: forward certified gate rejects partial H3 branches while accepting neutral and H4-only branches",
    !(ForwardPremiseCompiler.compileTextToLogicProfileChecked
        [("SRC.NT.JOHN.1.1-18", 0)] ForwardPremiseCompiler.canonicalSemanticCorpus).isOk &&
    !(ForwardPremiseCompiler.compileTextToLogicProfileChecked
        [("SRC.NT.JOHN.1.1-18", 1)] ForwardPremiseCompiler.canonicalSemanticCorpus).isOk &&
    (match ForwardPremiseCompiler.compileTextToLogicProfileChecked [] ForwardPremiseCompiler.canonicalSemanticCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent
      | .error _ => false) &&
    (match ForwardPremiseCompiler.compileTextToLogicProfileChecked
        [("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0),
         ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2)]
        ForwardPremiseCompiler.canonicalSemanticCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        p.activeReadings.contains "R.ER.ROM5.UNIVERSAL_SYMMETRY" &&
        !p.activeReadings.contains "R.PREM.H4.UNIFORM_CAP" &&
        (evalHinge4 p).status == .undetermined
      | .error _ => false)),
   ("Astra Wave 1 P0: evaluateProfile rejects raw uncertified Hinge 3 premises and exploratory mode tags isCertified=false",
    (match compileProfileFromReadings "stress_raw_h3_creator" "" ["R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"]
        standardPhilologyDossiers neutralCalibrationBase .standard false with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        let exploratory := evaluateExploratoryProfile p standardPhilologyDossiers
        !ev.isReadingConsistent && ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile] &&
        !exploratory.isCertified && exploratory.evaluation.isReadingConsistent
      | .error _ => false) &&
    (match compileProfileFromReadings "stress_raw_h3_agent" "" ["R.PREM.H3.COMMISSIONED_AGENT_SUFFICES"]
        standardPhilologyDossiers neutralCalibrationBase .standard false with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        let exploratory := evaluateExploratoryProfile p standardPhilologyDossiers
        !ev.isReadingConsistent && ev.verdicts.map ComputedVerdict.status == [.inconsistentProfile] &&
        !exploratory.isCertified && exploratory.evaluation.isReadingConsistent
      | .error _ => false)),
   ("Astra Wave 1 P0: UNSAT forward sentinel fails closed on direct evalHinge4 and all single-axis evaluators",
    let pUnsat := ForwardPremiseCompiler.compileTextToLogicProfile
      [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 1)]
      ForwardPremiseCompiler.canonicalSemanticCorpus
    (evalHinge4 pUnsat).status == .inconsistentProfile &&
    (evalHinge4 pUnsat).witnessTheorem.isNone &&
    (evalHinge3 pUnsat).status == .inconsistentProfile &&
    (evalHinge1 pUnsat).status == .inconsistentProfile &&
    (evalHinge2 pUnsat).status == .inconsistentProfile &&
    (evalHinge5 pUnsat).status == .inconsistentProfile &&
    (evalSignsAndCosmology pUnsat).status == .inconsistentProfile),
   ("Astra Wave 1 P1: custom dossier cannot smuggle unregistered reading ID past compiler or evaluateProfile",
    let fake : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.NONEXISTENT"
        readingVerdicts :=
          [ { readingId? := some "R.GA.NONEXISTENT"
              readingLabel := "Artificial"
              status := .linguisticallyAdmissible
              grammaticalReason := "Unregistered textual test" } ] }
    !(compileCertifiedProfileFromReadings "x" "x" ["R.GA.NONEXISTENT"] [fake]).isOk &&
    !(compileProfileFromReadings "x" "x" ["R.GA.NONEXISTENT"] [fake]).isOk &&
    !(evaluateProfile { neutralCalibrationBase with activeReadings := ["R.GA.NONEXISTENT"] }
      [fake]).isPhilologicallyAdmissible),
   ("Pericope-aware passageSpecific rejects split-Olivet mixedKAA while compiling cross-pericope mixedKKA",
    let mixedKAA :=
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE",
       "R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.AGENT", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    let mixedKKA :=
      ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE",
       "R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]
    !(compileCertifiedProfileFromReadings "stress_global_kaa" "" mixedKAA
        standardPhilologyDossiers .standard .globalClause).isOk &&
    !(compileCertifiedProfileFromReadings "stress_ps_kaa_split_olivet" "" mixedKAA
        standardPhilologyDossiers .standard .passageSpecific).isOk &&
    !(compileCertifiedProfileFromReadings "stress_global_kka" "" mixedKKA
        standardPhilologyDossiers .standard .globalClause).isOk &&
    (match compileCertifiedProfileFromReadings "stress_ps_kka" "" mixedKKA
        standardPhilologyDossiers .standard .passageSpecific with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        p.hinge3ClauseAccountingMode == .passageSpecific &&
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent
      | .error _ => false) &&
    !(compileCertifiedProfileFromReadings "stress_ps_global_nicaea" ""
        ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: mixedKKA)
        standardPhilologyDossiers .standard .passageSpecific).isOk),
   ("Paranoid Finding 1.1 & 2.1: monotone copy-star preserves Mark 14:62 verdict, stacks Johannine strictly, respects zero/neutral/symmetry, and parameterizes Creator rate",
    let paranoidBase :=
      [ "R.SYN.MARK.13.32.KENOSIS"
      , "R.SYN.MATT.24.36.KENOSIS"
      , "R.JA.JOHN14.ECONOMIC_SUBORDINATION"
      , "R.GA.MATT28.19.SHARED_DIVINE_NAME"
      , "R.ER.PHIL2.PREEXISTENT_IDENTITY"
      , "R.OT.PROV.8.22-31.CREATED_WISDOM"
      , "R.GA.JOHN20.28.REPRESENTATIVE_TITLE" ]
    (match compileProfileFromReadings "stress_paranoid_base" "" paranoidBase standardPhilologyDossiers,
           compileProfileFromReadings "stress_paranoid_plus" ""
             (paranoidBase ++ ["R.GA.MARK14.62.DIVINE_ENTHRONEMENT"]) standardPhilologyDossiers with
      | .ok pBase, .ok pPlus =>
        (evalHinge3 pBase).status == .creatorFavored &&
        (evalHinge3 pPlus).status == .creatorFavored &&
        decide (pBase.hinge3PrerogativeBF < pPlus.hinge3PrerogativeBF)
      | _, _ => false) &&
    matchesHinge3 ["R.GA.JOHN1.CREATOR_LOGOS"] .creatorFavored 13 &&
    matchesHinge3 ["R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN20.28.DIVINE_ADDRESS"] .creatorFavored (299 / 12) &&
    matchesHinge3 ["R.GA.JOHN1.CREATOR_LOGOS", "R.GA.JOHN20.28.DIVINE_ADDRESS",
      "R.CC.2JOHN.INCARNATIONAL_SAFEGUARDING_BOUNDARY"] .creatorFavored (6877 / 144) &&
    empiricalJointLR (1 / 10) [100, 1] == 100 &&
    empiricalJointLR empiricalCrossStreamRate_4gramExcess [13, 13, 13, 0] == 0 &&
    empiricalJointLR (1 / 3) [1 / 2, 1 / 3] == 1 / empiricalJointLR (1 / 3) [2, 3] &&
    classLRWithCreatorRate (13 / 14) .soleCosmicCreator == empiricalClassLR .soleCosmicCreator &&
    decide (classLRWithCreatorRate (3 / 4) .soleCosmicCreator < empiricalClassLR .soleCosmicCreator)),
   ("Track A Catch A1: replacement dossier cannot un-veto Luke 17 misreading from standardPhilologyDossiers",
    let luke17Misread := "R.GA.LUKE17.3-4.UNCONDITIONAL_TRUST_RESTORATION_MISREADING"
    let unveto : PhilologicalDossier :=
      { (default : PhilologicalDossier) with
        dossierId := "PHIL.TEST.UNVETO_LUKE17"
        readingVerdicts :=
          [ { readingId? := some luke17Misread
              readingLabel := "Forged un-veto"
              status := .linguisticallyAdmissible
              grammaticalReason := "Adversarial replacement dossier test" } ] }
    !(compileProfileFromReadings "stress_unveto_raw" "" [luke17Misread] [unveto]).isOk &&
    !(compileCertifiedProfileFromReadings "stress_unveto_cert" "" [luke17Misread] [unveto]).isOk &&
    !(evaluateProfile { neutralCalibrationBase with activeReadings := [luke17Misread] }
      [unveto]).isPhilologicallyAdmissible &&
    !(evaluateExploratoryProfile { neutralCalibrationBase with activeReadings := [luke17Misread] }
      [unveto]).evaluation.isPhilologicallyAdmissible),
   ("Track A Catch A2: evalHinge3 checks isUnsatOrInvalid before positive factor checks",
    let s := invalidProfileSentinel "bad" "bad"
    let s1 := { s with hinge3PrerogativeBF := 1 }
    let s13 := { s with hinge3PrerogativeBF := 13 }
    let sRel := applyRelationalReading s "R.PREM.H3.PREROGATIVE_CLEARS_PENALTY"
    (evalHinge3 s1).status == .inconsistentProfile && (evalHinge3 s1).witnessTheorem.isNone &&
    (evalHinge3 s13).status == .inconsistentProfile && (evalHinge3 s13).witnessTheorem.isNone &&
    (evalHinge3 sRel).status == .inconsistentProfile && (evalHinge3 sRel).witnessTheorem.isNone),
   ("Track A Catches A3, A4, A5: UNSAT sentinel synthesis, strict default forward evaluators, and registered source provenance",
    let conflict := [("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 1)]
    let univPermA :=
      [ ("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.ROM.5.18-19", 0)
      , ("SRC.NT.1COR.15.12-28", 0), ("SRC.NT.REV.20.10-15", 2) ]
    let univPermB :=
      [ ("SRC.NT.REV.20.10-15", 2), ("SRC.NT.1COR.15.12-28", 0)
      , ("SRC.NT.ROM.5.18-19", 0), ("SRC.NT.MATT.25.41-46", 2) ]
    let fakeCorpus : List ForwardPremiseCompiler.ParsedSemanticClause :=
      [ { (default : ForwardPremiseCompiler.ParsedSemanticClause) with
          sourceId := "SRC.FAKE.ROM5"
          branches := [default] } ]
    !(ForwardPremiseCompiler.synthesizePremiseReadingsChecked conflict
        ForwardPremiseCompiler.canonicalSemanticCorpus).isOk &&
    ForwardPremiseCompiler.synthesizePremiseReadings conflict
        ForwardPremiseCompiler.canonicalSemanticCorpus == ["R.PREM.UNSAT_CONFLICT_SENTINEL"] &&
    !(compileCertifiedProfileFromReadings "stress_unsat_synth" ""
        (ForwardPremiseCompiler.synthesizePremiseReadings conflict
          ForwardPremiseCompiler.canonicalSemanticCorpus)).isOk &&
    ForwardPremiseCompiler.evalForwardHinge3 [("SRC.NT.JOHN.1.1-18", 0)] == .inconsistentProfile &&
    ForwardPremiseCompiler.evalForwardHinge4 conflict == .inconsistentProfile &&
    ForwardPremiseCompiler.evalForwardHinge3Exploratory [("SRC.NT.JOHN.1.1-18", 0)] == .creatorFavored &&
    (ForwardPremiseCompiler.endToEndLanguageToMathMap.find?
      (fun ch => ch.chainId == "E2E.07.HINGE3_CHRISTOLOGY")).any
      (fun ch => (ch.stage5_logicAxisAndVerdict.splitOn "Exploratory").length > 1) &&
    !(ForwardPremiseCompiler.validateBranchChoices [("SRC.FAKE.ROM5", 0)] fakeCorpus).isOk &&
    !(ForwardPremiseCompiler.compileTextToLogicProfileChecked [] fakeCorpus).isOk &&
    (ForwardPremiseCompiler.compileTextToLogicProfileChecked univPermA
        ForwardPremiseCompiler.canonicalSemanticCorpus).isOk &&
    ForwardPremiseCompiler.compileTextToLogicProfileChecked univPermA
        ForwardPremiseCompiler.canonicalSemanticCorpus ==
      ForwardPremiseCompiler.compileTextToLogicProfileChecked univPermB
        ForwardPremiseCompiler.canonicalSemanticCorpus),
   ("Track A Catch A6 & Finding 2.1: passageSpecific double-charge blocks Pliny, Kefar Othnay, Melito, Polycarp, and Matt 28:18",
    (normalizeHinge3Clauses ["R.HIS.PLINY.DIVINE_WORSHIP", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge &&
    (normalizeHinge3Clauses ["R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS", "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge &&
    (normalizeHinge3Clauses ["R.HISC.MELITO.PRENICENE_CREATOR_LITURGY", "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge &&
    (normalizeHinge3Clauses ["R.HISC.POLYCARP.WORSHIP_BOUNDARY", "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION"]
      .standard .passageSpecific).hasDoubleCharge &&
    (normalizeHinge3Clauses ["R.SYN.MARK.13.32.KENOSIS", "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE"]
      .standard .globalClause).hasDoubleCharge),
   ("Astra v2 Items 1, 4, 5, 6: shared-voice crossover, Mark 13:32 strict H3, Matthew 25 dup fail-closed, domain-invalid direct evaluator guard",
    let badDomain := { neutralCalibrationBase with
      hinge5ReserveWeight := 2
      hinge3PrerogativeBF := 2 }
    let badEv := evaluateProfile badDomain standardPhilologyDossiers
    let matt25_20 := [("SRC.NT.MATT.25.41-46", 2), ("SRC.NT.MATT.25.41-46", 0)]
    let matt25_02 := [("SRC.NT.MATT.25.41-46", 0), ("SRC.NT.MATT.25.41-46", 2)]
    let h3CreatorBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
      , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    sharedVoiceMarginalLR (1 / 2) (2 / 3) (1 / 3) 2 == 5 / 2 &&
    decide (sharedVoiceMarginalLR (199 / 200) (13 / 14) (1 / 14) 5 < 16) &&
    decide (16 < empiricalJointLR (199 / 200) (List.replicate 5 13)) &&
    !profileDomainsValid badDomain &&
    badDomain.isUnsatOrInvalid &&
    (evalHinge3 badDomain).status == .inconsistentProfile &&
    (evalHinge3 badDomain).witnessTheorem.isNone &&
    !badEv.isReadingConsistent &&
    (evalHinge1 badDomain).status == .inconsistentProfile &&
    (evalHinge1 badDomain).witnessTheorem.isNone &&
    ForwardPremiseCompiler.synthesizePremiseReadings matt25_20
      ForwardPremiseCompiler.canonicalSemanticCorpus == ["R.PREM.UNSAT_CONFLICT_SENTINEL"] &&
    ForwardPremiseCompiler.synthesizePremiseReadings matt25_02
      ForwardPremiseCompiler.canonicalSemanticCorpus == ["R.PREM.UNSAT_CONFLICT_SENTINEL"] &&
    (match ForwardPremiseCompiler.compileTextToLogicProfileChecked
        h3CreatorBranches ForwardPremiseCompiler.canonicalHinge3CertifiedCorpus with
      | .ok p =>
        let ev := evaluateProfile p standardPhilologyDossiers
        ev.isPhilologicallyAdmissible && ev.isReadingConsistent &&
        (evalHinge3 p).status == .creatorFavored
      | .error _ => false)),
   ("Astra v3 Items 1, 2, 4, 5, 6: limitation-only 1/8 H3, public certified evalForwardHinge3, Planck/empty/dup corpus rejection, raw Genesis 99 UNSAT, sharedVoice n=0",
    let limOnlyKenosis :=
      [ ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let h3CreatorBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 0), ("SRC.NT.COL.1.15-20", 0)
      , ("SRC.NT.SYN.MARK.13.32", 0), ("SRC.NT.SYN.MATT.24.36", 0)
      , ("SRC.NT.JA.JOHN.14.15-28", 0) ]
    let h3AgentBranches :=
      [ ("SRC.NT.JOHN.1.1-18", 1), ("SRC.NT.COL.1.15-20", 1)
      , ("SRC.NT.SYN.MARK.13.32", 1), ("SRC.NT.SYN.MATT.24.36", 1)
      , ("SRC.NT.JA.JOHN.14.15-28", 1) ]
    let planckClause : ForwardPremiseCompiler.ParsedSemanticClause :=
      { (default : ForwardPremiseCompiler.ParsedSemanticClause) with
        sourceId := "SRC.EMP.PLANCK.2018"
        branches := [⟨"Injected Univ", "Test", .atom .universalRestoration⟩] }
    let dupContestedCorpus :=
      ForwardPremiseCompiler.canonicalHinge3CertifiedCorpus ++
        ForwardPremiseCompiler.canonicalContestedHinge3Clauses.map fun c =>
          { c with branches := c.branches.take 1 }
    let gen99RawFs := ForwardPremiseCompiler.compileCorpusFormulas .strictScoped
      [("SRC.OT.GEN.1.1-3", 99)] ForwardPremiseCompiler.canonicalSemanticCorpus
    sharedVoiceMarginalLR 1 (13 / 14) (1 / 14) 0 == 1 &&
    ForwardPremiseCompiler.evalForwardHinge3 limOnlyKenosis == .commissionedAgentFavored &&
    ForwardPremiseCompiler.evalForwardHinge3 h3CreatorBranches == .creatorFavored &&
    ForwardPremiseCompiler.evalForwardHinge3 h3AgentBranches == .commissionedAgentFavored &&
    (match ForwardPremiseCompiler.compileTextToLogicProfileChecked
        limOnlyKenosis ForwardPremiseCompiler.canonicalHinge3CertifiedCorpus with
      | .ok p => (evalHinge3 p).status == .commissionedAgentFavored && decide (hinge3PosteriorOdds p = 1 / 8)
      | .error _ => false) &&
    !(ForwardPremiseCompiler.validateCorpusSources []).isOk &&
    !(ForwardPremiseCompiler.validateCorpusSources [planckClause]).isOk &&
    !(ForwardPremiseCompiler.validateCorpusSources dupContestedCorpus).isOk &&
    !ForwardPremiseCompiler.isSatisfiable gen99RawFs &&
    ForwardPremiseCompiler.synthesizePremiseReadingsFromFormulas gen99RawFs ==
      ["R.PREM.UNSAT_CONFLICT_SENTINEL"]),
   ("universal frame", !equivalenceCollapses true),
   ("duplicated factor of two", !duplicatePreservesVerdict (0,2,1,0)),
   ("retaliation after recusal", !recusalSuffices ⟨4⟩),
   ("equal totals with opposite redress", !totalDecidesRedress (0,3)),
   ("mixed closed population", !closureForcesOneRival (0,1)),
   ("isolated root", !acyclicConeOmitsRoot (⟨0⟩, 0)),
   ("identity frame with a high bit", modalIdentity 25),
   ("empty counts have no binary law", (normalizeBinary 0 0).isNone && shannon (0,0)),
   ("closing a five-vertex chain creates a cycle", rejectsCycleMutation),
   ("rigidity flip on the identity cell", !allSixteenSwitchesAdmissible ⟨7⟩),
   ("three witnesses with one shared equivocator", !twoFPlusOneSufficesForByzantineHonestOverlap (0, true)),
   ("five witnesses with one shared equivocator", !twoFPlusOneSufficesForByzantineHonestOverlap (0, false))]

/-- Live Catch A7 regression: deleting `KripkeFrame.mk.inj` from a
`TarjanAuditSummary` cache MUST trigger `missingFromTarjan` inside
`DDF.Meta.TarjanAxiomAudit.checkLeanCollectAxiomsSubset` rather than silently
defaulting to `(0, #[])`. -/
private def checkTarjanMissingCacheDetection : IO Bool := do
  Lean.initSearchPath (← Lean.findSysroot)
  let modName : Lean.Name := `DDF.Foundations.ModalAndOntology
  let targetDecl : Lean.Name := `DDF.Foundations.ModalAndOntology.KripkeFrame.mk.inj
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false)
  let summary := DDF.Meta.TarjanAxiomAudit.auditEnvironmentTarjan
    env (fun m => m == modName) (fun _ => "Foundations") ["Foundations"]
  let hasTarget := (summary.declAxioms.get? targetDecl).isSome
  let cleanDiff := DDF.Meta.TarjanAxiomAudit.checkLeanCollectAxiomsSubset
    env (fun m => m == modName) summary
  let tamperedSummary : DDF.Meta.TarjanAxiomAudit.TarjanAuditSummary :=
    { summary with declAxioms := summary.declAxioms.erase targetDecl }
  let tamperedDiff := DDF.Meta.TarjanAxiomAudit.checkLeanCollectAxiomsSubset
    env (fun m => m == modName) tamperedSummary
  let detected := tamperedDiff.missingFromTarjan.any fun p => p.2 == targetDecl
  return hasTarget && cleanDiff.missingFromTarjan.isEmpty &&
    cleanDiff.tarjanUnderReports.isEmpty && detected

/-- Live Astra v2 Item 8 regression: looking up a nonexistent declaration in
`DDF.Meta.TarjanAxiomAudit.collectTarjan` MUST fail loudly (NOT cached in
`done` as `(0, #[])`, recorded in `unresolved`, and returning a non-empty
`unresolvedNameDefect` forbidden array). -/
private def checkTarjanUnresolvedNameDetection : IO Bool := do
  Lean.initSearchPath (← Lean.findSysroot)
  let modName : Lean.Name := `DDF.Foundations.ModalAndOntology
  let ghostDecl : Lean.Name := `DDF.Nonexistent.AstraV2GhostDecl
  let env ← Lean.importModules #[{ module := modName }] {} (loadExts := false)
  let fullEnv := env.setExporting false
  let ((_, (_, bad)), st) :=
    (DDF.Meta.TarjanAxiomAudit.collectTarjan fullEnv ghostDecl).run
      (DDF.Meta.TarjanAxiomAudit.TarjanState.withCapacity 64)
  let notCached := (st.done.get? ghostDecl).isNone
  let trackedUnresolved := st.unresolved.contains ghostDecl
  let flaggedDefect := bad.contains (DDF.Meta.TarjanAxiomAudit.unresolvedNameDefect ghostDecl)
  return notCached && trackedUnresolved && flaggedDefect

/-- Live Astra v3 Item 7 regression: reusing a `TarjanState` populated in one
environment (`DDF.Foundations.ModalAndOntology`) inside a second environment
lacking `KripkeFrame.mk.inj` (`Lean.mkEmptyEnvironment`) MUST check
`fullEnv.find?` BEFORE returning a cache hit from `done`, recording the missing
declaration in `unresolved` and returning `unresolvedNameDefect`. -/
private def checkTarjanCrossEnvCacheDetection : IO Bool := do
  Lean.initSearchPath (← Lean.findSysroot)
  let modName : Lean.Name := `DDF.Foundations.ModalAndOntology
  let targetDecl : Lean.Name := `DDF.Foundations.ModalAndOntology.KripkeFrame.mk.inj
  let env1 ← Lean.importModules #[{ module := modName }] {} (loadExts := false)
  let fullEnv1 := env1.setExporting false
  let ((_, (_, bad1)), st1) :=
    (DDF.Meta.TarjanAxiomAudit.collectTarjan fullEnv1 targetDecl).run
      (DDF.Meta.TarjanAxiomAudit.TarjanState.withCapacity 64)
  let cachedInSt1 := (st1.done.get? targetDecl).isSome && bad1.isEmpty
  let emptyEnv ← Lean.mkEmptyEnvironment
  let ((_, (_, bad2)), st2) :=
    (DDF.Meta.TarjanAxiomAudit.collectTarjan (emptyEnv.setExporting false) targetDecl).run st1
  let trackedUnresolved := st2.unresolved.contains targetDecl
  let flaggedDefect := bad2.contains (DDF.Meta.TarjanAxiomAudit.unresolvedNameDefect targetDecl)
  return cachedInSt1 && trackedUnresolved && flaggedDefect

/-- Execute all fixed regressions, randomized Plausible properties, and
intentional mutation-detection checks across both fixed seeds (1801, 1802).
Note: `Detected <mutation> ... issue: false does not hold` lines confirm that
the test harness successfully caught each planted false claim. -/
def runAll : IO UInt32 := do
  let mut failed := false
  Lean.initSearchPath (← Lean.findSysroot)
  let textEnv ← Lean.importModules #[{ module := `DDF.Kernel.TextLogic.Corpus }] {} (loadExts := false)
  match ← DDF.Kernel.TextLogicBridge.verify textEnv with
  | .error msg => IO.eprintln msg; failed := true
  | .ok _ => IO.println "TextLogic stress and provenance gates PASS"
  match DDF.Kernel.TextLogicBridge.Corpus.registry.bind DDF.Kernel.TextLogicBridge.Corpus.negativeControls with
  | .error msg => IO.eprintln msg; failed := true
  | .ok _ => IO.println "Full corpus mutation checks passed for every block and dossier"
  for (label, passed) in regressions do
    unless passed do
      IO.eprintln s!"Regression failed for {label}"
      failed := true
  let a7Ok ← checkTarjanMissingCacheDetection
  unless a7Ok do
    IO.eprintln "Regression failed for Track A Catch A7: Tarjan missing-cache detection on KripkeFrame.mk.inj"
    failed := true
  let a8Ok ← checkTarjanUnresolvedNameDetection
  unless a8Ok do
    IO.eprintln "Regression failed for Astra v2 Item 8: Tarjan unresolved-name lookup must fail loudly"
    failed := true
  let v3Item7Ok ← checkTarjanCrossEnvCacheDetection
  unless v3Item7Ok do
    IO.eprintln "Regression failed for Astra v3 Item 7: Tarjan cross-environment cache lookup must detect missing declaration"
    failed := true
  for seed in [1801, 1802] do
    for test in properties ++ mutations do
      try
        unless ← test.run seed do failed := true
      catch err =>
        IO.eprintln s!"Error in {test.label}, seed {seed}, {err}"
        failed := true
  if failed then return 1
  IO.println s!"Passed {regressions.length + 3} fixed checks ({regressions.length} pure + 3 live IO Tarjan), {properties.length} properties × {trials} trials × 2 seeds, and {mutations.length} mutations per seed."
  return 0

end DDF.Stress

def main : IO UInt32 := DDF.Stress.runAll

-- Execute the same entry point when Lean checks this file directly.
#eval do
  unless (← main) == 0 do throw (IO.userError "DDF stress suite failed")
