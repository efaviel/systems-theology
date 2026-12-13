import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.Reality.TimeCausationAndPersistence
import DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk

/-!
# Homes, Ecosystems, Records, and Care

- **Purpose:** Formal models of household travel/time budgets, ecological regime collapse, FAO SOFI interval arithmetic (`733` inside `[713, 757]`, exact arithmetic midpoint `735`), data-lineage propagation, diagnostic accuracy, and clinical-care boundaries.
- **Claims and Loci Covered:** Chapters 34 to 37 (`c34-decision`, `c35-supply`, `c35-table`, `c36-measures`, `c37-seizures`); Appendix B Claims `34`, `47`, `51`, `52`, and `53`.
- **Formal Boundaries:** Numerical checks separate reported empirical intervals from constructed witnesses; finite audit histories cannot certify ecological or algorithmic compliance without structural bounds.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.CoalitionResistantWhistleblowingAndCompressedRisk` (`compressed_report_preserves_all_risks_iff`), `DDF.Extensions.IntergenerationalObligationsAndEcology`, `DDF.FrontierDiscovery.UniversalCalibrationAndOmnipredictionBounds`.
-/

namespace DDF.CitiesEcologyDigitalCare

namespace City

open DDF.Foundations.ResourceAllocationAndFairness

/-- Minimum minutes required from one caregiver in disjoint parts of the day.
    Work travel already counted here is excluded from the extra service trip. -/
structure HouseholdDay where
  sleep : Nat
  work : Nat
  care : Nat
  workTravel : Nat

def HouseholdDay.committed (d : HouseholdDay) : Nat :=
  d.sleep + d.work + d.care + d.workTravel

/-- A complete option includes both legs and the time spent at the service.
    A connection includes safe boarding, opening hours and usable return. -/
structure Journey where
  outward : Nat
  appointment : Nat
  homeward : Nat
  connected : Prop

def Journey.minutes (j : Journey) : Nat := j.outward + j.appointment + j.homeward

structure Service where
  offered : Prop
  option : Journey → Prop

/-- Test each round trip against the same caregiver's day. Alternative trips
    do not consume one another's time. -/
def FitsDay (d : HouseholdDay) (j : Journey) : Prop :=
  BudgetFeasible {()} (fun _ => d.committed) (fun _ => j.minutes) (24 * 60)

theorem fitsDay_iff (d : HouseholdDay) (j : Journey) :
    FitsDay d j ↔ d.committed + j.minutes ≤ 24 * 60 := by
  simp [FitsDay, budgetFeasible_iff, FloorOn, DDF.Foundations.OrderAndLattices.FloorOn]

def RealAccess (d : HouseholdDay) (s : Service) : Prop :=
  s.offered ∧ ∃ j, s.option j ∧ j.connected ∧ FitsDay d j

/-- An infeasible lower bound must cover every connected alternative. A single
    expensive route cannot exclude a shorter usable route. -/
theorem journey_lower_bound_excludes_access (d : HouseholdDay) (s : Service)
    (minimum : Nat)
    (hLower : ∀ j, s.option j → j.connected → minimum ≤ j.minutes)
    (hSlack : 24 * 60 - d.committed < minimum) :
    (∀ j, s.option j → j.connected → 24 * 60 < d.committed + j.minutes) ∧
      ¬ RealAccess d s := by
  have over j (hj : s.option j) (hc : j.connected) :
      24 * 60 < d.committed + j.minutes := by
    have := hLower j hj hc
    omega
  refine ⟨over, ?_⟩
  rintro ⟨_, j, hj, hc, hFit⟩
  exact (Nat.not_lt_of_ge ((fitsDay_iff d j).mp hFit)) (over j hj hc)

/-- Constructed example. Switching the return connection saves 30 minutes
    on the same offered service and brings the day exactly to its limit. -/
theorem return_connection_changes_access :
    ∃ (d : HouseholdDay) (slow fast : Journey) (before after : Service),
      before.offered ∧ after.offered ∧ slow.connected ∧ fast.connected ∧
      (∀ j, before.option j ↔ j = slow) ∧
      (∀ j, after.option j ↔ before.option j ∨ j = fast) ∧
      slow.outward = fast.outward ∧ slow.appointment = fast.appointment ∧
      slow.homeward = fast.homeward + 30 ∧
      d.committed + slow.minutes = 1470 ∧ d.committed + fast.minutes = 1440 ∧
      ¬ RealAccess d before ∧ RealAccess d after := by
  let d : HouseholdDay := ⟨480, 480, 300, 60⟩
  let slow : Journey := ⟨45, 30, 75, True⟩
  let fast : Journey := { slow with homeward := 45 }
  let before : Service := ⟨True, fun j => j = slow⟩
  let after : Service := ⟨True, fun j => j = slow ∨ j = fast⟩
  refine ⟨d, slow, fast, before, after, trivial, trivial, trivial, trivial,
    fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl, rfl, rfl, ?_,
    trivial, fast, Or.inr rfl, trivial, (fitsDay_iff d fast).2 (by decide)⟩
  apply (journey_lower_bound_excludes_access d before 150 ?_ (by decide)).2
  rintro j (rfl : j = slow) _
  decide

/-- Even a journey inside the day can miss its connection. -/
theorem spare_time_does_not_supply_a_connection :
    ∃ (d : HouseholdDay) (s : Service) (j : Journey), s.offered ∧ s.option j ∧
      d.committed + j.minutes < 24 * 60 ∧ ¬ RealAccess d s := by
  let j : Journey := ⟨20, 30, 20, False⟩
  refine ⟨⟨480, 480, 300, 60⟩, ⟨True, fun x => x = j⟩, j, trivial, rfl, by decide, ?_⟩
  rintro ⟨_, x, (rfl : x = j), hc, _⟩
  exact hc

/-- Chapter 34 (`c34-decision`). Both capital totals exclude annual upkeep. -/
theorem crossing_capital_accounts :
    210000 + 30000 = (240000 : Nat) ∧
    206000 + 4000 + 30000 = (240000 : Nat) ∧
    (240000 : Nat) < 206000 + 4000 + 160000 := by decide

end City

namespace Ecology

inductive Stock where
  | depleted | established
  deriving DecidableEq

/-- Chapter 35 (`c35-table`). A parcel can require equipment absent from a home. -/
structure Provision where
  safe : Bool
  received : Bool
  needsCooker : Bool
  servings : Nat := 1

def usableMeal (p : Provision) (hasCooker : Bool) : Bool :=
  p.safe && p.received && (!p.needsCooker || hasCooker)

/-- Kitchen equipment and the livelihood requirements of the affected workers
    are fixed across the two plans. Household and worker indices name recipients. -/
structure Community where
  hasCooker : Nat → Bool
  livelihoodDue : Nat → Nat

structure Regime where
  next : Stock → Stock
  /-- A feeding event in which the prey suffers. -/
  predation : Stock → Bool
  /-- Severe husbandry injury, measured separately from natural predation. -/
  avoidableInjury : Stock → Bool
  food : Nat → Provision
  workerPay : Nat → Nat
  husbandryCost : Nat
  husbandryFunding : Nat

def Regime.usableServings (r : Regime) (c : Community) (home : Nat) : Nat :=
  let p := r.food home
  if usableMeal p (c.hasCooker home) then p.servings else 0

def evolve (r : Regime) (s : Stock) : Nat → Stock
  | 0 => s
  | n + 1 => r.next (evolve r s n)

/-- Persistence from equilibrium and eventual return after any modeled shock. -/
def Resilient (r : Regime) : Prop :=
  (∀ n, evolve r .established n = .established) ∧
  ∀ s, ∃ t, ∀ n, t ≤ n → evolve r s n = .established

/-- The example serves twelve homes and funds the livelihoods of two workers. -/
def farmCommunity : Community :=
  ⟨fun home => decide (6 ≤ home), fun worker => if worker < 2 then 4 else 0⟩

def managed (crowded : Bool) : Regime :=
  { next := fun _ => .established
    predation := fun _ => true
    avoidableInjury := fun _ => crowded
    food := fun home => ⟨true, decide (home < 12), false, 1⟩
    workerPay := farmCommunity.livelihoodDue
    husbandryCost := if crowded then 8 else 10
    husbandryFunding := if crowded then 8 else 10 }

/-- A sufficient welfare comparison. The reform removes established-stock
    injury, introduces none elsewhere, and preserves the other affected goods. -/
structure SaferAlternative (c : Community) (current candidate : Regime) : Prop where
  priorInjury : current.avoidableInjury .established = true
  injuryRemoved : candidate.avoidableInjury .established = false
  noNewInjury : ∀ s, candidate.avoidableInjury s = true → current.avoidableInjury s = true
  stockRecovers : Resilient candidate
  predationPreserved : candidate.predation = current.predation
  foodPreserved : ∀ home, current.usableServings c home ≤ candidate.usableServings c home
  workersFunded : ∀ w, max (c.livelihoodDue w) (current.workerPay w) ≤ candidate.workerPay w
  reformFunded : candidate.husbandryCost ≤ candidate.husbandryFunding

theorem managed_resilient (crowded : Bool) : Resilient (managed crowded) := by
  constructor
  · intro n
    cases n <;> rfl
  · intro s
    refine ⟨1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n => rfl

theorem managed_reform_is_safer :
    SaferAlternative farmCommunity (managed true) (managed false) := by
  exact ⟨rfl, rfl, fun _ h => Bool.noConfusion h, managed_resilient false,
    rfl, fun _ => le_rfl, fun _ => le_of_eq (max_self _), le_rfl⟩

/-- Replacing twelve recipients with twelve others, delivering uncookable
    food to the original homes, dropping a worker, and depleting the stock
    each independently defeat the proposed reform. -/
theorem managed_reform_rejects_losses :
    let safe := managed false
    let qualifies := SaferAlternative farmCommunity (managed true)
    ¬ qualifies { safe with food := fun h => ⟨true, decide (12 ≤ h ∧ h < 24), false, 1⟩ } ∧
    ¬ qualifies { safe with food := fun h => { safe.food h with needsCooker := true } } ∧
    ¬ qualifies { safe with workerPay := fun w => if w = 0 then 0 else safe.workerPay w } ∧
    ¬ qualifies { safe with next := fun _ => .depleted } := by
  exact ⟨fun h => (by decide : ¬ 1 ≤ 0) (h.foodPreserved 0),
    fun h => (by decide : ¬ 1 ≤ 0) (h.foodPreserved 0),
    fun h => (by decide : ¬ 4 ≤ 0) (h.workersFunded 0),
    fun h => Stock.noConfusion (h.stockRecovers.1 1)⟩

/-- The welfare premise concerns avoidable harm within a practice. The witness
    also has predation at every time, including after recovery from depletion. -/
theorem resilience_does_not_establish_goodness (Good : Regime → Prop)
    (Feasible : Regime → Prop) (hSaferFeasible : Feasible (managed false))
    (hAvoidable : ∀ r alt, Feasible alt → SaferAlternative farmCommunity r alt → ¬ Good r) :
    ∃ r, Resilient r ∧ (∀ n, r.predation (evolve r .depleted n) = true) ∧
      (∀ n, r.avoidableInjury (evolve r .established n) = true) ∧ ¬ Good r := by
  exact ⟨managed true, managed_resilient true, fun _ => rfl, fun _ => rfl,
    hAvoidable (managed true) (managed false) hSaferFeasible managed_reform_is_safer⟩

/-- An explicit interpretation of one moral test gives different verdicts
    with identical dynamics and predation. Both regimes recover from a shock. -/
theorem welfare_countermodel :
    ∃ (passesWelfare : Regime → Prop) (injurious safer : Regime),
      Resilient injurious ∧ Resilient safer ∧
      injurious.next = safer.next ∧ injurious.predation = safer.predation ∧
      ¬ passesWelfare injurious ∧ passesWelfare safer := by
  exact ⟨fun r => r.avoidableInjury .established = false, managed true,
    managed false, managed_resilient true, managed_resilient false, rfl, rfl,
    Bool.noConfusion, rfl⟩

theorem preparation_changes_provision :
    ∃ parcel meal : Provision, parcel.safe = true ∧ parcel.received = true ∧
      usableMeal parcel false = false ∧ usableMeal parcel true = true ∧
      meal.safe = parcel.safe ∧ meal.received = parcel.received ∧
      usableMeal meal false = true ∧ usableMeal meal true = true := by
  exact ⟨⟨true, true, true, 1⟩, ⟨true, true, false, 1⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Chapter 35 (`c35-supply`). A reported estimate can lie inside an interval
    without bisecting it. Doubling avoids any rounding convention. -/
theorem hunger_interval_check :
    713 ≤ (733 : Nat) ∧ (733 : Nat) ≤ 757 ∧
    2 * (735 : Nat) = 713 + 757 ∧ 2 * (733 : Nat) ≠ 713 + 757 := by decide

end Ecology

namespace Digital

open DDF.Foundations.CausalGraphsAndProvenance
open DataLineage
open DDF.Reality.InstitutionsPowerAndAccountability

/-- Three different uses of a finding about the same applicant. -/
inductive Use where
  | award | renewal | training
  deriving DecidableEq

instance : Fintype Use where
  elems := {.award, .renewal, .training}
  complete u := by cases u <;> decide

structure File where
  addressMatch : Bool
  sourceFraud : Bool
  copyFraud : Use → Bool

/-- The defective linkage copies an address comparison into the fraud field. -/
def linkByAddress (sharedAddress : Bool) : File :=
  ⟨sharedAddress, sharedAddress, fun _ => sharedAddress⟩

/-- Eligibility and actual fraud are facts about the applicant's claim.
    The address linkage reads neither when it writes its finding. -/
structure Application where
  address : Nat
  household : Nat
  eligible : Bool
  actualFraud : Bool

def compareApplications (a b : Application) : File :=
  linkByAddress (decide (a.address = b.address))

inductive Site where
  | source
  | replica (use : Use)
  deriving DecidableEq

inductive CopyEdge : Site → Site → Prop where
  | publish (u : Use) : CopyEdge .source (.replica u)

def lineage : RankedDAG Site where
  edges := CopyEdge
  rank
    | .source => 0
    | .replica _ => 1
  rank_lt _ _ edge := by
    cases edge
    exact Nat.zero_lt_one

def snapshot (f : File) : Site → Bool
  | .source => f.sourceFraud
  | .replica u => f.copyFraud u

def reader (site : Site) : DecisionRule Site Bool Bool := ⟨site, id⟩

/-- True means an adverse decision, or a positive label in the training set.
    An agency specifies which copy each decision consults. -/
def adverse (reads : Use → Use) (f : File) (u : Use) : Bool :=
  (reader (.replica (reads u))).run (snapshot f)

theorem adverse_eq_run (reads : Use → Use) (f : File) (u : Use) :
    adverse reads f u = (reader (.replica (reads u))).run (snapshot f) := rfl

structure AwardCase where
  claimant : Application
  record : File
  awardReceived : Bool

def AwardCase.Outstanding (c : AwardCase) : Prop :=
  c.claimant.eligible = true ∧ c.claimant.actualFraud = false ∧ c.awardReceived = false

def AwardCase.applyLink (c : AwardCase) (neighbor : Application) : AwardCase :=
  { c with record := compareApplications c.claimant neighbor }

/-- Hold the applicant, neighbor, true address match, receipt and reader
    fixed. Inferring fraud from the match changes every verdict on the same
    unpaid claim, including the award decision. -/
theorem true_match_propagates_false_finding :
    ∃ (before : AwardCase) (neighbor : Application),
      before.claimant.household ≠ neighbor.household ∧ before.claimant.address = neighbor.address ∧
      neighbor.eligible = true ∧ neighbor.actualFraud = false ∧
      let after := before.applyLink neighbor
      before.Outstanding ∧ after.Outstanding ∧ after.claimant = before.claimant ∧
      before.record.addressMatch = true ∧ after.record.addressMatch = true ∧
      before.record.sourceFraud = false ∧ after.record.sourceFraud = true ∧
      after.record.sourceFraud ≠ after.claimant.actualFraud ∧
      ∀ reads u, adverse reads before.record u = false ∧ adverse reads after.record u = true := by
  let before : AwardCase := ⟨⟨80, 1, true, false⟩, ⟨true, false, fun _ => false⟩, false⟩
  exact ⟨before, ⟨80, 2, true, false⟩, by decide, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, by decide,
    fun _ _ => ⟨rfl, rfl⟩⟩

structure Review where
  reachable : Bool
  evidenceOfSeparateEligibleHouseholds : Bool
  authorityToReverse : Bool

def Review.effective (a : Review) : Bool :=
  a.reachable && a.evidenceOfSeparateEligibleHouseholds && a.authorityToReverse

/-- Successful review retracts the inference at its source, keeps the true
    address observation and publishes only to the selected destinations. -/
def appeal (a : Review) (publish : Use → Bool) (f : File) : File :=
  if a.effective then
    { f with sourceFraud := false,
             copyFraud := fun u => if publish u then false else f.copyFraud u }
  else f

/-- Each selected destination receives an actual copy on a certified edge. -/
def destinations (publish : Use → Bool) : List {s // lineage.edges .source s} :=
  (([Use.award, .renewal, .training].filter publish).map
    fun u => ⟨.replica u, CopyEdge.publish u⟩)

/-- Writing the address comparison at the source and publishing along all
    three edges reproduces the defective file, from any prior fraud records. -/
theorem linkage_snapshot_eq (claimant neighbor : Application) (prior : File) :
    snapshot (compareApplications claimant neighbor) = publishReplicas lineage .source
      (Function.update (snapshot prior) .source (decide (claimant.address = neighbor.address)))
      (destinations fun _ => true) := by
  funext site
  rw [publishReplicas_apply]
  cases site with
  | source => simp [snapshot, compareApplications, linkByAddress]
  | replica u => cases u <;> simp [snapshot, compareApplications, linkByAddress, destinations]

theorem appeal_snapshot_eq (a : Review) (effective : a.effective = true)
    (publish : Use → Bool) (f : File) :
    snapshot (appeal a publish f) = publishReplicas lineage .source
      (Function.update (snapshot f) .source false) (destinations publish) := by
  have allUses (u : Use) : u ∈ [Use.award, .renewal, .training] := by cases u <;> simp
  funext s
  rw [publishReplicas_apply]
  cases s with
  | source => simp [snapshot, appeal, effective, destinations, List.map_map, List.mem_map]
  | replica u =>
    simp [snapshot, appeal, effective, destinations, List.map_map, List.mem_map, allUses]

/-- Source repair can fix today's award while stale copies block renewal and
    enter training. A reviewer without a reachable path cannot fix even the award. -/
theorem partial_publication_witness :
    ∃ (a : Review) (publish : Use → Bool) (wrong : File),
      (∀ u, adverse id wrong u = true) ∧
      (appeal a publish wrong).addressMatch = true ∧
      (appeal a publish wrong).sourceFraud = false ∧
      adverse id (appeal a publish wrong) .award = false ∧
      adverse id (appeal a publish wrong) .renewal = true ∧
      adverse id (appeal a publish wrong) .training = true ∧
      adverse id (appeal { a with reachable := false } publish wrong) .award = true := by
  exact ⟨⟨true, true, true⟩, fun u => decide (u = .award), linkByAddress true,
    fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After source-only review the old reader still refuses. Rerouting that
    interpreter clears its verdict immediately. Keeping it at the replica
    clears the verdict after a certified copy from the corrected source. -/
theorem appeal_copy_or_reroute (f : File) (a : Review) (effective : a.effective = true)
    (u : Use) (stale : f.copyFraud u = true) :
    let corrected := appeal a (fun _ => false) f
    let rule := reader (.replica u)
    corrected.addressMatch = f.addressMatch ∧ rule.run (snapshot corrected) = true ∧
      ({ rule with consult := Site.source }).run (snapshot corrected) = false ∧
      ∃ final, Propagation lineage .source (snapshot corrected) (.replica u) final ∧
        rule.run final = false := by
  dsimp only
  refine ⟨by simp [appeal, effective], ?_⟩
  have sourceOnly : snapshot (appeal a (fun _ => false) f) =
      Function.update (snapshot f) .source false :=
    appeal_snapshot_eq a effective (fun _ => false) f
  rw [sourceOnly]
  have wrong : (reader (.replica u)).run (snapshot f) ≠ false := by
    change f.copyFraud u ≠ false
    simp [stale]
  obtain ⟨persists, ⟨final, copied⟩, delivered, rerouted⟩ :=
    stale_replica_repair lineage (reader (.replica u)) (snapshot f) .source false false
      (.single (CopyEdge.publish u)) wrong rfl
  exact ⟨by simpa using persists, rerouted, final, copied, delivered final copied⟩

/-- Both readers see the same file and use the same interpreter. -/
theorem changed_reader_witness :
    ∃ f : File, f.addressMatch = true ∧ f.sourceFraud = false ∧
      adverse id f .renewal = true ∧
      ({ reader (.replica .renewal) with consult := Site.source }).run (snapshot f) = false := by
  let review : Review := ⟨true, true, true⟩
  obtain ⟨address, stale, rerouted, _⟩ :=
    appeal_copy_or_reroute (linkByAddress true) review rfl .renewal rfl
  exact ⟨appeal review (fun _ => false) (linkByAddress true), address, rfl, stale, rerouted⟩

/-- Each use can consult one replica. Several uses may consult the same one. -/
def footprint (reads : Use → Use) : DecisionFootprint Use Empty :=
  ⟨Finset.univ.image reads, ∅⟩

def replicaVerdict (f : File) : Use ⊕ Empty → Bool := Sum.elim f.copyFraud Empty.elim

def publicationPatch (publish : Use → Bool) : Finset (Use ⊕ Empty) :=
  (Finset.univ.filter fun u => publish u = true).disjSum ∅

private theorem operative_replica (reads : Use → Use) (k : Use) :
    Sum.inl k ∈ (footprint reads).operative ↔ ∃ u, reads u = k := by
  simp [footprint, DecisionFootprint.operative, Finset.mem_image]

private theorem live_footprint (reads : Use → Use) : (footprint reads).operative.Nonempty :=
  ⟨.inl (reads .award), (operative_replica reads _).2 ⟨.award, rfl⟩⟩

/-- Every operative replay uses a consulted copy, and the award reader
    supplies a replay even if all uses happen to consult the same copy. -/
theorem reliable_iff_readers_clear (reads : Use → Use) (evaluate : Use ⊕ Empty → Bool) :
    (footprint reads).ReliableDecision evaluate false ↔
      ∀ u, evaluate (.inl (reads u)) = false := by
  rw [DecisionFootprint.reliable_iff_live_and_agrees]
  constructor
  · exact fun ⟨_, agree⟩ u => agree _ ((operative_replica reads _).2 ⟨u, rfl⟩)
  · refine fun clear => ⟨live_footprint reads, ?_⟩
    rintro (k | impossible) member
    · obtain ⟨u, rfl⟩ := (operative_replica reads k).1 member
      exact clear u
    · exact impossible.elim

/-- Actual publication implements exactly the institutional patch on the
    copy verdicts. Only stale sources in the fixed footprint require a write. -/
theorem digital_clear_iff_operative_patch (f : File) (a : Review)
    (effective : a.effective = true) (reads : Use → Use) (publish : Use → Bool) :
    (∀ u, adverse reads (appeal a publish f) u = false) ↔
      (footprint reads).staleSources (replicaVerdict f) false ⊆ publicationPatch publish := by
  have published : replicaVerdict (appeal a publish f) =
      DecisionFootprint.repairResult false (replicaVerdict f) (publicationPatch publish) := by
    funext source
    cases source with
    | inl k => simp [replicaVerdict, appeal, effective, DecisionFootprint.repairResult, publicationPatch]
    | inr impossible => exact impossible.elim
  change (∀ u, replicaVerdict (appeal a publish f) (.inl (reads u)) = false) ↔ _
  rw [← reliable_iff_readers_clear, published, DecisionFootprint.reliable_after_repair_iff]
  exact and_iff_right (live_footprint reads)

/-- For a partly repaired file, successful review needs to publish precisely
    to the extent that adverse copies still govern a use. -/
theorem consulted_errors_require_publication (f : File) (a : Review)
    (hReview : a.effective = true) (reads : Use → Use) (publish : Use → Bool) :
    (∀ u, adverse reads (appeal a publish f) u = false) ↔
      ∀ u, adverse reads f u = true → publish (reads u) = true := by
  rw [digital_clear_iff_operative_patch f a hReview]
  constructor
  · intro covered u stale
    have member := (operative_replica reads _).2 ⟨u, rfl⟩
    have wrong : replicaVerdict f (.inl (reads u)) ≠ false := by
      change f.copyFraud (reads u) = true at stale
      simp [replicaVerdict, stale]
    have patched := covered (Finset.mem_filter.mpr ⟨member, wrong⟩)
    simpa [publicationPatch] using patched
  · rintro covered (k | impossible) hs
    · obtain ⟨member, wrong⟩ := Finset.mem_filter.mp hs
      obtain ⟨u, rfl⟩ := (operative_replica reads k).1 member
      have stale : adverse reads f u = true := by simpa [replicaVerdict, adverse,
        reader, DecisionRule.run, snapshot] using wrong
      simpa [publicationPatch] using covered u stale
    · exact impossible.elim

/-- Starting with the false finding at every copy, clearing all uses needs
    effective review and publication to every copy the fixed readers consult. -/
theorem clears_all_uses_iff (a : Review) (reads : Use → Use) (publish : Use → Bool) :
    (∀ u, adverse reads (appeal a publish (linkByAddress true)) u = false) ↔
      a.effective = true ∧ ∀ u, publish (reads u) = true := by
  cases effective : a.effective with
  | true =>
    rw [consulted_errors_require_publication _ _ effective]
    simp [adverse, reader, DecisionRule.run, snapshot, linkByAddress]
  | false =>
    constructor
    · intro clear
      have award := clear .award
      simp [appeal, effective, adverse, reader, DecisionRule.run, snapshot, linkByAddress] at award
    · rintro ⟨h, _⟩
      contradiction

/-- The payment office records the payee. A separate acknowledgement names
    the receiving household. Each observation concerns this award. -/
structure Remittance where
  issuedTo : Option Nat
  confirmedBy : Option Nat

def AwardCase.Settled (c : AwardCase) (r : Remittance) : Prop :=
  r.issuedTo = some c.claimant.household ∧ c.awardReceived = true ∧
    r.confirmedBy = some c.claimant.household

/-- All readers clear the erroneous finding while the unpaid claim survives.
    Once the award actually arrives, settlement still requires the payment
    record and acknowledgement to identify this household. -/
theorem clear_verdict_precedes_confirmed_receipt (claimant : Application)
    (eligible : claimant.eligible = true) (honest : claimant.actualFraud = false)
    (a : Review) (effective : a.effective = true) (reads : Use → Use) :
    let wrong := linkByAddress true
    let cleared : AwardCase := ⟨claimant, appeal a (fun _ => true) wrong, false⟩
    let received := { cleared with awardReceived := true }
    (∀ u, adverse reads wrong u = true ∧ adverse reads cleared.record u = false) ∧
      cleared.Outstanding ∧ (∀ r, ¬ cleared.Settled r) ∧ ¬ received.Outstanding ∧
      ∀ r, received.Settled r ↔
        r.issuedTo = some claimant.household ∧ r.confirmedBy = some claimant.household := by
  have clear := (clears_all_uses_iff a reads (fun _ => true)).2 ⟨effective, fun _ => rfl⟩
  exact ⟨fun u => ⟨rfl, clear u⟩, ⟨eligible, honest, rfl⟩,
    fun _ h => Bool.noConfusion h.2.1, fun h => Bool.noConfusion h.2.2,
    fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rfl, h.2⟩⟩⟩

/-- Chapter 36 (`c36-measures`). Cross products for sensitivity, specificity and
    positive predictive value, followed by nearest-tenth percent rounding. -/
theorem classifier_counts :
    10 + 990 = (1000 : Nat) ∧ 9 + 99 = (108 : Nat) ∧
    100 * 9 = 90 * (10 : Nat) ∧ 100 * (990 - 99) = 90 * (990 : Nat) ∧
    12 * 9 = (108 : Nat) ∧ (1000 * 9 + 108 / 2) / 108 = (83 : Nat) := by decide

end Digital

namespace Care

open DDF.Reality.TimeCausationAndPersistence

/-- Visits record the patient's bodily identifier separately from observed functions. -/
structure Visit where
  bearerId : Nat
  recallIntact : Bool
  canWork : Bool

inductive Loss where
  | work | recall

def change (v : Visit) : Loss → Visit
  | .work => { v with canWork := false }
  | .recall => { v with recallIntact := false }

/-- Basic entitlements can be interpreted independently of observed abilities. -/
inductive Claim where
  | comfort | protection | supportedParticipation

def FullStanding (owed : Nat → Claim → Prop) (v : Visit) : Prop :=
  ∀ c, owed v.bearerId c

/-- Any finite course built from losses of work or recall preserves the
    particular bearer, hence every basic entitlement that bearer held. -/
theorem course_preserves_bearer_and_standing (v : Visit) (course : List Loss)
    (owed : Nat → Claim → Prop) :
    (course.foldl change v).bearerId = v.bearerId ∧
    (FullStanding owed (course.foldl change v) ↔ FullStanding owed v) := by
  have stable (start : Visit) (steps : List Loss) :
      (steps.foldl change start).bearerId = start.bearerId := by
    induction steps generalizing start with
    | nil => rfl
    | cons loss rest ih =>
      exact (ih (change start loss)).trans (by cases loss <;> rfl)
  exact ⟨stable v course, by simp only [FullStanding, stable]⟩

/-- On the continuous embodiment history the patient at the final visit is
    the same bearer, whatever the order of the recorded losses. -/
theorem course_preserves_embodied_patient (v : Visit) (course : List Loss) :
    SameBearer (DisruptionStage.before (route := .continuousEmbodiment) v.bearerId)
      (.after (course.foldl change v).bearerId) := by
  apply (DisruptionStage.sameBearer_before_after_iff _ _ _).2
  exact ((course_preserves_bearer_and_standing v course (fun _ _ => True)).1).symm

/-- Construct an actual loss of both functions for any initially entitled
    bearer. The later visit differs from the earlier visit. -/
theorem both_losses_with_full_standing (person : Nat) (owed : Nat → Claim → Prop)
    (hEntitled : ∀ c, owed person c) :
    ∃ v : Visit, v.bearerId = person ∧
      v.canWork = true ∧ v.recallIntact = true ∧ FullStanding owed v ∧
      let later := [Loss.work, Loss.recall].foldl change v
      later ≠ v ∧ later.canWork = false ∧ later.recallIntact = false ∧
        later.bearerId = v.bearerId ∧ FullStanding owed later := by
  let v : Visit := {
    bearerId := person
    recallIntact := true
    canWork := true }
  have kept := course_preserves_bearer_and_standing v [.work, .recall] owed
  refine ⟨v, rfl, rfl, rfl, hEntitled, ?_, rfl, rfl, kept.1, kept.2.mpr hEntitled⟩
  intro equal
  exact Bool.noConfusion (congrArg Visit.canWork equal)

/-- Equal basic standing and a rule requiring work or recall disagree on a
    reachable visit, even if either function suffices for the rival rule. -/
theorem functional_threshold_fails (owed : Nat → Claim → Prop)
    (hEqualStanding : ∀ person c, owed person c) :
    ¬ (∀ v, FullStanding owed v ↔ v.canWork = true ∨ v.recallIntact = true) := by
  obtain ⟨v, _, _, _, _, _, hWork, hRecall, _, hFull⟩ :=
    both_losses_with_full_standing 7 owed (hEqualStanding 7)
  intro threshold
  have passes := (threshold _).mp hFull
  exact passes.elim (fun h => Bool.noConfusion (hWork.symm.trans h))
    (fun h => Bool.noConfusion (hRecall.symm.trans h))

/-- Equal remaining capacities alone cannot identify the continuing patient. -/
theorem observed_losses_do_not_identify_a_bearer (v : Visit) :
    ∃ w : Visit, w.bearerId ≠ v.bearerId ∧
      let course := [Loss.work, Loss.recall]
      (course.foldl change v).canWork = (course.foldl change w).canWork ∧
      (course.foldl change v).recallIntact = (course.foldl change w).recallIntact := by
  exact ⟨{ v with bearerId := v.bearerId + 1 }, Nat.succ_ne_self _, rfl, rfl⟩

/-- Chapter 37 (`c37-seizures`). In hundredths, the reported ratio interval includes
    both the point estimate and the null value. The p-value is 144 thousandths. -/
theorem seizure_trial_interval_check :
    56 < (78 : Nat) ∧ 78 < (100 : Nat) ∧ 100 < (109 : Nat) ∧
    50 < (144 : Nat) ∧ 313 + 55 = (368 : Nat) := by decide

end Care

end DDF.CitiesEcologyDigitalCare
