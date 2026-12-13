import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.InstitutionsPowerAndAccountability
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress
import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier

/-!
# Economics, Law, and Peoples

- **Purpose:** Formal models of essential household provision, IMF subsidy country counts (`19` distinct countries across `22` country-product studies), UNCAC Art. 32 witness-victim scope, licensing due process, and defensive custody-loss limits.
- **Claims and Loci Covered:** Chapters 31 to 33 (`c31-winter`, `c31-fulfillment`, `c32-law`, `c33-peoples`); Appendix B Claims `42`, `43`, `44`, `45`, `48`, and `56`.
- **Formal Boundaries:** Each scenario evaluates a specified bearer, claim, or proceeding; aggregate totals cannot discharge bearer-specific obligations or substitute for fresh contemporaneous defensive reassessment after custody fails.
- **Connected Hinges and Frontier Modules:** `DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary`, `DDF.FrontierDiscovery.BearerPreservingOptimalTransportRedress` (`swapped_delivery_separation`), `DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier`.
-/

namespace DDF.EconomicsLawAndPeoples

open DDF.Foundations.ResourceAllocationAndFairness (BudgetFeasible FloorOn budgetFeasible_iff)
open DDF.Reality.InstitutionsPowerAndAccountability (EntrustedInstitution ProvisionPipeline)

/-! ## Essential heat (Chapter 31, `c31-winter` and `c31-fulfillment`) -/

/-- One household in one billing period. Heat quantities measure usable heat
by the deadline. The credit gap and the earmark are amounts of currency. -/
structure HeatCase where
  eligibleInFact : Bool
  onRegister : Bool
  creditGap : Nat
  earmarked : Nat
  essentialHeat : Nat
  receivedHeat : Nat
  positiveGap : 0 < creditGap
  positiveNeed : 0 < essentialHeat

def Entitlement (c : HeatCase) : Prop := c.eligibleInFact = true
def Allocation (c : HeatCase) : Prop := c.creditGap ≤ c.earmarked
def Delivery (c : HeatCase) : Prop := c.essentialHeat ≤ c.receivedHeat

/-- A funded household can remain cold. A successful execution with the same
eligibility, record, need and appropriation is also possible. -/
theorem entitlement_and_allocation_do_not_entail_delivery :
    ∃ c : HeatCase, Entitlement c ∧ Allocation c ∧ ¬ Delivery c ∧
      Delivery { c with receivedHeat := c.essentialHeat } := by
  refine ⟨⟨true, true, 150, 150, 10, 0, by decide, by decide⟩, rfl, ?_, ?_, ?_⟩ <;>
    simp [Allocation, Delivery]

/-- A sufficient execution chain for this credit route. Released and applied
amounts are settled by the billing deadline. The service schedule converts
currency to heat, and the final bound concerns heat received by that deadline. -/
theorem funded_credit_delivers_of_execution (c : HeatCase) (released applied : Nat)
    (service : Nat → Nat) (funded : Allocation c)
    (financeReleases : c.earmarked ≤ released) (supplierCredits : released ≤ applied)
    (gapBuysHeat : c.essentialHeat ≤ service c.creditGap)
    (serviceMonotone : Monotone service) (supplyArrives : service applied ≤ c.receivedHeat) :
    Delivery c :=
  gapBuysHeat.trans ((serviceMonotone (funded.trans (financeReleases.trans supplierCredits))).trans
    supplyArrives)

/-- A favorable appeal can correct the operative list while the claim still
lacks funding. The appeal here changes the record alone. -/
theorem successful_appeal_with_unfunded_claim :
    ∃ c : HeatCase, Entitlement c ∧ c.onRegister = false ∧
      let reviewed := { c with onRegister := true }
      reviewed.onRegister = true ∧ ¬ Allocation reviewed ∧ ¬ Delivery reviewed := by
  refine ⟨⟨true, false, 150, 0, 10, 0, by decide, by decide⟩, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [Allocation, Delivery]

/-- The 90,000 estimate is an input from the stipulated consumption records. -/
theorem winter_budget :
    300 * 150 = (45000 : Nat) ∧ 45000 + 6000 + 9000 = (60000 : Nat) ∧
    60000 + 30000 = (90000 : Nat) ∧ 20 * 150 = (3000 : Nat) ∧
    3000 + 6000 = (9000 : Nat) ∧ 50 * 150 = (7500 : Nat) ∧
    6000 + 1500 = (7500 : Nat) := by decide

/-- Feasibility counts whole household credits. Administration has already
been paid, so the remaining reserve bears zero additional fee per credit. -/
def WinterCreditsFeasible (households reserve : Nat) : Prop :=
  BudgetFeasible (Finset.range households) (fun _ => 150) (fun _ => 0) reserve

theorem winter_credits_feasible_iff (households reserve : Nat) :
    WinterCreditsFeasible households reserve ↔ households * 150 ≤ reserve := by
  simp [WinterCreditsFeasible, budgetFeasible_iff, FloorOn, DDF.Foundations.OrderAndLattices.FloorOn]

/-- Forty households can be funded. Every feasible selection leaves at least
ten of the fifty without a full credit, even if partial payments are allowed. -/
theorem remaining_reserve_bound (funded : Nat) (hBudget : WinterCreditsFeasible funded 6000) :
    WinterCreditsFeasible 40 6000 ∧ funded + 10 ≤ 50 := by
  have cost := (winter_credits_feasible_iff ..).mp hBudget
  exact ⟨(winter_credits_feasible_iff ..).mpr (by decide), by omega⟩

/-- Exactly 1,500 in supplemental funds suffices to credit all fifty accounts.
This portfolio measures currency. Heating a home still requires the service
conversion and timely supply in `funded_credit_delivers_of_execution`. -/
theorem winter_full_credit_threshold (extra : ℝ) :
    (∃ p : ProvisionPipeline (Fin 50), p.entitled = (fun _ => 150) ∧
      p.WithinBudget Finset.univ (6000 + extra) ∧ ∀ i ∈ Finset.univ, p.FullyReached i) ↔
        1500 ≤ extra := by
  rw [ProvisionPipeline.full_delivery_feasible_iff (fun _ : Fin 50 => (150 : ℝ))
    (fun _ => by norm_num)]
  norm_num
  constructor <;> intro h <;> linarith

/-- Identify the households still short from actual receipts. Arbitrary
partial or undelivered credits cannot reduce their number below ten. -/
theorem winter_short_households (p : ProvisionPipeline (Fin 50))
    (claims : p.entitled = fun _ => 150) (budget : p.WithinBudget Finset.univ 6000) :
    ∃ short : Finset (Fin 50), (∀ i, i ∈ short ↔ p.delivered i < 150) ∧ 10 ≤ short.card := by
  classical
  let full := Finset.univ.filter p.FullyReached
  have subBudget : p.WithinBudget full 6000 := by
    change (∑ i ∈ full, p.allocated i) ≤ 6000
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ full)
      (fun i _ _ => (p.nonnegative i).trans (p.funded i))).trans budget
  have cost := (ProvisionPipeline.full_delivery_feasible_iff (fun _ : Fin 50 => (150 : ℝ))
    (fun _ => by norm_num) full 6000).1
    ⟨p, claims, subBudget, fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have count : full.card ≤ 40 := by
    simp only [Finset.sum_const, nsmul_eq_mul] at cost
    have bound : (full.card : ℝ) ≤ 40 := by linarith
    exact_mod_cast bound
  refine ⟨Finset.univ \ full, ?_, ?_⟩
  · intro i
    have claim : p.entitled i = 150 := congrFun claims i
    simp [full, ProvisionPipeline.FullyReached, claim]
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ full)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega

/-- Counting country case studies as distinct countries requires distinct
country labels on the studies. A repeated country forces a strict overcount. -/
theorem repeated_country_overcounts {Study Country : Type} [DecidableEq Country]
    (studies : Finset Study) (country : Study → Country) {i j : Study}
    (hi : i ∈ studies) (hj : j ∈ studies) (hDistinct : i ≠ j)
    (hSameCountry : country i = country j) :
    (studies.image country).card < studies.card := by
  apply Nat.lt_of_le_of_ne Finset.card_image_le
  intro h
  exact hDistinct ((Finset.card_image_iff.mp h) hi hj hSameCountry)

/-- Each entry is one reform episode in Table 1 of the IMF's 2013 case-study
supplement. A study is a country-product pair. Mexico's several reform dates
occupy one row. The distribution estimates in Figure 7 of the main report
come from Arze del Granado, Coady and Gillingham (2012). -/
theorem imf_country_recount :
    let fuel := ["Brazil", "Chile", "Ghana", "Indonesia", "Indonesia", "Indonesia",
      "Indonesia", "Iran", "Mauritania", "Mauritania", "Namibia", "Niger", "Nigeria",
      "Peru", "Philippines", "South Africa", "Turkey", "Yemen", "Yemen"]
    let electricity := ["Armenia", "Brazil", "Kenya", "Mexico", "Philippines", "Turkey", "Uganda"]
    let coal := ["Poland", "Poland"]
    let episodes := fuel ++ electricity ++ coal
    fuel.toFinset.card + electricity.toFinset.card + coal.toFinset.card = 22 ∧
      episodes.toFinset.card = 19 ∧ episodes.length = 28 ∧
      fuel.toFinset ∩ electricity.toFinset = {"Brazil", "Philippines", "Turkey"} := by decide

/-! ## Standing and work (Chapter 31, `c31-work`, `c31-vocation`) -/

inductive Employment where
  | employed | unemployed | retired | excluded
  deriving DecidableEq

/-- Disability and unpaid care can coexist with each other and with employment.
Accrued pay can remain due after a job ends. -/
structure WorkCircumstances where
  employment : Employment
  hasDisability : Bool
  providesUnpaidCare : Bool
  accruedPay : Nat

inductive LaborClaim (Good : Type) where
  | basic (good : Good)
  | wages (amount : Nat)

/-- The need-based floor concerns the good this bearer needs. Wage claims
instead arise from the amount of pay actually accrued. -/
inductive Owed {Person Good : Type} (essentialNeed : Person → Good → Prop)
    (p : Person) (w : WorkCircumstances) : LaborClaim Good → Prop where
  | personal {g} : essentialNeed p g → Owed essentialNeed p w (.basic g)
  | earned : 0 < w.accruedPay → Owed essentialNeed p w (.wages w.accruedPay)

/-- For the same bearer, all basic claims persist in both directions across
any change in work circumstances, including loss of all paid work. -/
theorem basic_standing_persists {Person Good : Type} (essentialNeed : Person → Good → Prop)
    (p : Person) (earlier later : WorkCircumstances) (g : Good) :
    Owed essentialNeed p earlier (.basic g) ↔ Owed essentialNeed p later (.basic g) := by
  constructor <;> intro h <;> cases h with
  | personal basis => exact .personal basis

/-- If two people with the same observed population and work records have
different needs, even a test tailored to the good cannot recover the floor. -/
theorem no_population_or_work_test_for_basic_standing {Person Good Metric : Type}
    (essentialNeed : Person → Good → Prop) (score : Person → Metric)
    (work : Person → WorkCircumstances) {p q : Person} {g : Good}
    (needed : essentialNeed p g) (unneeded : ¬ essentialNeed q g)
    (sameScore : score p = score q) (sameWork : work p = work q) :
    ¬ ∃ test : Metric → WorkCircumstances → Good → Prop,
      ∀ x k, test (score x) (work x) k ↔ Owed essentialNeed x (work x) (.basic k) := by
  rintro ⟨test, correct⟩
  have accepted := (correct p g).mpr (.personal needed)
  rw [sameScore, sameWork] at accepted
  cases (correct q g).mp accepted with
  | personal need => exact unneeded need

/-- For each work status both bearers have the same circumstances. Only one
needs this particular good, and neither has an accrued wage claim. -/
theorem standing_without_wages (status : Employment) :
    let need := fun (p : Bool) (_ : Unit) => p = true
    ∃ w : WorkCircumstances, w.employment = status ∧ w.hasDisability = true ∧
      w.providesUnpaidCare = true ∧ Owed need true w (.basic ()) ∧
      ¬ Owed need false w (.basic ()) ∧ ∀ p n, ¬ Owed need p w (.wages n) := by
  refine ⟨⟨status, true, true, 0⟩, rfl, rfl, rfl, .personal rfl, ?_, ?_⟩
  · intro h
    cases h with
    | personal need => contradiction
  · intro p n h
    cases h with
    | earned positive => exact (Nat.lt_irrefl 0) positive

/-- The debt specifies the periods of service actually owed. Its final
period exists even if there are gaps. The distinct moral premise excludes
a right to transfer the person who performs that service. -/
theorem finite_service_without_personal_title (servicePeriods : Finset Nat) {now : Nat}
    (dueNow : now ∈ servicePeriods) (personalTitle mayTransfer : Prop)
    (incidenceOfTitle : personalTitle → mayTransfer) (inalienability : ¬ mayTransfer) :
    now ∈ servicePeriods ∧ ¬ personalTitle ∧
      ∃ last ∈ servicePeriods, now ≤ last ∧ ∀ t > last, t ∉ servicePeriods := by
  let nonempty : servicePeriods.Nonempty := ⟨now, dueNow⟩
  refine ⟨dueNow, fun h => inalienability (incidenceOfTitle h),
    servicePeriods.max' nonempty, servicePeriods.max'_mem nonempty,
    servicePeriods.le_max' now dueNow, ?_⟩
  exact fun t later member => later.not_ge (servicePeriods.le_max' t member)

/-! ## Public authority (Chapter 32, `c32-law`, `c32-penalty`, `c32-public-life`) -/

inductive LicensingOfficer where
  | inspector | adjudicator
  deriving DecidableEq

inductive HearingParty where
  | trader | licensingOffice
  deriving DecidableEq

/-- One contested penalty and its completed hearing. Eligibility on this
docket includes authority to reverse and absence of disqualifying interests.
The electorate votes on the penalty rule. Sanction and limit are closure days. -/
structure LicensingPenalty where
  enacted : Bool
  competentOffice : Bool
  procedureFollowed : Bool
  votesFor : Nat
  votesAgainst : Nat
  tribunal : EntrustedInstitution LicensingOfficer Unit
  issuingOfficer : LicensingOfficer
  heardBy : LicensingOfficer
  notified : HearingParty → Bool
  couldAnswer : HearingParty → Bool
  evidenceHeardUnderStandard : Bool
  rulingImplemented : Bool
  closureDays : Nat
  warrantedDays : Nat

/-- The actual adjudicator must occupy a protected route for this docket.
Both parties receive notice and can answer the evidence. -/
def FairHearing (d : LicensingPenalty) : Prop :=
  d.heardBy ∈ d.tribunal.commissioned d.issuingOfficer () ∧
  d.tribunal.eligible d.issuingOfficer () d.heardBy ∧ d.issuingOfficer ≠ d.heardBy ∧
  d.tribunal.exposure d.issuingOfficer () d.heardBy = ∅ ∧
  (∀ party, d.notified party = true ∧ d.couldAnswer party = true) ∧
  d.evidenceHeardUnderStandard = true ∧ d.rulingImplemented = true

def Legal (d : LicensingPenalty) : Prop :=
  d.enacted = true ∧ d.competentOffice = true ∧ d.procedureFollowed = true ∧ FairHearing d

def Majority (d : LicensingPenalty) : Prop := d.votesAgainst < d.votesFor

/-- Procedural validity guarantees a commissioned and independent route
even when the issuing officer exercises every available veto. -/
theorem legal_penalty_has_independent_review {d : LicensingPenalty} (h : Legal d) :
    d.tribunal.IndependentAccountability d.issuingOfficer () := by
  obtain ⟨onRoster, qualified, apart, protectedRoute, _⟩ := h.2.2.2
  exact (d.tribunal.independent_iff_protected_route ..).mpr
    ⟨d.heardBy, onRoster, qualified, apart, protectedRoute⟩

/-- Suppose the established obstruction warrants at most one closure day.
A rule imposing thirty days can command a majority and receive its independent
hearing while violating any standard that limits punishment to what is warranted. -/
theorem legal_majority_can_wrong_a_trader (Just : LicensingPenalty → Prop)
    (proportionality : ∀ d, Just d → d.closureDays ≤ d.warrantedDays) :
    ∃ d, Legal d ∧ Majority d ∧ FairHearing d ∧
      d.warrantedDays < d.closureDays ∧ ¬ Just d := by
  let tribunal : EntrustedInstitution LicensingOfficer Unit := {
    commissioned := fun _ _ => {.adjudicator}
    eligible := fun _ _ reviewer => reviewer = .adjudicator
    exposure := fun _ _ _ => ∅ }
  let d : LicensingPenalty := {
    enacted := true, competentOffice := true, procedureFollowed := true
    votesFor := 2, votesAgainst := 1, tribunal := tribunal
    issuingOfficer := .inspector, heardBy := .adjudicator
    notified := fun _ => true, couldAnswer := fun _ => true
    evidenceHeardUnderStandard := true, rulingImplemented := true
    closureDays := 30, warrantedDays := 1 }
  have heard : FairHearing d :=
    ⟨Finset.mem_singleton_self _, rfl, by decide, rfl, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩
  have excess : d.warrantedDays < d.closureDays := by decide
  exact ⟨d, ⟨rfl, rfl, rfl, heard⟩, (by decide : 1 < 2), heard, excess,
    fun just => excess.not_ge (proportionality d just)⟩

/-- Fix an appropriate stage where Article 32(5) of UNCAC provides for victims'
views under domestic law and with defense rights respected. Paragraph 4 extends
the retaliation provision to victims in their capacity as testifying witnesses.
The difference concerns that basis for protection. A relative or expert can
also qualify through a different provision of the article. -/
theorem victim_witness_scope_strict_iff {Person : Type} (victims testifying : Set Person) :
    victims ∩ testifying ⊂ victims ↔ ∃ p ∈ victims, p ∉ testifying := by
  classical
  constructor
  · intro strict
    by_contra! allTestify
    exact strict.2 (fun p victim => ⟨victim, allTestify p victim⟩)
  · rintro ⟨p, victim, silent⟩
    exact ⟨Set.inter_subset_left, fun all => silent (all victim).2⟩

/-- Even a regime exercising genuine temporal authority has
different jurisdiction when final judgment is reserved to Christ (Claim 56). -/
theorem present_regime_distinct_from_kingdom {Authority Matter : Type}
    (hasJurisdiction : Authority → Matter → Prop) (kingdom regime : Authority)
    (temporal finalJudgment : Matter)
    (publicTrust : hasJurisdiction regime temporal)
    (kingdomScope : hasJurisdiction kingdom finalJudgment)
    (boundedOffice : ¬ hasJurisdiction regime finalJudgment) :
    regime ≠ kingdom ∧ temporal ≠ finalJudgment := by
  constructor
  · intro h
    exact boundedOffice (h ▸ kingdomScope)
  · intro h
    exact boundedOffice (h ▸ publicTrust)

inductive Matter where
  | publicProtection | finalJudgment
  deriving DecidableEq

/-- Overlapping jurisdiction over a public good is consistent with the
regime's lack of final authority. Both jurisdictions inhabit the same type. -/
theorem overlapping_jurisdictions_witness :
    ∃ regime kingdom : Finset Matter,
      .publicProtection ∈ regime ∧ .publicProtection ∈ kingdom ∧
      .finalJudgment ∈ kingdom ∧ .finalJudgment ∉ regime ∧ regime ≠ kingdom := by
  refine ⟨{.publicProtection}, {.publicProtection, .finalJudgment}, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Facts at successive times. Secure custody here means effective protection
by detention. Another adequate means must also be available and permissible. -/
structure DefenseHistory where
  ongoingGraveAttack : Nat → Prop
  secureCustody : Nat → Prop
  otherAdequateMeans : Nat → Prop
  reasonableProspect : Nat → Prop
  proportionateHarm : Nat → Prop

def ProtectiveReason (h : DefenseHistory) (t : Nat) : Prop :=
  h.ongoingGraveAttack t ∧ ¬ (h.secureCustody t ∨ h.otherAdequateMeans t)

/-- The manuscript's further premise subjects penal permission to necessary
conditions of defense. It leaves other requirements for punishment open. -/
def EntrustedLimit (h : DefenseHistory) (permitted : Nat → Prop) : Prop :=
  ∀ t, permitted t → ProtectiveReason h t ∧ h.reasonableProspect t ∧ h.proportionateHarm t

theorem custody_excludes_execution (h : DefenseHistory) (permitted : Nat → Prop)
    (limit : EntrustedLimit h permitted) (t : Nat) :
    (h.secureCustody t → ¬ permitted t) ∧ (permitted t → ¬ h.secureCustody t) := by
  have excludes := fun (allow : permitted t) (held : h.secureCustody t) =>
    (limit t allow).1.2 (Or.inl held)
  exact ⟨fun held allow => excludes allow held, excludes⟩

/-- At time zero the attack supplies a protective reason, but the harm would
be disproportionate. The attack is over by time one. Custody then fails at
time two, with no other adequate means, yet the protective reason stays absent. -/
theorem unavailable_custody_is_insufficient :
    ∃ h : DefenseHistory, ProtectiveReason h 0 ∧ h.reasonableProspect 0 ∧
      ¬ h.proportionateHarm 0 ∧ (∀ t ≥ 1, ¬ h.ongoingGraveAttack t) ∧
      h.secureCustody 1 ∧ ¬ h.secureCustody 2 ∧ ¬ h.otherAdequateMeans 2 ∧
      h.reasonableProspect 2 ∧ h.proportionateHarm 2 ∧ ¬ ProtectiveReason h 2 ∧
      ∀ permitted, EntrustedLimit h permitted → ¬ permitted 0 ∧ ¬ permitted 2 := by
  let h : DefenseHistory := {
    ongoingGraveAttack := (· = 0), secureCustody := (· = 1)
    otherAdequateMeans := fun _ => False, reasonableProspect := fun _ => True
    proportionateHarm := (· ≠ 0) }
  have ended : ∀ t ≥ 1, ¬ h.ongoingGraveAttack t := by
    intro t ht
    change t ≠ 0
    omega
  have noReason : ¬ ProtectiveReason h 2 := fun reason => ended 2 (by decide) reason.1
  refine ⟨h, ⟨rfl, by decide⟩, trivial, fun fits => fits rfl, ended, rfl, by decide,
    id, trivial, by decide, noReason, ?_⟩
  exact fun _ limit => ⟨fun allow => (limit 0 allow).2.2 rfl,
    fun allow => noReason (limit 2 allow).1⟩

/-! ## Civilian protection and population data (Chapter 33, `c33-protection`, `c33-counts`) -/

/-- The same floor applies to civilians taking no active part, irrespective of
the public authority's own national attachments. A policy can recognize
additional claims. Recognition here is normative, distinct from receipt of aid. -/
def RespectsCivilians {Person : Type} (civilian takingPart recognizes : Person → Prop) : Prop :=
  ∀ p, civilian p → ¬ takingPart p → recognizes p

/-- A policy restricting all protection claims to compatriots contradicts the
civilian floor as soon as there is one nonparticipating foreign civilian. -/
theorem loyalty_cannot_cancel_protection {Person Nation : Type}
    (civilian takingPart : Person → Prop) (nation : Person → Nation) (home : Nation)
    (protectedPerson : Person) (hCivilian : civilian protectedPerson)
    (hOut : ¬ takingPart protectedPerson) (hForeign : nation protectedPerson ≠ home) :
    ¬ ∃ recognizes : Person → Prop, RespectsCivilians civilian takingPart recognizes ∧
      ∀ p, recognizes p → nation p = home := by
  rintro ⟨recognizes, floor, onlyCompatriots⟩
  exact hForeign (onlyCompatriots _ (floor _ hCivilian hOut))

/-- The population is fixed. Even a decoder given a person's name and an
arbitrary summary cannot always recover status if the summary is unchanged
when the sole qualifying person is swapped. -/
theorem aggregate_cannot_decide_status {Metric : Type}
    (summary : Finset Bool → Metric)
    (anonymous : summary {false} = summary {true}) :
    ¬ ∃ verdict : Metric → Bool → Prop,
      ∀ (members : Finset Bool) (p : Bool), verdict (summary members) p ↔ p ∈ members := by
  rintro ⟨verdict, correct⟩
  have yes := (correct {false} false).mpr (by simp)
  rw [anonymous] at yes
  have no := (correct {true} false).mp yes
  simp at no

/-- Both worlds have one qualifying and one other person. -/
theorem headcount_cannot_decide_status :
    ¬ ∃ verdict : Nat → Bool → Prop,
      ∀ (members : Finset Bool) (p : Bool), verdict members.card p ↔ p ∈ members :=
  aggregate_cannot_decide_status Finset.card (by simp)

/-- The impossibility concerns a decoder correct on every population.
An exhaustive roster of cardinality zero settles every membership query. -/
theorem exact_zero_count_settles_absence {Person : Type} (members : Finset Person)
    (completeZero : members.card = 0) (p : Person) : p ∉ members := by
  rw [Finset.card_eq_zero.mp completeZero]
  exact Finset.notMem_empty p

/-- With overlap, the sum strictly exceeds the unique headcount. -/
theorem overlapping_registers_overcount {Person : Type} [DecidableEq Person]
    (a b : Finset Person) {p : Person} (ha : p ∈ a) (hb : p ∈ b) :
    (a ∪ b).card < a.card + b.card := by
  have overlap := Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  have total := Finset.card_union_add_card_inter a b
  omega

/-- Review just the disputed clauses of Refugee Convention Articles 1A(2),
1E and 1F. Fix applicants of one nationality who are abroad owing to a
well-founded fear on a Convention ground, with other conditions held fixed.
Unwillingness must arise from that fear. National treatment here means the
competent residence authorities recognize the rights and duties of nationality. -/
def passesReviewedRefugeeClauses {Person : Type} [DecidableEq Person]
    (unable unwillingFromFear nationalTreatment article1FGrounds : Finset Person) : Finset Person :=
  (unable ∪ unwillingFromFear) \ (nationalTreatment ∪ article1FGrounds)

/-- All three can avail themselves of home-country protection and none has an
Article 1F ground. Applicants 1 and 2 are unwilling for the specified fear.
Only applicant 2 has national treatment in the country of residence. -/
theorem refugee_clause_witness :
    let afraidToSeek : Finset (Fin 3) := {1, 2}
    let nationalTreatment : Finset (Fin 3) := {2}
    passesReviewedRefugeeClauses ∅ afraidToSeek nationalTreatment ∅ = {1} ∧
      passesReviewedRefugeeClauses ∅ ∅ nationalTreatment ∅ = ∅ ∧
      passesReviewedRefugeeClauses ∅ afraidToSeek ∅ ∅ = {1, 2} := by decide

/-! ## Original guilt and present repair (Chapter 33, `c33-remedies`) -/

/-- A quantified restitution award for one historical wrong. All receipts here
concern that award. An in-kind return of one asset can be measured in one unit.
Capacity means the person can make the outstanding restitution. Supersession
is the result of a separate judgment about this particular award. -/
structure HistoricalClaim (Person : Type) where
  participated : Person → Prop
  guiltyOfOriginal : Person → Prop
  controlsRemedy : Person → Prop
  canAddress : Person → Prop
  claimant : Person
  award : Nat
  received : Person → Nat
  superseded : Prop
  attribution : ∀ p, guiltyOfOriginal p → participated p

namespace HistoricalClaim

variable {Person : Type} (c : HistoricalClaim Person)

def claimStillAttaches : Prop :=
  ¬ c.superseded ∧ c.received c.claimant < c.award

/-- The chapter's rule for this award assigns a responsible holder the
positive installment that would complete restitution to the injured party. -/
def installmentDue (holder : Person) (amount : Nat) : Prop :=
  c.controlsRemedy holder ∧ c.canAddress holder ∧ ¬ c.superseded ∧
    0 < amount ∧ c.received c.claimant + amount = c.award

def owesRepair (holder : Person) : Prop := ∃ amount, c.installmentDue holder amount

/-- The records determine both the existence of the duty and its exact amount. -/
theorem installmentDue_iff (holder : Person) (amount : Nat) :
    c.installmentDue holder amount ↔ c.claimStillAttaches ∧ c.controlsRemedy holder ∧
      c.canAddress holder ∧ amount = c.award - c.received c.claimant := by
  constructor
  · rintro ⟨control, capacity, valid, positive, total⟩
    exact ⟨⟨valid, by omega⟩, control, capacity, by omega⟩
  · rintro ⟨⟨valid, shortfall⟩, control, capacity, rfl⟩
    exact ⟨control, capacity, valid, by omega, by omega⟩

theorem owesRepair_iff (holder : Person) :
    c.owesRepair holder ↔ c.claimStillAttaches ∧ c.controlsRemedy holder ∧ c.canAddress holder := by
  simp [owesRepair, installmentDue_iff]

/-- Record an actual receipt against this award at the named recipient. -/
def recordReceipt [DecidableEq Person] (recipient : Person) (amount : Nat) : HistoricalClaim Person :=
  { c with received := Function.update c.received recipient (c.received recipient + amount) }

/-- Compare two payment histories from the same live award. The same amount
leaves the same capable holder liable exactly when someone else receives it. -/
theorem duty_after_balance_payment_iff [DecidableEq Person] (holder recipient : Person)
    (live : c.claimStillAttaches) (control : c.controlsRemedy holder) (capacity : c.canAddress holder) :
    (c.recordReceipt recipient (c.award - c.received c.claimant)).owesRepair holder ↔
      recipient ≠ c.claimant := by
  obtain ⟨valid, shortfall⟩ := live
  rw [owesRepair_iff]
  by_cases who : recipient = c.claimant
  · subst recipient
    simp [recordReceipt, claimStillAttaches, Nat.add_sub_of_le shortfall.le]
  · simp [recordReceipt, claimStillAttaches, Function.update_of_ne (Ne.symm who),
      valid, shortfall, control, capacity, who]

end HistoricalClaim

/-- The same identity labels can accompany opposite verdicts on the original
wrong. No rule of race and ethnicity alone then classifies guilt correctly. -/
theorem identity_does_not_transmit_guilt {Person Race Ethnicity : Type}
    (c : HistoricalClaim Person) (race : Person → Race) (ethnicity : Person → Ethnicity)
    {ancestor child : Person} (sameRace : race ancestor = race child)
    (sameEthnicity : ethnicity ancestor = ethnicity child)
    (ancestorGuilty : c.guiltyOfOriginal ancestor) (childAbsent : ¬ c.participated child) :
    ¬ c.guiltyOfOriginal child ∧
      ¬ ∃ classify : Race → Ethnicity → Prop,
        ∀ p, classify (race p) (ethnicity p) ↔ c.guiltyOfOriginal p := by
  have innocent := fun h => childAbsent (c.attribution child h)
  refine ⟨innocent, ?_⟩
  rintro ⟨classify, correct⟩
  have h := (correct ancestor).mpr ancestorGuilty
  rw [sameRace, sameEthnicity] at h
  exact innocent ((correct child).mp h)

/-- Innocence follows from the original attribution. The unique installment
is computed from the award and the injured person's receipts. -/
theorem innocent_successor_owes_repair {Person : Type} (c : HistoricalClaim Person)
    (successor : Person) (absentAtWrong : ¬ c.participated successor)
    (live : c.claimStillAttaches) (control : c.controlsRemedy successor)
    (capacity : c.canAddress successor) :
    ¬ c.guiltyOfOriginal successor ∧ c.owesRepair successor ∧
      ∃! amount, c.installmentDue successor amount := by
  refine ⟨fun h => absentAtWrong (c.attribution successor h),
    (c.owesRepair_iff successor).2 ⟨live, control, capacity⟩,
    c.award - c.received c.claimant, (c.installmentDue_iff ..).2 ⟨live, control, capacity, rfl⟩, ?_⟩
  exact fun _ due => ((c.installmentDue_iff ..).1 due).2.2.2

inductive RestitutionParty where
  | predecessor | successor | injured
  deriving DecidableEq

/-- Of ten awarded units the injured party has received three. Two otherwise
identical histories deliver the seven-unit balance to different recipients. -/
theorem family_repair_witness :
    ∃ c : HistoricalClaim RestitutionParty, c.claimant = .injured ∧
      c.guiltyOfOriginal .predecessor ∧ ¬ c.participated .successor ∧
      ¬ c.guiltyOfOriginal .successor ∧ ¬ c.controlsRemedy .predecessor ∧
      c.claimStillAttaches ∧ c.controlsRemedy .successor ∧ c.canAddress .successor ∧
      c.owesRepair .successor ∧ c.installmentDue .successor 7 ∧
      ¬ (c.recordReceipt .injured 7).owesRepair .successor ∧
      (c.recordReceipt .predecessor 7).owesRepair .successor := by
  let family : HistoricalClaim RestitutionParty := {
    participated := (· = .predecessor)
    guiltyOfOriginal := (· = .predecessor)
    controlsRemedy := (· = .successor)
    canAddress := fun _ => True
    claimant := .injured, award := 10
    received := fun recipient => if recipient = .injured then 3 else 0
    superseded := False
    attribution := fun _ h => h }
  have live : family.claimStillAttaches := ⟨id, by decide⟩
  have due : family.installmentDue .successor 7 := ⟨rfl, trivial, id, by decide, rfl⟩
  have balance (recipient : RestitutionParty) :
      (family.recordReceipt recipient 7).owesRepair .successor ↔ recipient ≠ .injured :=
    family.duty_after_balance_payment_iff .successor recipient live rfl trivial
  exact ⟨family, rfl, rfl, by decide, by decide, by decide, live, rfl, trivial,
    ⟨7, due⟩, due, fun h => (balance .injured).1 h rfl, (balance .predecessor).2 (by decide)⟩

end DDF.EconomicsLawAndPeoples
