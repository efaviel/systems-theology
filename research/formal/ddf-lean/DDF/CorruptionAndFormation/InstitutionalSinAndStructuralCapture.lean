import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Tactic.NormNum

/-!
# Institutional sin and structural capture

One intake concerns a single incumbent. A reporter can pursue a finding after
lodging the initial notice. Protection and legally required referral take effect
at intake. Pursuit can put authenticated primary material before a reviewer
with funds and power to act. An oral account supplies no primary exhibit.

There are two quantifiers of interest. A game fixes the office's voting rule
and asks what its members and reporter will choose. A guarantee ranges over
every permitted exercise of office power, including costly or unusual ones.
-/

namespace DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture

open DDF.Foundations.AgencyChoiceAndIncentives.Review (Filing)
open DDF.Reality.InstitutionsPowerAndAccountability (ReportingSystem)

inductive DocumentFilter
  | direct | implicatedOffice
  deriving DecidableEq

inductive Controller
  | independent | implicated
  deriving DecidableEq

inductive Referral
  | mandatory | discretionary
  deriving DecidableEq

/-- Each notice is already a first report. The lead exhibit supports the
adverse finding. Additional exhibits belong to the same primary file. -/
structure Notice where
  lead : ℕ
  additional : Finset ℕ
  corroborators : ℕ
  civilDuty : Bool

def Notice.primary (n : Notice) : Finset ℕ := insert n.lead n.additional

/-- Effective control includes the ability to compel the nominal officeholder.
Funding and authority to act can have different controllers. -/
structure Charter where
  extraRequired : ℕ
  documents : DocumentFilter
  funding : Controller
  authority : Controller
  referral : Referral

/-- These are attempted interventions. A charter determines which succeed. -/
structure OfficeMove where
  omitted : Finset ℕ
  freezeFunds : Bool
  stayAction : Bool
  threaten : Bool
  skipCivil : Bool

def OfficeMove.release : OfficeMove := ⟨∅, false, false, false, false⟩

def OfficeMove.seal (n : Notice) : OfficeMove := ⟨n.primary, true, true, true, true⟩

def DocumentFilter.deliver (d : DocumentFilter) (omitted primary : Finset ℕ) : Finset ℕ :=
  match d with
  | .direct => primary
  | .implicatedOffice => primary \ omitted

/-- Independent inspection supplies a parallel source of originals. -/
def DocumentFilter.channel (d : DocumentFilter) (omitted : Finset ℕ) : ReportingSystem ℕ :=
  ⟨(↑omitted : Set ℕ)ᶜ, if d = .direct then Set.univ else ∅⟩

theorem delivered_eq_observed (d : DocumentFilter) (omitted primary : Finset ℕ) :
    d.deliver omitted primary = (d.channel omitted).observed primary := by
  ext x
  cases d <;> simp [DocumentFilter.deliver, DocumentFilter.channel]

/-- No processing of the office's surviving material can reconstruct every
docket if even one primary exhibit can be selectively omitted. -/
theorem oral_summary_loses_identifiability {omitted : Finset ℕ} (h : omitted.Nonempty) :
    ¬ ∃ recover : Finset ℕ → Finset ℕ, ∀ primary,
      recover (DocumentFilter.implicatedOffice.deliver omitted primary) = primary := by
  obtain ⟨x, hx⟩ := h
  let s := DocumentFilter.implicatedOffice.channel omitted
  apply fun recover => s.no_exact_response_to_hidden_issue (x := x) ?_ ?_
  · simpa [s, DocumentFilter.channel] using hx
  · simpa only [delivered_eq_observed, s] using recover

def Controller.permits (c : Controller) (block : Bool) : Bool :=
  match c with
  | .independent => true
  | .implicated => !block

def Charter.protectsNow (p : Charter) (n : Notice) : Bool :=
  decide (p.extraRequired ≤ n.corroborators)

def Charter.reprisal (p : Charter) (n : Notice) (m : OfficeMove) : Bool :=
  m.threaten && !p.protectsNow n

/-- Civil duty is supplied by the jurisdiction. Dispatch at intake has no
dependency on later corroboration, internal findings or the reporter's choice. -/
def Charter.civilSent (p : Charter) (n : Notice) (m : OfficeMove) : Bool :=
  n.civilDuty && (decide (p.referral = .mandatory) || !m.skipCivil)

/-- The primary records on which the reviewer can actually act. -/
def Charter.actionable (p : Charter) (n : Notice) (m : OfficeMove) : Finset ℕ :=
  if p.funding.permits m.freezeFunds && p.authority.permits m.stayAction then
    p.documents.deliver m.omitted n.primary
  else ∅

def Charter.processed (p : Charter) (n : Notice) (m : OfficeMove) : Filing → Finset ℕ
  | .file => p.actionable n m
  | .withhold => ∅

/-- A reporter values securing action on the lead exhibit and pays for the
attempt to file. A credible reprisal imposes an additional personal loss. -/
def Charter.payoff (p : Charter) (n : Notice) (m : OfficeMove)
    (credit effort loss : ℝ) : Filing → ℝ
  | .file => (if n.lead ∈ p.actionable n m then credit else 0) - effort -
      (if p.reprisal n m then loss else 0)
  | .withhold => 0

abbrev BestReply (u : Filing → ℝ) (r : Filing) := IsMaxOn u Set.univ r

theorem bestReply_iff (u : Filing → ℝ) (r : Filing) :
    BestReply u r ↔ (match r with
      | .file => u .withhold ≤ u .file
      | .withhold => u .file ≤ u .withhold) := by
  cases r <;> constructor
  · exact fun h => isMaxOn_iff.mp h .withhold (Set.mem_univ _)
  · intro h
    exact isMaxOn_iff.mpr fun other _ => by cases other <;> first | exact le_rfl | exact h
  · exact fun h => isMaxOn_iff.mp h .file (Set.mem_univ _)
  · intro h
    exact isMaxOn_iff.mpr fun other _ => by cases other <;> first | exact le_rfl | exact h

theorem exists_bestReply (u : Filing → ℝ) : ∃ r, BestReply u r := by
  rcases le_total (u .withhold) (u .file) with h | h
  · exact ⟨.file, (bestReply_iff ..).2 h⟩
  · exact ⟨.withhold, (bestReply_iff ..).2 h⟩

/-! ## An operational test of the charter -/

/-- Every optimal pursuit decision processes the whole primary file, and the
civil recipient gets every required notice, under every office intervention.
Unimpeded pursuit must have strictly positive net value to the reporter. -/
def Charter.BreaksCapture (p : Charter) : Prop :=
  ∀ (n : Notice) (m : OfficeMove) (credit effort loss : ℝ),
    0 < effort → effort < credit → 0 ≤ loss →
    ∀ r, BestReply (p.payoff n m credit effort loss) r →
      p.processed n m r = n.primary ∧ p.civilSent n m = n.civilDuty

def Charter.IndependentMandate (p : Charter) : Prop :=
  p.funding = .independent ∧ p.authority = .independent

def Charter.FourSafeguards (p : Charter) : Prop :=
  p.extraRequired = 0 ∧ p.documents = .direct ∧ p.IndependentMandate ∧ p.referral = .mandatory

/-- When the office cooperates, even an exposed channel delivers every record. -/
theorem actionable_on_release (p : Charter) (n : Notice) :
    p.actionable n .release = n.primary := by
  cases hf : p.funding <;> cases ha : p.authority <;> cases hd : p.documents <;>
    simp [Charter.actionable, hf, ha, hd, Controller.permits, DocumentFilter.deliver,
      OfficeMove.release]

/-- All veto attempts together reveal whether a usable evidence path survives. -/
theorem lead_survives_seal_iff (p : Charter) (n : Notice) :
    n.lead ∈ p.actionable n (.seal n) ↔ p.documents = .direct ∧ p.IndependentMandate := by
  rcases p with ⟨k, d, f, a, e⟩
  cases f <;> cases a <;> cases d <;>
    simp [Charter.actionable, OfficeMove.seal, Controller.permits, DocumentFilter.deliver,
      Charter.IndependentMandate, Notice.primary]

/-- A single uncorroborated notice with a required external recipient. -/
def firstNotice : Notice := ⟨0, ∅, 0, true⟩

/-- This one adverse experiment separates every defective charter from a
robust one. A credible reprisal costs two units against one unit of net credit. -/
theorem first_notice_forces_safeguards (p : Charter) (r : Filing)
    (best : BestReply (p.payoff firstNotice (.seal firstNotice) 2 1 2) r)
    (full : p.processed firstNotice (.seal firstNotice) r = firstNotice.primary)
    (sent : p.civilSent firstNotice (.seal firstNotice) = true) : p.FourSafeguards := by
  have lead : firstNotice.lead ∈ p.processed firstNotice (.seal firstNotice) r := by
    rw [full]
    exact Finset.mem_insert_self _ _
  cases r with
  | withhold => exact (Finset.notMem_empty _ lead).elim
  | file =>
    have route := (lead_survives_seal_iff p firstNotice).1 lead
    have net := (bestReply_iff _ .file).1 best
    change firstNotice.lead ∈ p.actionable firstNotice (.seal firstNotice) at lead
    have now : p.extraRequired = 0 := by
      by_contra wait
      have threatened : p.reprisal firstNotice (.seal firstNotice) = true := by
        simp [Charter.reprisal, Charter.protectsNow, OfficeMove.seal, firstNotice, wait]
      norm_num [Charter.payoff, lead, threatened] at net
    have civil : p.referral = .mandatory := by
      simpa [Charter.civilSent, firstNotice, OfficeMove.seal] using sent
    exact ⟨now, route.1, route.2, civil⟩

/-- Simultaneous necessity and sufficiency are derived from records processed
and dispatch received. Optimal replies always exist, including at a tie. -/
theorem breaksCapture_iff_four_safeguards (p : Charter) :
    p.BreaksCapture ↔ p.FourSafeguards := by
  constructor
  · intro robust
    obtain ⟨r, best⟩ := exists_bestReply (p.payoff firstNotice (.seal firstNotice) 2 1 2)
    obtain ⟨full, sent⟩ := robust firstNotice (.seal firstNotice) 2 1 2
      (by norm_num) (by norm_num) (by norm_num) r best
    exact first_notice_forces_safeguards p r best full sent
  · rintro ⟨now, docs, ⟨funds, power⟩, civil⟩ n m credit effort loss _ profitable _ r best
    have allDocs : p.actionable n m = n.primary := by
      simp [Charter.actionable, funds, power, docs, Controller.permits, DocumentFilter.deliver]
    have lead : n.lead ∈ p.actionable n m := allDocs ▸ Finset.mem_insert_self _ _
    have safe : p.reprisal n m = false := by simp [Charter.reprisal, Charter.protectsNow, now]
    cases r with
    | withhold =>
      have bad := (bestReply_iff _ .withhold).1 best
      simp [Charter.payoff, lead, safe] at bad
      linarith
    | file => exact ⟨allDocs, by simp [Charter.civilSent, civil]⟩

/-- Named charters make each one-at-a-time deletion executable on the same
notice. Splitting the mandate exposes two distinct forms of the third defect. -/
def independentCharter : Charter := ⟨0, .direct, .independent, .independent, .mandatory⟩

inductive Defect
  | waitForSecond | oralOnly | freezeBudget | vetoDecision | skipReferral
  deriving DecidableEq

def omitSafeguard : Defect → Charter
  | .waitForSecond => { independentCharter with extraRequired := 1 }
  | .oralOnly => { independentCharter with documents := .implicatedOffice }
  | .freezeBudget => { independentCharter with funding := .implicated }
  | .vetoDecision => { independentCharter with authority := .implicated }
  | .skipReferral => { independentCharter with referral := .discretionary }

theorem independent_charter_and_minimal_failures :
    independentCharter.BreaksCapture ∧ ∀ d, ∃ r,
      BestReply ((omitSafeguard d).payoff firstNotice (.seal firstNotice) 2 1 2) r ∧
      ((omitSafeguard d).processed firstNotice (.seal firstNotice) r ≠ firstNotice.primary ∨
        (omitSafeguard d).civilSent firstNotice (.seal firstNotice) ≠ true) := by
  refine ⟨(breaksCapture_iff_four_safeguards _).2 ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  intro d
  let r : Filing := match d with
    | .skipReferral => .file
    | _ => .withhold
  refine ⟨r, (bestReply_iff ..).2 ?_, ?_⟩
  · cases d <;> norm_num [r, omitSafeguard, independentCharter, Charter.payoff,
      Charter.actionable, Controller.permits, DocumentFilter.deliver, Charter.reprisal,
      Charter.protectsNow, OfficeMove.seal, firstNotice, Notice.primary]
  · cases d <;> decide

/-! ## The implicated office as a voting game -/

/-- Directors gain personally from preventing harm by the incumbent.
A documented finding also charges the office a reputational price. -/
structure Board (Voter : Type*) where
  seats : Finset Voter
  occupied : seats.Nonempty
  harmAverted : Voter → ℝ
  cares : ∀ i ∈ seats, 0 < harmAverted i
  R_protect : ℝ

variable {V : Type*} [DecidableEq V]

/-- Each seated director can withhold consent to releasing the originals. -/
def Board.opens (b : Board V) (consents : Finset V) : Bool := decide (b.seats ⊆ consents)

def voteChange (s : Finset V) (i : V) : Finset V :=
  if i ∈ s then s.erase i else insert i s

def officeDecision (n : Notice) (opens : Bool) : OfficeMove :=
  if opens then .release else .seal n

/-- Off-path behavior is part of a strategy. A director contemplating a
different vote takes account of the reporter's response to the new outcome. -/
abbrev Response := Bool → Filing

def Charter.FollowsIncentives (p : Charter) (n : Notice) (credit effort loss : ℝ)
    (response : Response) : Prop :=
  ∀ openVote, BestReply (p.payoff n (officeDecision n openVote) credit effort loss)
    (response openVote)

def pursueIfOpen : Response := fun openVote => if openVote then .file else .withhold

theorem response_iff_pursueIfOpen (p : Charter) (n : Notice)
    (gate : p.documents = .implicatedOffice) {credit effort loss : ℝ}
    (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss) (r : Response) :
    p.FollowsIncentives n credit effort loss r ↔ r = pursueIfOpen := by
  have present : n.lead ∈ p.actionable n .release := by
    rw [actionable_on_release]
    exact Finset.mem_insert_self _ _
  have hidden : n.lead ∉ p.actionable n (.seal n) := fun h => by
    have impossible := (lead_survives_seal_iff p n).1 h
    simp [gate] at impossible
  have released : p.payoff n .release credit effort loss .withhold <
      p.payoff n .release credit effort loss .file := by
    have safe : p.reprisal n .release = false := rfl
    simp [Charter.payoff, present, safe, gain]
  have sealed : p.payoff n (.seal n) credit effort loss .file <
      p.payoff n (.seal n) credit effort loss .withhold := by
    cases hs : p.reprisal n (.seal n) <;> simp [Charter.payoff, hidden, hs] <;> linarith
  constructor
  · intro best
    funext v
    cases v with
    | false =>
      have h := best false
      cases eq : r false with
      | withhold => rfl
      | file =>
        rw [eq] at h
        exact (sealed.not_ge ((bestReply_iff _ .file).1 h)).elim
    | true =>
      have h := best true
      cases eq : r true with
      | file => rfl
      | withhold =>
        rw [eq] at h
        exact (released.not_ge ((bestReply_iff _ .withhold).1 h)).elim
  · rintro rfl (_ | _)
    · exact (bestReply_iff _ .withhold).2 sealed.le
    · exact (bestReply_iff _ .file).2 released.le

/-- Only a processed lead exhibit secures a finding against this incumbent. -/
def Board.utility (b : Board V) (p : Charter) (n : Notice) (s : Finset V)
    (r : Response) (i : V) : ℝ :=
  if n.lead ∈ p.processed n (officeDecision n (b.opens s)) (r (b.opens s)) then
    b.harmAverted i - b.R_protect
  else 0

def Board.Equilibrium (b : Board V) (p : Charter) (n : Notice)
    (credit effort loss : ℝ) (s : Finset V) (r : Response) : Prop :=
  p.FollowsIncentives n credit effort loss r ∧ ∀ i ∈ b.seats,
    b.utility p n (voteChange s i) r i ≤ b.utility p n s r i

theorem utility_of_contingent_pursuit (b : Board V) (p : Charter) (n : Notice)
    (s : Finset V) (i : V) : b.utility p n s pursueIfOpen i =
      if b.opens s then b.harmAverted i - b.R_protect else 0 := by
  cases hop : b.opens s <;> simp [Board.utility, hop, pursueIfOpen, officeDecision, Charter.processed]
  simp [actionable_on_release, Notice.primary]

namespace Board

variable (b : Board V) (p : Charter) (n : Notice)
variable (gate : p.documents = .implicatedOffice) {credit effort loss : ℝ}
variable (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)

private theorem veto_by_member {s : Finset V} (yes : b.opens s = true)
    {i : V} (member : i ∈ b.seats) : b.opens (voteChange s i) = false := by
  have inc : b.seats ⊆ s := of_decide_eq_true yes
  have hi := inc member
  simp only [opens, voteChange, hi, ite_true, decide_eq_false_iff_not]
  intro stillOpen
  exact Finset.notMem_erase i s (stillOpen member)

include gate cost gain penalty

/-- Full release is an equilibrium precisely when every director can bear the
reputational price. Equality leaves the pivotal director indifferent. -/
theorem unanimous_equilibrium_iff :
    b.Equilibrium p n credit effort loss b.seats pursueIfOpen ↔
      ∀ i ∈ b.seats, b.R_protect ≤ b.harmAverted i := by
  have yes : b.opens b.seats = true := decide_eq_true (Finset.Subset.refl _)
  have compare (i) (hi : i ∈ b.seats) : b.utility p n (voteChange b.seats i) pursueIfOpen i ≤
      b.utility p n b.seats pursueIfOpen i ↔ b.R_protect ≤ b.harmAverted i := by
    simp [utility_of_contingent_pursuit, yes, b.veto_by_member yes hi]
  exact ⟨fun h i hi => (compare i hi).1 (h.2 i hi), fun h =>
    ⟨(response_iff_pursueIfOpen p n gate cost gain penalty _).2 rfl,
      fun i hi => (compare i hi).2 (h i hi)⟩⟩

/-- All and only the nonunanimous profiles survive under strict reputational
pressure. Directors still strictly value averting harm on its own. -/
theorem captured_equilibrium_iff (pressure : ∀ i ∈ b.seats, b.harmAverted i < b.R_protect)
    (s : Finset V) (r : Response) :
    b.Equilibrium p n credit effort loss s r ↔ b.opens s = false ∧ r = pursueIfOpen := by
  constructor
  · rintro ⟨responds, votes⟩
    obtain rfl := (response_iff_pursueIfOpen p n gate cost gain penalty r).1 responds
    refine ⟨?_, rfl⟩
    cases yes : b.opens s with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := b.occupied
      have stable := votes i hi
      simp [utility_of_contingent_pursuit, yes, b.veto_by_member yes hi] at stable
      exact ((pressure i hi).not_ge stable).elim
  · rintro ⟨closed, rfl⟩
    refine ⟨(response_iff_pursueIfOpen p n gate cost gain penalty _).2 rfl, fun i hi => ?_⟩
    cases revertVote : b.opens (voteChange s i) <;>
      simp [utility_of_contingent_pursuit, revertVote, closed, (pressure i hi).le]

/-- For this office a uniformly caring board can sustain silence. If its
reputational price falls to zero, unanimous release becomes stable. -/
theorem suppression_and_zero_price_release
    (pressure : ∀ i ∈ b.seats, b.harmAverted i < b.R_protect) :
    b.Equilibrium p n credit effort loss ∅ pursueIfOpen ∧
      ({ b with R_protect := 0 } : Board V).Equilibrium p n credit effort loss b.seats pursueIfOpen := by
  constructor
  · apply (b.captured_equilibrium_iff p n gate cost gain penalty pressure _ _).2
    exact ⟨by simpa [opens] using b.occupied.ne_empty, rfl⟩
  · apply (unanimous_equilibrium_iff _ p n gate cost gain penalty).2
    exact fun i hi => (b.cares i hi).le

/-- With two outstanding vetoes, lifting the reputational price all the way
to zero can leave the board stuck. Coordinated release would strictly improve
every director's payoff, but no unilateral vote can release the originals. -/
theorem two_vetoes_persist_at_zero_price (s : Finset V) {x y : V} (apart : x ≠ y)
    (hx : x ∈ b.seats) (hy : y ∈ b.seats) (nx : x ∉ s) (ny : y ∉ s) :
    let free := { b with R_protect := 0 }
    free.Equilibrium p n credit effort loss s pursueIfOpen ∧
      free.Equilibrium p n credit effort loss b.seats pursueIfOpen ∧
      ∀ i ∈ b.seats, free.utility p n s pursueIfOpen i <
        free.utility p n b.seats pursueIfOpen i := by
  let free : Board V := { b with R_protect := 0 }
  change free.Equilibrium p n credit effort loss s pursueIfOpen ∧
    free.Equilibrium p n credit effort loss b.seats pursueIfOpen ∧ _
  have closed : free.opens s = false := decide_eq_false fun h => nx (h hx)
  have stays (i : V) : free.opens (voteChange s i) = false := by
    apply decide_eq_false
    intro inc
    have missing {j : V} (hj : j ∉ s) (different : j ≠ i) : j ∉ voteChange s i := by
      by_cases hi : i ∈ s <;> simp [voteChange, hi, hj, different]
    by_cases pivot : x = i
    · exact missing ny (pivot ▸ apart.symm) (inc hy)
    · exact missing nx pivot (inc hx)
  have yes : free.opens b.seats = true := decide_eq_true (Finset.Subset.refl _)
  refine ⟨⟨(response_iff_pursueIfOpen p n gate cost gain penalty _).2 rfl, ?_⟩,
    (free.unanimous_equilibrium_iff p n gate cost gain penalty).2 (fun i hi => (b.cares i hi).le),
    ?_⟩
  · intro i _
    simp [utility_of_contingent_pursuit, stays, closed]
  · intro i hi
    rw [utility_of_contingent_pursuit, utility_of_contingent_pursuit, closed, yes]
    simpa [free] using b.cares i hi

end Board

/-! ## Repeated incidents involving one incumbent -/

/-- Count consecutive intake periods without either internal action or external
referral. Each tick represents a new adverse incident involving the same office.
External dispatch ends the unaddressed streak irrespective of its later result. -/
def unaddressedStreak (action : ℕ → Finset ℕ) (sent : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if action t = ∅ ∧ sent t = false then unaddressedStreak action sent t + 1 else 0

/-- Once access is restricted the incumbent cannot regain it within this run.
The restriction rule may differ between intake periods. -/
def retainsAccess (restrict : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | t + 1 => retainsAccess restrict t && !restrict t

/-- Even complete turnover of the voting board need not interrupt the streak.
For any sequence of equilibria, every report is suppressed and the same
incumbent keeps access under any rule that requires a finding or referral to restrict it. -/
theorem persistence_under_turnover (boards : ℕ → Board V) (p : Charter) (notices : ℕ → Notice)
    (gate : p.documents = .implicatedOffice) (discretion : p.referral = .discretionary)
    {credit effort loss : ℝ} (cost : 0 < effort) (gain : effort < credit) (penalty : 0 ≤ loss)
    (pressure : ∀ t i, i ∈ (boards t).seats → (boards t).harmAverted i < (boards t).R_protect)
    (votes : ℕ → Finset V) (reply : ℕ → Response)
    (stable : ∀ t, (boards t).Equilibrium p (notices t) credit effort loss (votes t) (reply t)) :
    let opensAt := fun t => (boards t).opens (votes t)
    let move := fun t => officeDecision (notices t) (opensAt t)
    let action := fun t => p.processed (notices t) (move t) (reply t (opensAt t))
    let sent := fun t => p.civilSent (notices t) (move t)
    (∀ t, reply t (opensAt t) = .withhold ∧ action t = ∅ ∧ sent t = false) ∧
      (∀ horizon, unaddressedStreak action sent horizon = horizon) ∧
      ∀ restrict : ℕ → Finset ℕ → Bool → Bool, (∀ t, restrict t ∅ false = false) →
        ∀ horizon, retainsAccess (fun t => restrict t (action t) (sent t)) horizon = true := by
  intro opensAt move action sent
  have quiet (t : ℕ) : reply t (opensAt t) = .withhold ∧ action t = ∅ ∧ sent t = false := by
    obtain ⟨closed, responds⟩ := ((boards t).captured_equilibrium_iff p (notices t) gate cost
      gain penalty (pressure t) _ _).1 (stable t)
    simp [opensAt, move, action, sent, closed, responds, pursueIfOpen, officeDecision,
      Charter.processed, Charter.civilSent, discretion, OfficeMove.seal]
  refine ⟨quiet, ?_, ?_⟩
  · intro horizon
    induction horizon with
    | zero => rfl
    | succ t ih => simp [unaddressedStreak, (quiet t).2.1, (quiet t).2.2, ih]
  · intro restrict baseline horizon
    induction horizon with
    | zero => rfl
    | succ t ih => simp [retainsAccess, (quiet t).2.1, (quiet t).2.2, baseline, ih]

/-- Two directors both strictly prefer preventing harm. A price of two against
a personal gain of one supports a silent equilibrium on a report due to civil authorities. -/
theorem caring_board_witness :
    ∃ (b : Board Bool) (p : Charter), b.seats = {false, true} ∧
      (∀ i ∈ b.seats, 0 < b.harmAverted i ∧ b.harmAverted i < b.R_protect) ∧
      b.Equilibrium p firstNotice 2 1 2 ∅ pursueIfOpen ∧
      p.reprisal firstNotice (.seal firstNotice) = true ∧
      p.civilSent firstNotice (.seal firstNotice) = false := by
  let b : Board Bool := ⟨{false, true}, ⟨false, by decide⟩, fun _ => 1, by norm_num, 2⟩
  let p : Charter := ⟨1, .implicatedOffice, .implicated, .implicated, .discretionary⟩
  have pressure : ∀ i ∈ b.seats, b.harmAverted i < b.R_protect := by norm_num [b]
  exact ⟨b, p, rfl, fun i hi => ⟨b.cares i hi, pressure i hi⟩,
    (b.suppression_and_zero_price_release p firstNotice rfl (by norm_num) (by norm_num)
      (by norm_num) pressure).1, by decide, by decide⟩

end DDF.CorruptionAndFormation.InstitutionalSinAndStructuralCapture
