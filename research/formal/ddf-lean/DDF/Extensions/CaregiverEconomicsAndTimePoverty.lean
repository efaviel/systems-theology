import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Reality.HumanBecomingAndDevelopment

/-!
# Caregiver economics and household time poverty

Durations are whole minutes in a common horizon. Paid work is a fixed commitment.
Each minute of delivered childcare replaces one minute of eligible unpaid care.
A positive booking incurs a fixed pickup time and a fixed fee plus a unit price.
Cash is measured in integer currency units. Unused time and cash may be retained.

A household plan covers the same calendar period for both caregivers, so their
horizons must have equal duration. Personal commitments can leave different amounts
of time free. Only the shared care obligation may be reassigned. Shocks consume time
on the clock of the person affected.
-/

namespace DDF.Extensions.CaregiverEconomicsAndTimePoverty

open DDF.Foundations.ResourceAllocationAndFairness
open DDF.Reality.HumanBecomingAndDevelopment

/-- All fields refer to the same person and horizon. -/
structure Day where
  /-- Duration of the calendar period, in minutes, before personal commitments. -/
  horizon : ℕ
  paid : ℕ
  commute : ℕ
  care : ℕ
  restFloor : ℕ
  deriving Repr, DecidableEq

/-- Minutes committed before any external care or disruption. -/
def Day.load (d : Day) : ℕ := d.paid + d.commute + d.care + d.restFloor

/-- A schedule supplies the remaining care, protects actual rest and funds both
activities and their time costs. The external provider may cover only eligible care. -/
def Day.Protects (d : Day) (covered extra : ℕ) : Prop :=
  covered ≤ d.care ∧ ∃ rest other : ℕ, d.restFloor ≤ rest ∧
    BudgetFeasible (Finset.univ : Finset (Fin 2)) ![d.paid, d.care - covered]
      ![d.commute, extra] other ∧ other + rest ≤ d.horizon

/-- Eliminating the schedule gives a physical cap and a time inequality. -/
theorem Day.protects_iff (d : Day) (covered extra : ℕ) :
    d.Protects covered extra ↔ covered ≤ d.care ∧ d.load + extra ≤ d.horizon + covered := by
  have budget (other : ℕ) :
      BudgetFeasible (Finset.univ : Finset (Fin 2)) ![d.paid, d.care - covered]
        ![d.commute, extra] other ↔ d.paid + (d.care - covered) + (d.commute + extra) ≤ other := by
    simp [budgetFeasible_iff, FloorOn, Fin.sum_univ_two]
  simp only [Protects, budget, load]
  constructor
  · rintro ⟨hc, rest, other, hr, ho, ht⟩
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, ht⟩
    exact ⟨hc, d.restFloor, _, le_rfl, le_rfl, by omega⟩

/-- Time relief required after all specified overhead has been counted. -/
def Day.requiredCover (d : Day) (extra : ℕ) : ℕ := d.load + extra - d.horizon

/-- The endpoints describe all feasible quantities, including an empty interval. -/
theorem Day.protects_iff_interval (d : Day) (covered extra : ℕ) :
    d.Protects covered extra ↔ d.requiredCover extra ≤ covered ∧ covered ≤ d.care := by
  rw [d.protects_iff]
  unfold requiredCover
  omega

structure ChildcareOffer where
  capacity : ℕ
  pickup : ℕ
  fee : ℕ
  price : ℕ
  deriving Repr, DecidableEq

def ChildcareOffer.bill (o : ChildcareOffer) (q : ℕ) : ℕ := o.fee + o.price * q

/-- Positive take-up incurs the fixed charges once. The disruption is additional time. -/
def Booking (d : Day) (o : ChildcareOffer) (wallet shock q : ℕ) : Prop :=
  0 < q ∧ q ≤ o.capacity ∧ o.bill q ≤ wallet ∧ d.Protects q (o.pickup + shock)

/-- Staying out incurs neither the provider's fee nor its pickup time. -/
def Access (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) : Prop :=
  d.Protects 0 shock ∨ ∃ q, Booking d o wallet shock q

def minBooking (d : Day) (o : ChildcareOffer) (shock : ℕ) : ℕ :=
  max 1 (d.requiredCover (o.pickup + shock))

theorem booking_iff (d : Day) (o : ChildcareOffer) (wallet shock q : ℕ) :
    Booking d o wallet shock q ↔ minBooking d o shock ≤ q ∧ q ≤ d.care ∧
      q ≤ o.capacity ∧ o.bill q ≤ wallet := by
  rw [Booking, d.protects_iff_interval]
  unfold minBooking
  omega

/-- If any booking works, its least attainable quantity also minimizes the bill. -/
theorem least_booking_of_booking {d : Day} {o : ChildcareOffer} {wallet shock q : ℕ}
    (h : Booking d o wallet shock q) :
    Booking d o wallet shock (minBooking d o shock) ∧
      minBooking d o shock ≤ q ∧ o.bill (minBooking d o shock) ≤ o.bill q := by
  obtain ⟨lo, hc, hp, hw⟩ := (booking_iff ..).mp h
  have cheap := Nat.add_le_add_left (Nat.mul_le_mul_left o.price lo) o.fee
  exact ⟨(booking_iff ..).mpr ⟨le_rfl, lo.trans hc, lo.trans hp, cheap.trans hw⟩, lo, cheap⟩

/-- A closed threshold in the three resources: eligible care, service and money. -/
theorem exists_booking_iff (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) :
    (∃ q, Booking d o wallet shock q) ↔
      minBooking d o shock ≤ d.care ∧ minBooking d o shock ≤ o.capacity ∧
        o.bill (minBooking d o shock) ≤ wallet := by
  constructor
  · rintro ⟨q, h⟩
    exact ((booking_iff ..).mp (least_booking_of_booking h).1).2
  · exact fun h => ⟨_, (booking_iff ..).mpr ⟨le_rfl, h⟩⟩

theorem access_iff (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) :
    Access d o wallet shock ↔ d.load + shock ≤ d.horizon ∨
      (minBooking d o shock ≤ d.care ∧ minBooking d o shock ≤ o.capacity ∧
        o.bill (minBooking d o shock) ≤ wallet) := by
  simp [Access, d.protects_iff, exists_booking_iff]

/-- Exact maximum quantity affordable, including the free marginal price case. -/
def ChildcareOffer.affordable (o : ChildcareOffer) (wallet : ℕ) : ℕ :=
  if wallet < o.fee then 0 else
    if o.price = 0 then o.capacity else min o.capacity ((wallet - o.fee) / o.price)

theorem ChildcareOffer.le_affordable_iff (o : ChildcareOffer) (wallet q : ℕ) (hq : 0 < q) :
    q ≤ o.affordable wallet ↔ q ≤ o.capacity ∧ o.bill q ≤ wallet := by
  unfold affordable bill
  split_ifs with hf hp
  · omega
  · simp [hp, Nat.le_of_not_lt hf]
  · rw [le_min_iff, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hp), Nat.mul_comm q o.price]
    omega

/-- Choosing the better of staying out and the largest affordable usable booking
gives the exact shock frontier. Pickup can exceed the entire relief purchased. -/
theorem access_iff_time_frontier (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) :
    Access d o wallet shock ↔
      d.load + shock ≤ d.horizon + (min d.care (o.affordable wallet) - o.pickup) := by
  let m := minBooking d o shock
  have pos : 0 < m := by dsimp [m, minBooking]; omega
  have purch := o.le_affordable_iff wallet m pos
  rw [access_iff]
  change (_ ∨ m ≤ d.care ∧ m ≤ o.capacity ∧ o.bill m ≤ wallet) ↔ _
  rw [← purch]
  dsimp [m, minBooking, Day.requiredCover]
  omega

/-- Minutes missing from the horizon after using the best affordable care option. -/
def timeShortfall (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) : ℕ :=
  d.load + shock - (d.horizon + (min d.care (o.affordable wallet) - o.pickup))

/-- The time-poverty measure is attained. Every smaller time grant leaves the
household unable to protect the rest floor in this horizon. -/
theorem timeShortfall_isLeast (d : Day) (o : ChildcareOffer) (wallet shock : ℕ) :
    IsLeast {t : ℕ | Access { d with horizon := d.horizon + t } o wallet shock}
      (timeShortfall d o wallet shock) := by
  have fits (t : ℕ) : Access { d with horizon := d.horizon + t } o wallet shock ↔
      timeShortfall d o wallet shock ≤ t := by
    rw [access_iff_time_frontier]
    change (d.load + shock ≤ d.horizon + t + (min d.care (o.affordable wallet) - o.pickup)) ↔ _
    unfold timeShortfall
    omega
  exact ⟨(fits _).mpr le_rfl, fun t ht => (fits t).mp ht⟩

/-- Additional paid minutes use the same commute. Their net wages are available
to pay for childcare within this horizon. -/
def ShiftAccess (d : Day) (o : ChildcareOffer) (wallet wage more : ℕ) : Prop :=
  Access { d with paid := d.paid + more } o (wallet + wage * more) 0

/-- At a binding time budget with exactly the original bill in hand, extending a
shift requires one more eligible provider minute per work minute. The net wage
must cover the marginal price. This applies when the original day needs care relief. -/
theorem extra_shift_iff {d : Day} {o : ChildcareOffer} {q more : ℕ} (wage : ℕ)
    (positive : 0 < more) (needsRelief : d.horizon < d.load)
    (tight : d.load + o.pickup = d.horizon + q) :
    ShiftAccess d o (o.bill q) wage more ↔
      q + more ≤ min d.care o.capacity ∧ o.price ≤ wage := by
  let longer : Day := { d with paid := d.paid + more }
  have longerLoad : longer.load = d.load + more := by
    simp only [longer, Day.load]
    omega
  have minimum : minBooking longer o 0 = q + more := by
    unfold minBooking Day.requiredCover
    rw [longerLoad]
    change max 1 (d.load + more + (o.pickup + 0) - d.horizon) = _
    omega
  have cost : o.bill (q + more) ≤ o.bill q + wage * more ↔ o.price ≤ wage := by
    simp only [ChildcareOffer.bill, Nat.mul_add]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right (by omega : o.price * more ≤ wage * more) positive
    · intro h
      have wages := Nat.mul_le_mul_right more h
      omega
  change Access longer o (o.bill q + wage * more) 0 ↔ _
  rw [access_iff, minimum, longerLoad, cost]
  change (d.load + more + 0 ≤ d.horizon ∨ q + more ≤ d.care ∧
    q + more ≤ o.capacity ∧ o.price ≤ wage) ↔ _
  omega

/-! ## Sharing unpaid care under localized disruption -/

/-- Within one common horizon the first caregiver takes exactly `x` minutes of the shared need. -/
def SplitFits (a b : Day) (need x u v : ℕ) : Prop :=
  a.horizon = b.horizon ∧ x ≤ need ∧ ({ a with care := a.care + x } : Day).Protects 0 u ∧
    ({ b with care := b.care + (need - x) } : Day).Protects 0 v

def SharedPlan (a b : Day) (need u v : ℕ) : Prop := ∃ x, SplitFits a b need x u v

theorem splitFits_iff (a b : Day) (need x u v : ℕ) :
    SplitFits a b need x u v ↔ a.horizon = b.horizon ∧ x ≤ need ∧ a.load + u + x ≤ a.horizon ∧
      b.load + v + (need - x) ≤ b.horizon := by
  simp only [SplitFits, Day.protects_iff, Nat.zero_le, true_and, Nat.add_zero, Day.load]
  omega

/-- All admissible splits form an integer interval once personal commitments fit. -/
theorem splitFits_iff_interval (a b : Day) (need x u v : ℕ) :
    SplitFits a b need x u v ↔ a.horizon = b.horizon ∧
      a.load + u ≤ a.horizon ∧ b.load + v ≤ b.horizon ∧
      need - (b.horizon - (b.load + v)) ≤ x ∧ x ≤ min need (a.horizon - (a.load + u)) := by
  rw [splitFits_iff]
  omega

/-- In a common horizon the two individual limits and one pooled limit are jointly sufficient.
The construction assigns the first caregiver only what the second cannot absorb. -/
theorem sharedPlan_iff (a b : Day) (need u v : ℕ) :
    SharedPlan a b need u v ↔ a.horizon = b.horizon ∧
      a.load + u ≤ a.horizon ∧ b.load + v ≤ b.horizon ∧
      a.load + b.load + need + u + v ≤ a.horizon + b.horizon := by
  constructor
  · rintro ⟨x, hx⟩
    rw [splitFits_iff] at hx
    omega
  · intro h
    exact ⟨need - (b.horizon - (b.load + v)), (splitFits_iff_interval ..).mpr (by omega)⟩

/-- Every shock of total size at most the radius admits a subsequent assignment. -/
def Resilient (a b : Day) (need radius : ℕ) : Prop :=
  ∀ u v, u + v ≤ radius → SharedPlan a b need u v

/-- Testing the two concentrated shocks certifies the entire uncertainty set. -/
theorem resilient_iff_endpoints (a b : Day) (need radius : ℕ) :
    Resilient a b need radius ↔ SharedPlan a b need radius 0 ∧ SharedPlan a b need 0 radius := by
  constructor
  · exact fun h => ⟨h _ _ (by omega), h _ _ (by omega)⟩
  · rintro ⟨left, right⟩ u v bounded
    rw [sharedPlan_iff] at left right ⊢
    omega

theorem resilient_iff (a b : Day) (need radius : ℕ) :
    Resilient a b need radius ↔ a.horizon = b.horizon ∧
      a.load + radius ≤ a.horizon ∧ b.load + radius ≤ b.horizon ∧
      a.load + b.load + need + radius ≤ a.horizon + b.horizon := by
  rw [resilient_iff_endpoints, sharedPlan_iff, sharedPlan_iff]
  omega

/-- Conditional on initial feasibility, this is the largest absorbable total shock. -/
def shockRadius (a b : Day) (need : ℕ) : ℕ :=
  min (a.horizon - a.load) (min (b.horizon - b.load)
    (a.horizon + b.horizon - (a.load + b.load + need)))

theorem resilient_iff_le_radius {a b : Day} {need : ℕ} (base : SharedPlan a b need 0 0)
    (radius : ℕ) : Resilient a b need radius ↔ radius ≤ shockRadius a b need := by
  rw [sharedPlan_iff] at base
  rw [resilient_iff]
  unfold shockRadius
  omega

/-- The first unaffordable minute has a witness on a single person's clock. -/
theorem first_breaking_shock {a b : Day} {need : ℕ} (base : SharedPlan a b need 0 0) :
    let r := shockRadius a b need
    Resilient a b need r ∧ (¬ SharedPlan a b need (r + 1) 0 ∨
      ¬ SharedPlan a b need 0 (r + 1)) := by
  dsimp only
  refine ⟨(resilient_iff_le_radius base _).mpr le_rfl, ?_⟩
  by_contra! both
  have impossible := (resilient_iff_le_radius base _).mp ((resilient_iff_endpoints ..).mpr both)
  omega

/-- One fixed assignment must work for all subsequent shock locations. -/
def Preassigned (a b : Day) (need radius : ℕ) : Prop :=
  ∃ x, ∀ u v, u + v ≤ radius → SplitFits a b need x u v

/-- Committing in advance costs a full reserve on each clock. -/
theorem preassigned_iff (a b : Day) (need radius : ℕ) :
    Preassigned a b need radius ↔ a.horizon = b.horizon ∧
      a.load + radius ≤ a.horizon ∧ b.load + radius ≤ b.horizon ∧
      a.load + b.load + need + 2 * radius ≤ a.horizon + b.horizon := by
  have fixed : Preassigned a b need radius ↔ SharedPlan a b need radius radius := by
    constructor
    · rintro ⟨x, works⟩
      have l := (splitFits_iff ..).mp (works radius 0 (by omega))
      have r := (splitFits_iff ..).mp (works 0 radius (by omega))
      exact ⟨x, (splitFits_iff ..).mpr (by omega)⟩
    · rintro ⟨x, fits⟩
      have bounds := (splitFits_iff ..).mp fits
      exact ⟨x, fun u v h => (splitFits_iff ..).mpr (by omega)⟩
  rw [fixed, sharedPlan_iff]
  omega

/-- Exactly the pooled reserve distinguishes adaptive from fixed assignment. -/
theorem adaptation_advantage_iff (a b : Day) (need radius : ℕ) :
    (Resilient a b need radius ∧ ¬ Preassigned a b need radius) ↔
      a.horizon = b.horizon ∧ a.load + radius ≤ a.horizon ∧ b.load + radius ≤ b.horizon ∧
      a.load + b.load + need + radius ≤ a.horizon + b.horizon ∧
      a.horizon + b.horizon < a.load + b.load + need + 2 * radius := by
  rw [resilient_iff, preassigned_iff]
  omega

/-! ## Buying resilience and funding recovery -/

/-- External care is secured before the shock. The first caregiver makes the pickup,
and the household may reassign the remaining shared care after observing the shock. -/
def BookedResilience (a b : Day) (o : ChildcareOffer) (need wallet radius : ℕ) : Prop :=
  ∃ q, 0 < q ∧ q ≤ need ∧ q ≤ o.capacity ∧ o.bill q ≤ wallet ∧
    Resilient { a with commute := a.commute + o.pickup } b (need - q) radius

/-- Least positive purchase that closes the pooled shortfall including pickup. -/
def pooledBooking (a b : Day) (o : ChildcareOffer) (need radius : ℕ) : ℕ :=
  max 1 (a.load + b.load + need + o.pickup + radius - (a.horizon + b.horizon))

/-- Even unlimited service for the common need cannot repair a personal clock.
Once both clocks fit, the least purchase tests every remaining constraint. -/
theorem bookedResilience_iff (a b : Day) (o : ChildcareOffer) (need wallet radius : ℕ) :
    BookedResilience a b o need wallet radius ↔
      a.horizon = b.horizon ∧ a.load + o.pickup + radius ≤ a.horizon ∧ b.load + radius ≤ b.horizon ∧
        pooledBooking a b o need radius ≤ min need (o.affordable wallet) := by
  have pickupLoad : ({ a with commute := a.commute + o.pickup } : Day).load =
      a.load + o.pickup := by simp [Day.load, Nat.add_comm, Nat.add_left_comm]
  constructor
  · rintro ⟨q, pos, eligible, cap, cash, safe⟩
    have purch := (o.le_affordable_iff wallet q pos).mpr ⟨cap, cash⟩
    rw [resilient_iff, pickupLoad] at safe
    change a.horizon = b.horizon ∧ a.load + o.pickup + radius ≤ a.horizon ∧ b.load + radius ≤ b.horizon ∧
      a.load + o.pickup + b.load + (need - q) + radius ≤ a.horizon + b.horizon at safe
    unfold pooledBooking
    omega
  · rintro ⟨period, left, right, purch⟩
    let q := pooledBooking a b o need radius
    have pos : 0 < q := by dsimp [q, pooledBooking]; omega
    obtain ⟨eligible, affordable⟩ := le_min_iff.mp purch
    obtain ⟨cap, cash⟩ := (o.le_affordable_iff wallet q pos).mp affordable
    refine ⟨q, pos, eligible, cap, cash, (resilient_iff ..).mpr ?_⟩
    rw [pickupLoad]
    refine ⟨period, left, right, ?_⟩
    change a.load + o.pickup + b.load + (need - q) + radius ≤ a.horizon + b.horizon
    dsimp [q, pooledBooking]
    omega

/-- Least recovered bandwidth needed for the requested repetitions. A zero dose
requires no recovery even if the initial state is already overloaded. -/
def recoveryNeeded (w : PracticeWindow) (s : FormationState) (dose : ℕ) : ℕ :=
  if dose = 0 then 0 else s.traumaLoad + w.demands + dose - s.regulatoryBandwidth

/-- Here `practiceTime` measures minutes. The practice model receives the number
of whole repetitions that fit in those minutes at the specified duration. -/
theorem feasible_with_recovery_iff (w : PracticeWindow) (s : FormationState)
    (minutesPerRep : ℕ+) (dose r : ℕ) :
    ({ w with rest := r, practiceTime := w.practiceTime / (minutesPerRep : ℕ) }
      : PracticeWindow).Feasible s dose ↔
      dose ≤ w.correctedAttempts.card ∧ dose ≤ s.epistemicReadiness ∧
      dose ≤ w.safeCapacity s ∧ dose * (minutesPerRep : ℕ) ≤ w.practiceTime ∧
      recoveryNeeded w s dose ≤ r := by
  rw [PracticeWindow.feasible_iff_le_consolidated]
  change dose ≤ min w.correctedAttempts.card (min s.epistemicReadiness
    (min (w.safeCapacity s) (min (s.regulatoryBandwidth + r - (s.traumaLoad + w.demands))
      (w.practiceTime / (minutesPerRep : ℕ))))) ↔ _
  have windowFits : dose ≤ w.practiceTime / (minutesPerRep : ℕ) ↔
      dose * (minutesPerRep : ℕ) ≤ w.practiceTime := Nat.le_div_iff_mul_le minutesPerRep.property
  simp only [le_min_iff, recoveryNeeded]
  rw [windowFits]
  split <;> omega

/-- Given delivered coverage and overhead, a minute of rest can serve the personal
floor and supply recovery. Practice minutes must fit both the window and the day. -/
def SupportsDose (d : Day) (covered extra : ℕ) (w : PracticeWindow) (s : FormationState)
    (minutesPerUnit minutesPerRep : ℕ+) (dose : ℕ) : Prop :=
  ∃ r : ℕ, ({ w with rest := r, practiceTime := w.practiceTime / (minutesPerRep : ℕ) }
      : PracticeWindow).Feasible s dose ∧
    ({ d with restFloor := max d.restFloor (r * (minutesPerUnit : ℕ)) } : Day).Protects
      covered (extra + dose * (minutesPerRep : ℕ))

/-- Joint time and practice feasibility reduces to funding the least recovery
and satisfying each of the four remaining practice limits. -/
theorem supportsDose_iff (d : Day) (covered extra : ℕ) (w : PracticeWindow) (s : FormationState)
    (minutesPerUnit minutesPerRep : ℕ+) (dose : ℕ) :
    SupportsDose d covered extra w s minutesPerUnit minutesPerRep dose ↔
      dose ≤ w.correctedAttempts.card ∧ dose ≤ s.epistemicReadiness ∧
      dose ≤ w.safeCapacity s ∧ dose * (minutesPerRep : ℕ) ≤ w.practiceTime ∧
      ({ d with restFloor := max d.restFloor (recoveryNeeded w s dose * (minutesPerUnit : ℕ)) }
        : Day).Protects covered (extra + dose * (minutesPerRep : ℕ)) := by
  constructor
  · rintro ⟨r, feasible, funded⟩
    obtain ⟨events, ready, safe, time, recovery⟩ := (feasible_with_recovery_iff ..).mp feasible
    refine ⟨events, ready, safe, time, ?_⟩
    have cost := Nat.mul_le_mul_right (minutesPerUnit : ℕ) recovery
    rw [Day.protects_iff] at funded ⊢
    simp only [Day.load] at funded ⊢
    omega
  · rintro ⟨events, ready, safe, time, funded⟩
    exact ⟨_, (feasible_with_recovery_iff ..).mpr ⟨events, ready, safe, time, le_rfl⟩, funded⟩

/-- The same affordable booking delivers the coverage and incurs the pickup time
used in the practice schedule. The disruption also falls within that day. -/
def BookedDose (d : Day) (o : ChildcareOffer) (wallet shock : ℕ)
    (w : PracticeWindow) (s : FormationState) (minutesPerUnit minutesPerRep : ℕ+) (dose : ℕ) : Prop :=
  ∃ q, Booking d o wallet shock q ∧
    SupportsDose d q (o.pickup + shock) w s minutesPerUnit minutesPerRep dose

namespace Examples

/-- A 480-minute horizon with 300 minutes of paid work, 40 of travel,
120 of care and a protected 60-minute rest period. -/
def workday : Day := ⟨480, 300, 40, 120, 60⟩

def service : ChildcareOffer := ⟨60, 20, 30, 2⟩

/-- At the threshold, sixty purchased minutes leave forty after pickup.
One lost minute of supply, time, or one lost currency unit breaks access. -/
theorem binding_childcare_threshold :
    Booking workday service 150 0 60 ∧ ¬ Booking workday service 150 0 59 ∧
    ¬ Access workday service 149 0 ∧ ¬ Access workday { service with capacity := 59 } 150 0 ∧
    ¬ Access workday { service with pickup := 21 } 150 0 ∧ ¬ Access workday service 150 1 ∧
    ¬ Access { workday with commute := 41 } service 150 0 ∧
    ¬ Access { workday with restFloor := 61 } service 150 0 ∧
    ¬ Access { workday with paid := 301 } service 150 0 ∧
    ¬ Access { workday with care := 121 } service 150 0 := by
  simp only [booking_iff, access_iff]
  decide

/-- The extra minute offered by the provider cannot replace ineligible time. -/
theorem full_coverage_cannot_fund_pickup :
    let d := { workday with paid := 380 }
    let o : ChildcareOffer := ⟨121, 0, 30, 0⟩
    Booking d o 30 0 120 ∧ ¬ Access d { o with pickup := 1 } 30 0 ∧
      minBooking d { o with pickup := 1 } 0 = 121 ∧ ¬ d.Protects 121 1 := by
  dsimp only
  simp only [booking_iff, access_iff, Day.protects_iff]
  decide

/-- Unpaid care can be viable without take-up. Even with a free marginal minute,
the provider's fixed fee still binds on a day requiring outside help. -/
theorem outside_option_and_flat_price :
    let d := { workday with horizon := 520 }
    let freeUnit := { service with price := 0 }
    Access d service 0 0 ∧ ¬ (∃ q, Booking d service 0 0 q) ∧
      Booking workday freeUnit 30 0 60 ∧ ¬ Access workday freeUnit 29 0 ∧
      freeUnit.affordable 29 = 0 ∧ 29 < freeUnit.bill 0 ∧ freeUnit.affordable 30 = 60 ∧
      service.affordable 149 = 59 ∧ timeShortfall workday service 149 0 = 1 := by
  dsimp only
  simp only [exists_booking_iff]
  simp only [access_iff, booking_iff]
  repeat' apply And.intro
  all_goals decide

/-- With three free service minutes, pickup can erase all relief. Crossing the
pickup threshold by one minute determines whether a one-minute shock is absorbed. -/
theorem pickup_consumes_relief :
    let d := { workday with horizon := 520 }
    let o : ChildcareOffer := ⟨3, 4, 0, 0⟩
    Access d o 0 0 ∧ ¬ (∃ q, Booking d o 0 0 q) ∧
    Booking d { o with pickup := 3 } 0 0 3 ∧ ¬ Access d { o with pickup := 3 } 0 1 ∧
    Booking d { o with pickup := 2 } 0 1 3 ∧ timeShortfall d { o with pickup := 2 } 0 2 = 1 := by
  dsimp only
  simp only [exists_booking_iff]
  simp only [access_iff, booking_iff]
  decide

/-- At the margin, wage parity works and either a one-unit pay cut or a full
provider blocks the shift. Cash slack, baseline time slack, and zero extra work
each permit examples below wage parity. -/
theorem wage_boundary_and_exceptions :
    let o := { service with capacity := 61 }
    ShiftAccess workday o 150 2 1 ∧ ¬ ShiftAccess workday o 150 1 1 ∧
    ¬ ShiftAccess workday service 150 2 1 ∧
    ShiftAccess workday o 152 0 1 ∧ ShiftAccess workday o 150 0 0 ∧
    ShiftAccess { workday with horizon := 530 } o (o.bill 10) 0 1 := by
  dsimp only
  simp only [ShiftAccess, access_iff]
  decide

/-- The same working day with a specified number of minutes left uncommitted. -/
def withSpare (n : ℕ) : Day := { workday with horizon := workday.load + n }

/-- A shorter paid shift frees minutes while the calendar horizon stays fixed. -/
private def shortenShift (minutes : ℕ) : Day :=
  { workday with horizon := workday.load, paid := workday.paid - minutes }

/-- Three shared minutes fit on two idle two-minute clocks. A one-minute period
cannot be pooled with a two-minute period, even when their lengths sum to three. -/
theorem shared_care_needs_common_horizon :
    let idle (h : ℕ) : Day := ⟨h, 0, 0, 0, 0⟩
    ¬ SharedPlan (idle 1) (idle 2) 3 0 0 ∧ ¬ SharedPlan (idle 1) (idle 1) 3 0 0 ∧
      SharedPlan (idle 2) (idle 2) 3 0 0 := by
  dsimp only
  simp only [sharedPlan_iff]
  decide

/-- Holding both total time and need constant, either personal clock can bind.
Increasing shared need by one instead violates only the pooled limit. -/
theorem local_and_pooled_limits_bind :
    Resilient (shortenShift 3) (shortenShift 3) 3 3 ∧
    (¬ SharedPlan (shortenShift 2) (shortenShift 4) 3 3 0 ∧
      SharedPlan (shortenShift 2) (shortenShift 4) 3 0 3) ∧
    (SharedPlan (shortenShift 4) (shortenShift 2) 3 3 0 ∧
      ¬ SharedPlan (shortenShift 4) (shortenShift 2) 3 0 3) ∧
    ¬ Resilient (shortenShift 3) (shortenShift 3) 4 3 := by
  simp only [resilient_iff, sharedPlan_iff]
  decide

/-- Both interval endpoints work. Moving one minute past either breaks a clock. -/
theorem split_endpoints_bind :
    SplitFits (shortenShift 3) (shortenShift 4) 5 1 0 0 ∧
    SplitFits (shortenShift 3) (shortenShift 4) 5 3 0 0 ∧
    ¬ SplitFits (shortenShift 3) (shortenShift 4) 5 0 0 0 ∧
    ¬ SplitFits (shortenShift 3) (shortenShift 4) 5 4 0 0 := by
  simp only [splitFits_iff]
  decide

/-- The adaptive radius can be exactly twice the fixed-assignment radius. For
odd spare time the fixed radius rounds down to the next integer. -/
theorem exact_price_of_preassignment (spare radius : ℕ) :
    (Resilient (withSpare spare) (withSpare spare) spare radius ↔ radius ≤ spare) ∧
    (Preassigned (withSpare spare) (withSpare spare) spare radius ↔ 2 * radius ≤ spare) := by
  simp only [resilient_iff, preassigned_iff, withSpare, Day.load, eq_self, true_and]
  omega

/-- Saturating subtraction reports zero reserve on an already impossible day. -/
theorem zero_radius_requires_baseline :
    let partner := { workday with paid := 210 }
    shockRadius workday partner 1 = 0 ∧ ¬ Resilient workday partner 1 0 ∧
    shockRadius (shortenShift 0) (shortenShift 10) 1 = 0 ∧
      Resilient (shortenShift 0) (shortenShift 10) 1 0 := by
  dsimp only
  simp only [resilient_iff]
  decide

/-- Three purchased minutes restore robustness. Moving the pickup to a caregiver
with only two spare minutes defeats this repair despite the same aggregate time. -/
theorem booking_restores_household_resilience :
    let o : ChildcareOffer := ⟨3, 1, 1, 2⟩
    ¬ Resilient (shortenShift 4) (shortenShift 4) 8 2 ∧
    BookedResilience (shortenShift 4) (shortenShift 4) o 8 7 2 ∧
    ¬ BookedResilience (shortenShift 4) (shortenShift 4) o 8 6 2 ∧
    ¬ BookedResilience (shortenShift 4) (shortenShift 4) { o with capacity := 2 } 8 7 2 ∧
    ¬ BookedResilience (shortenShift 2) (shortenShift 6) o 8 7 2 ∧
    ¬ BookedResilience (shortenShift 7) (shortenShift 1) o 8 7 2 := by
  dsimp only
  simp only [resilient_iff, bookedResilience_iff]
  decide

def practice : PracticeWindow where
  observed := {0, 1}
  attempt := fun _ => ⟨true, 1, some 1, true⟩
  practiceTime := 2
  coercion := 1
  demands := 2

def caregiver : FormationState := ⟨3, 4, 5, 2, 0, le_rfl, zero_le_one⟩

/-- An hour-long repetition requires sixty practice minutes in the window and
two additional recovery minutes in the day. -/
theorem hour_of_practice_fits_iff (horizon windowMinutes : ℕ) :
    SupportsDose ⟨horizon, 0, 0, 0, 0⟩ 0 0 { practice with practiceTime := windowMinutes }
      caregiver 1 60 1 ↔ 60 ≤ windowMinutes ∧ 62 ≤ horizon := by
  rw [supportsDose_iff, Day.protects_iff]
  change (1 ≤ 2 ∧ 1 ≤ 2 ∧ 1 ≤ 2 ∧ 60 ≤ windowMinutes ∧ 0 ≤ 0 ∧ 62 ≤ horizon + 0) ↔ _
  omega

def practiceDay : Day := ⟨26, 9, 2, 9, 3⟩

/-- With two minutes of care already covered and zero overhead, the day funds
two repetitions. Each time, recovery and practice constraint can bind on its own. -/
theorem care_relief_and_practice_limits :
    let d := practiceDay
    recoveryNeeded practice caregiver 2 = 3 ∧ SupportsDose d 2 0 practice caregiver 2 1 2 ∧
    ¬ SupportsDose d 1 0 practice caregiver 2 1 2 ∧ ¬ SupportsDose d 2 1 practice caregiver 2 1 2 ∧
    ¬ SupportsDose d 2 0 practice caregiver 3 1 2 ∧
    ¬ SupportsDose d 2 0 { practice with practiceTime := 4 } caregiver 2 2 2 ∧
    ¬ SupportsDose { d with restFloor := 7 } 2 0 practice caregiver 2 1 2 ∧
    ¬ SupportsDose d 2 0 { practice with observed := {0} } caregiver 2 1 2 ∧
    ¬ SupportsDose d 2 0 practice { caregiver with epistemicReadiness := 1 } 2 1 2 ∧
    ¬ SupportsDose d 2 0 { practice with coercion := 2 } caregiver 2 1 2 ∧
    ¬ SupportsDose d 2 0 { practice with practiceTime := 1 } caregiver 2 1 2 ∧
    ¬ SupportsDose d 2 0 { practice with demands := 3 } caregiver 2 1 2 := by
  dsimp only
  simp only [supportsDose_iff, Day.protects_iff]
  repeat' apply And.intro
  all_goals decide

/-- On this day both offered minutes must be purchased. Their bill is five
currency units, and recovery and practice leave no minute for pickup. -/
theorem purchase_supports_practice_iff (wallet pickup : ℕ) :
    BookedDose practiceDay ⟨2, pickup, 1, 2⟩ wallet 0 practice caregiver 2 1 2 ↔
      5 ≤ wallet ∧ pickup = 0 := by
  constructor
  · rintro ⟨q, booked, supported⟩
    have cap : q ≤ 2 := booked.2.1
    have bill : 1 + 2 * q ≤ wallet := booked.2.2.1
    obtain ⟨_, _, _, _, funded⟩ := (supportsDose_iff ..).mp supported
    have clock := ((Day.protects_iff ..).mp funded).2
    change 26 + (pickup + 0 + 2) ≤ 26 + q at clock
    omega
  · rintro ⟨cash, rfl⟩
    refine ⟨2, ⟨by decide, by decide, cash, (Day.protects_iff ..).mpr (by decide)⟩, ?_⟩
    exact care_relief_and_practice_limits.2.1

/-- An overloaded person can schedule zero repetitions at zero recovery cost.
One repetition on the same clock would require two recovery units. -/
theorem zero_dose_at_overload :
    let d : Day := ⟨23, 9, 2, 9, 3⟩
    recoveryNeeded practice caregiver 0 = 0 ∧ recoveryNeeded practice caregiver 1 = 2 ∧
    SupportsDose d 0 0 practice caregiver 2 1 0 ∧ ¬ SupportsDose d 0 0 practice caregiver 2 1 1 := by
  dsimp only
  simp only [supportsDose_iff, Day.protects_iff]
  decide

end Examples

end DDF.Extensions.CaregiverEconomicsAndTimePoverty
