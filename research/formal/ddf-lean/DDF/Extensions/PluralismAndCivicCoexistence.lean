import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib.Combinatorics.Hall.Finite

/-!
# Voluntary civic protection under worldview disagreement

Citizens may affirm incompatible foundational positions or decline to declare
one. A civic compact offers one place per vulnerable resident. Each usable place
has a volunteering host, freely accepted terms and a channel for requesting
access. Places have unit capacity. A closure may block several channels at once.
Public law governs which declarations are permitted. The state has no power
in this mechanism to collect a pledge from a citizen who declines.

Hosts play a complete-information assurance game. A pledge is charged only
when the coalition can guarantee the service. We study pure unilateral
deviations and allow the assignment of places to respond to actual declarations.
-/

namespace DDF.Extensions.PluralismAndCivicCoexistence

open DDF.Foundations.AgencyChoiceAndIncentives (Agreement Lever)
open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes)
open scoped Classical

noncomputable section

/-- A host receives its valuation when the common project succeeds. Its own
positive participation cost is incurred only on a collected pledge. -/
structure Incentives (Citizen : Type*) where
  benefit : Citizen → ℤ
  cost : Citizen → ℤ
  cost_pos : ∀ i, 0 < cost i

/-- Pure equilibrium for binary pledges under any specified payoff rule. -/
def PledgeEquilibrium {C R : Type*} [DecidableEq C] [LE R]
    (utility : C → Finset C → R) (s : Finset C) : Prop :=
  (∀ i ∈ s, utility i (s.erase i) ≤ utility i s) ∧
  (∀ i ∉ s, utility i (insert i s) ≤ utility i s)

namespace Incentives

variable {C : Type*} [DecidableEq C] (g : Incentives C) (wins : Finset C → Prop)

/-- Escrow refunds a failed project and never bills a nonparticipant. -/
def charge (i : C) (s : Finset C) : ℤ :=
  if wins s ∧ i ∈ s then g.cost i else 0

def payoff (i : C) (s : Finset C) : ℤ :=
  (if wins s then g.benefit i else 0) - g.charge wins i s

/-- Each citizen can unilaterally withdraw or pledge. These are all the pure deviations. -/
def Nash (s : Finset C) : Prop :=
  PledgeEquilibrium (g.payoff wins) s

theorem charge_pos_iff (i : C) (s : Finset C) :
    0 < g.charge wins i s ↔ wins s ∧ i ∈ s := by
  by_cases h : wins s ∧ i ∈ s <;> simp [charge, h, g.cost_pos]

/-- At a funded equilibrium every signer is pivotal and accepts the price.
An outsider would pay a positive cost for a benefit already available. -/
theorem winning_nash_iff (mono : Monotone wins) {s : Finset C} (won : wins s) :
    g.Nash wins s ↔ ∀ i ∈ s, ¬ wins (s.erase i) ∧ g.cost i ≤ g.benefit i := by
  constructor
  · intro eqm i hi
    have withdraw := eqm.1 i hi
    have pivotal : ¬ wins (s.erase i) := by
      intro survives
      simp [payoff, charge, won, hi, survives] at withdraw
      linarith [g.cost_pos i]
    exact ⟨pivotal, by simpa [payoff, charge, pivotal, won, hi] using withdraw⟩
  · intro key
    constructor
    · intro i hi
      simpa [payoff, charge, (key i hi).1, won, hi] using (key i hi).2
    · intro i hi
      have grows := mono (Finset.subset_insert i s) won
      simp [payoff, charge, won, grows, hi, (g.cost_pos i).le]

/-- At an unfunded profile, only a strictly profitable rescue by one
outsider can upset equilibrium. Equality leaves abstention optimal. -/
theorem losing_nash_iff (mono : Monotone wins) {s : Finset C} (lost : ¬ wins s) :
    g.Nash wins s ↔ ∀ i ∉ s, wins (insert i s) → g.benefit i ≤ g.cost i := by
  constructor
  · intro eqm i hi rescue
    simpa [payoff, charge, lost, rescue] using eqm.2 i hi
  · intro noRescue
    constructor
    · intro i _
      have smaller : ¬ wins (s.erase i) := fun h => lost (mono (Finset.erase_subset ..) h)
      simp [payoff, charge, smaller, lost]
    · intro i hi
      by_cases h : wins (insert i s)
      · simpa [payoff, charge, h, lost] using noRescue i hi h
      · simp [payoff, charge, h, lost]

/-- The largest pool that would weakly prefer paying to losing the project. -/
def willing [Fintype C] : Finset C := Finset.univ.filter fun i => g.cost i ≤ g.benefit i

/-- Choose a smallest successful subset of the willing pool. This constructs
a funded equilibrium even when the whole pool would unravel by free riding. -/
theorem exists_winning_nash_iff [Fintype C] (mono : Monotone wins) :
    (∃ s, wins s ∧ g.Nash wins s) ↔ wins g.willing := by
  constructor
  · rintro ⟨s, won, eqm⟩
    apply mono _ won
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((g.winning_nash_iff wins mono won).1 eqm i hi).2⟩
  · intro possible
    let options := g.willing.powerset.filter wins
    have mem : g.willing ∈ options := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _, possible⟩
    obtain ⟨s, hs, smallest⟩ := options.exists_min_image Finset.card ⟨_, mem⟩
    obtain ⟨sub, won⟩ := Finset.mem_filter.mp hs
    have within := Finset.mem_powerset.mp sub
    refine ⟨s, won, (g.winning_nash_iff wins mono won).2 ?_⟩
    intro i hi
    refine ⟨?_, (Finset.mem_filter.mp (within hi)).2⟩
    intro smaller
    have entry : s.erase i ∈ options := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans within), smaller⟩
    exact (Finset.card_lt_card (Finset.erase_ssubset hi)).not_ge (smallest _ entry)

/-- A funded Nash outcome also resists coordinated changes of pledges.
Every distinct profile leaves at least one actual switcher weakly worse off.
At an unfunded destination a pivotal signer exits. At a funded destination a
new signer must pay for a benefit it previously received for free. -/
theorem winning_nash_resists_coalitions (mono : Monotone wins) {s : Finset C}
    (won : wins s) (eqm : g.Nash wins s) (t : Finset C) (diff : t ≠ s) :
    ∃ i, ((i ∈ s ∧ i ∉ t) ∨ (i ∈ t ∧ i ∉ s)) ∧
      g.payoff wins i t ≤ g.payoff wins i s := by
  have key := (g.winning_nash_iff wins mono won).1 eqm
  by_cases next : wins t
  · have grows : ¬ t ⊆ s := by
      intro sub
      have losesMember : ¬ s ⊆ t := fun back => diff (Finset.Subset.antisymm sub back)
      obtain ⟨i, hi, departed⟩ := Finset.not_subset.mp losesMember
      apply (key i hi).1
      apply mono _ next
      exact fun j hj => Finset.mem_erase.mpr ⟨fun h => departed (h ▸ hj), sub hj⟩
    obtain ⟨i, arrived, fresh⟩ := Finset.not_subset.mp grows
    exact ⟨i, Or.inr ⟨arrived, fresh⟩, by
      simp [payoff, charge, next, won, arrived, fresh, (g.cost_pos i).le]⟩
  · obtain ⟨i, hi, gone⟩ := Finset.not_subset.mp (fun sub => next (mono sub won))
    exact ⟨i, Or.inl ⟨hi, gone⟩, by simpa [payoff, charge, next, won, hi] using (key i hi).2⟩

end Incentives

/-- The public rule governs expression by every citizen. Admission criteria
may vary by resident and place. The assent is to a contingent offer, so a
matching supplies available options and each resident retains an exit.
Channel identifiers are local to a request. -/
structure Compact (Citizen Voice Seat Fact Exit : Type*) where
  vulnerable : Finset Citizen
  lawful : Citizen → Set (Option Voice)
  places : Citizen → Finset Seat
  host : Seat → Citizen
  accepts : Citizen → Seat → Set (Option Voice)
  terms : Citizen → Seat → Agreement Fact Exit
  channels : Citizen → Seat → ReviewRoutes ℕ Lever

namespace Compact

variable {C V S F E : Type*} [DecidableEq C] (n : Compact C V S F E)

/-- Admissible edges of the placement problem for one resident and declaration.
The channel must actually survive the specified closures. -/
def menu (pledged : Finset C) (closed : Set Lever) (p : C) (v : Option V) : Finset S :=
  (n.places p).filter fun a => n.host a ∈ pledged ∧ v ∈ n.accepts p a ∧
    (n.terms p a).Free ∧ (n.channels p a).Available closed

/-- The entire electorate can keep its declarations. Each vulnerable resident
has an exclusive place under the same closure and at the actual profile. -/
def Guarantees (pledged : Finset C) : Prop :=
  ∀ (speech : C → Option V) (closed : Set Lever),
    (∀ p, speech p ∈ n.lawful p) ∧
    ∃ f : n.vulnerable → S, Function.Injective f ∧
      ∀ p : n.vulnerable, f p ∈ n.menu pledged closed p (speech p)

theorem guarantees_mono : Monotone n.Guarantees := by
  intro c d sub safe speech closed
  obtain ⟨legal, f, inj, fits⟩ := safe speech closed
  refine ⟨legal, f, inj, fun p => ?_⟩
  obtain ⟨listed, host, rest⟩ := Finset.mem_filter.mp (fits p)
  exact Finset.mem_filter.mpr ⟨listed, sub host, rest⟩

/-- At maximal closure an edge exists exactly when it has a request channel
with no exposed gate. Nominal eligibility or a closed channel cannot suffice. -/
theorem mem_menu_univ_iff (pledged : Finset C) (p : C) (v : Option V) (a : S) :
    a ∈ n.menu pledged Set.univ p v ↔ a ∈ n.places p ∧ n.host a ∈ pledged ∧
      v ∈ n.accepts p a ∧ (n.terms p a).Free ∧
      ∃ r ∈ (n.channels p a).eligible, (n.channels p a).exposure r = ∅ := by
  simp [menu, ReviewRoutes.Available]

theorem menu_univ_subset (pledged : Finset C) (closed : Set Lever) (p : C) (v : Option V) :
    n.menu pledged Set.univ p v ⊆ n.menu pledged closed p v := by
  intro a ha
  obtain ⟨listed, host, permission, free, route⟩ := (n.mem_menu_univ_iff ..).1 ha
  exact Finset.mem_filter.mpr ⟨listed, host, permission, free,
    ((n.channels p a).robust_iff_protected_route.mpr route) closed⟩

/-- Residents in this set can each make a declaration that confines all of
their protected places to the specified pool, possibly the empty pool. -/
def confined (pledged : Finset C) (pool : Finset S) : Finset n.vulnerable :=
  Finset.univ.filter fun p => ∃ v, n.menu pledged Set.univ p v ⊆ pool

/-- An exact obstruction criterion. Independent declarations can be assembled
into a single adverse profile. Conversely, every Hall obstruction at that
profile confines too many residents to the union of their menus. -/
theorem guarantees_iff_capacity (pledged : Finset C) :
    n.Guarantees pledged ↔ (∀ p, n.lawful p = Set.univ) ∧
      ∀ pool, (n.confined pledged pool).card ≤ pool.card := by
  constructor
  · intro safe
    constructor
    · intro p
      exact Set.eq_univ_of_forall fun v => (safe (fun _ => v) Set.univ).1 p
    · intro pool
      let bad (i : C) := ∃ v, n.menu pledged Set.univ i v ⊆ pool
      let speech (i : C) : Option V := if h : bad i then h.choose else none
      obtain ⟨_, f, inj, fits⟩ := safe speech Set.univ
      apply Finset.card_le_card_of_injOn f _ inj.injOn
      intro p hp
      have confined := (Finset.mem_filter.mp hp).2
      have h : bad p := confined
      exact h.choose_spec (by simpa [speech, h] using fits p)
  · rintro ⟨liberty, bounds⟩ speech closed
    refine ⟨fun p => liberty p ▸ Set.mem_univ _, ?_⟩
    let t (p : n.vulnerable) := n.menu pledged Set.univ p (speech p)
    obtain ⟨f, inj, fits⟩ : ∃ f : n.vulnerable → S, Function.Injective f ∧ ∀ p, f p ∈ t p := by
      apply (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1
      intro group
      apply (Finset.card_le_card (t := n.confined pledged (group.biUnion t)) _).trans (bounds _)
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, speech p,
        fun a ha => Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩
    exact ⟨f, inj, fun p => n.menu_univ_subset _ _ _ _ (fits p)⟩

/-- Law, reservation values and local capacity cuts characterize equilibrium
protection without quantifying over coalitions or joint declaration profiles. -/
theorem exists_protective_equilibrium_iff [Fintype C] (g : Incentives C) :
    (∃ s, n.Guarantees s ∧ g.Nash n.Guarantees s) ↔
      (∀ p, n.lawful p = Set.univ) ∧ ∀ pool, (n.confined g.willing pool).card ≤ pool.card :=
  (g.exists_winning_nash_iff n.Guarantees n.guarantees_mono).trans (n.guarantees_iff_capacity _)

/-- A defect at the willing pool obstructs every successful equilibrium.
The witness is either a forbidden declaration or a concrete overcrowded pool. -/
theorem no_equilibrium_iff_obstruction [Fintype C] (g : Incentives C) :
    (¬ ∃ s, n.Guarantees s ∧ g.Nash n.Guarantees s) ↔
      (∃ p v, v ∉ n.lawful p) ∨ ∃ pool, pool.card < (n.confined g.willing pool).card := by
  rw [n.exists_protective_equilibrium_iff]
  simp only [Set.eq_univ_iff_forall, not_and_or, not_forall, not_le]

/-- With a single listed place per resident the capacity cuts reduce to
distinct places. The remaining tests are local to that very same place. -/
theorem single_place_iff (place : C → S) (listed : ∀ p : n.vulnerable, n.places p = {place p})
    (pledged : Finset C) :
    n.Guarantees pledged ↔ (∀ i, n.lawful i = Set.univ) ∧
      Function.Injective (fun p : n.vulnerable => place p) ∧
      ∀ p : n.vulnerable, n.host (place p) ∈ pledged ∧
        n.accepts p (place p) = Set.univ ∧ (n.terms p (place p)).Free ∧
        (n.channels p (place p)).Robust := by
  have forced {f : n.vulnerable → S} {v : Option V}
      (fits : ∀ p : n.vulnerable, f p ∈ n.menu pledged Set.univ p v) (p : n.vulnerable) :
      f p = place p := by
    simpa [listed p] using ((n.mem_menu_univ_iff ..).1 (fits p)).1
  constructor
  · intro safe
    have edge (p : n.vulnerable) (v : Option V) : place p ∈ n.menu pledged Set.univ p v := by
      obtain ⟨_, f, _, fits⟩ := safe (fun _ => v) Set.univ
      exact forced fits p ▸ fits p
    obtain ⟨_, f, inj, fits⟩ := safe (fun _ => none) Set.univ
    refine ⟨((n.guarantees_iff_capacity _).1 safe).1, ?_, ?_⟩
    · intro p q eq
      exact inj ((forced fits p).trans (eq.trans (forced fits q).symm))
    · intro p
      obtain ⟨_, host, _, free, route⟩ := (n.mem_menu_univ_iff ..).1 (edge p none)
      exact ⟨host, Set.eq_univ_of_forall fun v =>
        ((n.mem_menu_univ_iff ..).1 (edge p v)).2.2.1, free,
        (n.channels p (place p)).robust_iff_protected_route.mpr route⟩
  · rintro ⟨liberty, inj, localAccess⟩ speech closed
    refine ⟨fun p => liberty p ▸ Set.mem_univ _, fun p => place p, inj, fun p => ?_⟩
    obtain ⟨host, permission, free, route⟩ := localAccess p
    exact Finset.mem_filter.mpr ⟨by simp [listed p], host, permission ▸ Set.mem_univ _, free, route closed⟩

end Compact

/-! ## A divided electorate and unilateral changes to its compact -/

namespace DividedTown

abbrev Citizen := Fin 5
abbrev Town := Compact Citizen Bool Bool Bool Unit

/-- Five residents take a position on one foundational proposition. Each
holds exactly one of its two incompatible truth values. The two dissenters
need simultaneous protection. -/
def conviction (i : Citizen) : Bool := decide (i.val < 3)

def atRisk : Finset Citizen := {3, 4}

theorem electorate_division :
    (Finset.univ.filter fun i => conviction i = true).card = 3 ∧
    (Finset.univ.filter fun i => conviction i = false) = atRisk ∧ atRisk.card = 2 ∧
    ¬ ∃ v, ∀ i, conviction i = v := by decide

/-- Each of the two places is offered by a different member of the majority. -/
def usualPlace (p : Citizen) : Bool := decide (p = 4)

def hostOf : Bool → Citizen
  | false => 0
  | true => 1

def openTerms : Agreement Bool Unit where
  facts := {true}
  material := Set.univ
  disclosed := {true}
  understood := True
  assented := True
  exits := Set.univ
  usable := Set.univ
  reprisals := ∅

theorem openTerms_free : openTerms.Free :=
  ⟨trivial, trivial, Set.Subset.rfl, fun _ h => h.2, ⟨(), trivial, trivial⟩, Set.disjoint_empty _⟩

/-- A single request channel with the indicated exposure. -/
def channel (gates : Set Lever) : ReviewRoutes ℕ Lever := ⟨{0}, fun _ => gates⟩

theorem channel_robust_iff (gates : Set Lever) : (channel gates).Robust ↔ gates = ∅ := by
  simp [ReviewRoutes.robust_iff_protected_route, channel]

def town : Town where
  vulnerable := atRisk
  lawful := fun _ => Set.univ
  places := fun p => {usualPlace p}
  host := hostOf
  accepts := fun _ _ => Set.univ
  terms := fun _ _ => openTerms
  channels := fun _ _ => channel ∅

def hosts : Finset Citizen := {0, 1}

def preferences (value : ℤ) : Incentives Citizen :=
  ⟨fun _ => value, fun _ => 1, fun _ => by decide⟩

private theorem distinct_places : Function.Injective (fun p : atRisk => usualPlace p) := by
  decide

private theorem host_pledges (s : Finset Citizen) :
    (∀ p : atRisk, hostOf (usualPlace p) ∈ s) ↔ hosts ⊆ s := by
  constructor
  · intro h i hi
    rcases (show i = 0 ∨ i = 1 by simpa [hosts] using hi) with rfl | rfl
    · exact h ⟨3, by decide⟩
    · exact h ⟨4, by decide⟩
  · intro sub p
    exact sub (show hostOf (usualPlace p) ∈ hosts from by cases usualPlace p <;> decide)

theorem town_guarantees_iff (s : Finset Citizen) : town.Guarantees s ↔ hosts ⊆ s := by
  rw [town.single_place_iff usualPlace (fun _ => rfl)]
  constructor
  · intro h
    exact (host_pledges s).1 fun p => (h.2.2 p).1
  · intro sub
    exact ⟨fun _ => rfl, distinct_places, fun p =>
      ⟨(host_pledges s).2 sub p, rfl, openTerms_free, (channel_robust_iff _).2 rfl⟩⟩

/-- Exactly the two majority hosts sign at a successful equilibrium. The
threshold on their valuations is weak, so indifference can sustain provision. -/
theorem town_winning_nash_iff (g : Incentives Citizen) (s : Finset Citizen) :
    town.Guarantees s ∧ g.Nash town.Guarantees s ↔
      s = hosts ∧ ∀ i ∈ hosts, g.cost i ≤ g.benefit i := by
  constructor
  · rintro ⟨won, eqm⟩
    have sub := (town_guarantees_iff s).1 won
    have pivotal := (g.winning_nash_iff _ town.guarantees_mono won).1 eqm
    have eq := Finset.Subset.antisymm (s₁ := s) (s₂ := hosts) (by
      intro i hi
      by_contra outside
      exact (pivotal i hi).1 ((town_guarantees_iff _).2
        (fun j hj => Finset.mem_erase.mpr ⟨fun h => outside (h ▸ hj), sub hj⟩))) sub
    exact ⟨eq, fun i hi => (pivotal i (sub hi)).2⟩
  · rintro ⟨rfl, willing⟩
    have won := (town_guarantees_iff _).2 (by rfl)
    refine ⟨won, (g.winning_nash_iff _ town.guarantees_mono won).2 fun i hi => ⟨?_, willing i hi⟩⟩
    exact fun still => Finset.notMem_erase i hosts ((town_guarantees_iff _).1 still hi)

/-- The actual dissenters can retain their convictions and decline to fund
the compact. Their majority neighbors voluntarily supply both places. -/
theorem coexistence_under_disagreement :
    (¬ ∃ v, ∀ i, conviction i = v) ∧
    town.Guarantees hosts ∧ (preferences 3).Nash town.Guarantees hosts ∧
    (∀ i ∈ hosts, conviction i = true) ∧
    ∀ i ∈ atRisk, conviction i = false ∧ (preferences 3).charge town.Guarantees i hosts = 0 := by
  obtain ⟨won, eqm⟩ := (town_winning_nash_iff (preferences 3) hosts).2 ⟨rfl, by decide⟩
  refine ⟨electorate_division.2.2.2, won, eqm, by decide, ?_⟩
  intro i hi
  have diff : Disjoint atRisk hosts := by decide
  have dissent := Finset.mem_filter.mp (electorate_division.2.1 ▸ hi :
    i ∈ Finset.univ.filter fun j => conviction j = false)
  exact ⟨dissent.2, by simp [Incentives.charge, Finset.disjoint_left.mp diff hi]⟩

/-- Everyone strictly prefers provision to universal abstention, but no single
host can fund both places. The empty coalition is also an equilibrium. -/
theorem coordination_failure :
    (preferences 3).Nash town.Guarantees ∅ ∧ ¬ town.Guarantees ∅ ∧
    ∀ i, (preferences 3).payoff town.Guarantees i ∅ <
      (preferences 3).payoff town.Guarantees i hosts := by
  have lost : ¬ town.Guarantees ∅ := fun h => (by decide : ¬ hosts ⊆ ∅) ((town_guarantees_iff _).1 h)
  have won := (town_guarantees_iff hosts).2 (by rfl)
  refine ⟨((preferences 3).losing_nash_iff _ town.guarantees_mono lost).2 ?_, lost, ?_⟩
  · intro i _ rescues
    have two := Finset.card_le_card ((town_guarantees_iff _).1 rescues)
    simp [hosts] at two
  · intro i
    by_cases hi : i ∈ hosts <;> simp [Incentives.payoff, Incentives.charge, preferences, lost, won, hi]

/-- Moving just one pivotal host from indifference to a one-unit shortfall
destroys every protective equilibrium, although full cooperation is feasible. -/
theorem pivotal_reservation_boundary :
    let short : Incentives Citizen := { preferences 1 with benefit := fun i => if i = 0 then 0 else 1 }
    (preferences 1).Nash town.Guarantees hosts ∧ town.Guarantees hosts ∧
      ¬ ∃ s, town.Guarantees s ∧ short.Nash town.Guarantees s := by
  obtain ⟨won, eqm⟩ := (town_winning_nash_iff (preferences 1) hosts).2 ⟨rfl, by decide⟩
  refine ⟨eqm, won, ?_⟩
  rintro ⟨s, h⟩
  have bad := ((town_winning_nash_iff _ s).1 h).2 0 (by decide)
  exact (by decide : ¬ (1 : ℤ) ≤ 0) bad

/-- The two places still work at every profile after a speech ban. The ban on
even one person's declaration nevertheless defeats the civic guarantee. -/
theorem selective_speech_ban (v : Option Bool) :
    let gag : Town := { town with lawful := fun i => if i = 4 then {v}ᶜ else Set.univ }
    (∀ speech : Citizen → Option Bool, ∀ closed, ∃ f : gag.vulnerable → Bool,
      Function.Injective f ∧ ∀ p : gag.vulnerable, f p ∈ gag.menu hosts closed p (speech p)) ∧
    ∀ s, ¬ gag.Guarantees s := by
  dsimp only
  refine ⟨fun speech closed => (((town_guarantees_iff _).2 (by rfl)) speech closed).2, ?_⟩
  intro s safe
  have banned := (safe (fun _ => v) ∅).1 4
  simp at banned

/-- Change just the offer to the first dissenter. The other dissenter's place
and the public law are fixed throughout these comparisons. -/
def amend (listed : Bool) (admission : Set (Option Bool)) (terms : Agreement Bool Unit)
    (review : ReviewRoutes ℕ Lever) : Town :=
  { town with
    places := fun p => if p = 3 ∧ listed = false then ∅ else town.places p
    accepts := fun p a => if p = 3 then admission else town.accepts p a
    terms := fun p a => if p = 3 then terms else town.terms p a
    channels := fun p a => if p = 3 then review else town.channels p a }

/-- An exact test for the amended offer. All four tests concern the same
dissenter, even though the second place remains in perfect working order. -/
theorem amended_offer_iff (listed : Bool) (admission : Set (Option Bool))
    (terms : Agreement Bool Unit) (review : ReviewRoutes ℕ Lever) :
    (amend listed admission terms review).Guarantees hosts ↔
      listed = true ∧ admission = Set.univ ∧ terms.Free ∧ review.Robust := by
  cases listed with
  | false =>
    simp only [Bool.false_eq_true, false_and, iff_false]
    intro safe
    obtain ⟨_, f, _, fits⟩ := safe (fun _ => none) ∅
    have place := (Finset.mem_filter.mp (fits ⟨3, show 3 ∈ atRisk by decide⟩)).1
    simp [amend] at place
  | true =>
    let n := amend true admission terms review
    change n.Guarantees hosts ↔ _
    rw [n.single_place_iff usualPlace (by intro p; simp [n, amend, town])]
    constructor
    · intro h
      have access := (h.2.2 ⟨3, show 3 ∈ atRisk by decide⟩).2
      simpa [n, amend] using access
    · rintro ⟨_, allowed, free, robust⟩
      refine ⟨fun _ => rfl, distinct_places, fun p => ⟨(host_pledges hosts).2 (by rfl) p, ?_⟩⟩
      by_cases h : p.val = 3
      · simpa [n, amend, h] using And.intro allowed (And.intro free robust)
      · simpa [n, amend, town, h] using And.intro openTerms_free ((channel_robust_iff ∅).2 rfl)

/-- The creed demanded here is the actual majority answer. Both places are
available exactly at profiles where the targeted dissenter professes it. -/
def oathTown := amend true {some true} openTerms (channel ∅)

theorem oath_placement_iff (speech : Citizen → Option Bool) (closed : Set Lever) :
    (∃ f : oathTown.vulnerable → Bool, Function.Injective f ∧
      ∀ p : oathTown.vulnerable, f p ∈ oathTown.menu hosts closed p (speech p)) ↔
      speech 3 = some true := by
  constructor
  · rintro ⟨f, _, fits⟩
    have permitted := (Finset.mem_filter.mp (fits ⟨3, by decide⟩)).2.2.1
    simpa [oathTown, amend] using permitted
  · intro profess
    refine ⟨fun p => usualPlace p, distinct_places, fun p => ?_⟩
    have baseline := ((town_guarantees_iff hosts).2 (by rfl) speech closed).2
    obtain ⟨f, _, fits⟩ := baseline
    obtain ⟨listed, host, _, free, route⟩ := Finset.mem_filter.mp (fits p)
    have unique : f p = usualPlace p := Finset.mem_singleton.mp listed
    rw [unique] at host free route
    refine Finset.mem_filter.mpr ⟨by simp [oathTown, amend, town], host, ?_, ?_, ?_⟩
    · by_cases h : p.val = 3 <;> simp [oathTown, amend, town, h, profess]
    · simpa [oathTown, amend, town] using free
    · simpa [oathTown, amend, town] using route

/-- Permit host zero an extra private return for imposing the oath. Compare
the actual payoffs in the two institutions, with all pledges held fixed. -/
theorem oath_unprofitable_iff (g : Incentives Citizen) (rent : ℤ) :
    g.payoff oathTown.Guarantees 0 hosts + rent ≤ g.payoff town.Guarantees 0 hosts ↔
      g.cost 0 + rent ≤ g.benefit 0 := by
  have lost : ¬ oathTown.Guarantees hosts := fun safe =>
    (by decide : (none : Option Bool) ≠ some true)
      ((oath_placement_iff (fun _ => none) ∅).1 (safe (fun _ => none) ∅).2)
  have won := (town_guarantees_iff hosts).2 (by rfl)
  have signer : (0 : Citizen) ∈ hosts := by decide
  simp [Incentives.payoff, Incentives.charge, lost, won, signer]
  omega

/-- At equality the neutral offer survives the extra deviation. One more unit
of private reward makes pressuring the dissenter strictly profitable. -/
theorem oath_incentive_boundary :
    let g := preferences 3
    g.Nash town.Guarantees hosts ∧
    g.payoff oathTown.Guarantees 0 hosts + 2 = g.payoff town.Guarantees 0 hosts ∧
    g.payoff town.Guarantees 0 hosts < g.payoff oathTown.Guarantees 0 hosts + 3 := by
  let g := preferences 3
  have low := (oath_unprofitable_iff g 2).2 (by decide)
  have below : ¬ g.payoff oathTown.Guarantees 0 hosts + 3 ≤ g.payoff town.Guarantees 0 hosts :=
    fun h => (by decide : ¬ (1 : ℤ) + 3 ≤ 3) ((oath_unprofitable_iff g 3).1 h)
  have tie : g.payoff oathTown.Guarantees 0 hosts + 2 = g.payoff town.Guarantees 0 hosts := by omega
  exact ⟨coexistence_under_disagreement.2.2.1, tie, lt_of_not_ge below⟩

inductive ConsentFault
  | unsigned | misunderstood | falseDisclosure | omission | unusableExit | reprisal

def flawedTerms : ConsentFault → Agreement Bool Unit
  | .unsigned => { openTerms with assented := False }
  | .misunderstood => { openTerms with understood := False }
  | .falseDisclosure => { openTerms with disclosed := Set.univ }
  | .omission => { openTerms with disclosed := ∅ }
  | .unusableExit => { openTerms with usable := ∅ }
  | .reprisal => { openTerms with reprisals := Set.univ }

/-- Independently changing each of the six consent safeguards destroys the
guarantee, while retaining both hosts, physical places and request channels. -/
theorem consent_fault_defeats_protection (fault : ConsentFault) :
    ¬ (amend true Set.univ (flawedTerms fault) (channel ∅)).Guarantees hosts := by
  intro safe
  have free := ((amended_offer_iff ..).1 safe).2.2.1
  cases fault with
  | unsigned => exact free.assent
  | misunderstood => exact free.informed
  | falseDisclosure => exact Bool.false_ne_true (free.truthful (show false ∈ Set.univ from trivial))
  | omission => exact free.complete (show true ∈ Set.univ ∩ ({true} : Set Bool) from ⟨trivial, rfl⟩)
  | unusableExit => exact free.exit.elim fun _ h => h.2
  | reprisal => exact Agreement.not_free_of_reprisal (x := ()) trivial trivial free

/-- Listing a place and commissioning a channel are independently necessary.
One may delete either while the rest of the original offer remains intact. -/
theorem missing_place_or_channel :
    ¬ (amend false Set.univ openTerms (channel ∅)).Guarantees hosts ∧
    ¬ (amend true Set.univ openTerms ⟨∅, fun _ => ∅⟩).Guarantees hosts := by
  constructor
  · exact fun safe => Bool.false_ne_true ((amended_offer_iff ..).1 safe).1
  · intro safe
    have protectedRoute := (ReviewRoutes.robust_iff_protected_route _).mp
      (((amended_offer_iff ..).1 safe).2.2.2)
    exact protectedRoute.elim fun _ h => h.1

/-- Each single gate closure leaves a channel for the minority resident.
Closing both types of gate defeats the entire compact. -/
theorem separate_channels_joint_capture :
    let q : ReviewRoutes ℕ Lever := ⟨{0, 1}, fun r => if r = 0 then {.budget} else {.evidence}⟩
    (∀ l, q.Available {l}) ∧ (¬ q.Available {.budget, .evidence}) ∧
      ¬ (amend true Set.univ openTerms q).Guarantees hosts := by
  let q : ReviewRoutes ℕ Lever := ⟨{0, 1}, fun r => if r = 0 then {.budget} else {.evidence}⟩
  have joint : ¬ q.Available {.budget, .evidence} := by
    rintro ⟨r, _, disj⟩
    by_cases h : r = 0 <;> simp [q, h] at disj
  refine ⟨?_, joint, fun safe => joint (((amended_offer_iff ..).1 safe).2.2.2 _)⟩
  intro l
  cases l with
  | budget => exact ⟨1, by simp, by simp⟩
  | evidence => exact ⟨0, by simp, by simp⟩
  | retaliation => exact ⟨0, by simp, by simp⟩

/-- Every dissenter separately has a usable, protected place at every
profile. Offering the same place twice prevents simultaneous protection. -/
theorem competing_for_one_place :
    let crowded : Town := { town with places := fun _ => {false} }
    (∀ p ∈ atRisk, ∀ v closed, (crowded.menu hosts closed p v).Nonempty) ∧
      ¬ crowded.Guarantees hosts := by
  let crowded : Town := { town with places := fun _ => {false} }
  constructor
  · intro p _ v closed
    exact ⟨false, Finset.mem_filter.mpr ⟨by simp, by decide, trivial,
      openTerms_free, ((channel_robust_iff ∅).2 rfl) closed⟩⟩
  · intro safe
    have inj := ((crowded.single_place_iff (fun _ => false) (fun _ => rfl) hosts).1 safe).2.1
    have eq := inj (a₁ := ⟨3, by decide⟩) (a₂ := ⟨4, by decide⟩) rfl
    exact (by decide : (3 : Citizen) ≠ 4) (congrArg Subtype.val eq)

/-- Without monotonicity, an extra willing pledge can veto the project. A
funded equilibrium then exists although the entire willing pool fails. -/
theorem surplus_pledge_veto :
    let g := preferences 3
    let exactly := fun s : Finset Citizen => s = hosts
    g.Nash exactly hosts ∧ exactly hosts ∧ ¬ exactly g.willing ∧ ¬ Monotone exactly := by
  let exactly := fun s : Finset Citizen => s = hosts
  have outsiders : (2 : Citizen) ∉ hosts := by decide
  have full : (preferences 3).willing = Finset.univ := by
    ext i
    simp [Incentives.willing, preferences]
  have lost : ¬ exactly (Finset.univ : Finset Citizen) := by
    intro e
    exact outsiders (e ▸ Finset.mem_univ _)
  refine ⟨⟨?_, ?_⟩, rfl, full ▸ lost, fun mono => lost (mono (Finset.subset_univ hosts) rfl)⟩
  · intro i hi
    have bad : ¬ exactly (hosts.erase i) := (Finset.erase_ssubset hi).ne
    simp [Incentives.payoff, Incentives.charge, preferences, hi, show hosts.erase i ≠ hosts from bad]
  · intro i hi
    have bad : insert i hosts ≠ hosts := fun e => hi (e ▸ Finset.mem_insert_self i hosts)
    simp [Incentives.payoff, Incentives.charge, preferences, hi, bad]

/-- The first dissenter requests either kind of place. A silent resident
uses the default. The second dissenter can use the remaining place. -/
def flexible : Town :=
  { town with
    places := fun _ => Finset.univ
    accepts := fun i a => if i = 3 then {v | v.getD false = a} else Set.univ }

/-- Every speech profile has a placement, and choosing it can require knowing
the declarations. Both places have free terms and protected channels. -/
theorem adaptive_placement_necessary :
    flexible.Guarantees hosts ∧
    ¬ ∃ f : flexible.vulnerable → Bool, ∀ speech : Citizen → Option Bool,
      ∀ p : flexible.vulnerable, f p ∈ flexible.menu hosts ∅ p (speech p) := by
  constructor
  · intro speech closed
    let requested := (speech 3).getD false
    let f (p : flexible.vulnerable) := xor (usualPlace p) requested
    have perm : ∀ b, Function.Injective (fun a : Bool => xor a b) := by decide
    refine ⟨fun _ => trivial, f, (perm requested).comp distinct_places, fun p => ?_⟩
    have host : hostOf (f p) ∈ hosts := by cases f p <;> decide
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, host, ?_, openTerms_free,
      ((channel_robust_iff ∅).2 rfl) closed⟩
    by_cases h : p.val = 3
    · simp [flexible, f, usualPlace, h, requested]
    · simp [flexible, h]
  · rintro ⟨f, always⟩
    let p : flexible.vulnerable := ⟨3, by decide⟩
    have silent := (Finset.mem_filter.mp (always (fun _ => none) p)).2.2.1
    have voiced := (Finset.mem_filter.mp (always (fun _ => some true) p)).2.2.1
    have h₀ : false = f p := by simpa [flexible, p] using silent
    have h₁ : true = f p := by simpa [flexible, p] using voiced
    exact Bool.false_ne_true (h₀.trans h₁.symm)

/-- Three vulnerable people live in a district of seven. Two can reach only
the first place. The third can reach either remaining place. -/
def district : Compact (Fin 7) Bool (Fin 3) Bool Unit where
  vulnerable := {4, 5, 6}
  lawful := fun _ => Set.univ
  places := fun p => if p = 6 then {1, 2} else {0}
  host := fun _ => 0
  accepts := fun _ _ => Set.univ
  terms := fun _ _ => openTerms
  channels := fun _ _ => channel ∅

/-- Individual access and sufficient total reachable capacity both hold
under every closure. A proper subgroup still cannot be accommodated. -/
theorem aggregate_capacity_misses_subgroup :
    (∀ (speech : Fin 7 → Option Bool) closed,
      let choices := fun p : district.vulnerable => district.menu {0} closed p (speech p)
      (∀ p, (choices p).Nonempty) ∧
      (Finset.univ.biUnion choices).card = district.vulnerable.card) ∧
    ¬ district.Guarantees {0} := by
  have menu (i : Fin 7) (v : Option Bool) (closed : Set Lever) :
      district.menu {0} closed i v = district.places i := by
    ext a
    simp [Compact.menu, district, openTerms_free, ((channel_robust_iff ∅).2 rfl) closed]
  constructor
  · intro speech closed
    dsimp only
    simp_rw [menu]
    decide
  · intro safe
    obtain ⟨_, f, inj, fits⟩ := safe (fun _ => none) ∅
    let p : district.vulnerable := ⟨4, by decide⟩
    let q : district.vulnerable := ⟨5, by decide⟩
    have left : f p = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp (fits p)).1
    have right : f q = 0 := Finset.mem_singleton.mp (Finset.mem_filter.mp (fits q)).1
    exact (by decide : (4 : Fin 7) ≠ 5) (congrArg Subtype.val (inj (left.trans right.symm)))

/-- Waiving one redundant signer's cost preserves its pledge at equilibrium.
Collecting the ordinary positive cost destroys that same equilibrium. -/
theorem waived_cost_allows_redundant_pledge :
    let g := preferences 3
    let signed := insert (2 : Citizen) hosts
    let rebated := fun i s => g.payoff town.Guarantees i s +
      (if i = 2 then g.charge town.Guarantees i s else 0)
    PledgeEquilibrium rebated signed ∧ town.Guarantees (signed.erase 2) ∧
      ¬ g.Nash town.Guarantees signed := by
  let signed := insert (2 : Citizen) hosts
  let g := preferences 3
  have sub : hosts ⊆ signed := Finset.subset_insert _ _
  have won := (town_guarantees_iff _).2 sub
  have redundant : town.Guarantees (signed.erase 2) :=
    (town_guarantees_iff _).2 (show hosts ⊆ (insert (2 : Citizen) hosts).erase 2 by decide)
  have signer : (2 : Citizen) ∈ signed := Finset.mem_insert_self _ _
  refine ⟨⟨?_, ?_⟩, redundant, fun eqm =>
    (((g.winning_nash_iff _ town.guarantees_mono won).1 eqm) 2 signer).1 redundant⟩
  · intro i hi
    change i ∈ signed at hi
    change g.payoff _ i (signed.erase i) + _ ≤ g.payoff _ i signed + _
    by_cases h : i = 2
    · subst i
      change g.payoff town.Guarantees 2 (signed.erase 2) + g.charge town.Guarantees 2 (signed.erase 2) ≤
        g.payoff town.Guarantees 2 signed + g.charge town.Guarantees 2 signed
      simp [Incentives.payoff, redundant, won]
    · have main : i ∈ hosts := (Finset.mem_insert.mp hi).resolve_left h
      have removed : ¬ town.Guarantees (signed.erase i) := fun left =>
        Finset.notMem_erase i signed ((town_guarantees_iff _).1 left main)
      simp [Incentives.payoff, Incentives.charge, won, hi, h, removed, g, preferences]
  · intro i hi
    change i ∉ signed at hi
    change g.payoff _ i (insert i signed) + _ ≤ g.payoff _ i signed + _
    have h : i ≠ 2 := fun eq => hi (eq ▸ signer)
    have more := town.guarantees_mono (Finset.subset_insert i signed) won
    simp [Incentives.payoff, Incentives.charge, won, hi, h, more, g, preferences]

end DividedTown

end

end DDF.Extensions.PluralismAndCivicCoexistence

