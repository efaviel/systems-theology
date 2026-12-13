import DDF.Foundations.ResourceAllocationAndFairness
import DDF.Meta.SafeguardingFormalVerificationSuite
import Mathlib.Data.Finset.Max

/-!
# Human dignity, equal standing and administrative discretion

A floor has two operational requirements for each person. At least one effective
route must remain available, and the institution must withhold authorization for
every act that infringes the floor. A route for non-coerced disclosure can, for
example, implement a person's decision to decline. Permission to compel an answer
is a separate infringement even when that route exists.

An independent standard specifies infringements and when a route delivers its
floor to its bearer. The institution must justify its classifications against
that standard. Welfare ranks policies within the feasible set. A two-person
institution exhibits the difference between this ordering and charging a
finite penalty for a breach.
-/

namespace DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors

open DDF.Reality.InstitutionsPowerAndAccountability (ReviewRoutes)
open DDF.Foundations.ResourceAllocationAndFairness (weightedTotal)
open DDF.Meta.SafeguardingFormalVerificationSuite
  (HelpRoute DeviceFeature referenceProtocol reference_satisfies_all)

inductive NonDerogableFloor
  | life | freedomFromTortureAndAbuse | emergencyHelp | fairHearing | nonCoercedDisclosure
  deriving DecidableEq

inductive Circumstance
  | ordinary | emergency | institutionalPressure
  deriving DecidableEq

/-- Curfews, device limits and schedules close operational gates. A rule can
also grant staff permission to act. Both effects are subject to review. -/
structure RuleEffect (Gate Conduct : Type*) where
  closed : Set Gate
  authorized : Set Conduct

structure DerogablePolicy (Person Gate Conduct : Type*) where
  effect : Circumstance → Person → RuleEffect Gate Conduct

/-- Each floor protects every bearer against at least one common infringement.
Further harms and the means of realizing a floor can depend on the bearer.
Realization is assessed under the closures actually in force. -/
structure FloorStandard (Person Gate Conduct : Type*) (Route : NonDerogableFloor → Type*) where
  objectiveHarm : Person → NonDerogableFloor → Set Conduct
  common_infringement : ∀ f, ∃ act, ∀ p, act ∈ objectiveHarm p f
  realizes : Person → (f : NonDerogableFloor) → Route f → Set Gate → Prop

/-- The institution may recognize additional harms and use conservative gate
estimates. Every eligible route must deliver the floor whenever its gates are open. -/
structure FloorSystem (Person Gate Conduct : Type*) (Route : NonDerogableFloor → Type*)
    (standard : FloorStandard Person Gate Conduct Route) where
  routes : Person → (f : NonDerogableFloor) → ReviewRoutes (Route f) Gate
  harmful : Person → NonDerogableFloor → Set Conduct
  harm_complete : ∀ p f, standard.objectiveHarm p f ⊆ harmful p f
  route_sound : ∀ p f r, r ∈ (routes p f).eligible → ∀ closed,
    Disjoint ((routes p f).exposure r) closed → standard.realizes p f r closed

section General

variable {Person Gate Conduct : Type*} {Route : NonDerogableFloor → Type*}

namespace DerogablePolicy

/-- Replace the rule in one circumstance. The replacement has its own effects. -/
def overrideAt (base replacement : DerogablePolicy Person Gate Conduct) (trigger : Circumstance) :
    DerogablePolicy Person Gate Conduct :=
  ⟨fun c p => if c = trigger then replacement.effect c p else base.effect c p⟩

/-- Exempt selected gates from closure and revoke selected permissions. -/
def repair (P : DerogablePolicy Person Gate Conduct) (reopen : Person → Set Gate)
    (revoke : Person → Set Conduct) : DerogablePolicy Person Gate Conduct :=
  ⟨fun c p => ⟨(P.effect c p).closed \ reopen p, (P.effect c p).authorized \ revoke p⟩⟩

end DerogablePolicy

/-- Renaming bearers transports their entitlements and access needs together. -/
def FloorStandard.reindex (standard : FloorStandard Person Gate Conduct Route)
    {Other : Type*} (name : Other → Person) : FloorStandard Other Gate Conduct Route where
  objectiveHarm i := standard.objectiveHarm (name i)
  common_infringement f := by
    obtain ⟨act, every⟩ := standard.common_infringement f
    exact ⟨act, fun i => every (name i)⟩
  realizes i := standard.realizes (name i)

namespace FloorSystem

variable {standard : FloorStandard Person Gate Conduct Route}
variable (S : FloorSystem Person Gate Conduct Route standard)

def ValidAt (P : DerogablePolicy Person Gate Conduct) (c : Circumstance) : Prop :=
  ∀ p f, (S.routes p f).Available (P.effect c p).closed ∧
    Disjoint (S.harmful p f) (P.effect c p).authorized

theorem validAt_excludes_objective_harm {P : DerogablePolicy Person Gate Conduct}
    {c : Circumstance} (valid : S.ValidAt P c) (p : Person) (f : NonDerogableFloor)
    {act : Conduct} (harm : act ∈ standard.objectiveHarm p f) :
    act ∉ (P.effect c p).authorized :=
  Set.disjoint_left.mp (valid p f).2 (S.harm_complete p f harm)

theorem validAt_realizes_floor {P : DerogablePolicy Person Gate Conduct}
    {c : Circumstance} (valid : S.ValidAt P c) (p : Person) (f : NonDerogableFloor) :
    ∃ r ∈ (S.routes p f).eligible, standard.realizes p f r (P.effect c p).closed := by
  obtain ⟨r, eligible, openGates⟩ := (valid p f).1
  exact ⟨r, eligible, S.route_sound p f r eligible _ openGates⟩

/-- Full authorization against even one bearer defeats every certified classification. -/
theorem full_authorization_invalid {P : DerogablePolicy Person Gate Conduct}
    {c : Circumstance} (p : Person) (allActs : (P.effect c p).authorized = Set.univ) :
    ¬ S.ValidAt P c := by
  obtain ⟨act, harm⟩ := standard.common_infringement .life
  intro valid
  exact S.validAt_excludes_objective_harm valid p .life (harm p) (allActs ▸ Set.mem_univ act)

/-- Opening all gates and withholding all permissions witnesses baseline feasibility. -/
theorem exists_validAt_iff (c : Circumstance) :
    (∃ P, S.ValidAt P c) ↔ ∀ p f, (S.routes p f).eligible.Nonempty := by
  constructor
  · rintro ⟨P, valid⟩ p f
    obtain ⟨r, eligible, _⟩ := (valid p f).1
    exact ⟨r, eligible⟩
  · intro feasible
    refine ⟨⟨fun _ _ => ⟨∅, ∅⟩⟩, fun p f => ?_⟩
    obtain ⟨r, eligible⟩ := feasible p f
    exact ⟨⟨r, eligible, disjoint_bot_right⟩, disjoint_bot_right⟩

/-- A cut meets the exposure of every eligible route, possibly at different gates. -/
def CutsAllRoutes (e : RuleEffect Gate Conduct) (p : Person) (f : NonDerogableFloor) : Prop :=
  ∀ r ∈ (S.routes p f).eligible, ((S.routes p f).exposure r ∩ e.closed).Nonempty

/-- A breach has a bearer, a protected interest and an operational failure. -/
def Breach (e : RuleEffect Gate Conduct) (p : Person) (f : NonDerogableFloor) : Prop :=
  S.CutsAllRoutes e p f ∨ (S.harmful p f ∩ e.authorized).Nonempty

theorem cutsAllRoutes_iff_unavailable (e : RuleEffect Gate Conduct) (p : Person)
    (f : NonDerogableFloor) :
    S.CutsAllRoutes e p f ↔ ¬ (S.routes p f).Available e.closed := by
  constructor
  · rintro cut ⟨r, eligible, apart⟩
    exact (Set.not_disjoint_iff_nonempty_inter.mpr (cut r eligible)) apart
  · intro unavailable r eligible
    exact Set.not_disjoint_iff_nonempty_inter.mp fun apart => unavailable ⟨r, eligible, apart⟩

/-- Invalidity always has a local witness, even for an infinite population. -/
theorem invalid_iff_exists_breach (P : DerogablePolicy Person Gate Conduct) (c : Circumstance) :
    ¬ S.ValidAt P c ↔ ∃ p f, S.Breach (P.effect c p) p f := by
  classical
  simp only [ValidAt, Breach, cutsAllRoutes_iff_unavailable, ← Set.not_disjoint_iff_nonempty_inter,
    not_forall, not_and_or]

/-- An emergency order cannot authorize the loss of a floor. The same result
applies if institutional pressure is the occasion for changing the rule. -/
theorem emergency_override_invalid (base replacement : DerogablePolicy Person Gate Conduct)
    (c : Circumstance) {p : Person} {f : NonDerogableFloor}
    (breach : S.Breach (replacement.effect c p) p f) :
    ¬ S.ValidAt (base.overrideAt replacement c) c := by
  apply (S.invalid_iff_exists_breach _ c).2
  exact ⟨p, f, by simpa [DerogablePolicy.overrideAt] using breach⟩

/-- Audit an entire delegation at its maximal effects. Each eligible witness
from that audit survives every combination of closures within the delegation. -/
theorem all_overrides_valid_iff (bound : Person → RuleEffect Gate Conduct) :
    (∀ (P : DerogablePolicy Person Gate Conduct) (c : Circumstance),
      (∀ p, (P.effect c p).closed ⊆ (bound p).closed ∧
        (P.effect c p).authorized ⊆ (bound p).authorized) → S.ValidAt P c) ↔
    ∀ p f, (∃ r ∈ (S.routes p f).eligible, Disjoint ((S.routes p f).exposure r) (bound p).closed) ∧
      Disjoint (S.harmful p f) (bound p).authorized := by
  constructor
  · intro safe
    exact safe ⟨fun _ => bound⟩ .ordinary (fun _ => ⟨le_rfl, le_rfl⟩)
  · intro audit P c within p f
    obtain ⟨⟨r, eligible, apart⟩, withheld⟩ := audit p f
    exact ⟨⟨r, eligible, apart.mono_right (within p).1⟩, withheld.mono_right (within p).2⟩

private theorem disjoint_after_removal_iff {α : Type*} (risk active removed : Set α) :
    Disjoint risk (active \ removed) ↔ risk ∩ active ⊆ removed := by
  constructor
  · intro apart x hx
    by_contra remains
    exact Set.disjoint_left.mp apart hx.1 ⟨hx.2, remains⟩
  · exact fun cover => Set.disjoint_left.mpr fun _ hx held => held.2 (cover ⟨hx, held.1⟩)

/-- A repair must reopen every closed gate on one eligible route per floor
and revoke every active permission to inflict a prohibited harm. -/
theorem repair_valid_iff (P : DerogablePolicy Person Gate Conduct) (c : Circumstance)
    (reopen : Person → Set Gate) (revoke : Person → Set Conduct) :
    S.ValidAt (P.repair reopen revoke) c ↔ ∀ p f,
      (∃ r ∈ (S.routes p f).eligible,
        (S.routes p f).exposure r ∩ (P.effect c p).closed ⊆ reopen p) ∧
      S.harmful p f ∩ (P.effect c p).authorized ⊆ revoke p := by
  simp only [ValidAt, DerogablePolicy.repair, ReviewRoutes.Available, disjoint_after_removal_iff]

theorem exists_valid_repair_iff (P : DerogablePolicy Person Gate Conduct) (c : Circumstance) :
    (∃ reopen revoke, S.ValidAt (P.repair reopen revoke) c) ↔
      ∀ p f, (S.routes p f).eligible.Nonempty := by
  constructor
  · rintro ⟨reopen, revoke, valid⟩
    exact (S.exists_validAt_iff c).1 ⟨P.repair reopen revoke, valid⟩
  · intro feasible
    refine ⟨fun _ => Set.univ, fun _ => Set.univ, (S.repair_valid_iff ..).2 fun p f => ?_⟩
    obtain ⟨r, eligible⟩ := feasible p f
    exact ⟨⟨r, eligible, Set.subset_univ _⟩, Set.subset_univ _⟩

def reindex {Other : Type*} (name : Other → Person) :
    FloorSystem Other Gate Conduct Route (standard.reindex name) where
  routes i := S.routes (name i)
  harmful i := S.harmful (name i)
  harm_complete i := S.harm_complete (name i)
  route_sound i := S.route_sound (name i)

/-- Pulling back along a surjection can duplicate bearers or rename them.
Every original bearer's protections can still be recovered by taking a preimage. -/
theorem equal_standing_reindex {Other : Type*} (name : Other → Person)
    (covers : Function.Surjective name) (P : DerogablePolicy Person Gate Conduct) (c : Circumstance) :
    let policy : DerogablePolicy Other Gate Conduct := ⟨fun t i => P.effect t (name i)⟩
    (S.reindex name).ValidAt policy c ↔ S.ValidAt P c := by
  constructor
  · intro valid p f
    obtain ⟨i, rfl⟩ := covers p
    exact valid i f
  · exact fun valid i f => valid (name i) f

section Choice

variable {Option Score : Type*} [Preorder Score]

/-- Score maximization over the lawful members of a policy menu. -/
def Selected (policy : Option → DerogablePolicy Person Gate Conduct) (c : Circumstance)
    (menu : Set Option) (score : Option → Score) (x : Option) : Prop :=
  x ∈ menu ∧ S.ValidAt (policy x) c ∧
    ∀ y ∈ menu, S.ValidAt (policy y) c → score y ≤ score x

/-- The union of the winners over all score functions is exactly the lawful
part of the menu. Constant scores witness attainability even when all options tie. -/
theorem selectable_iff [Nonempty Score] (policy : Option → DerogablePolicy Person Gate Conduct)
    (c : Circumstance) (menu : Set Option) (x : Option) :
    (∃ score : Option → Score, S.Selected policy c menu score x) ↔
      x ∈ menu ∧ S.ValidAt (policy x) c := by
  constructor
  · rintro ⟨_, member, safe, _⟩
    exact ⟨member, safe⟩
  · obtain ⟨v⟩ := ‹Nonempty Score›
    exact fun ⟨member, safe⟩ => ⟨fun _ => v, member, safe, fun _ _ _ => le_rfl⟩

/-- With two alternatives, one breach determines the choice for every welfare
ordering, including orders assigning the higher score to the offending rule. -/
theorem equal_standing_independent_of_utility (policy : Option → DerogablePolicy Person Gate Conduct)
    (c : Circumstance) {good bad : Option} (safe : S.ValidAt (policy good) c)
    {p : Person} {f : NonDerogableFloor} (breach : S.Breach ((policy bad).effect c p) p f)
    (score : Option → Score) (x : Option) :
    S.Selected policy c {good, bad} score x ↔ x = good := by
  have invalid := (S.invalid_iff_exists_breach _ c).2 ⟨p, f, breach⟩
  have onlyGood {y : Option} (member : y ∈ ({good, bad} : Set Option))
      (valid : S.ValidAt (policy y) c) : y = good := by
    rcases member with eq | eq
    · exact eq
    · exact (invalid (eq ▸ valid)).elim
  constructor
  · exact fun win => onlyGood win.1 win.2.1
  · rintro rfl
    refine ⟨Or.inl rfl, safe, ?_⟩
    intro y member valid
    rw [onlyGood member valid]

end Choice

private theorem exists_lawful_maximizer_iff {Option Score : Type*} [LinearOrder Score]
    (lawful : Option → Prop)
    (menu : Finset Option) (score : Option → Score) :
    (∃ x ∈ menu, lawful x ∧ ∀ y ∈ menu, lawful y → score y ≤ score x) ↔
      ∃ x ∈ menu, lawful x := by
  classical
  constructor
  · rintro ⟨x, member, safe, _⟩
    exact ⟨x, member, safe⟩
  · rintro ⟨x, member, safe⟩
    let candidates := menu.filter lawful
    have inhabited : candidates.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨member, safe⟩⟩
    obtain ⟨winner, hw, best⟩ := candidates.exists_max_image score inhabited
    obtain ⟨inMenu, valid⟩ := Finset.mem_filter.mp hw
    exact ⟨winner, inMenu, valid, fun y hy vy => best y (Finset.mem_filter.mpr ⟨hy, vy⟩)⟩

/-- A finite menu has a lawful maximizer exactly when it contains a lawful rule. -/
theorem exists_selected_iff {Option Score : Type*} [LinearOrder Score]
    (policy : Option → DerogablePolicy Person Gate Conduct) (c : Circumstance)
    (menu : Finset Option) (score : Option → Score) :
    (∃ x, S.Selected policy c (↑menu) score x) ↔ ∃ x ∈ menu, S.ValidAt (policy x) c :=
  exists_lawful_maximizer_iff (fun x => S.ValidAt (policy x) c) menu score

/-- A standing policy must preserve the floors in every circumstance. -/
def ValidPolicy (P : DerogablePolicy Person Gate Conduct) : Prop := ∀ c, S.ValidAt P c

def SelectedPolicy {Option Score : Type*} [Preorder Score]
    (policy : Option → DerogablePolicy Person Gate Conduct) (menu : Set Option)
    (score : Option → Score) (x : Option) : Prop :=
  x ∈ menu ∧ S.ValidPolicy (policy x) ∧
    ∀ y ∈ menu, S.ValidPolicy (policy y) → score y ≤ score x

theorem exists_selectedPolicy_iff {Option Score : Type*} [LinearOrder Score]
    (policy : Option → DerogablePolicy Person Gate Conduct)
    (menu : Finset Option) (score : Option → Score) :
    (∃ x, S.SelectedPolicy policy (↑menu) score x) ↔ ∃ x ∈ menu, S.ValidPolicy (policy x) :=
  exists_lawful_maximizer_iff (fun x => S.ValidPolicy (policy x)) menu score

end FloorSystem

end General

namespace DeviceExample

/-! Two people face the same posted rule. The first can summon emergency help
only by voice. The second has the reference protocol's independent help point.
For the other floors an independent service supplies a direct, effective route. -/

inductive Conduct
  | threatenLife | inflictAbuse | withholdHelp | denyHearing | compelDisclosure
  deriving DecidableEq

def infringement : NonDerogableFloor → Conduct
  | .life => .threatenLife
  | .freedomFromTortureAndAbuse => .inflictAbuse
  | .emergencyHelp => .withholdHelp
  | .fairHearing => .denyHearing
  | .nonCoercedDisclosure => .compelDisclosure

def RouteFor : NonDerogableFloor → Type
  | .emergencyHelp => HelpRoute
  | _ => Unit

def direct : ReviewRoutes Unit DeviceFeature := ⟨Set.univ, fun _ => ∅⟩

def phoneOnly : ReviewRoutes HelpRoute DeviceFeature :=
  ⟨{.emergencyPhone}, fun _ => {.voice}⟩

/-- The hearing service can require device features. The other direct services
operate independently of the device. Only the second bearer can use the help point. -/
def floorStandard (hearingGates : Set DeviceFeature) :
    FloorStandard (Fin 2) DeviceFeature Conduct RouteFor where
  objectiveHarm _ f := {infringement f}
  common_infringement f := ⟨infringement f, fun _ => rfl⟩
  realizes p f := match f with
    | .emergencyHelp => fun r closed => match r with
      | .emergencyPhone => DeviceFeature.voice ∉ closed
      | .staffedHelpPoint => p ≠ 0
    | .fairHearing => fun _ closed => Disjoint hearingGates closed
    | .life | .freedomFromTortureAndAbuse | .nonCoercedDisclosure => fun _ _ => True

def routesWithHearing (hearingGates : Set DeviceFeature) (p : Fin 2) :
    (f : NonDerogableFloor) → ReviewRoutes (RouteFor f) DeviceFeature
  | .emergencyHelp => if p = 0 then phoneOnly else referenceProtocol.emergencyHelp
  | .fairHearing => ⟨Set.univ, fun _ => hearingGates⟩
  | .life | .freedomFromTortureAndAbuse | .nonCoercedDisclosure => direct

def routesFor := routesWithHearing ∅

def institutionWithHearing (hearingGates : Set DeviceFeature) :
    FloorSystem (Fin 2) DeviceFeature Conduct RouteFor (floorStandard hearingGates) where
  routes := routesWithHearing hearingGates
  harmful _ f := {infringement f}
  harm_complete _ _ := Set.Subset.rfl
  route_sound p f r eligible closed apart := by
    cases f with
    | emergencyHelp =>
      by_cases hp : p = 0
      · subst p
        have eqPhone : r = .emergencyPhone := eligible
        subst r
        exact Set.disjoint_left.mp apart rfl
      · cases r with
        | emergencyPhone =>
          change Disjoint ((if p = 0 then phoneOnly else referenceProtocol.emergencyHelp).exposure
            .emergencyPhone) closed at apart
          rw [ite_eq_right hp] at apart
          exact Set.disjoint_left.mp apart rfl
        | staffedHelpPoint => exact hp
    | fairHearing => exact apart
    | _ => trivial

def institution := institutionWithHearing ∅

inductive DeviceRule
  | screenLimit | blanket
  deriving DecidableEq

def closedFeatures : DeviceRule → Set DeviceFeature
  | .screenLimit => {.screen}
  | .blanket => Set.univ

def devicePolicy (mode : DeviceRule) : DerogablePolicy (Fin 2) DeviceFeature Conduct :=
  ⟨fun _ _ => ⟨closedFeatures mode, ∅⟩⟩

/-- Any institution certified against this standard must keep voice available
to the phone-only bearer and protect each bearer from every listed infringement. -/
theorem device_standard_requires {hearingGates : Set DeviceFeature}
    (S : FloorSystem (Fin 2) DeviceFeature Conduct RouteFor (floorStandard hearingGates))
    {P : DerogablePolicy (Fin 2) DeviceFeature Conduct} {c : Circumstance} (valid : S.ValidAt P c) :
    DeviceFeature.voice ∉ (P.effect c 0).closed ∧
      (∀ p, Disjoint hearingGates (P.effect c p).closed) ∧
      ∀ p f, infringement f ∉ (P.effect c p).authorized := by
  refine ⟨?_, fun p => ?_, fun p f => S.validAt_excludes_objective_harm valid p f rfl⟩
  · obtain ⟨r, _, delivers⟩ := S.validAt_realizes_floor valid 0 .emergencyHelp
    cases r with
    | emergencyPhone => exact delivers
    | staffedHelpPoint => exact (delivers rfl).elim
  · obtain ⟨_, _, delivers⟩ := S.validAt_realizes_floor valid p .fairHearing
    exact delivers

/-- For the specified institution these necessary conditions also suffice. -/
theorem device_valid_with_hearing_iff (hearingGates : Set DeviceFeature)
    (P : DerogablePolicy (Fin 2) DeviceFeature Conduct) (c : Circumstance) :
    (institutionWithHearing hearingGates).ValidAt P c ↔
      DeviceFeature.voice ∉ (P.effect c 0).closed ∧
      (∀ p, Disjoint hearingGates (P.effect c p).closed) ∧
      ∀ p f, infringement f ∉ (P.effect c p).authorized := by
  constructor
  · exact device_standard_requires _
  · rintro ⟨voiceOpen, hearingOpen, withheld⟩ p f
    refine ⟨?_, Set.disjoint_singleton_left.mpr (withheld p f)⟩
    cases f with
    | emergencyHelp =>
      change (if p = 0 then phoneOnly else referenceProtocol.emergencyHelp).Available (P.effect c p).closed
      by_cases hp : p = 0
      · subst p
        rw [ite_eq_left rfl]
        exact ⟨.emergencyPhone, rfl, Set.disjoint_singleton_left.mpr voiceOpen⟩
      · rw [ite_eq_right hp]
        exact reference_satisfies_all 5 _
    | fairHearing => exact ⟨(), Set.mem_univ _, hearingOpen p⟩
    | _ => exact ⟨(), Set.mem_univ _, disjoint_bot_left⟩

theorem device_policy_valid_iff (P : DerogablePolicy (Fin 2) DeviceFeature Conduct)
    (c : Circumstance) :
    institution.ValidAt P c ↔ DeviceFeature.voice ∉ (P.effect c 0).closed ∧
      ∀ p f, infringement f ∉ (P.effect c p).authorized := by
  simpa [institution] using device_valid_with_hearing_iff ∅ P c

/-- For a uniform restriction granting no permissions, only the voice gate matters. -/
theorem device_valid_iff (closed : Set DeviceFeature) (c : Circumstance) :
    institution.ValidAt ⟨fun _ _ => ⟨closed, ∅⟩⟩ c ↔ DeviceFeature.voice ∉ closed := by
  simp [device_policy_valid_iff]

/-- A hearing that uses messaging can be blocked even with voice open and
every harmful permission withheld. -/
theorem messaging_closure_blocks_hearing (p : Fin 2) (c : Circumstance) :
    let P : DerogablePolicy (Fin 2) DeviceFeature Conduct :=
      ⟨fun _ i => ⟨if i = p then {.messaging} else ∅, ∅⟩⟩
    (institutionWithHearing {.messaging}).CutsAllRoutes (P.effect c p) p .fairHearing := by
  dsimp only
  intro r _
  exact ⟨.messaging, rfl, by simp⟩

/-- Under blanket closure exactly one bearer loses exactly one floor.
The operational fallback still works for the other bearer. -/
theorem blanket_breach_iff (c : Circumstance) (p : Fin 2) (f : NonDerogableFloor) :
    institution.Breach ((devicePolicy .blanket).effect c p) p f ↔
      p = 0 ∧ f = .emergencyHelp := by
  have cut : institution.Breach ((devicePolicy .blanket).effect c p) p f ↔
      ¬ (routesFor p f).Available Set.univ := by
    simp [FloorSystem.Breach, FloorSystem.cutsAllRoutes_iff_unavailable, devicePolicy,
      closedFeatures, institution, institutionWithHearing, routesFor]
  rw [cut]
  have directOpen : direct.Available Set.univ := ⟨(), Set.mem_univ _, disjoint_bot_left⟩
  cases f with
  | emergencyHelp =>
    by_cases hp : p = 0
    · subst p
      simp only [routesFor, routesWithHearing, ↓reduceIte, and_self, iff_true]
      rintro ⟨r, _, apart⟩
      exact Set.disjoint_left.mp apart (show DeviceFeature.voice ∈ phoneOnly.exposure r from rfl)
        (Set.mem_univ _)
    · simp [routesFor, routesWithHearing, hp]
      exact reference_satisfies_all 5 Set.univ
  | _ =>
    simp [routesFor, routesWithHearing]
    exact directOpen

/-- Escalating a lawful screen limit to a blanket ban makes the order invalid
precisely in the circumstance that triggers escalation. -/
theorem escalation_valid_iff (trigger c : Circumstance) :
    institution.ValidAt ((devicePolicy .screenLimit).overrideAt (devicePolicy .blanket) trigger) c ↔
      c ≠ trigger := by
  by_cases h : c = trigger
  · subst c
    have breach := (blanket_breach_iff trigger 0 .emergencyHelp).2 ⟨rfl, rfl⟩
    simp only [ne_self_iff_false, iff_false]
    exact institution.emergency_override_invalid _ _ trigger breach
  · have valid := (device_valid_iff (closedFeatures .screenLimit) c).2 (by simp [closedFeatures])
    simpa [FloorSystem.ValidAt, DerogablePolicy.overrideAt, h, devicePolicy] using valid

/-- Coercion invalidates a policy with every gate open. Revoking exactly that
permission restores validity without changing a single route. -/
theorem coerced_disclosure_and_repair (c : Circumstance) :
    let compel : DerogablePolicy (Fin 2) DeviceFeature Conduct :=
      ⟨fun _ _ => ⟨∅, {.compelDisclosure}⟩⟩
    ¬ institution.ValidAt compel c ∧
      institution.ValidAt (compel.repair (fun _ => ∅) (fun _ => {.compelDisclosure})) c := by
  dsimp only
  constructor
  · apply (institution.invalid_iff_exists_breach _ c).2
    exact ⟨0, .nonCoercedDisclosure, Or.inr ⟨.compelDisclosure, rfl, rfl⟩⟩
  · simpa [FloorSystem.ValidAt, DerogablePolicy.repair] using
      (device_valid_iff ∅ c).2 (Set.notMem_empty _)

/-- Grant one harmful permission against one bearer, leaving every gate open. -/
def isolatedPermission (bearer : Fin 2) (target : NonDerogableFloor) :
    DerogablePolicy (Fin 2) DeviceFeature Conduct :=
  ⟨fun _ p => ⟨∅, if p = bearer then {infringement target} else ∅⟩⟩

/-- Each bearer and each of the five interests can be the sole point of
failure. Checking all other bearer and floor pairs cannot certify this one. -/
theorem isolated_permission_breach_iff (bearer p : Fin 2) (target f : NonDerogableFloor)
    (c : Circumstance) :
    institution.Breach ((isolatedPermission bearer target).effect c p) p f ↔
      p = bearer ∧ f = target := by
  have access : (institution.routes p f).Available ∅ :=
    ((device_valid_iff ∅ c).2 (Set.notMem_empty _) p f).1
  have distinct : Function.Injective infringement := by
    intro a b
    cases a <;> cases b <;> simp [infringement]
  rw [FloorSystem.Breach, FloorSystem.cutsAllRoutes_iff_unavailable]
  change (¬ (institution.routes p f).Available ∅ ∨
    (({infringement f} : Set Conduct) ∩
      (if p = bearer then {infringement target} else ∅)).Nonempty) ↔ _
  by_cases hp : p = bearer
  · subst p
    simp [access, distinct.eq_iff, eq_comm]
  · simp [hp, access]

/-- Under the screen limit the first person receives one unit. Under blanket
closure that unit is lost and the second person receives the efficiency return. -/
def payoff (gain : ℕ) (mode : DeviceRule) (p : Fin 2) : ℤ :=
  match mode with
  | .screenLimit => if p = 0 then 1 else 0
  | .blanket => if p = 0 then 0 else (gain : ℤ) + 2

def welfare (gain : ℕ) (mode : DeviceRule) : ℤ :=
  weightedTotal Finset.univ (fun _ => 1) (payoff gain mode)

/-- For every finite natural penalty there is an equal-weight aggregate gain
exceeding that penalty on the unique breach. The screen limit is still the
unique lawful winner at the very scores that favor blanket closure. -/
theorem no_finite_breach_price (price : ℕ) (c : Circumstance) :
    ∃ gain : ℕ, welfare gain .screenLimit < welfare gain .blanket - (price : ℤ) ∧
      ∀ x, institution.Selected devicePolicy c {.screenLimit, .blanket} (welfare gain) x ↔
        x = .screenLimit := by
  refine ⟨price, ?_, ?_⟩
  · simp [welfare, weightedTotal, Fin.sum_univ_two, payoff]
  · exact institution.equal_standing_independent_of_utility devicePolicy c
      ((device_valid_iff (closedFeatures .screenLimit) c).2 (by simp [closedFeatures]))
      ((blanket_breach_iff c 0 .emergencyHelp).2 ⟨rfl, rfl⟩) (welfare price)

end DeviceExample

/- Check transitive dependencies of all local theorems, including private proofs. -/
run_cmd do
  let localDecls := (← Lean.getEnv).constants.map₂
  unless localDecls.contains ``DeviceExample.device_standard_requires do
    throwError "The device standard theorem is missing from the dependency check"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in localDecls do
    if info.isTheorem then
      for dependency in ← Lean.collectAxioms name do
        unless allowed.contains dependency do throwError "{name} depends on {dependency}"

end DDF.LawAndEthics.HumanDignityRightsAndNonDerogableFloors
