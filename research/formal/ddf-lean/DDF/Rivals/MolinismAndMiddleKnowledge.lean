import DDF.Foundations.ModalAndOntology
import DDF.Reality.GroundAndContingency
import DDF.Reality.WorldviewComparisonEngine
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Molinism and middle knowledge

A decree can refrain or settle a circumstance. Two creatures then act in order.
The second can respond to the first. A counterfactual of creaturely freedom (CCF)
specifies what a creature would freely do, including at histories never reached.
Logical priority orders explanations. It carries no assumption about elapsed time.

Natural knowledge ranges over all possible histories. Middle knowledge fixes a
table of contingent answers prior to the decree. Free knowledge evaluates truths
at the resulting history. A local alternative changes one response at the same
decree, circumstance, and prior acts. Global freedom also requires a circumstance
in which creation can occur.
-/

namespace DDF.Rivals.MolinismAndMiddleKnowledge

open DDF.Foundations.ModalAndOntology (KripkeFrame readout_exists_iff)
open DDF.Reality.GroundAndContingency (CreativeAgency CreativeFreedom)
open DDF.Reality.WorldviewComparisonEngine (EvidenceRegister)

variable {C A B : Type*}

/-- The first row answers a circumstance. The second answers a circumstance and
the first act, even when the first creature would have acted differently there. -/
@[ext] structure CCF (C A B : Type*) where
  first : C → A
  second : C → A → B

/-- A counterfactual asserts a particular response under a fully specified antecedent. -/
inductive Counterfactual (C A B : Type*)
  | first (circumstance : C) (act : A)
  | second (circumstance : C) (priorAct : A) (act : B)

/-- The truth conditions of the middle moment take no decree as an argument. -/
def MiddleKnowledge (t : CCF C A B) : Counterfactual C A B → Prop
  | .first c a => t.first c = a
  | .second c a b => t.second c a = b

/-- Refraining and complete created histories are the natural possibilities. -/
abbrev World (C A B : Type*) := Option (C × A × B)

def CCF.trace (t : CCF C A B) (c : C) : A × B :=
  (t.first c, t.second c (t.first c))

def actualize (t : CCF C A B) (d : Option C) : World C A B :=
  d.map fun c => (c, t.trace c)

def NaturalKnowledge (P : Set (World C A B)) : Prop := ∀ w, w ∈ P

def FreeKnowledge (t : CCF C A B) (d : Option C) (P : Set (World C A B)) : Prop :=
  actualize t d ∈ P

/-- An operational specification tests each act against the row reached by its past. -/
def Enacts (t : CCF C A B) : Option C → World C A B → Prop
  | none, none => True
  | some c, some (k, a, b) =>
    c = k ∧ MiddleKnowledge t (.first k a) ∧ MiddleKnowledge t (.second k a b)
  | _, _ => False

/-- The graph of the middle table over a specified set of available decrees. -/
def FeasibleWith (t : CCF C A B) (available : Set (Option C)) : World C A B → Prop
  | none => none ∈ available
  | some (c, ab) => some c ∈ available ∧ t.trace c = ab

/-- The unrestricted menu makes every decree available. -/
def Feasible (t : CCF C A B) : World C A B → Prop := FeasibleWith t Set.univ

/-- At a given world, a history needs an accessible, divinely permitted world
whose decree enacts it. Accessibility and permission are supplied independently. -/
def FeasibleAt {S : Type*} (t : CCF C A B) (frame : KripkeFrame S) (permitted : Set S)
    (decree : S → Option C) (s : S) (w : World C A B) : Prop :=
  ∃ v, frame.access s v ∧ v ∈ permitted ∧ Enacts t (decree v) w

theorem enacts_iff_actualize (t : CCF C A B) (d : Option C) (w : World C A B) :
    Enacts t d w ↔ actualize t d = w := by
  cases d with
  | none => cases w <;> simp [Enacts, actualize]
  | some c =>
    rcases w with _ | ⟨k, a, b⟩
    · simp [Enacts, actualize]
    · simp only [Enacts, MiddleKnowledge, actualize, Option.map_some, Option.some.injEq,
        CCF.trace, Prod.mk.injEq]
      constructor <;> rintro ⟨rfl, rfl, h⟩ <;> exact ⟨rfl, rfl, h⟩

section

variable {S : Type*} (t : CCF C A B) (frame : KripkeFrame S) (permitted : Set S)
    (decree : S → Option C) (s : S)

/-- Only a decree to refrain can enact the uncreated history. -/
theorem feasibleAt_none_iff :
    FeasibleAt t frame permitted decree s none ↔
      ∃ v, frame.access s v ∧ v ∈ permitted ∧ decree v = none := by
  simp only [FeasibleAt, enacts_iff_actualize, actualize, Option.map_eq_none_iff]

/-- A created history requires both an available decree for its circumstance
and the pair of responses given by the middle table there. -/
theorem feasibleAt_some_iff (c : C) (ab : A × B) :
    FeasibleAt t frame permitted decree s (some (c, ab)) ↔
      (∃ v, frame.access s v ∧ v ∈ permitted ∧ decree v = some c) ∧ t.trace c = ab := by
  constructor
  · rintro ⟨v, hv, hp, he⟩
    have h := (enacts_iff_actualize ..).1 he
    cases hd : decree v with
    | none => simp [hd, actualize] at h
    | some k =>
      obtain ⟨rfl, hab⟩ := Prod.mk.inj (Option.some.inj (hd ▸ h))
      exact ⟨⟨v, hv, hp, hd⟩, hab⟩
  · rintro ⟨⟨v, hv, hp, hd⟩, rfl⟩
    exact ⟨v, hv, hp, (enacts_iff_actualize ..).2 (by rw [hd]; rfl)⟩

/-- The available decrees are precisely the images of accessible, permitted
worlds. Several such worlds may issue the same decree. -/
theorem feasibleAt_iff (w : World C A B) :
    FeasibleAt t frame permitted decree s w ↔
      FeasibleWith t {k | ∃ v, frame.access s v ∧ v ∈ permitted ∧ decree v = k} w := by
  rcases w with _ | ⟨c, ab⟩
  · exact feasibleAt_none_iff ..
  · exact feasibleAt_some_iff ..

end

/-- Taking decrees themselves as worlds recovers the unrestricted menu when
every world is accessible and every decree is permitted. -/
theorem feasibleAt_unrestricted_iff (t : CCF C A B) (d : Option C) (w : World C A B) :
    FeasibleAt t (.universal _) Set.univ id d w ↔ Feasible t w := by
  rw [feasibleAt_iff]
  simp [Feasible, KripkeFrame.universal]

theorem unrestricted_refraining (t : CCF C A B) : Feasible t none :=
  (feasibleAt_unrestricted_iff t none none).1
    ((feasibleAt_none_iff ..).2 ⟨none, trivial, Set.mem_univ _, rfl⟩)

/-- The first bit records a request to create and the second its authorization.
Accessibility preserves the request. Permission requires authorization. At an
authorized request creation is feasible and forced. Relaxing either constraint
restores a witness for refraining with the very same middle table. -/
theorem forced_creation_countermodel (t : CCF Unit A B) :
    let frame : KripkeFrame (Bool × Bool) := ⟨fun s v => s.1 = v.1⟩
    let permitted : Set (Bool × Bool) := {v | v.2 = true}
    let decree := fun v : Bool × Bool => if v.1 && v.2 then some () else none
    let here := (true, true)
    FeasibleAt t frame permitted decree here (some ((), t.trace ())) ∧
      ¬ FeasibleAt t frame permitted decree here none ∧
      FeasibleAt t frame Set.univ decree here none ∧
      FeasibleAt t (.universal _) permitted decree here none := by
  dsimp only
  refine ⟨(feasibleAt_some_iff ..).2 ⟨⟨(true, true), rfl, rfl, rfl⟩, rfl⟩, ?_,
    (feasibleAt_none_iff ..).2 ⟨(true, false), rfl, Set.mem_univ _, rfl⟩,
    (feasibleAt_none_iff ..).2 ⟨(false, true), trivial, rfl, rfl⟩⟩
  intro h
  obtain ⟨⟨requested, authorized⟩, hr, ha, hn⟩ := (feasibleAt_none_iff ..).1 h
  change true = requested at hr
  change authorized = true at ha
  subst requested
  subst authorized
  contradiction

/-- Constant response tables already suffice to realize any one natural possibility. -/
theorem every_history_realizable [Nonempty A] [Nonempty B] (w : World C A B) :
    ∃ (t : CCF C A B) (d : Option C), actualize t d = w := by
  rcases w with _ | ⟨c, a, b⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact ⟨⟨fun _ => a, fun _ _ => b⟩, none, rfl⟩
  · exact ⟨⟨fun _ => a, fun _ _ => b⟩, some c, rfl⟩

theorem natural_iff_free_everywhere [Nonempty A] [Nonempty B] (P : Set (World C A B)) :
    NaturalKnowledge P ↔ ∀ (t : CCF C A B) (d : Option C), FreeKnowledge t d P := by
  refine ⟨fun h t d => h (actualize t d), ?_⟩
  intro h w
  obtain ⟨t, d, rfl⟩ := every_history_realizable w
  exact h t d

/-- Natural possibility allows the middle table to vary as well as the decree. -/
theorem natural_possibility_iff [Nonempty A] [Nonempty B] (w : World C A B)
    (P : Set (World C A B)) :
    w ∈ (KripkeFrame.universal _).dia P ↔ ∃ t d, FreeKnowledge t d P := by
  rw [KripkeFrame.mem_universal_dia]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨t, d, rfl⟩ := every_history_realizable v
    exact ⟨t, d, hv⟩
  · rintro ⟨t, d, h⟩
    exact ⟨actualize t d, h⟩

/-- Meticulous providence specifies every act of the complete history. -/
def Meticulous (t : CCF C A B) : Prop :=
  ∀ d, ∃! w, Enacts t d w

/-- Every feasible history can be selected, and every selected history is feasible. -/
def SovereignOverFeasible (t : CCF C A B) : Prop :=
  ∀ w, Feasible t w ↔ ∃ d, Enacts t d w

theorem providence_and_sovereignty (t : CCF C A B) :
    Meticulous t ∧ SovereignOverFeasible t := by
  constructor
  · intro d
    exact ⟨actualize t d, (enacts_iff_actualize ..).2 rfl,
      fun w hw => ((enacts_iff_actualize ..).1 hw).symm⟩
  · intro w
    simpa [FeasibleAt, KripkeFrame.universal] using
      (feasibleAt_unrestricted_iff t none w).symm

/-- The entire second response function and every other first response agree. -/
def CCF.AgreesExceptFirst (t u : CCF C A B) (c : C) : Prop :=
  u.second = t.second ∧ ∀ k, k ≠ c → u.first k = t.first k

/-- A second response is indexed by both the circumstance and the prior act. -/
def CCF.AgreesExceptSecond (t u : CCF C A B) (c : C) (a : A) : Prop :=
  u.first = t.first ∧ ∀ k x, (k, x) ≠ (c, a) → u.second k x = t.second k x

/-- Both alternatives execute the decree to create in `c`. In the second
comparison the first creature actually performs the same act as before. -/
def LibertarianAt (t : CCF C A B) (c : C) : Prop :=
  (∃ u a b, t.AgreesExceptFirst u c ∧ Enacts u (some c) (some (c, a, b)) ∧ a ≠ t.first c) ∧
  (∃ u b, t.AgreesExceptSecond u c (t.first c) ∧
    Enacts u (some c) (some (c, t.first c, b)) ∧ b ≠ (t.trace c).2)

/-- A global freedom claim has a possible creation and both local alternatives
at every circumstance in which creation can occur. -/
def Libertarian (t : CCF C A B) : Prop := Nonempty C ∧ ∀ c, LibertarianAt t c

theorem libertarianAt_iff (t : CCF C A B) (c : C) :
    LibertarianAt t c ↔ (∃ a, a ≠ t.first c) ∧ (∃ b, b ≠ (t.trace c).2) := by
  classical
  constructor
  · rintro ⟨⟨_, a, _, _, _, ha⟩, ⟨_, b, _, _, hb⟩⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let u : CCF C A B := { t with first := Function.update t.first c a }
    let v : CCF C A B := { t with second := fun k x =>
      if (k, x) = (c, t.first c) then b else t.second k x }
    refine ⟨⟨u, a, t.second c a, ⟨rfl, fun k hk => Function.update_of_ne hk ..⟩,
      ⟨rfl, Function.update_self .., rfl⟩, ha⟩, ?_⟩
    exact ⟨v, b, ⟨rfl, fun k x h => by simp [v, h]⟩,
      ⟨rfl, rfl, by simp [MiddleKnowledge, v]⟩, hb⟩

/-- In the unrestricted space of tables these are the exact population
requirements on circumstances and on the two creatures' acts. -/
theorem libertarian_iff (t : CCF C A B) :
    Libertarian t ↔ Nonempty C ∧ Nontrivial A ∧ Nontrivial B := by
  constructor
  · rintro ⟨⟨c⟩, localFreedom⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (libertarianAt_iff t c).1 (localFreedom c)
    exact ⟨⟨c⟩, ⟨a, t.first c, ha⟩, ⟨b, (t.trace c).2, hb⟩⟩
  · rintro ⟨hc, hA, hB⟩
    exact ⟨hc, fun c => (libertarianAt_iff t c).2 ⟨exists_ne _, exists_ne _⟩⟩

theorem local_alternatives [Nonempty C] (t : CCF C A B)
    (otherA : A → A) (ha : ∀ a, otherA a ≠ a)
    (otherB : B → B) (hb : ∀ b, otherB b ≠ b) : Libertarian t := by
  exact ⟨‹Nonempty C›, fun c => (libertarianAt_iff t c).2
    ⟨⟨_, ha (t.first c)⟩, ⟨_, hb (t.trace c).2⟩⟩⟩

/-- The second creature's answer depends on what the first did, including on
the unchosen branch. Both circumstances and both possible first acts occur. -/
def responsive : CCF Bool Bool Bool := ⟨id, fun c a => c ^^ a⟩

theorem simultaneous_witness :
    Meticulous responsive ∧ Libertarian responsive ∧ SovereignOverFeasible responsive ∧
    actualize responsive (some false) ≠ actualize responsive (some true) ∧
    Feasible responsive none ∧ ¬ Feasible responsive (some (false, true, false)) ∧
    Enacts (⟨fun _ => true, fun _ _ => false⟩ : CCF Bool Bool Bool)
      (some false) (some (false, true, false)) := by
  have flip (b : Bool) : (!b) ≠ b := by cases b <;> decide
  obtain ⟨hm, hs⟩ := providence_and_sovereignty responsive
  exact ⟨hm, local_alternatives responsive Bool.not flip Bool.not flip,
    hs, by decide, unrestricted_refraining _, fun h => Bool.noConfusion (congrArg Prod.fst h.2),
    rfl, rfl, rfl⟩

/-! ## Creative freedom and the menu of providence -/

/-- Intention specifies the whole history. Execution obtains the second act by
consulting the row indexed by the first act actually made. -/
def agency (t : CCF C A B) : CreativeAgency (Option C) (C × A × B) where
  frame := KripkeFrame.universal _
  perfect := Set.univ
  wills := actualize t
  outcome
    | none => none
    | some c => some (c, t.first c, t.second c (t.first c))

/-- Test a proposed menu and an independently supplied execution function. Each
result must enact its own decree, even if it belongs to the feasible menu. -/
theorem creativeFreedom_iff_menu_and_enactment (t : CCF C A B) (d : Option C)
    (fitting : World C A B → Prop) (execute : Option C → World C A B) :
    CreativeFreedom { agency t with outcome := execute } d fitting ↔
      (∀ w, fitting w ↔ Feasible t w) ∧ ∀ k, Enacts t k (execute k) := by
  have hs := (providence_and_sovereignty t).2
  constructor
  · intro laws
    refine ⟨fun w => ⟨?_, ?_⟩, fun k => (enacts_iff_actualize ..).2
      (laws.effective k trivial).symm⟩
    · intro hw
      obtain ⟨k, _, hk⟩ := laws.realizable w hw
      exact (hs w).2 ⟨k, (enacts_iff_actualize ..).2 hk⟩
    · intro hw
      obtain ⟨k, hk⟩ := (hs w).1 hw
      exact (enacts_iff_actualize t k w).1 hk ▸ laws.sound k trivial (Set.mem_univ _)
  · rintro ⟨menu, execution⟩
    constructor
    · intro k _ _
      exact (menu _).2 ((hs _).2 ⟨k, (enacts_iff_actualize ..).2 rfl⟩)
    · intro w hw
      obtain ⟨k, hk⟩ := (hs w).1 ((menu w).1 hw)
      exact ⟨k, trivial, (enacts_iff_actualize ..).1 hk⟩
    · exact fun k _ => ((enacts_iff_actualize ..).1 (execution k)).symm

/-- Executing the table row by row enacts each decree. For this execution,
creative freedom holds exactly when the proposed menu lists the feasible histories. -/
theorem creativeFreedom_iff_feasible (t : CCF C A B) (d : Option C)
    (fitting : World C A B → Prop) :
    CreativeFreedom (agency t) d fitting ↔ ∀ w, fitting w ↔ Feasible t w := by
  have execution (k : Option C) : Enacts t k ((agency t).outcome k) := by
    cases k with
    | none => trivial
    | some c => exact ⟨rfl, rfl, rfl⟩
  exact (creativeFreedom_iff_menu_and_enactment t d fitting (agency t).outcome).trans
    (and_iff_left execution)

/-- When a complete circumstance is decreed, the graph test is the exact extra
restriction on a fitting menu. Responses off the selected history may be filled
in freely when constructing a table. -/
theorem molinist_representation_iff (d : Option C) (fitting : World C A B → Prop) :
    (∃ t : CCF C A B, CreativeFreedom (agency t) d fitting) ↔
      fitting none ∧ ∀ c, ∃! ab : A × B, fitting (some (c, ab)) := by
  constructor
  · rintro ⟨t, ht⟩
    have menu := (creativeFreedom_iff_feasible t d fitting).1 ht
    refine ⟨(menu none).2 (unrestricted_refraining t),
      fun c => ⟨t.trace c, (menu _).2 ⟨Set.mem_univ _, rfl⟩, ?_⟩⟩
    exact fun ab h => ((menu _).1 h).2.symm
  · rintro ⟨hn, hg⟩
    choose f hf using fun c => (hg c).exists
    let t : CCF C A B := ⟨fun c => (f c).1, fun c _ => (f c).2⟩
    refine ⟨t, (creativeFreedom_iff_feasible ..).2 ?_⟩
    rintro (_ | ⟨c, ab⟩)
    · exact ⟨fun _ => unrestricted_refraining t, fun _ => hn⟩
    · change fitting (some (c, ab)) ↔ some c ∈ (Set.univ : Set (Option C)) ∧ f c = ab
      simp only [Set.mem_univ, true_and]
      exact ⟨fun h => (hg c).unique (hf c) h, fun h => h ▸ hf c⟩

/-- A general DDF agency can realize two different replies in one circumstance.
This fitting menu exceeds the reach of every fixed pre-volitional table. -/
theorem creativeFreedom_beyond_fixed_middle :
    ∃ (D : CreativeAgency (World Unit Bool Bool) (Unit × Bool × Bool)),
      CreativeFreedom D none (fun _ => True) ∧
      ¬ ∃ t : CCF Unit Bool Bool, CreativeFreedom (agency t) none (fun _ => True) := by
  let D : CreativeAgency (World Unit Bool Bool) (Unit × Bool × Bool) :=
    ⟨KripkeFrame.universal _, Set.univ, id, id⟩
  refine ⟨D, ⟨fun _ _ _ => trivial, fun w _ => ⟨w, trivial, rfl⟩, fun _ _ => rfl⟩, ?_⟩
  intro h
  have one := ((molinist_representation_iff ..).1 h).2 ()
  have eq := one.unique (y₁ := (false, false)) (y₂ := (true, false)) trivial trivial
  exact Bool.noConfusion (congrArg Prod.fst eq)

/-! ## How much middle knowledge can complete histories disclose? -/

/-- Count all feasible worlds, including refraining, by projecting each world
back to the decree that selects its circumstance. -/
theorem finite_feasible_worlds [Fintype C] [DecidableEq C] [DecidableEq A] [DecidableEq B]
    (t : CCF C A B) :
    let menu := Finset.univ.image (actualize t)
    (∀ w, w ∈ menu ↔ Feasible t w) ∧ menu.card = Fintype.card C + 1 := by
  have retract (d : Option C) : (actualize t d).map Prod.fst = d := by cases d <;> rfl
  have inj : Function.Injective (actualize t) := by
    intro x y h
    exact (retract x).symm.trans ((congrArg (Option.map Prod.fst) h).trans (retract y))
  constructor
  · intro w
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, enacts_iff_actualize] using
      ((providence_and_sovereignty t).2 w).symm
  · simp [Finset.card_image_of_injective _ inj]

/-- A complete experimental register records the pair of acts after each
circumstance. Citations and adverse cases can select any part of that record. -/
def historyRegister (history : C → A × B) (cited : List C) (adverse : Finset C) :
    EvidenceRegister Unit C (A × B) :=
  ⟨fun _ => (), history, cited, adverse⟩

/-- For binary first acts, one unused second response per circumstance completes
a full register of actualizable histories to a middle table. -/
def complete (history : C → Bool × B) (offPath : C → B) : CCF C Bool B where
  first c := (history c).1
  second c a := if a = (history c).1 then (history c).2 else offPath c

def completionEquiv (history : C → Bool × B) :
    {t : CCF C Bool B // ∀ c, t.trace c = history c} ≃ (C → B) where
  toFun t c := t.val.second c (!(history c).1)
  invFun offPath := ⟨complete history offPath, fun c => by simp [CCF.trace, complete]⟩
  left_inv t := by
    apply Subtype.ext
    apply CCF.ext
    · funext c
      exact (congrArg Prod.fst (t.property c)).symm
    · funext c a
      have firstAct : t.val.first c = (history c).1 := congrArg Prod.fst (t.property c)
      have reply : t.val.second c (t.val.first c) = (history c).2 :=
        congrArg Prod.snd (t.property c)
      change (if a = (history c).1 then (history c).2 else _) = _
      by_cases h : a = (history c).1
      · simp [h, ← firstAct, reply]
      · have flip : (!(history c).1) = a := by
          cases a <;> cases e : (history c).1 <;> simp_all
        simp [h, flip]
  right_inv offPath := by
    funext c
    have h (a : Bool) : (!a) ≠ a := by cases a <;> decide
    simp [complete, h]

/-- Even observing every producible history leaves exponentially many tables.
The exponent counts circumstances at which the other first act was possible. -/
theorem number_of_completions [Finite C] [Finite B] (history : C → Bool × B) :
    Nat.card {t : CCF C Bool B // ∀ c, t.trace c = history c} = Nat.card B ^ Nat.card C := by
  rw [Nat.card_congr (completionEquiv history), Nat.card_fun]

/-- Different unused replies yield identical evidence for any choice of sources.
Even recovering the histories for all decrees cannot recover these CCFs. -/
theorem same_records_distinct_middle (cited : List Bool) (adverse : Finset Bool) :
    ∃ t u : CCF Bool Bool Bool, t ≠ u ∧
      (∀ d, actualize t d = actualize u d) ∧
      historyRegister t.trace cited adverse = historyRegister u.trace cited adverse := by
  let e := completionEquiv responsive.trace
  let t := e.symm (fun _ => false)
  let u := e.symm (fun _ => true)
  have same : t.val.trace = u.val.trace := funext fun c => (t.property c).trans (u.property c).symm
  refine ⟨t.val, u.val, ?_, ?_, congrArg (fun k => historyRegister k cited adverse) same⟩
  · intro h
    have impossible := e.symm.injective (show t = u from Subtype.ext h)
    exact Bool.noConfusion (congrFun impossible false)
  · rintro (_ | c)
    · rfl
    · exact congrArg (fun p => some (c, p)) (congrFun same c)

/-! ## Sufficient grounds and explanatory priority -/

variable {S E : Type*}

/-- A sufficient ground determines the table on every attainable value of the
ground. This is a supervenience condition. Explanatory direction is tested below. -/
def DeterminedBy (basis : S → E) (middle : S → CCF C A B) : Prop :=
  ∃ read : Set.range basis → CCF C A B, ∀ s, read (Set.rangeFactorization basis s) = middle s

/-- Hold the divine essence fixed while varying all other background facts. A
necessarily identical essence gives universal accessibility. -/
def essenceFrame (essence : S → E) : KripkeFrame S :=
  ⟨fun s v => essence s = essence v⟩

/-- Necessitarianism for CCFs means that each true atomic answer is necessary,
including all answers to antecedents contrary to the actual creaturely history. -/
def CCFNecessity (essence : S → E) (middle : S → CCF C A B) : Prop :=
  (∀ s c, s ∈ (essenceFrame essence).box
    {v | MiddleKnowledge (middle v) (.first c ((middle s).first c))}) ∧
  (∀ s c a, s ∈ (essenceFrame essence).box
    {v | MiddleKnowledge (middle v) (.second c a ((middle s).second c a))})

theorem essence_determines_iff_necessary (essence : S → E) (middle : S → CCF C A B) :
    DeterminedBy essence middle ↔ CCFNecessity essence middle := by
  rw [DeterminedBy, readout_exists_iff]
  constructor
  · intro same
    exact ⟨fun s c v h => congrArg (fun t : CCF C A B => t.first c) (same s v h).symm,
      fun s c a v h => congrArg (fun t : CCF C A B => t.second c a) (same s v h).symm⟩
  · rintro ⟨firstRow, secondRow⟩ s v h
    exact CCF.ext (funext fun c => (firstRow s c v h).symm)
      (funext fun c => funext fun a => (secondRow s c a v h).symm)

/-- An additional pre-volitional fact suffices exactly when it distinguishes
every conflicting pair left unresolved by the essence. This permits independent
third-source theories to be tested on the same models. -/
theorem additional_ground_iff {G : Type*} (essence : S → E) (extra : S → G)
    (middle : S → CCF C A B) :
    DeterminedBy (fun s => (essence s, extra s)) middle ↔
      ∀ s v, essence s = essence v → middle s ≠ middle v → extra s ≠ extra v := by
  rw [DeterminedBy, readout_exists_iff]
  constructor
  · intro same s v he hm hg
    exact hm (same s v (Prod.ext he hg))
  · intro separates s v h
    by_contra differs
    exact separates s v (congrArg Prod.fst h) differs (congrArg Prod.snd h)

/-- Even granting the whole record under every decree as a potential source,
some contingent CCFs have no readout from that record and a fixed essence. -/
theorem full_record_fails_to_ground :
    ∃ middle : Bool → CCF Bool Bool Bool,
      ¬ DeterminedBy (fun s => ((), actualize (middle s))) middle := by
  obtain ⟨t, u, hne, histories, _⟩ := same_records_distinct_middle [] ∅
  let middle : Bool → CCF Bool Bool Bool := fun s => if s then u else t
  refine ⟨middle, fun h => hne ?_⟩
  apply (readout_exists_iff _ middle).1 h false true
  exact Prod.ext rfl (funext histories)

/-- The primitive proposal supplements the essence with facts given before the decree. -/
inductive Source
  | essence | actualActs | primitive
  deriving DecidableEq

inductive Stage
  | essence | primitiveFacts | middle | decree | acts

/-- The decree consults the middle table and occasions the actual acts.
Retrospective grounding adds an edge from those acts back to the table. -/
inductive Prior (source : Source) : Stage → Stage → Prop
  | consult : Prior source .middle .decree
  | enact : Prior source .decree .acts
  | essential : source ≠ .actualActs → Prior source .essence .middle
  | primitive : source = .primitive → Prior source .primitiveFacts .middle
  | retrospective : source = .actualActs → Prior source .acts .middle

private def stageRank : Stage → ℕ
  | .essence | .primitiveFacts => 0
  | .middle => 1
  | .decree => 2
  | .acts => 3

/-- Explanatory circularity follows even if actual acts perfectly disclose the
table. The obstruction is a directed cycle of length three. The other two
sources have an explicit ranking by explanatory priority. -/
theorem priority_wellFounded_iff (source : Source) :
    WellFounded (Prior source) ↔ source ≠ .actualActs := by
  constructor
  · rintro wf rfl
    have path : Relation.TransGen (Prior .actualActs) .middle .acts :=
      (Relation.TransGen.single .consult).tail .enact
    exact wf.transGen.irrefl.irrefl _ (path.tail (.retrospective rfl))
  · intro h
    apply (measure stageRank).wf.mono
    intro i j edge
    change stageRank i < stageRank j
    cases edge with
    | consult => decide
    | enact => decide
    | essential _ => decide
    | primitive _ => decide
    | retrospective eq => exact (h eq).elim

/-- A viable account has a background, a well-founded order, and a determining
basis. For the primitive proposal the caller supplies the pre-volitional facts. -/
def Viable {G P : Type*} (essence : S → E) (acts : S → G) (basis : S → P)
    (middle : S → CCF C A B) (source : Source) : Prop :=
  Nonempty S ∧ WellFounded (Prior source) ∧
    match source with
    | .essence => DeterminedBy essence middle
    | .actualActs => DeterminedBy acts middle
    | .primitive => DeterminedBy (fun s => (essence s, basis s)) middle

/-- Actual acts create a priority cycle. Essence alone requires necessary CCFs.
Additional facts must distinguish every pair of conflicting tables at fixed essence. -/
theorem grounding_hinge {G P : Type*} (essence : S → E) (acts : S → G) (basis : S → P)
    (middle : S → CCF C A B) (source : Source) :
    Viable essence acts basis middle source ↔ Nonempty S ∧
      ((source = .primitive ∧
        ∀ s v, essence s = essence v → middle s ≠ middle v → basis s ≠ basis v) ∨
       (source = .essence ∧ CCFNecessity essence middle)) := by
  cases source with
  | essence => simp [Viable, priority_wellFounded_iff, essence_determines_iff_necessary]
  | actualActs => simp [Viable, priority_wellFounded_iff]
  | primitive => simp [Viable, priority_wellFounded_iff, additional_ground_iff]

/-! ## Choosing a circumstance in light of middle knowledge -/

/-- In one background the second creature assents after a negative first act,
in the other after an affirmative first act. Both have the same natural options. -/
def assentTable (s : Bool) : CCF Bool Bool Bool :=
  ⟨id, fun _ a => decide (a = s)⟩

def assent : Set (World Bool Bool Bool) := {w | ∃ c a, w = some (c, a, true)}

/-- With fixed essence, a primitive observation grounds the assent tables
exactly when it distinguishes the two backgrounds. A constant reading fails. -/
theorem assent_primitive_viable_iff {G P : Type*} (acts : Bool → G) (basis : Bool → P) :
    Viable (fun _ => ()) acts basis assentTable .primitive ↔ basis false ≠ basis true := by
  have distinct : assentTable false ≠ assentTable true := fun h =>
    Bool.noConfusion (congrArg (fun t : CCF Bool Bool Bool => t.second false false) h)
  constructor
  · intro viable
    exact (additional_ground_iff _ _ _).1 viable.2.2 false true rfl distinct
  · intro separates
    refine ⟨inferInstance, (priority_wellFounded_iff _).2 (by decide),
      (additional_ground_iff _ _ _).2 ?_⟩
    intro s v _ differs same
    cases s <;> cases v
    · exact differs rfl
    · exact separates same
    · exact separates same.symm
    · exact differs rfl

/-- Consulting the table before settling a circumstance can secure assent in
both backgrounds. Moving the decree outside that dependence makes this impossible. -/
theorem middle_knowledge_changes_what_can_be_secured :
    (∃ select : CCF Bool Bool Bool → Option Bool,
      ∀ s, FreeKnowledge (assentTable s) (select (assentTable s)) assent) ∧
    ¬ ∃ d, ∀ s, FreeKnowledge (assentTable s) d assent := by
  constructor
  · refine ⟨fun t => if (t.trace false).2 then some false else some true, ?_⟩
    intro s
    cases s <;> exact ⟨_, _, rfl⟩
  · rintro ⟨_ | c, h⟩
    · obtain ⟨_, _, impossible⟩ := h false
      contradiction
    · obtain ⟨k, a, hk⟩ := h (!c)
      cases c <;> simp [actualize, CCF.trace, assentTable] at hk

/-- The decree that secures assent discloses the table through the first act.
Of the three sources, only the primitive proposal with the supplied Boolean
signal grounds the contingent table in explanatory order. -/
theorem creative_freedom_with_contingent_middle :
    (∀ s d, CreativeFreedom (agency (assentTable s)) d (Feasible (assentTable s))) ∧
    DeterminedBy (fun s => (assentTable s).trace s) assentTable ∧
    (∀ source, Viable (fun _ : Bool => ()) (fun s => (assentTable s).trace s)
      Bool.not assentTable source ↔ source = .primitive) := by
  refine ⟨fun s d => (creativeFreedom_iff_feasible _ d _).2 (fun _ => Iff.rfl),
    ⟨fun observed => assentTable observed.val.1, fun _ => rfl⟩, ?_⟩
  have varies : ¬ CCFNecessity (fun _ : Bool => ()) assentTable := by
    intro h
    exact Bool.noConfusion (h.2 false false false true rfl)
  intro source
  constructor
  · intro viable
    rcases ((grounding_hinge ..).1 viable).2 with ⟨hs, _⟩ | ⟨_, hn⟩
    · exact hs
    · exact (varies hn).elim
  · rintro rfl
    exact (assent_primitive_viable_iff _ _).2 (by decide)

/-- Necessity of every CCF can coexist with a contingent created history. The
essence argument forces necessity only for the truths its proposed basis fixes. -/
theorem necessary_middle_with_contingent_outcome :
    let essence := fun _ : Option Bool => ()
    let middle := fun _ : Option Bool => responsive
    CCFNecessity essence middle ∧
      ∃ P : Set (World Bool Bool Bool), FreeKnowledge responsive (some false) P ∧
        some false ∉ (essenceFrame essence).box {d | FreeKnowledge responsive d P} := by
  refine ⟨(essence_determines_iff_necessary ..).1 ⟨fun _ => responsive, fun _ => rfl⟩,
    ⟨{actualize responsive (some false)}, Set.mem_singleton _, ?_⟩⟩
  intro h
  have impossible := Set.mem_singleton_iff.mp (h none rfl)
  contradiction

/- Check the transitive logical dependencies of every theorem in this module. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in (← Lean.getEnv).constants.map₂.toList do
    if info matches .thmInfo _ then
      checked := checked + 1
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do
          throwError "{name} depends on {dep}"
  if checked == 0 then
    throwError "No local theorems were checked"
  Lean.logInfo m!"Checked logical dependencies of {checked} theorems."

end DDF.Rivals.MolinismAndMiddleKnowledge
