import DDF.Foundations.ModalAndOntology
import Mathlib.Logic.Relation

/-!
# Classical Thomistic simplicity

An order of present dependence, the succession of a life, and alternatives to
a creative act have separate indices. A proper principle can be metaphysical,
as in a distinction of act and receptive subject. A possible creature is an
object of active power. Passive potency is a capacity of the agent to receive
a determination. Keeping these roles separate lets the two modal arguments
share the same account of infallible intentional agency.
-/

namespace DDF.Rivals.ClassicalThomisticSimplicity

open Relation

variable {Being Power Time State World Act Creature : Type*}

/-- Arrows run from an explanatory prior to that which depends on it here and now. -/
structure GroundOrder (Being Power : Type*) where
  present : Being → Prop
  /-- Classifies individuals that bear determinations in their own right.
  The separate presence predicate records which individuals actually exist. -/
  subsists : Being → Prop
  prior : Being → Being → Prop
  properPrinciple : Being → Being → Prop
  passive : Being → Power → Prop

def Aseity (G : GroundOrder Being Power) (g : Being) : Prop :=
  G.present g ∧ ∀ p, ¬ G.prior p g

def NonComposition (G : GroundOrder Being Power) (g : Being) : Prop :=
  ∀ p, ¬ G.properPrinciple p g

def ActusPurus (G : GroundOrder Being Power) (g : Being) : Prop :=
  G.present g ∧ G.subsists g ∧ ∀ k, ¬ G.passive g k

/-- Reception presupposes a real constitutive distinction even if the capacity
is never exercised. This premise also covers a permanently dormant potency. -/
structure GroundLaws (G : GroundOrder Being Power) : Prop where
  sustains : ∀ {p x}, G.prior p x → G.present x → G.present p
  partPriority : ∀ {p x}, G.properPrinciple p x → G.prior p x
  reception : ∀ {x k}, G.passive x k → ∃ p, G.properPrinciple p x
  /-- A present nonsubsisting principle requires an explanatory prior.
  Subsisting individuals can also depend on a prior. -/
  subsistsOrDepends : ∀ {x}, G.present x → G.subsists x ∨ ∃ p, G.prior p x

theorem simplicity_of_aseity {G : GroundOrder Being Power} (law : GroundLaws G)
    {g : Being} (ground : Aseity G g) : NonComposition G g ∧ ActusPurus G g := by
  have simple : NonComposition G g := fun p part => ground.2 p (law.partPriority part)
  have bearer := (law.subsistsOrDepends ground.1).resolve_right fun ⟨p, edge⟩ => ground.2 p edge
  refine ⟨simple, ground.1, bearer, ?_⟩
  intro k potency
  obtain ⟨p, part⟩ := law.reception potency
  exact simple p part

/-- Local accessibility suffices. The result locates a source on the actual
dependence path of the designated being. Other series may have other sources. -/
theorem accessible_reaches_pure_ground {G : GroundOrder Being Power} (law : GroundLaws G)
    {x : Being} (access : Acc G.prior x) (real : G.present x) :
    ∃ g, Aseity G g ∧ NonComposition G g ∧ ActusPurus G g ∧ ReflTransGen G.prior g x := by
  obtain ⟨g, hg, root, path⟩ :=
    DDF.Foundations.ModalAndOntology.exists_root_of_acc_inv (R := G.prior) (Inv := G.present)
      (fun h => law.sustains h) access real
  obtain ⟨simple, pureAct⟩ := simplicity_of_aseity law ⟨hg, root⟩
  exact ⟨g, ⟨hg, root⟩, simple, pureAct, path⟩

theorem accessible_excludes_regress {r : Being → Being → Prop} {x : Being} (access : Acc r x) :
    ¬ ∃ f : Nat → Being, f 0 = x ∧ ∀ n, r (f (n + 1)) (f n) := by
  induction access with
  | intro x _ ih =>
    rintro ⟨f, atStart, step⟩
    apply ih (f 1) (atStart ▸ step 0)
    exact ⟨fun n => f (n + 1), rfl, fun n => step (n + 1)⟩

/-- Deriving necessary existence from aseity also uses an explanation
principle for contingent existence. -/
theorem necessary_presence_of_aseity (orders : World → GroundOrder Being Power) {w : World}
    (explains : ∀ x, (orders w).present x → (∃ v, ¬ (orders v).present x) →
      ∃ p, (orders w).prior p x) {g : Being} (ground : Aseity (orders w) g) :
    ∀ v, (orders v).present g := by
  intro v
  apply Classical.byContradiction
  intro absent
  obtain ⟨p, edge⟩ := explains g ground.1 ⟨v, absent⟩
  exact ground.2 p edge

/-- External dates index descriptions. Succession records a before and after
in the subject's own life. A constant observed state alone leaves this open. -/
structure TemporalLife (Being Time State : Type*) where
  stateAt : Being → Time → State
  succession : Being → Time → Time → Prop

def TimelessImmutability (L : TemporalLife Being Time State) (g : Being) : Prop :=
  (∀ t u, L.stateAt g t = L.stateAt g u) ∧ ∀ t u, ¬ L.succession g t u

structure TemporalLaws (G : GroundOrder Being Power) (L : TemporalLife Being Time State) : Prop where
  change : ∀ {x t u}, L.stateAt x t ≠ L.stateAt x u → ∃ k, G.passive x k
  succession : ∀ {x t u}, L.succession x t u → ∃ k, G.passive x k

theorem timeless_of_pure_act {G : GroundOrder Being Power} {L : TemporalLife Being Time State}
    (law : TemporalLaws G L) {g : Being} (pureAct : ActusPurus G g) :
    TimelessImmutability L g := by
  have excludes : ¬ ∃ k, G.passive g k := fun ⟨k, h⟩ => pureAct.2.2 k h
  exact ⟨fun _ _ => Classical.byContradiction fun h => excludes (law.change h),
    fun _ _ h => excludes (law.succession h)⟩

/-- Strict, asymmetric explanatory priority can still have an endless descent.
Every member of this series exists and has both a constituent and a potency. -/
def regressiveOrder : GroundOrder Nat Unit where
  present _ := True
  subsists _ := True
  prior p x := x < p
  properPrinciple p x := p = x + 1
  passive _ _ := True

theorem endless_series_without_aseity :
    GroundLaws regressiveOrder ∧ (∀ x y, regressiveOrder.prior x y → ¬ regressiveOrder.prior y x) ∧
    (¬ ∃ g, Aseity regressiveOrder g) ∧ ∀ x, ¬ Acc regressiveOrder.prior x := by
  refine ⟨⟨fun _ h => h, ?_, fun {x} {_} _ => ⟨x + 1, rfl⟩, fun _ => .inl trivial⟩,
    fun _ _ h => Nat.lt_asymm h, ?_, ?_⟩
  · intro p x part
    exact part ▸ Nat.lt_succ_self x
  · rintro ⟨g, _, independent⟩
    exact independent (g + 1) (Nat.lt_succ_self g)
  · intro x access
    exact accessible_excludes_regress access
      ⟨fun n => x + n, Nat.add_zero x, fun n => Nat.lt_succ_self (x + n)⟩

/-- A permanently quiescent independent bearer with a primitive passive power
tests the premise about the constitution of a receptive subject. -/
theorem dormant_potency_boundary :
    ∃ (G : GroundOrder Unit Unit) (L : TemporalLife Unit Bool Unit),
      Aseity G () ∧ NonComposition G () ∧ TemporalLaws G L ∧ TimelessImmutability L () ∧
      ¬ ActusPurus G () ∧ ¬ GroundLaws G := by
  let G : GroundOrder Unit Unit := ⟨fun _ => True, fun _ => True, fun _ _ => False,
    fun _ _ => False, fun _ _ => True⟩
  let L : TemporalLife Unit Bool Unit := ⟨fun _ _ => (), fun _ _ _ => False⟩
  refine ⟨G, L, ⟨trivial, fun _ => id⟩, fun _ => id,
    ⟨fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩,
    ⟨fun _ _ => rfl, fun _ _ => id⟩, fun h => h.2.2 () trivial, ?_⟩
  intro law
  obtain ⟨_, part⟩ := law.reception (x := ()) (k := ()) trivial
  exact part

/-- A homogeneous life can be postulated to have two successive stages.
Ruling this out takes the premise about succession even when every qualitative
description stays constant. -/
theorem quiescence_with_succession :
    ∃ (G : GroundOrder Unit Unit) (L : TemporalLife Unit Bool Unit),
      GroundLaws G ∧ ActusPurus G () ∧ (∀ t u, L.stateAt () t = L.stateAt () u) ∧
      L.succession () false true ∧ ¬ TemporalLaws G L := by
  let G : GroundOrder Unit Unit := ⟨fun _ => True, fun _ => True, fun _ _ => False,
    fun _ _ => False, fun _ _ => False⟩
  let L : TemporalLife Unit Bool Unit := ⟨fun _ _ => (), fun _ t u => t = false ∧ u = true⟩
  have later : L.succession () false true := ⟨rfl, rfl⟩
  refine ⟨G, L, ⟨fun h => h.elim, fun h => h, fun h => h.elim, fun _ => .inl trivial⟩,
    ⟨trivial, trivial, fun _ => id⟩, fun _ _ => rfl, later, ?_⟩
  intro law
  obtain ⟨_, potency⟩ := law.succession later
  exact potency

/-! ## Necessity of the act and necessity of its object -/

/-- Worlds range over the alternatives under comparison. Each world has an
actual divine life. A single carrier lets simplicity assert real identity
across distinct descriptions of essence, existing, understanding and willing. -/
structure Agency (World Act Creature : Type*) where
  essence : Act
  esse : World → Act
  intellect : World → Act
  will : World → Act
  terminates : World → Act → Creature → Prop
  created : World → Creature → Prop

def DivineSimplicity (M : Agency World Act Creature) : Prop :=
  ∀ w, M.esse w = M.essence ∧ M.intellect w = M.esse w ∧ M.will w = M.intellect w

/-- A real distinction between the essence and one of these intrinsic
perfections would make that perfection a constitutive principle. The
assumption concerns the divine life itself, leaving relational descriptions open. -/
theorem divineSimplicity_of_aseity (M : Agency World Act Creature)
    (G : World → GroundOrder Act Power) (laws : ∀ w, GroundLaws (G w))
    (ground : ∀ w, Aseity (G w) M.essence)
    (constituent : ∀ w a, (a = M.esse w ∨ a = M.intellect w ∨ a = M.will w) →
      a ≠ M.essence → (G w).properPrinciple a M.essence) : DivineSimplicity M := by
  intro w
  have simple := (simplicity_of_aseity (laws w) (ground w)).1
  have identical (a) (intrinsic : a = M.esse w ∨ a = M.intellect w ∨ a = M.will w) :
      a = M.essence := Classical.byContradiction fun h => simple a (constituent w a intrinsic h)
  have existsAs := identical _ (Or.inl rfl)
  have knowsAs := identical _ (Or.inr (Or.inl rfl))
  have willsAs := identical _ (Or.inr (Or.inr rfl))
  exact ⟨existsAs, knowsAs.trans existsAs.symm, willsAs.trans knowsAs.symm⟩

def Intends (M : Agency World Act Creature) (w : World) (c : Creature) : Prop :=
  M.terminates w (M.will w) c

/-- An intention here is an effective creative intention. Every created
object receives its existence intentionally, and every such intention succeeds. -/
structure CreativeLaws (M : Agency World Act Creature) : Prop where
  efficacy : ∀ {w c}, Intends M w c → M.created w c
  sourcing : ∀ {w c}, M.created w c → Intends M w c

def Necessary (P : World → Prop) : Prop := ∀ w, P w

/-- Collapse for positive facts of creation at every candidate actuality. -/
def ModalCollapse (M : Agency World Act Creature) : Prop :=
  ∀ w c, M.created w c → Necessary (fun v => M.created v c)

/-- At this world and for this object, reidentifying the intrinsic act
suffices to carry its intentional terminus into another possible world. -/
def EssentialTerminus (M : Agency World Act Creature) (w : World) (c : Creature) : Prop :=
  ∀ v, M.will v = M.will w → Intends M w c → Intends M v c

/-- Extensional factorization of the intentions through the intrinsic act.
The predicate may be recovered from the intentions themselves. -/
def IntrinsicContent (M : Agency World Act Creature) : Prop :=
  ∃ content : Act → Creature → Prop, ∀ w c, Intends M w c ↔ content (M.will w) c

theorem will_eq_essence {M : Agency World Act Creature} (simple : DivineSimplicity M) (w : World) :
    M.will w = M.essence := by
  obtain ⟨existsAs, knowsAs, willsAs⟩ := simple w
  exact willsAs.trans (knowsAs.trans existsAs)

theorem same_intrinsic_act {M : Agency World Act Creature} (simple : DivineSimplicity M)
    (u v : World) : M.will u = M.will v :=
  (will_eq_essence simple u).trans (will_eq_essence simple v).symm

/-- The direction used by the challenge needs only efficacy, a de re
intention, rigidity of the act, and essentiality of this terminus. -/
theorem necessary_of_essential_terminus {M : Agency World Act Creature} {w : World} {c : Creature}
    (rigid : ∀ v, M.will v = M.will w) (essential : EssentialTerminus M w c)
    (intended : Intends M w c) (effective : ∀ v, Intends M v c → M.created v c) :
    Necessary (fun v => M.created v c) :=
  fun v => effective v (essential v (rigid v) intended)

theorem necessary_creation_iff_essential_terminus {M : Agency World Act Creature}
    (simple : DivineSimplicity M) (law : CreativeLaws M) {w : World} {c : Creature}
    (actual : M.created w c) : Necessary (fun v => M.created v c) ↔ EssentialTerminus M w c := by
  constructor
  · exact fun necessary v _ _ => law.sourcing (necessary v)
  · exact fun h => necessary_of_essential_terminus (fun v => same_intrinsic_act simple v w)
      h (law.sourcing actual) (fun _ => law.efficacy)

/-- Content factors through the act exactly when every object survives
transport between worlds with that act. The constructed predicate also
handles possible act values which never occur. -/
theorem intrinsicContent_iff {M : Agency World Act Creature} :
    IntrinsicContent M ↔ ∀ w c, EssentialTerminus M w c := by
  constructor
  · rintro ⟨content, represents⟩ w c v same intended
    apply (represents v c).mpr
    exact same ▸ (represents w c).mp intended
  · intro invariant
    refine ⟨fun a c => ∃ u, M.will u = a ∧ Intends M u c, fun w c => ⟨?_, ?_⟩⟩
    · exact fun intended => ⟨w, rfl, intended⟩
    · rintro ⟨u, same, intended⟩
      exact invariant u c w same.symm intended

/-- Collapse lets one reconstruct content from the observed intentions.
To infer collapse from such content, rigidity of the will suffices. -/
theorem modalCollapse_iff_intrinsicContent_of_rigid_will {M : Agency World Act Creature}
    (rigid : ∀ u v, M.will u = M.will v) (law : CreativeLaws M) :
    ModalCollapse M ↔ IntrinsicContent M := by
  rw [intrinsicContent_iff]
  constructor
  · intro collapse w c v _ intended
    exact law.sourcing (collapse w c (law.efficacy intended) v)
  · intro essential w c actual
    exact necessary_of_essential_terminus (fun v => rigid v w) (essential w c)
      (law.sourcing actual) (fun _ => law.efficacy)

theorem modalCollapse_iff_intrinsicContent {M : Agency World Act Creature}
    (simple : DivineSimplicity M) (law : CreativeLaws M) : ModalCollapse M ↔ IntrinsicContent M :=
  modalCollapse_iff_intrinsicContent_of_rigid_will (same_intrinsic_act simple) law

/-- Even a single intrinsic act can realize any prescribed creation profile
under the abstract agency laws. Those laws leave the selection of a gift open. -/
theorem realizes_any_creation_profile (profile : World → Creature → Prop) :
    ∃ M : Agency World Unit Creature, DivineSimplicity M ∧ CreativeLaws M ∧
      ∀ w c, M.created w c ↔ profile w c := by
  let M : Agency World Unit Creature := {
    essence := (), esse := fun _ => (), intellect := fun _ => (), will := fun _ => ()
    terminates := fun w _ c => profile w c, created := profile }
  exact ⟨M, fun _ => ⟨rfl, rfl, rfl⟩, ⟨fun h => h, fun h => h⟩, fun _ _ => Iff.rfl⟩

/-- The precise cost for an intrinsically differentiated account of willing.
An effect difference requires a real intrinsic difference if the content is intrinsic. -/
theorem distinct_acts_of_distinct_creation {M : Agency World Act Creature}
    (law : CreativeLaws M) (content : IntrinsicContent M) {u v : World} {c : Creature}
    (here : M.created u c) (absent : ¬ M.created v c) : M.will u ≠ M.will v := by
  intro same
  exact absent (law.efficacy (intrinsicContent_iff.mp content u c v same.symm (law.sourcing here)))

/-- Extending the conclusion to other facts takes a further premise about
what those facts depend on. -/
theorem necessary_fact_of_creation_profile {M : Agency World Act Creature} (collapse : ModalCollapse M)
    {P : World → Prop} (tracks : ∀ u v, (∀ c, M.created u c ↔ M.created v c) → P u → P v)
    {w : World} (actual : P w) : Necessary P :=
  fun v => tracks w v (fun c => ⟨fun h => collapse w c h v, fun h => collapse v c h w⟩) actual

/-! ## Interpretations on the same created alternatives -/

namespace Models

/-- A created whole has a constituent of its own. The source sustains the
constituent and remains distinct from every constituent of the whole. -/
inductive BeingHere
  | source
  | basis (c : Bool)
  | whole (c : Bool)
  deriving DecidableEq

open BeingHere

inductive Prior (choice : Option Bool) : BeingHere → BeingHere → Prop
  | sustain {c} (chosen : choice = some c) : Prior choice source (basis c)
  | constitute {c} (chosen : choice = some c) : Prior choice (basis c) (whole c)

def order (choice : Option Bool) : GroundOrder BeingHere Unit where
  present
    | source => True
    | basis c | whole c => choice = some c
  subsists
    | source | whole _ => True
    | basis _ => False
  prior := Prior choice
  properPrinciple p x := ∃ c, choice = some c ∧ p = basis c ∧ x = whole c
  passive x _ := ∃ c, choice = some c ∧ x = whole c

theorem order_laws (choice : Option Bool) : GroundLaws (order choice) where
  sustains := by
    intro p x edge _
    cases edge with
    | sustain => trivial
    | constitute chosen => exact chosen
  partPriority := by
    rintro p x ⟨c, chosen, rfl, rfl⟩
    exact .constitute chosen
  reception := by
    rintro x k ⟨c, chosen, rfl⟩
    exact ⟨basis c, c, chosen, rfl, rfl⟩
  subsistsOrDepends := by
    intro x present
    cases x with
    | source | whole _ => exact .inl trivial
    | basis c => exact .inr ⟨source, .sustain present⟩

private def rank : BeingHere → Nat
  | source => 0
  | basis _ => 1
  | whole _ => 2

theorem order_wellFounded (choice : Option Bool) : WellFounded (order choice).prior := by
  apply Subrelation.wf (r := (measure rank).rel) _ (measure rank).wf
  intro p x edge
  cases edge <;> exact Nat.lt_succ_self _

theorem unique_ground (choice : Option Bool) (x : BeingHere) :
    Aseity (order choice) x ↔ x = source := by
  constructor
  · rintro ⟨present, independent⟩
    cases x with
    | source => rfl
    | basis c => exact (independent _ (.sustain present)).elim
    | whole c => exact (independent _ (.constitute present)).elim
  · rintro rfl
    exact ⟨trivial, fun _ edge => nomatch edge⟩

/-- The chosen basis is a real, dependent constituent. Its lack of a passive
capacity is compatible with its role as a nonsubsisting principle. -/
theorem chosen_basis (c : Bool) :
    let G := order (some c)
    G.present (basis c) ∧ G.prior source (basis c) ∧ G.properPrinciple (basis c) (whole c) ∧
      (∀ k, ¬ G.passive (basis c) k) ∧ ¬ G.subsists (basis c) ∧ ¬ ActusPurus G (basis c) := by
  refine ⟨rfl, .sustain rfl, ⟨c, rfl, rfl, rfl⟩, ?_, id, fun pureAct => pureAct.2.1⟩
  rintro _ ⟨_, _, impossible⟩
  cases impossible

/-- In every alternative the source is the unique bearer of pure act.
A present whole subsists and has a passive capacity. -/
theorem unique_pure_act (choice : Option Bool) (x : BeingHere) :
    ActusPurus (order choice) x ↔ x = source := by
  constructor
  · rintro ⟨present, bearer, noCapacity⟩
    cases x with
    | source => rfl
    | basis _ => exact False.elim bearer
    | whole c => exact (noCapacity () ⟨c, present, rfl⟩).elim
  · rintro rfl
    exact (simplicity_of_aseity (order_laws choice) ((unique_ground choice source).mpr rfl)).2

theorem source_alone_without_creation (x : BeingHere) : (order none).present x ↔ x = source := by
  cases x <;> simp [order]

/-- An intrinsic state can vary at different dates in a created whole. -/
noncomputable def life (choice : Option Bool) : TemporalLife BeingHere Bool Bool := by
  classical
  exact {
    stateAt := fun x t => if (order choice).passive x () then t else false
    succession := fun x t u => (order choice).passive x () ∧ t = false ∧ u = true }

theorem temporal_laws (choice : Option Bool) : TemporalLaws (order choice) (life choice) where
  change := by
    intro x t u changes
    by_cases capacity : (order choice).passive x ()
    · exact ⟨(), capacity⟩
    · exact (changes (by simp [life, capacity])).elim
  succession := fun h => ⟨(), h.1⟩

theorem ground_life (choice : Option Bool) :
    Aseity (order choice) source ∧ NonComposition (order choice) source ∧
    ActusPurus (order choice) source ∧ TimelessImmutability (life choice) source := by
  have ground := (unique_ground choice source).mpr rfl
  obtain ⟨simple, pureAct⟩ := simplicity_of_aseity (order_laws choice) ground
  exact ⟨ground, simple, pureAct, timeless_of_pure_act (temporal_laws choice) pureAct⟩

theorem changing_composite (c : Bool) :
    let G := order (some c)
    let L := life (some c)
    G.properPrinciple (basis c) (whole c) ∧ G.passive (whole c) () ∧
      L.succession (whole c) false true ∧ L.stateAt (whole c) false ≠ L.stateAt (whole c) true ∧
      ¬ G.prior source (whole c) := by
  have capacity : (order (some c)).passive (whole c) () := ⟨c, rfl, rfl⟩
  exact ⟨⟨c, rfl, rfl, rfl⟩, capacity, ⟨capacity, rfl, rfl⟩,
    by simp [life, capacity], fun edge => nomatch edge⟩

/-- The creative terminus belongs to the source's act. A positive path
through the recipient's constituent witnesses its dependence on that act. -/
def mixedAgency (choice : World → Option Bool) : Agency World BeingHere Bool where
  essence := source
  esse _ := source
  intellect _ := source
  will _ := source
  terminates w a c := a = source ∧ TransGen (order (choice w)).prior a (whole c)
  created w c := (order (choice w)).present (whole c)

theorem mixed_simple (choice : World → Option Bool) : DivineSimplicity (mixedAgency choice) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- This classifies every candidate act, including a constituent with a
constitutive edge to the recipient. -/
theorem mixed_terminates_iff (choice : World → Option Bool) (w : World) (a : BeingHere) (c : Bool) :
    (mixedAgency choice).terminates w a c ↔ a = source ∧ choice w = some c := by
  constructor
  · rintro ⟨rfl, path⟩
    obtain ⟨_, _, edge⟩ := TransGen.tail'_iff.mp path
    cases edge with
    | constitute chosen => exact ⟨rfl, chosen⟩
  · rintro ⟨rfl, chosen⟩
    exact ⟨rfl, (TransGen.single (Prior.sustain chosen)).tail (Prior.constitute chosen)⟩

theorem mixed_creative_laws (choice : World → Option Bool) : CreativeLaws (mixedAgency choice) where
  efficacy := fun {w c} h => ((mixed_terminates_iff choice w source c).mp h).2
  sourcing := fun {w c} h => (mixed_terminates_iff choice w source c).mpr ⟨rfl, h⟩

/-- A constituent reaches its whole by a genuine dependence path while
only the source has the whole as its creative terminus. -/
theorem constituent_path_without_creative_terminus (c : Bool) :
    TransGen (order (some c)).prior (basis c) (whole c) ∧
    ¬ (mixedAgency id).terminates (some c) (basis c) c := by
  refine ⟨.single (.constitute rfl), ?_⟩
  intro h
  exact BeingHere.noConfusion ((mixed_terminates_iff id (some c) (basis c) c).mp h).1

/-- Every particular can be the sole gift, and all can be omitted together.
The necessary intrinsic act retains its identity across all three alternatives. -/
theorem mixed_alternatives (c : Bool) :
    let M := mixedAgency (id : Option Bool → Option Bool)
    Intends M (some c) c ∧ (∀ d, M.created (some c) d ↔ d = c) ∧
    (∀ d, ¬ M.created none d) ∧ ¬ EssentialTerminus M (some c) c := by
  let M := mixedAgency (id : Option Bool → Option Bool)
  have law : CreativeLaws M := mixed_creative_laws _
  have actual : M.created (some c) c := rfl
  have empty (d : Bool) : ¬ M.created none d := by intro h; cases h
  refine ⟨law.sourcing actual, ?_, empty, ?_⟩
  · intro d
    change some c = some d ↔ d = c
    simp [eq_comm]
  · intro essential
    have necessary := (necessary_creation_iff_essential_terminus (mixed_simple _) law actual).mpr essential
    exact empty c (necessary none)

theorem mixed_escapes_collapse :
    let M := mixedAgency (id : Option Bool → Option Bool)
    ¬ ModalCollapse M ∧ ¬ IntrinsicContent M := by
  let M := mixedAgency (id : Option Bool → Option Bool)
  have noCollapse : ¬ ModalCollapse M := fun collapse =>
    (mixed_alternatives true).2.2.1 true (collapse (some true) true rfl none)
  exact ⟨noCollapse, fun content =>
    noCollapse ((modalCollapse_iff_intrinsicContent (mixed_simple _) (mixed_creative_laws _)).mpr content)⟩

/-- The same semantics supports a necessitating reading. Two worlds share
one actual created object, while a proposition about the world index varies. -/
theorem fixed_terminus_model :
    let M := mixedAgency (fun _ : Bool => some true)
    DivineSimplicity M ∧ CreativeLaws M ∧ IntrinsicContent M ∧ ModalCollapse M ∧
    Necessary (fun w => M.created w true) ∧ (∀ w, ¬ M.created w false) ∧
    ¬ Necessary (fun w : Bool => w = true) := by
  let M := mixedAgency (fun _ : Bool => some true)
  have simple : DivineSimplicity M := mixed_simple _
  have law : CreativeLaws M := mixed_creative_laws _
  have content : IntrinsicContent M := by
    refine ⟨fun a c => a = source ∧ c = true, ?_⟩
    intro w c
    change (mixedAgency (fun _ : Bool => some true)).terminates w source c ↔ source = source ∧ c = true
    rw [mixed_terminates_iff]
    simp [eq_comm]
  have collapse := (modalCollapse_iff_intrinsicContent simple law).mpr content
  exact ⟨simple, law, content, collapse,
    fun _ => rfl, fun _ h => Bool.noConfusion (Option.some.inj h), fun h => Bool.noConfusion (h false)⟩

/-- Restricting the admissible alternatives to the two gifts forces some
creation while preserving the contingency of each particular creature. -/
theorem necessary_some_without_necessary_particular :
    let M := mixedAgency (some : Bool → Option Bool)
    Necessary (fun w => ∃ c, M.created w c) ∧
      (¬ ∃ c, Necessary (fun w => M.created w c)) ∧ ¬ ModalCollapse M := by
  let M := mixedAgency (some : Bool → Option Bool)
  have actual (c : Bool) : M.created c c := rfl
  have alternative (c : Bool) : ¬ M.created (!c) c := by
    change some (!c) ≠ some c
    cases c <;> decide
  refine ⟨fun w => ⟨w, actual w⟩, ?_, ?_⟩
  · rintro ⟨c, necessary⟩
    exact alternative c (necessary (!c))
  · intro collapse
    exact alternative true (collapse true true (actual true) false)

/-- An intrinsically specified intention can still be free across worlds:
the alternative selection then changes the intrinsic volition itself. -/
def differentiatedAgency : Agency (Option Bool) (Option Bool) Bool where
  essence := none
  esse _ := none
  intellect _ := none
  will w := w
  terminates _ a c := a = some c
  created w c := (order w).present (whole c)

/-- The two agencies agree on which creatures exist in each world. -/
theorem differentiated_alternative :
    let D := differentiatedAgency
    let M := mixedAgency (id : Option Bool → Option Bool)
    (∀ w c, D.created w c ↔ M.created w c) ∧ CreativeLaws D ∧ IntrinsicContent D ∧
    ¬ ModalCollapse D ∧ ¬ DivineSimplicity D := by
  have law : CreativeLaws differentiatedAgency := ⟨fun h => h, fun h => h⟩
  have content : IntrinsicContent differentiatedAgency := ⟨fun a c => a = some c, fun _ _ => Iff.rfl⟩
  have absent : ¬ differentiatedAgency.created none true := by intro h; cases h
  have actual : differentiatedAgency.created (some true) true := rfl
  exact ⟨fun _ _ => Iff.rfl, law, content, fun collapse => absent (collapse _ _ actual none),
    fun simple => distinct_acts_of_distinct_creation law content actual absent (same_intrinsic_act simple _ _)⟩

/-- The particular volition identifies a recipient. Its state is initially
false and becomes true at the later date. -/
private def recipientState (w : Option Bool) (x : BeingHere) (t : Bool) : Bool :=
  t && decide ((differentiatedAgency.will w).map whole = some x)

def differentiatedLife (w : Option Bool) : TemporalLife BeingHere Bool Bool where
  stateAt := recipientState w
  succession x t u := recipientState w x t = false ∧ recipientState w x u = true

/-- For these choices of life the act's selected recipient and the order's
receptive whole have the same states and the same succession at every date. -/
theorem differentiated_history_agreement (w : Option Bool) :
    TemporalLaws (order w) (differentiatedLife w) ∧
    (∀ x t, (differentiatedLife w).stateAt x t = (life w).stateAt x t) ∧
    ∀ x t u, (differentiatedLife w).succession x t u ↔ (life w).succession x t u := by
  have selected (x : BeingHere) :
      (differentiatedAgency.will w).map whole = some x ↔ (order w).passive x () := by
    cases w <;> simp [differentiatedAgency, order, eq_comm]
  have states (x t) : (differentiatedLife w).stateAt x t = (life w).stateAt x t := by
    by_cases h : (order w).passive x () <;> simp [differentiatedLife, recipientState, life, selected, h]
  have stages (x t u) : (differentiatedLife w).succession x t u ↔ (life w).succession x t u := by
    by_cases h : (order w).passive x () <;> simp [differentiatedLife, recipientState, life, selected, h]
  refine ⟨⟨?_, ?_⟩, states, stages⟩
  · intro x t u changes
    exact (temporal_laws w).change (by simpa only [states] using changes)
  · intro x t u step
    exact (temporal_laws w).succession ((stages x t u).mp step)

/-- The very same order, including the chosen whole and its passive capacity,
also permits a life in which that capacity is never exercised. -/
theorem different_histories_of_same_gift (c : Bool) :
    let G := order (some c)
    let L := life (some c)
    ∃ quiet : TemporalLife BeingHere Bool Bool,
      TemporalLaws G L ∧ TemporalLaws G quiet ∧
      L.stateAt (whole c) false ≠ L.stateAt (whole c) true ∧ L.succession (whole c) false true ∧
      TimelessImmutability quiet (whole c) := by
  let quiet : TemporalLife BeingHere Bool Bool := ⟨fun _ _ => false, fun _ _ _ => False⟩
  obtain ⟨_, _, step, changes, _⟩ := changing_composite c
  exact ⟨quiet, temporal_laws _, ⟨fun h => (h rfl).elim, fun h => h.elim⟩,
    changes, step, fun _ _ => rfl, fun _ _ => id⟩

end Models

end DDF.Rivals.ClassicalThomisticSimplicity
