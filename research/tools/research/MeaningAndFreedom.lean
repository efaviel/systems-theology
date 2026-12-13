import DDF.Reality.AseityCoverage
import DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
import DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant
import DDF.MindAndLanguage.SemanticsReferenceAndTruth
import DDF.Theology.PrayerPetitionAndProvidentialInteraction
import DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence

/-!
# What follows for the meaning of a free act?

Direction, dependence, authorship and immediate acquaintance are distinct.
See docs/research/theology/divine-knowledge.md for the two origins
and the argument from explanatory priority.
-/

namespace DDF.Research.MeaningAndFreedom

open Relation
open DDF.Reality.AseityCoverage
open DDF.Rivals.ClassicalThomisticSimplicity

set_option autoImplicit false

variable {W X P M : Type}

/-! ## A consequence of the aseity equation for an actual difference -/

/-- Positions, identities and direct dependencies are fixed. The acts,
bearers and relations obtaining at each history may vary. -/
structure Family (W X P : Type) where
  order : GroundOrder X P
  facts : W → Set X
  source : X

namespace Family

variable (F : Family W X P)

def atWorld (w : W) : GroundOrder X P :=
  {F.order with present := fun x => x ∈ F.facts w}

/-- The existence of a solution is enough. The general uniqueness theorem
in AseityCoverage does not assume a finite or well-founded order. -/
structure Grounded : Prop where
  back : ∀ w, ∀ {x y}, F.order.prior x y → y ∈ F.facts w → x ∈ F.facts w
  solvable : ∀ w, ∃ T, Solves (F.atWorld w) T
  unique : ∀ w x, Aseity (F.atWorld w) x ↔ x = F.source

/-- A contingent positive feature cannot be its own ungrounded source. -/
theorem rooted (h : F.Grounded) {u v : W} {x : X}
    (here : x ∈ F.facts u) (absent : x ∉ F.facts v) :
    TransGen F.order.prior F.source x := by
  have ne : x ≠ F.source := fun eq => absent ((h.unique v x).mpr eq).1
  have dep : ∃ y, F.order.prior y x := by
    by_contra! none
    exact ne ((h.unique u x).mp ⟨here,none⟩)
  obtain ⟨T, sol⟩ := h.solvable u
  have ident := identifies (F.atWorld u) (h.back u) sol
  rw [ident] at sol
  obtain ⟨g, path, root⟩ := (aseity_solves_iff _).mp sol x here dep
  rwa [← (h.unique u g).mp root]

/-- A basis uses positive constituents of this episode. Sufficiency is
tested in all histories, including histories with extra constituents. -/
def Basis (m : W → M) (u : W) (B : Set X) : Prop :=
  B ⊆ F.facts u ∧ ∀ v, B ⊆ F.facts v → m v = m u

def Varying (u : W) : Set X := {x | x ∈ F.facts u ∧ ∃ v, x ∉ F.facts v}

def Derived (u : W) : Set X :=
  {x | x ∈ F.Varying u ∧ TransGen F.order.prior F.source x}

/-- Every positive basis can shed its invariant background. All that
remains is dependent on the same source by strict paths. -/
theorem trim (h : F.Grounded) {m : W → M} {u : W} {B : Set X}
    (basis : F.Basis m u B) : F.Basis m u (B ∩ F.Derived u) := by
  refine ⟨fun _ hx => basis.1 hx.1, fun v occurs => basis.2 v ?_⟩
  intro x hx
  by_contra absent
  exact absent (occurs ⟨hx, ⟨basis.1 hx, v, absent⟩, F.rooted h (basis.1 hx) absent⟩)

/-- The exact obstruction is an alternative that retains every positive
constituent here while changing the answer. -/
theorem basis_iff (h : F.Grounded) (m : W → M) (u : W) :
    (∃ B, F.Basis m u B ∧ B ⊆ F.Derived u) ↔
      ∀ v, F.facts u ⊆ F.facts v → m v = m u := by
  constructor
  · rintro ⟨B, basis, _⟩ v sub
    exact basis.2 v (basis.1.trans sub)
  · intro sufficient
    exact ⟨_, F.trim h ⟨Set.Subset.rfl, sufficient⟩, Set.inter_subset_right⟩

/-- Every basis must contain a dependent constituent lacking in the
contrasting history. No unique bearer or exclusive cause is needed. -/
theorem hits (h : F.Grounded) {m : W → M} {u v : W} {B : Set X}
    (basis : F.Basis m u B) (other : m v ≠ m u) :
    ∃ x ∈ B, x ∈ F.facts u ∧ x ∉ F.facts v ∧ TransGen F.order.prior F.source x := by
  have missing : ¬ B ⊆ F.facts v := fun incl => other (basis.2 v incl)
  obtain ⟨x, hx, no⟩ := Set.not_subset.mp missing
  exact ⟨x, hx, basis.1 hx, no, F.rooted h (basis.1 hx) no⟩

/-- Loss of support propagates to dependents inside the actual history. -/
theorem downstream (h : F.Grounded) {u v : W} {x y : X}
    (path : TransGen F.order.prior x y)
    (lost : x ∈ F.facts u \ F.facts v) (here : y ∈ F.facts u) :
    y ∈ F.facts u \ F.facts v := by
  refine ⟨here, fun yes => lost.2 ?_⟩
  induction path with
  | single e => exact h.back v e yes
  | tail initial e ih => exact ih (h.back u e here) (h.back v e yes)

/-- A positive constituent rule is supplied independently of the priority
relation. Its upward closure is needed only within the backgrounds studied. -/
def Reads (Q : Set X → Prop) (claim : W → Prop) : Prop :=
  Monotone Q ∧ ∀ w, Q (F.facts w) ↔ claim w

/-- Withdrawal to the common background destroys the positive reading.
The common background is closed under prior requirements. Whether it
is an admissible episode with the same words is a separate question. -/
theorem common_remainder (h : F.Grounded) {Q : Set X → Prop} {claim : W → Prop}
    (reads : F.Reads Q claim) {u v : W} (yes : claim u) (no : ¬ claim v) :
    (∀ x ∈ F.facts u \ F.facts v, TransGen F.order.prior F.source x) ∧
    (∀ x y, F.order.prior x y → y ∈ F.facts u ∩ F.facts v → x ∈ F.facts u ∩ F.facts v) ∧
    Q (F.facts u) ∧ ¬ Q (F.facts u ∩ F.facts v) ∧
    (∀ B, B ⊆ F.facts u → Q B → ∃ x ∈ B, x ∈ F.facts u \ F.facts v) := by
  have denied : ¬ Q (F.facts v) := fun q => no ((reads.2 v).mp q)
  refine ⟨fun _ hx => F.rooted h hx.1 hx.2,
    fun _ _ e hy => ⟨h.back u e hy.1, h.back v e hy.2⟩,
    (reads.2 u).mpr yes, fun q => denied (reads.1 Set.inter_subset_right q), ?_⟩
  intro B sub ok
  obtain ⟨x, inside, miss⟩ := Set.not_subset.mp (show ¬ B ⊆ F.facts v from
    fun le => denied (reads.1 le ok))
  exact ⟨x, inside, sub inside, miss⟩

end Family

/-! ## Does the direction of the realized act have to be the one chosen? -/

namespace Address

variable {A : Type}

/-- Changing the name of an unselected party cannot distinguish that
party from any other unselected party in the realized address. This permits
addressing all outsiders, and does not assert fidelity to the selection. -/
def Neutral (out : Set A → Set A) : Prop :=
  ∀ S x y, x ∉ S → y ∉ S → x ∈ out S → y ∈ out S

def Room (A : Type) : Prop := ∀ x : A, ∃ y z, y ≠ x ∧ z ≠ x ∧ z ≠ y

/-- The singleton argument requires just two further strict increases.
If a singleton reached any outsider it would reach all outsiders, leaving
room for at most one more increase. -/
theorem single {out : Set A → Set A} {x : A}
    (symm : Neutral out) (yes : (out {x}).Nonempty)
    (room : ∃ U V, out {x} ⊂ out U ∧ out U ⊂ out V) : out {x} = {x} := by
  obtain ⟨U, V, one, two⟩ := room
  obtain ⟨a, inU, missing⟩ := Set.not_subset.mp one.2
  obtain ⟨b, _, outside⟩ := Set.not_subset.mp two.2
  have inside : out {x} ⊆ {x} := by
    intro y hy
    by_contra other
    have first : a ∈ ({x} : Set A) := by
      by_contra no
      exact missing (symm _ y a other no hy)
    have second : b ∈ ({x} : Set A) := by
      by_contra no
      exact outside (one.1 (symm _ y b other no hy))
    have eq := (Set.mem_singleton_iff.mp first).trans (Set.mem_singleton_iff.mp second).symm
    exact outside (eq ▸ inU)
  obtain ⟨i, hit⟩ := yes
  have eq := Set.mem_singleton_iff.mp (inside hit)
  exact Set.Subset.antisymm inside (Set.singleton_subset_iff.mpr (eq ▸ hit))

/-- The speaker can add another party without losing the previous reach
and with some new effect. No identity between the new effect and the
added party is assumed. This holds also on infinite sets of addressees. -/
theorem fidelity (room : Room A) {out : Set A → Set A}
    (grows : StrictMono out) (neutral : Neutral out) : out = id := by
  classical
  have one (x : A) : out {x} = {x} := by
    apply single neutral
    · have lt := grows (show (∅ : Set A) < {x} from
        ⟨Set.empty_subset _, fun h => h (Set.mem_singleton x)⟩)
      obtain ⟨i, hi, _⟩ := Set.not_subset.mp lt.2
      exact ⟨i, hi⟩
    obtain ⟨y,z,yx,zx,zy⟩ := room x
    have first : ({x} : Set A) < insert y {x} :=
      ⟨Set.subset_insert _ _, fun h => yx (Set.mem_singleton_iff.mp (h (Set.mem_insert _ _)))⟩
    have second : insert y ({x} : Set A) < Set.univ := by
      refine ⟨Set.subset_univ _, fun rev => ?_⟩
      have stuck := rev (Set.mem_univ z)
      simp [zy,zx] at stuck
    exact ⟨_,_,grows first,grows second⟩
  funext S
  have forward : S ⊆ out S := by
    intro x hx
    exact grows.monotone (Set.singleton_subset_iff.mpr hx) (by rw [one]; exact rfl)
  refine Set.Subset.antisymm (fun x hx => ?_) forward
  by_contra no
  have strict : S < Set.univ := ⟨Set.subset_univ _, fun h => no (h (Set.mem_univ _))⟩
  apply (grows strict).2
  intro y _
  by_cases mem : y ∈ S
  · exact forward mem
  · exact neutral S x y no mem hx

/-- A binary reversal respects strict growth and outsider neutrality.
An empty selection is also preserved. -/
def reverse (s : Set Bool) : Set Bool := {x | (!x) ∈ s}

theorem binary_exception :
    StrictMono reverse ∧ Neutral reverse ∧ reverse ∅ = ∅ ∧ reverse {true} = {false} := by
  have twice (s) : reverse (reverse s) = s := by ext x; simp [reverse]
  have mono : Monotone reverse := fun _ _ h _ hx => h hx
  refine ⟨fun s t lt => ⟨mono lt.le, fun rev => lt.not_ge ?_⟩, ?_, rfl, ?_⟩
  · simpa only [twice] using mono rev
  · intro s x y _ hy seen
    by_cases h : x = y
    · exact h ▸ seen
    · have eq : (!x) = y := by cases x <;> cases y <;> simp_all
      exact (hy (eq ▸ (show (!x) ∈ s from seen))).elim
  · ext x
    cases x <;> simp [reverse]

/-- Agreement with a larger context on the original recipients rules
out the binary reversal. The new recipient need never be addressed. -/
theorem extension {B : Type} (room : Room B) {large : Set B → Set B}
    (grows : StrictMono large) (neutral : Neutral large) (inc : A ↪ B)
    {small : Set A → Set A}
    (stable : ∀ s x, x ∈ small s ↔ inc x ∈ large (inc '' s)) : small = id := by
  have eq := fidelity room grows neutral
  funext s
  ext x
  rw [stable, eq]
  exact inc.injective.mem_set_image

/-- Any actively addressed party, in contrast with an episode omitting that
party, requires a source-dependent constituent even at fixed wording. -/
theorem direction_grounded {F : Family (Set A) X P} (roots : F.Grounded)
    (room : Room A) {out : Set A → Set A} (grows : StrictMono out)
    (neutral : Neutral out) {x : A} {Q : Set X → Prop}
    (real : F.Reads Q (fun s => x ∈ out s))
    {s t : Set A} (target : x ∈ s) (omitted : x ∉ t) :
    Q (F.facts s) ∧ ¬ Q (F.facts s ∩ F.facts t) ∧
    (∀ B, B ⊆ F.facts s → Q B → ∃ i ∈ B, i ∉ F.facts t ∧
      TransGen F.order.prior F.source i) := by
  have eq := fidelity room grows neutral
  have h := F.common_remainder roots real
    (u := s) (v := t) (by simpa only [eq,id] using target) (by simpa only [eq,id] using omitted)
  refine ⟨h.2.2.1, h.2.2.2.1, ?_⟩
  intro B sub live
  obtain ⟨i, hi, lost⟩ := h.2.2.2.2 B sub live
  exact ⟨i, hi, lost.2, h.1 i lost⟩

end Address

/-! ## Two uses of the same equation, existence and the first difference -/

namespace Family

variable (F : Family W X P)

/-- No change with all immediate grounds unchanged, except at designated
places. It is an empirical or metaphysical premise which places qualify. -/
def SettledOutside (choices : Set X) : Prop :=
  ∀ u v x, x ∉ choices →
    (∀ y, F.order.prior y x → (y ∈ F.facts u ↔ y ∈ F.facts v)) →
    (x ∈ F.facts u ↔ x ∈ F.facts v)

def contrast (u v : W) : GroundOrder X P :=
  {F.order with present := fun x => x ∈ F.facts u \ F.facts v}

/-- It suffices for the difference in question to have first members.
Full well-foundedness is one sufficient condition. -/
theorem contrast_of_wf (wf : WellFounded F.order.prior) (u v : W) :
    ∃ T, Solves (F.contrast u v) T :=
  ((uniform_iff_wellFounded F.order).mpr wf (fun x => x ∈ F.facts u \ F.facts v)).exists

/-- The first occurrence on the changing suborder can itself be strictly
dependent on an unchanged source. The paths have different starting points. -/
theorem double_origin {choices : Set X} (h : F.Grounded)
    (law : F.SettledOutside choices) {u v : W}
    (trace : ∃ T, Solves (F.contrast u v) T) {x : X} (lost : x ∈ F.facts u \ F.facts v) :
    ∃ c ∈ choices, c ∈ F.facts u \ F.facts v ∧
      TransGen F.order.prior F.source c ∧ ReflTransGen F.order.prior c x ∧
      ∀ y, TransGen F.order.prior y c → y ∈ F.facts u → y ∈ F.facts v := by
  obtain ⟨c, first, path⟩ := (solvable_iff _).mp trace x lost
  have change : c ∈ F.facts u \ F.facts v := first.1
  have common : ∀ y, TransGen F.order.prior y c → y ∈ F.facts u → y ∈ F.facts v := by
    intro y edge hy
    by_contra miss
    exact first.2 y edge ⟨hy,miss⟩
  have free : c ∈ choices := by
    by_contra outside
    apply change.2
    apply (law u v c outside ?_).mp change.1
    intro y e
    have here := h.back u e change.1
    exact iff_of_true here (common y (.single e) here)
  exact ⟨c,free,change,F.rooted h change.1 change.2,path,common⟩

end Family

/-! ## Resolving roles through concrete operations -/

namespace Roles

variable {A R : Type} {F : Family (Set A) X P}

/-- Each role is exercised by a concrete token. Its reference comes
from a context held fixed across the comparison. Several roles can
lead to the same person. No output address is stored as a fact. -/
structure Routing (R A X : Type) where
  token : R → X
  resolves : R → Set A

def audience (D : Routing R A X) (facts : Set X) : Set A :=
  {a | ∃ r, D.token r ∈ facts ∧ a ∈ D.resolves r}

def outcome (F : Family (Set A) X P) (D : Routing R A X) (s : Set A) :=
  audience D (F.facts s)

theorem audience_mono (D : Routing R A X) : Monotone (audience D) := by
  rintro _ _ sub _ ⟨r, on, ref⟩
  exact ⟨r, sub on, ref⟩

/-- An actual invocation leading to a recipient must disappear in every
history where the speaker omits that recipient. Its dependence is positive.
The first difference lies at a choice site even if the token is downstream. -/
theorem target_direction {D : Routing R A X} {choices : Set X}
    (ground : F.Grounded) (law : F.SettledOutside choices)
    {a : A} (aligned : ∀ u, a ∈ outcome F D u ↔ a ∈ u) {s t : Set A}
    (trace : ∃ T, Solves (F.contrast s t) T) (chosen : a ∈ s) (other : a ∉ t) :
    ∃ r, a ∈ D.resolves r ∧ D.token r ∈ F.facts s ∧
      (∀ v, a ∉ v → D.token r ∉ F.facts v) ∧
      TransGen F.order.prior F.source (D.token r) ∧
      ∃ c ∈ choices, c ∈ F.facts s \ F.facts t ∧
        TransGen F.order.prior F.source c ∧ ReflTransGen F.order.prior c (D.token r) ∧
        ∀ y, TransGen F.order.prior y c → y ∈ F.facts s → y ∈ F.facts t := by
  have actual : a ∈ outcome F D s := (aligned s).mpr chosen
  obtain ⟨r, on, ref⟩ := actual
  have missing (v : Set A) (no : a ∉ v) : D.token r ∉ F.facts v := by
    intro active
    have there : a ∈ outcome F D v := ⟨r,active,ref⟩
    exact no ((aligned v).mp there)
  exact ⟨r,ref,on,missing,F.rooted ground on (missing t other),
    F.double_origin ground law trace ⟨on,missing t other⟩⟩

/-- Select the source's actual dependent termini, independently of meaning.
The reference relation is then used by the interpreter. -/
def dependent (F : Family (Set A) X P) (s : Set A) : Set X :=
  {x | x ∈ F.facts s ∧ TransGen F.order.prior F.source x}

/-- The output can be read using only actual dependent exercises, even
when several roles can stand for one person. -/
theorem dependent_reading {D : Routing R A X} (ground : F.Grounded)
    (room : Address.Room A) (grows : StrictMono (outcome F D))
    (neutral : Address.Neutral (outcome F D)) (s : Set A) :
    audience D (dependent F s) = s := by
  have eq := Address.fidelity room grows neutral
  have exactAt (t : Set A) : audience D (F.facts t) = t := congrFun eq t
  apply Set.Subset.antisymm
  · exact (audience_mono D (show dependent F s ⊆ F.facts s from fun _ h => h.1)).trans
      (exactAt s).subset
  · intro a ha
    obtain ⟨r, on, ref⟩ := (exactAt s).symm.subset ha
    have gone : D.token r ∉ F.facts ∅ := by
      intro still
      have bad : a ∈ audience D (F.facts ∅) := ⟨r,still,ref⟩
      rw [exactAt] at bad
      exact bad
    exact ⟨r, ⟨on, F.rooted ground on gone⟩, ref⟩

/-- Self-knowledge of these outward relations is a further premise. It
would suffice for knowing the entire audience, without deciding it. -/
theorem personal_knowledge {D : Routing R A X} (ground : F.Grounded)
    (room : Address.Room A) (grows : StrictMono (outcome F D))
    (neutral : Address.Neutral (outcome F D)) {W : Type} (choice : W → Set A)
    (I : DDF.Foundations.ModalAndOntology.KripkeFrame W)
    (self : ∀ u v, I.access u v → dependent F (choice u) = dependent F (choice v))
    (w : W) (Q : Set (Set A)) (holds : choice w ∈ Q) :
    w ∈ I.box {v | choice v ∈ Q} := by
  intro v edge
  change choice v ∈ Q
  rw [← dependent_reading ground room grows neutral (choice v), ← self w v edge,
      dependent_reading ground room grows neutral]
  exact holds

end Roles

/-! ## Same permission, real alternatives and control by the speaker -/

namespace Agency

open DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
  (Menu Mechanism action authored intervention_separation observe)
open DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
  (SustenanceState verticalConcurrence IsNonCompetingConcurrence)

variable {A : Type} {out : Set A → Set A}

def actualize (out : Set A → Set A) : SustenanceState → Set A → Option (Set A) :=
  verticalConcurrence (fun _ : Unit => out) ()

/-- At full support the relation between choices and realized addresses
is the diagonal on any independently specified feasible set. This neither
derives that the set contains alternatives nor requires a varying permission. -/
theorem preserves_menu (room : Address.Room A) (grows : StrictMono out)
    (neutral : Address.Neutral out) (feasible : Set (Set A)) :
    (∀ s, actualize out .withdrawn s = none) ∧
    ∀ t, (∃ s ∈ feasible, actualize out .full s = some t) ↔ t ∈ feasible := by
  rw [Address.fidelity room grows neutral]
  exact ⟨fun _ => rfl, fun t => ⟨fun ⟨s,h,e⟩ => (show s = t from Option.some.inj e) ▸ h,
    fun h => ⟨t,h,rfl⟩⟩⟩

theorem alternatives (room : Address.Room A) (grows : StrictMono out)
    (neutral : Address.Neutral out) {H : Type} (past : W → H) (decideAt : W → Set A)
    (w : W) :
    (∃ v, past v = past w ∧
      actualize out .full (decideAt v) ≠ actualize out .full (decideAt w)) ↔
    ∃ v, past v = past w ∧ decideAt v ≠ decideAt w := by
  rw [Address.fidelity room grows neutral]
  simp [actualize,verticalConcurrence]

/-- At unchanged external pressure and proxy input, varying the person's
own reason must change the realized direction exactly when DDF's authorship
test passes. Mere variation in responses does not pass this test. -/
def select (x : A) (m : Mechanism) (k : Menu) : Set A :=
  if action m k then {x} else ∅

def directs (out : Set A → Set A) (x : A) (m : Mechanism) : Prop :=
  ∀ external proxy : Bool,
    actualize out .full (select x m ⟨true,external,proxy⟩) ≠
    actualize out .full (select x m ⟨false,external,proxy⟩)

theorem personal_control (room : Address.Room A) (grows : StrictMono out)
    (neutral : Address.Neutral out) (x : A) (m : Mechanism) :
    (directs out x m ↔ authored m) ∧ (directs out x m ↔ m = .internal) ∧
    observe m = observe .internal ∧ IsNonCompetingConcurrence (actualize out) .full := by
  have eq := Address.fidelity room grows neutral
  have test : directs out x m ↔ authored m := by
    rw [eq]
    unfold directs authored
    apply forall_congr'
    intro e
    apply forall_congr'
    intro p
    unfold select
    cases action m ⟨true,e,p⟩ <;> cases action m ⟨false,e,p⟩ <;>
      simp [actualize,verticalConcurrence]
  refine ⟨test, test.trans (intervention_separation.2.1 m),
    intervention_separation.1 m, ∅, {x}, ?_⟩
  rw [eq]
  simp [actualize,verticalConcurrence]

end Agency

/-! ## A fully inhabited model of a directed exercise -/

namespace Episode

open Roles

abbrev Person := Fin 3
abbrev Selection := Set Person

inductive Site
  | source
  | speaker
  | words
  | settles (i : Person)
  | invokes (i : Person)
  deriving DecidableEq

open Site

/-- Same speaker and words in every comparison. With an empty audience
the speaker rehearses the words. -/
def occurs (s : Selection) : Site → Prop
  | source | speaker | words => True
  | settles i | invokes i => i ∈ s

def parent : Site → Option Site
  | source => none
  | speaker => some source
  | words | settles _ => some speaker
  | invokes i => some (settles i)

def depth : Site → ℕ
  | source => 0
  | speaker => 1
  | words | settles _ => 2
  | invokes _ => 3

def frame : Family Selection Site Unit where
  order := {
    present := fun _ => True
    prior := fun x y => parent y = some x
    subsists := fun x => x = source ∨ x = speaker
    properPrinciple := fun _ _ => False
    passive := fun _ _ => False }
  facts s := {x | occurs s x}
  source := source

theorem wf : WellFounded frame.order.prior := by
  apply (measure depth).wf.mono
  intro i j edge
  change parent j = some i at edge
  change depth i < depth j
  cases j <;> simp [parent] at edge <;> subst i <;> simp [depth]

theorem grounded : frame.Grounded where
  back := by
    intro s x y edge yes
    change parent y = some x at edge
    change occurs s y at yes
    change occurs s x
    cases y <;> simp [parent] at edge <;> subst x <;> simp_all [occurs]
  solvable := fun s => ((uniform_iff_wellFounded frame.order).mpr wf
    (fun x => x ∈ frame.facts s)).exists
  unique := by
    intro s x
    change (occurs s x ∧ ∀ y, ¬ parent x = some y) ↔ x = source
    cases x <;> simp [parent,occurs]

def choices : Set Site := {x | ∃ i, x = settles i}

theorem local_law : frame.SettledOutside choices := by
  intro s t x fixed same
  change occurs s x ↔ occurs t x
  cases x with
  | settles i => exact (fixed ⟨i,rfl⟩).elim
  | invokes i => exact same (settles i) rfl
  | _ => exact Iff.rfl

def route : Routing Person Person Site := ⟨invokes, fun i => {i}⟩

theorem room : Address.Room Person := by unfold Address.Room; decide

theorem reads (s : Selection) : outcome frame route s = s := by
  ext i
  change (∃ j : Person, j ∈ s ∧ i = j) ↔ i ∈ s
  simp

theorem grows : StrictMono (outcome frame route) := by
  intro s t lt
  rwa [reads, reads]

theorem neutral : Address.Neutral (outcome frame route) := by
  intro s a b absent _ yes
  rw [reads] at yes
  exact (absent yes).elim

/-- Realization of the main result with the same words and the same
direct dependents of the root. The two pathways start at different sites. -/
theorem prayer_and_rehearsal (i : Person) :
    frame.Grounded ∧ frame.SettledOutside choices ∧
    (∀ s : Selection, words ∈ frame.facts s) ∧
    (∀ s t : Selection, ∀ x, frame.order.prior source x →
      (x ∈ frame.facts s ↔ x ∈ frame.facts t)) ∧
    (∀ s t : Selection, frame.facts (s ∩ t) = frame.facts s ∩ frame.facts t) ∧
    (outcome frame route {i} = {i} ∧ outcome frame route ∅ = ∅) ∧
    (∃ r, i ∈ route.resolves r ∧ route.token r ∈ frame.facts {i} ∧
      (∀ v, i ∉ v → route.token r ∉ frame.facts v) ∧
      TransGen frame.order.prior source (route.token r) ∧
      ∃ c ∈ choices, c ∈ frame.facts {i} \ frame.facts ∅ ∧
        TransGen frame.order.prior source c ∧ ReflTransGen frame.order.prior c (route.token r) ∧
        ∀ y, TransGen frame.order.prior y c → y ∈ frame.facts {i} → y ∈ frame.facts ∅) := by
  refine ⟨grounded,local_law,fun _ => trivial,?_,?_,⟨reads _,reads _⟩,
    target_direction (D := route) grounded local_law
      (fun u => by rw [Address.fidelity room grows neutral]; exact Iff.rfl)
      (frame.contrast_of_wf wf _ _)
      (Set.mem_singleton i) (Set.notMem_empty _)⟩
  · intro s t x edge
    change parent x = some source at edge
    cases x <;> simp [parent] at edge
    exact Iff.rfl
  · intro s t
    ext x
    change occurs (s ∩ t) x ↔ occurs s x ∧ occurs t x
    cases x <;> simp [occurs]

/-- A source knowing every detail of its immediate dependents can still
leave an address open. The outer subject's information is extra structure. -/
def directInfo : DDF.Foundations.ModalAndOntology.KripkeFrame Selection :=
  ⟨fun s t => ∀ x, frame.order.prior source x → (x ∈ frame.facts s ↔ x ∈ frame.facts t)⟩

theorem direct_only (i : Person) :
    ({i} : Selection) ∉ directInfo.box {s | i ∈ outcome frame route s} := by
  intro know
  have absent : i ∈ outcome frame route ∅ :=
    know ∅ ((prayer_and_rehearsal i).2.2.2.1 _ _)
  rw [reads] at absent
  exact absent

end Episode

/-! ## A second measure of meaning, the exercise of a power to promise -/

namespace Promise

open DDF.MindAndLanguage.PragmaticsSpeechActsAndCovenant

variable {I A Exit : Type}

/-- Compare commitments with fixed wording. The target is an independently
defined register, including previously incurred obligations. -/
noncomputable def record (c : Occasion I A Exit) (a : A)
    (L : Multiset (Duty I A)) (undertake : Bool) : Multiset (Duty I A) :=
  if undertake then c.update (.commissive a) L
  else c.update (.assertive (.predicts c.speaker a) false) L

/-- Any determination of the new register from a complete arrangement
of facts forces a grounded change on at least one side. No monotonicity
of the effect is assumed here. -/
theorem either_side {F : Family Bool X P} (h : F.Grounded)
    (c : Occasion I A Exit) (a : A) (L : Multiset (Duty I A))
    (ok : c.Felicitous (.commissive a))
    (effect : Set X → Multiset (Duty I A))
    (realizes : ∀ b, effect (F.facts b) = record c a L b) :
    ∃ b x, x ∈ F.facts b \ F.facts (!b) ∧ TransGen F.order.prior F.source x := by
  obtain ⟨steady, change, _⟩ := c.promise_vs_forecast L a ok
  have ne : F.facts true ≠ F.facts false := by
    intro eq
    have same := (realizes true).symm.trans ((congrArg effect eq).trans (realizes false))
    exact change.ne (steady.symm.trans same.symm)
  by_cases sub : F.facts true ⊆ F.facts false
  · obtain ⟨x,hx,miss⟩ := Set.not_subset.mp (show ¬ F.facts false ⊆ F.facts true from
      fun rev => ne (Set.Subset.antisymm sub rev))
    exact ⟨false,x,⟨hx,miss⟩,F.rooted h hx miss⟩
  · obtain ⟨x,hx,miss⟩ := Set.not_subset.mp sub
    exact ⟨true,x,⟨hx,miss⟩,F.rooted h hx miss⟩

/-- A positive account of issuance specifically locates a contributing
exercise on the promise side. An earlier identical debt cannot mask it.
Only the first differences in the history of its constituents are traced. -/
theorem undertaking {F : Family Bool X P} (h : F.Grounded)
    {choices : Set X} (law : F.SettledOutside choices)
    (trace : ∃ T, Solves (F.contrast true false) T)
    (c : Occasion I A Exit) (a : A) (L : Multiset (Duty I A))
    (ok : c.Felicitous (.commissive a))
    (effect : Set X → Multiset (Duty I A)) (adds : Monotone effect)
    (realizes : ∀ b, effect (F.facts b) = record c a L b) :
    (∀ B, B ⊆ F.facts true → L < effect B →
      ∃ x ∈ B, x ∉ F.facts false ∧ TransGen F.order.prior F.source x) ∧
    ∃ r ∈ choices, r ∈ F.facts true \ F.facts false ∧
      TransGen F.order.prior F.source r ∧
      ∀ y, TransGen F.order.prior y r → y ∈ F.facts true → y ∈ F.facts false := by
  obtain ⟨steady, change, _⟩ := c.promise_vs_forecast L a ok
  have old : effect (F.facts false) = L := (realizes false).trans steady
  have new : L < effect (F.facts true) := by rw [realizes]; exact change
  have witness (B : Set X) (sub : B ⊆ F.facts true) (rise : L < effect B) :
      ∃ x ∈ B, x ∉ F.facts false ∧ TransGen F.order.prior F.source x := by
    obtain ⟨x,hx,no⟩ := Set.not_subset.mp (show ¬ B ⊆ F.facts false from
      fun all => rise.not_ge ((adds all).trans old.le))
    exact ⟨x,hx,no,F.rooted h (sub hx) no⟩
  obtain ⟨x,hx,no,_⟩ := witness _ Set.Subset.rfl new
  obtain ⟨r,site,diff,below,_,first⟩ := F.double_origin h law trace (x := x) ⟨hx,no⟩
  exact ⟨witness,r,site,diff,below,first⟩

end Promise

/-! ## Controls against circular explanations -/

namespace Controls

open DDF.MindAndLanguage.SemanticsReferenceAndTruth
open Episode

/-- Keep all represented carriers fixed and vary the unrepresented
convention. The same assertion has four distinct contents in DDF. -/
def carrierOnly : Family Use Site Unit where
  order := frame.order
  facts _ := frame.facts ∅
  source := frame.source

theorem missing_context :
    carrierOnly.Grounded ∧
    Function.Injective (fun u : Use => conveyed u.convention assertion) ∧
    ¬ ∃ B, carrierOnly.Basis (fun u => conveyed u.convention assertion) .literal B := by
  refine ⟨⟨fun _ => grounded.back ∅, fun _ => grounded.solvable ∅,
    fun _ => grounded.unique ∅⟩, four_distinct_intentions, ?_⟩
  rintro ⟨B,h⟩
  have eq : Use.ironic = Use.literal := four_distinct_intentions (h.2 .ironic h.1)
  contradiction

/-- If an act is identified only by a missing positive feature,
backward determination by the complete state does not provide a
positive basis for the absence. -/
theorem omission (i : Person) :
    (∀ s t, frame.facts s = frame.facts t → s = t) ∧
    ¬ ∃ B, frame.Basis (fun s => i ∉ s) ∅ B := by
  constructor
  · intro s t eq
    ext a
    exact Set.ext_iff.mp eq (Site.settles a)
  · rintro ⟨B,basis⟩
    have sub : frame.facts ∅ ⊆ frame.facts {i} := by
      intro x hx
      change occurs ∅ x at hx
      change occurs {i} x
      cases x <;> simp_all [occurs]
    have eq : (i ∉ ({i} : Selection)) = (i ∉ (∅ : Selection)) :=
      basis.2 {i} (basis.1.trans sub)
    simp at eq

/-- Both laws in the fidelity theorem do work. A constant result can
be neutral. A strictly increasing map can systematically transpose two
parties. Ordinary correlation with a changing output is inadequate. -/
theorem separate_hypotheses :
    (∃ f : Selection → Selection, Address.Neutral f ∧ f ≠ id) ∧
    (∃ f : Selection → Selection, StrictMono f ∧ f ≠ id) := by
  constructor
  · refine ⟨fun _ => Set.univ, fun _ _ _ _ _ _ => trivial, ?_⟩
    intro same
    have eq : (Set.univ : Selection) = ∅ := congrFun same ∅
    have bad : (0 : Person) ∈ (∅ : Selection) := eq ▸ Set.mem_univ (0 : Person)
    exact bad
  · let swap := Equiv.swap (0 : Person) 1
    let f : Selection → Selection := fun s => swap ⁻¹' s
    have mono : Monotone f := fun _ _ sub _ hx => sub hx
    refine ⟨f, fun s t lt => ⟨mono lt.le, ?_⟩, ?_⟩
    · intro reverse
      apply lt.not_ge
      intro a ha
      obtain ⟨x,rfl⟩ := swap.surjective a
      exact @reverse x ha
    · intro same
      have yes : (1 : Person) ∈ f {0} := by
        change swap 1 = 0
        exact Equiv.swap_apply_right _ _
      rw [same] at yes
      exact (by decide : (1 : Person) ≠ 0) yes

end Controls

/-! ## A distinguished addressee without symmetry between persons -/

namespace Reference

variable {A R : Type}

/-- The ordering of possible audiences is preserved and reflected. This
permits every renaming, including a complete swap of the intended parties.
Only two realized ranges, no address and the designated party alone, are
required to be available. Neither input is specified. -/
structure Control (f : Set A → Set A) (g : A) : Prop where
  compare : ∀ s t, f s ⊆ f t ↔ s ⊆ t
  silence : ∃ t, f t = ∅
  alone : ∃ t, f t = {g}

/-- A particular output must be controlled by some single input. We have
not yet established which input it is. -/
theorem unique_input {f : Set A → Set A} {g : A} (law : Control f g) :
    ∃! x, ∀ s, g ∈ f s ↔ x ∈ s := by
  obtain ⟨t, alone⟩ := law.alone
  obtain ⟨w, quiet⟩ := law.silence
  have off : f ∅ ⊆ (∅ : Set A) :=
    ((law.compare ∅ w).mpr (Set.empty_subset _)).trans quiet.subset
  have nonempty : t.Nonempty := by
    by_contra bad
    rw [Set.not_nonempty_iff_eq_empty.mp bad] at alone
    exact off (alone.symm.subset (Set.mem_singleton g))
  obtain ⟨x,hx⟩ := nonempty
  have small : f {x} ⊆ {g} :=
    ((law.compare _ _).mpr (Set.singleton_subset_iff.mpr hx)).trans alone.subset
  have yes : g ∈ f {x} := by
    by_contra bad
    have none : f {x} ⊆ f ∅ := fun i hi => (bad ((Set.mem_singleton_iff.mp (small hi)) ▸ hi)).elim
    exact (law.compare _ _).mp none (Set.mem_singleton x)
  have same (s : Set A) : g ∈ f s ↔ x ∈ s := by
    constructor
    · intro ok
      exact (law.compare _ _).mp (small.trans (Set.singleton_subset_iff.mpr ok))
        (Set.mem_singleton x)
    · exact fun ok => (law.compare _ _).mpr (Set.singleton_subset_iff.mpr ok) yes
  exact ⟨x,same,fun y other => Set.mem_singleton_iff.mp ((other {x}).mp yes)⟩

/-- Calibration is exact. Even knowing the full outcomes on the test
family is insufficient if one other party has the same test memberships. -/
theorem calibration_iff (test : Set (Set A)) (g : A) :
    (∀ f : Set A → Set A, Control f g → (∀ s ∈ test, f s = s) →
      ∀ s, g ∈ f s ↔ g ∈ s) ↔
    ∀ x, (∀ s ∈ test, x ∈ s ↔ g ∈ s) → x = g := by
  classical
  constructor
  · intro forces x profile
    let swap := Equiv.swap g x
    let f (s : Set A) := swap ⁻¹' s
    have law : Control f g := by
      constructor
      · intro s t
        constructor
        · intro le a ha
          obtain ⟨i,rfl⟩ := swap.surjective a
          exact @le i ha
        · exact fun sub _ hi => sub hi
      · exact ⟨∅,rfl⟩
      · refine ⟨{swap g}, ?_⟩
        ext i
        exact swap.injective.eq_iff
    have ok : ∀ s ∈ test, f s = s := by
      intro s hs
      ext i
      change Equiv.swap g x i ∈ s ↔ i ∈ s
      by_cases left : i = g
      · rw [left, Equiv.swap_apply_left]
        exact profile _ hs
      by_cases right : i = x
      · rw [right, Equiv.swap_apply_right]
        exact (profile _ hs).symm
      rw [Equiv.swap_apply_of_ne_of_ne left right]
    have known := (forces f law ok {g}).mpr (Set.mem_singleton g)
    change Equiv.swap g x g = g at known
    rwa [Equiv.swap_apply_left] at known
  · intro distinguish f law ok
    obtain ⟨x, driven, _⟩ := unique_input law
    have eq := distinguish x fun s hs => (driven s).symm.trans (by rw [ok s hs])
    subst x
    exact driven

/-- Each other party appears in at least one independently known
non-address to g. No observation of a successful address to g is needed. -/
theorem exclusions {f : Set A → Set A} {g : A} (law : Control f g)
    (others : ∀ x, x ≠ g → ∃ s, x ∈ s ∧ g ∉ s ∧ g ∉ f s) :
    ∀ s, g ∈ f s ↔ g ∈ s := by
  obtain ⟨x, driven, _⟩ := unique_input law
  have eq : x = g := by
    by_contra ne
    obtain ⟨s, hit, _, no⟩ := others x ne
    exact no ((driven s).mpr hit)
  subst x
  exact driven

/-- The result for a particular addressee leaves all other identities
potentially unsettled. No universal knowledge or forced choice appears. -/
theorem directed {F : Family (Set A) X P} {D : Roles.Routing R A X}
    {choices : Set X} {g : A}
    (ground : F.Grounded) (law : F.SettledOutside choices)
    (control : Control (Roles.outcome F D) g)
    (others : ∀ x, x ≠ g → ∃ s, x ∈ s ∧ g ∉ s ∧ g ∉ Roles.outcome F D s)
    {s t : Set A} (trace : ∃ T, Solves (F.contrast s t) T)
    (chosen : g ∈ s) (other : g ∉ t) :
    (∀ u, g ∈ Roles.outcome F D u ↔ g ∈ u) ∧
    ∃ r, g ∈ D.resolves r ∧ D.token r ∈ F.facts s ∧
      (∀ v, g ∉ v → D.token r ∉ F.facts v) ∧
      TransGen F.order.prior F.source (D.token r) ∧
      ∃ c ∈ choices, c ∈ F.facts s \ F.facts t ∧
        TransGen F.order.prior F.source c ∧ ReflTransGen F.order.prior c (D.token r) ∧
        ∀ y, TransGen F.order.prior y c → y ∈ F.facts s → y ∈ F.facts t := by
  have aligned := exclusions control others
  exact ⟨aligned, Roles.target_direction (D := D) ground law aligned trace chosen other⟩

end Reference

/-! ## The addressee identified by a description, with no proper name -/

namespace Invocation

/-- The description "an ultimate ground of this speaker" uses only
presence and explanatory priority. No field names the answer. -/
def referents (F : Family W X P) (w : W) (speaker : X) : Set X :=
  {g | g ∈ F.facts w ∧ (∀ x, ¬ F.order.prior x g) ∧
    TransGen F.order.prior g speaker}

/-- The speaker exercises a second-person use of this description.
Rehearsing or quoting it need not exercise that role. -/
def addressed (F : Family W X P) (w : W) (speaker useToken : X) : Set X :=
  {g | useToken ∈ F.facts w ∧ g ∈ referents F w speaker}

/-- For a dependent speaker, solvability gives nonempty reference even
before imposing global uniqueness. -/
theorem has_referent {F : Family W X P} {w : W} {speaker : X}
    (back : ∀ {x y}, F.order.prior x y → y ∈ F.facts w → x ∈ F.facts w)
    (sol : ∃ T, Solves (F.atWorld w) T)
    (present : speaker ∈ F.facts w) (dependent : ∃ x, F.order.prior x speaker) :
    (referents F w speaker).Nonempty := by
  obtain ⟨T,eq⟩ := sol
  rw [identifies (F.atWorld w) back eq] at eq
  obtain ⟨g, path, root⟩ := (aseity_solves_iff _).mp eq speaker present dependent
  exact ⟨g,root.1,root.2,path⟩

theorem identifies_source {F : Family W X P} (ground : F.Grounded)
    {w : W} {speaker : X} (present : speaker ∈ F.facts w)
    (dependent : ∃ x, F.order.prior x speaker) :
    referents F w speaker = {F.source} := by
  obtain ⟨g,h⟩ := has_referent (F := F) (w := w) (ground.back w)
    (ground.solvable w) present dependent
  have unique (x) (he : x ∈ referents F w speaker) : x = F.source :=
    (ground.unique w x).mp ⟨he.1,he.2.1⟩
  exact Set.Subset.antisymm unique (Set.singleton_subset_iff.mpr ((unique g h) ▸ h))

/-- An ultimate ground of the speaker is also a ground of the concrete
exercise issuing from the speaker. Being addressed creates no reverse
grounding edge, even on orders that are not well founded. -/
theorem directed_dependence {F : Family W X P} {w : W} {speaker useToken g : X}
    (expression : TransGen F.order.prior speaker useToken)
    (called : g ∈ addressed F w speaker useToken) :
    TransGen F.order.prior g useToken ∧ ¬ TransGen F.order.prior useToken g := by
  refine ⟨called.2.2.2.trans expression, fun path => ?_⟩
  obtain ⟨x, _, last⟩ := TransGen.tail'_iff.mp path
  exact called.2.2.1 x last

/-- The same unchosen referent is available in both histories. A positive
exercise picks it up in just one. The first contrast lies on the creature's
side of the comparison, assuming all other positions are locally settled. -/
theorem prayer {F : Family W X P} {choices : Set X} {u v : W} {speaker token : X}
    (ground : F.Grounded) (law : F.SettledOutside choices)
    (trace : ∃ T, Solves (F.contrast u v) T)
    (existsBoth : speaker ∈ F.facts u ∩ F.facts v)
    (dependent : ∃ x, F.order.prior x speaker)
    (expression : TransGen F.order.prior speaker token)
    (exercise : token ∈ F.facts u \ F.facts v) :
    referents F u speaker = referents F v speaker ∧
    addressed F u speaker token = {F.source} ∧ addressed F v speaker token = ∅ ∧
    TransGen F.order.prior F.source token ∧ ¬ TransGen F.order.prior token F.source ∧
    ∃ c ∈ choices, c ∈ F.facts u \ F.facts v ∧ TransGen F.order.prior F.source c ∧
      ReflTransGen F.order.prior c token ∧
      ∀ y, TransGen F.order.prior y c → y ∈ F.facts u → y ∈ F.facts v := by
  have first := identifies_source ground existsBoth.1 dependent
  have second := identifies_source ground existsBoth.2 dependent
  have yes : addressed F u speaker token = {F.source} := by
    ext x
    simp only [addressed, Set.mem_ofPred_eq, exercise.1, true_and, first]
  have no : addressed F v speaker token = ∅ := by
    ext x
    simp [addressed, exercise.2]
  have dep := directed_dependence expression (show F.source ∈ addressed F u speaker token from
    yes.symm ▸ Set.mem_singleton F.source)
  exact ⟨first.trans second.symm,yes,no,dep.1,dep.2,F.double_origin ground law trace exercise⟩

open Episode
open Episode.Site
open DDF.FrontierDiscovery.AgencyAuthorshipHardeningAndGrace
  (Mechanism Menu action authored intervention_separation)

/-- Read a single slot as a mode of use. Its referent is supplied by the
grounding order above, independently of the slot's numerical label. -/
def result (slot : Person) (m : Mechanism) (k : Menu) : Set Site :=
  addressed frame (Agency.select slot m k) speaker (invokes slot)

theorem result_iff (slot : Person) (m : Mechanism) (k : Menu) :
    source ∈ result slot m k ↔ action m k = true := by
  have fixed : source ∈ referents frame (Agency.select slot m k) speaker := by
    rw [identifies_source (w := Agency.select slot m k) (speaker := speaker)
      grounded trivial ⟨source,rfl⟩]; exact rfl
  change (slot ∈ Agency.select slot m k ∧ source ∈ referents frame _ speaker) ↔ _
  rw [and_iff_left fixed]
  cases h : action m k <;> simp [Agency.select,h]

/-- Exact authorship test for this descriptive address, under fixed
external and proxy controls. Also exhibit both episodes with fixed words. -/
theorem speaker_control (slot : Person) (m : Mechanism) :
    ((∀ e p, source ∈ result slot m ⟨true,e,p⟩ ∧
       source ∉ result slot m ⟨false,e,p⟩) ↔ authored m) ∧
    (words ∈ frame.facts {slot} ∩ frame.facts ∅) ∧
    addressed frame {slot} speaker (invokes slot) = {source} ∧
    addressed frame ∅ speaker (invokes slot) = ∅ ∧
    TransGen frame.order.prior source (invokes slot) ∧
    ¬ TransGen frame.order.prior (invokes slot) source ∧
    (settles slot ∈ choices ∧ settles slot ∈ frame.facts {slot} \ frame.facts ∅ ∧
      ∀ x, frame.order.prior x (settles slot) →
        (x ∈ frame.facts {slot} ↔ x ∈ frame.facts ∅)) := by
  have demo := prayer (F := frame) (u := {slot}) (v := ∅)
    (speaker := speaker) (token := invokes slot)
    grounded local_law (frame.contrast_of_wf wf _ _) ⟨trivial,trivial⟩
    ⟨source,rfl⟩ (.tail (.single (show frame.order.prior speaker (settles slot) from rfl)) rfl)
    ⟨rfl, Set.notMem_empty slot⟩
  refine ⟨?_, ⟨trivial,trivial⟩,demo.2.1,demo.2.2.1,demo.2.2.2.1,demo.2.2.2.2.1,
    ⟨slot,rfl⟩,⟨rfl, Set.notMem_empty slot⟩,?_⟩
  · rw [intervention_separation.2.1 m]
    cases m <;> simp [result_iff,action]
  · intro x edge
    have eq : speaker = x := Option.some.inj edge
    subst x
    exact Iff.rfl

end Invocation

/-!
## First differences and the removal of evidence

Compare u with v. Keep their common facts and an arbitrary selection of
the first positive differences. The original order and its source survive.
These are structural models. Other laws can prohibit such experiments.
-/

namespace Family

variable (F : Family W X P) (u v : W)

def first : Set X := {x | PresentMinimum (F.contrast u v) x}

def base : Set X := F.facts u ∩ F.facts v

def stage (s : Set X) : Set X := F.base u v ∪ (F.first u v ∩ s)

def trials : Family (Set X) X P := ⟨F.order, F.stage u v, F.source⟩

theorem first_change {x : X} (hx : x ∈ F.first u v) :
    x ∈ F.facts u ∧ x ∉ F.facts v := hx.1

theorem first_disjoint : Disjoint (F.base u v) (F.first u v) :=
  Set.disjoint_left.mpr fun _ common start => start.1.2 common.2

/-- All the prior grounds of a first positive difference are common. -/
theorem prior_common (h : F.Grounded) {c x : X} (start : c ∈ F.first u v)
    (path : TransGen F.order.prior x c) : x ∈ F.base u v := by
  have backwards : ∀ {a b : X}, TransGen F.order.prior a b →
      b ∈ F.facts u → a ∈ F.facts u := by
    intro a b e
    induction e with
    | single step => exact h.back u step
    | tail _ step ih => exact fun found => ih (h.back u step found)
  have here := backwards path start.1.1
  exact ⟨here,by
    by_contra no
    exact start.2 x path ⟨here,no⟩⟩

theorem first_never_upstream {c d : X} (hc : c ∈ F.first u v) (hd : d ∈ F.first u v) :
    ¬ TransGen F.order.prior c d := fun path => hd.2 c path hc.1

theorem first_at_choices {choices : Set X} (h : F.Grounded)
    (law : F.SettledOutside choices) : F.first u v ⊆ choices := by
  intro c first
  by_contra no
  apply first.1.2
  apply (law u v c no ?_).mp first.1.1
  intro y edge
  have yes := F.prior_common u v h first (.single edge)
  exact iff_of_true yes.1 yes.2

theorem stage_sub (s : Set X) : F.stage u v s ⊆ F.facts u := by
  rintro x (h | h)
  · exact h.1
  · exact h.1.1.1

theorem stage_mem (s : Set X) {x : X} (hx : x ∈ F.first u v) :
    x ∈ F.stage u v s ↔ x ∈ s := by
  refine ⟨?_, fun yes => .inr ⟨hx,yes⟩⟩
  rintro (comm | hit)
  · exact (hx.1.2 comm.2).elim
  · exact hit.2

/-- The aseity equation on the first differences admits every subfamily.
No assumption about independence in the original set W of worlds is needed. -/
theorem trials_grounded (h : F.Grounded) : (F.trials u v).Grounded := by
  have back (s : Set X) {a b : X} (edge : F.order.prior a b)
      (here : b ∈ F.stage u v s) : a ∈ F.stage u v s := by
    apply Or.inl
    rcases here with comm | hit
    · exact ⟨h.back u edge comm.1,h.back v edge comm.2⟩
    · exact F.prior_common u v h hit.1 (.single edge)
  have root (s : Set X) : Aseity ((F.trials u v).atWorld s) F.source := by
    have ru := (h.unique u F.source).mpr rfl
    have rv := (h.unique v F.source).mpr rfl
    exact ⟨.inl ⟨ru.1,rv.1⟩,ru.2⟩
  refine ⟨fun s => back s, ?_, ?_⟩
  · intro s
    refine ⟨_, (aseity_solves_iff _).mpr ?_⟩
    intro x on hasPrior
    obtain ⟨T,sol⟩ := h.solvable u
    rw [identifies (F.atWorld u) (h.back u) sol] at sol
    obtain ⟨g,path,hg⟩ := (aseity_solves_iff _).mp sol x (F.stage_sub u v s on) hasPrior
    refine ⟨F.source, ?_, root s⟩
    rwa [← (h.unique u g).mp hg]
  · intro s x
    exact ⟨fun hx => (h.unique u x).mp ⟨F.stage_sub u v s hx.1,hx.2⟩,
      fun eq => eq.symm ▸ root s⟩

theorem trials_settled : (F.trials u v).SettledOutside (F.first u v) := by
  intro s t x fixed _
  change x ∈ F.stage u v s ↔ x ∈ F.stage u v t
  simp [stage,fixed]

/-- If the original difference equation has a solution, every change
removed at the all-on stage is a strict consequence of a first change. -/
theorem removed_downstream (trace : ∃ T, Solves (F.contrast u v) T)
    {x : X} (lost : x ∈ F.facts u \ F.stage u v Set.univ) :
    ∃ c ∈ F.first u v, TransGen F.order.prior c x := by
  have no : x ∉ F.facts v := fun hv => lost.2 (.inl ⟨lost.1,hv⟩)
  obtain ⟨c, start, path⟩ := (solvable_iff _).mp trace x ⟨lost.1,no⟩
  refine ⟨c,start,?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp path with same | strict
  · subst c
    exact (lost.2 (.inr ⟨start,trivial⟩)).elim
  · exact strict

/-- A changed exercise cannot be read off its strict predecessors. -/
theorem no_earlier_rule (h : F.Grounded) {c : X} (start : c ∈ F.first u v) :
    ¬ ∃ rule : Set X → Prop, ∀ w,
      rule {x | TransGen F.order.prior x c ∧ x ∈ F.facts w} ↔ c ∈ F.facts w := by
  rintro ⟨rule, right⟩
  have same : {x | TransGen F.order.prior x c ∧ x ∈ F.facts u} =
      {x | TransGen F.order.prior x c ∧ x ∈ F.facts v} := by
    ext x
    exact ⟨fun hx => ⟨hx.1,(F.prior_common u v h start hx.1).2⟩,
      fun hx => ⟨hx.1,(F.prior_common u v h start hx.1).1⟩⟩
  have yes := (right u).mpr start.1.1
  rw [same] at yes
  exact start.1.2 ((right v).mp yes)

end Family

/-! ## How much access can a single non-epistemic task require? -/

namespace Immediacy

open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open scoped Classical

variable {L : Type}

/-- D is the set of parties whose free assent is required to turn the
gift into a partnership. The same alternatives are open in every trial.
Silent here means that the joint invitation is absent. -/
noncomputable def invitation (D S : Set X) : Petition :=
  if D ⊆ S then .free else .silent

/-- A personal choice of concrete reply using the available basic
presentations. The decision function may use arbitrary inference. -/
def CanRespond (v : Valuation) (prior : Bool) (D : Set X) (view : Set X → Set L) : Prop :=
  ∃ plan : Set L → Reply, ∀ S,
    v.OptimalWithAuthorization prior (invitation D S) (plan (view S))

/-- The test for a single basic presentation, prior to any reasoning.
A matching label need not yet be understood by the subject. -/
def Specific (view : Set X → Set L) (x : X) : Prop :=
  ∃ l, ∀ S, l ∈ view S ↔ x ∈ S

/-- Pooling the presentations of two groups introduces no primitive
feature of the conjunction. Derived conclusions may still be holistic. -/
def Pools (view : Set X → Set L) : Prop :=
  ∀ S T, view (S ∪ T) = view S ∪ view T

theorem Pools.mono {view : Set X → Set L} (p : Pools view) : Monotone view := by
  intro S T sub
  have eq := p S T
  rw [Set.union_eq_right.mpr sub] at eq
  exact fun x hx => (show view S ∪ view T ⊆ view T from eq.symm.subset) (.inl hx)

theorem task_iff (v : Valuation) (range : v.InRange) (D : Set X)
    (view : Set X → Set L) :
    CanRespond v false D view ↔ ∀ S T, view S = view T → D ⊆ S → D ⊆ T := by
  constructor
  · rintro ⟨plan, good⟩ S T same full
    by_contra missing
    have yes := (optimal_iff_responsive range _ _).mp (good S)
    have no := (optimal_iff_responsive range _ _).mp (good T)
    rw [same] at yes
    simpa [invitation,full,missing,responsive] using yes.symm.trans no
  · intro separates
    let ok := fun o => ∃ S, view S = o ∧ D ⊆ S
    refine ⟨fun o => if ok o then .grant else .withhold, fun S => ?_⟩
    apply (optimal_iff_responsive range _ _).mpr
    have yes : ok (view S) ↔ D ⊆ S :=
      ⟨fun ⟨T,same,ht⟩ => separates _ _ same ht, fun h => ⟨S,rfl,h⟩⟩
    by_cases full : D ⊆ S <;> simp [invitation,yes,full,responsive]

/-- A single bit of decision can force one primitive distinction per
actor, even for infinitely many actors. For necessity it suffices to
compare all assents with the omission of each actor separately. -/
theorem one_decision {v : Valuation} (range : v.InRange) (D : Set X)
    {view : Set X → Set L} (pool : Pools view) :
    CanRespond v false D view ↔ ∀ x ∈ D, Specific view x := by
  rw [task_iff v range]
  constructor
  · intro separates x required
    let rest := ({x}ᶜ : Set X)
    have diff : ¬ view Set.univ ⊆ view rest := by
      intro sub
      have eq := Set.Subset.antisymm sub (pool.mono (Set.subset_univ _))
      exact separates _ _ eq (Set.subset_univ D) required rfl
    obtain ⟨l,all,no⟩ := Set.not_subset.mp diff
    have union : Set.univ = ({x} : Set X) ∪ rest := by simp [rest]
    rw [union, pool _ _] at all
    have atom : l ∈ view {x} := (show l ∈ view {x} ∨ l ∈ view rest from all).resolve_right no
    refine ⟨l,fun S => ⟨fun found => ?_,fun here => pool.mono
      (Set.singleton_subset_iff.mpr here) atom⟩⟩
    by_contra absent
    have sub : S ⊆ rest := fun y hy eq => absent ((Set.mem_singleton_iff.mp eq) ▸ hy)
    exact no (pool.mono sub found)
  · intro each S T same full x req
    obtain ⟨l,read⟩ := each x req
    exact (read T).mp (same ▸ (read S).mpr (full req))

/-- Both strict margins and the absence of standing authority matter.
Outside this range a single constant answer is already optimal. -/
theorem uninformative (v : Valuation) (prior : Bool)
    (weak : prior = true ∨ ¬ v.InRange) :
    ∃ r, ∀ p, v.OptimalWithAuthorization prior p r := by
  by_cases range : v.InRange
  · have yes := weak.resolve_right (fun h => h range)
    subst prior
    exact ⟨.grant,fun p => (optimal_with_authorization_iff range true p _).mpr rfl⟩
  · unfold Valuation.InRange at range
    by_cases small : v.benefit ≤ -(v.partnership : ℤ)
    · refine ⟨.withhold, ?_⟩
      intro p r
      cases prior <;> cases p <;> cases r <;>
        simp [Valuation.goodValue,outcomeWithAuthorization] <;> omega
    · refine ⟨.grant, ?_⟩
      intro p r
      cases prior <;> cases p <;> cases r <;>
        simp [Valuation.goodValue,outcomeWithAuthorization] <;> omega

theorem full_price (v : Valuation) (prior : Bool) (D : Set X)
    {view : Set X → Set L} (pool : Pools view) :
    CanRespond v prior D view ↔
      prior = true ∨ ¬ v.InRange ∨ ∀ x ∈ D, Specific view x := by
  by_cases weak : prior = true ∨ ¬ v.InRange
  · obtain ⟨r,good⟩ := uninformative v prior weak
    exact iff_of_true ⟨fun _ => r, fun _ => good _⟩ (weak.imp_right Or.inl)
  push Not at weak
  have no : prior = false := Bool.eq_false_iff.mpr weak.1
  rw [no]
  simpa only [Bool.false_eq_true, false_or, weak.2, not_true] using one_decision weak.2 D pool

/-- A full occurrence combined with each single omission is all that is
required. This formulation allows some joint choices to be impossible. -/
theorem single_omissions {v : Valuation} (range : v.InRange) {D : Set X}
    {view : Set X → Set L} (pool : Pools view)
    (plan : Set L → Reply)
    (all : v.Optimal .free (plan (view Set.univ)))
    (miss : ∀ x ∈ D, v.Optimal .silent (plan (view {x}ᶜ))) :
    ∀ x ∈ D, Specific view x := by
  apply (one_decision range D pool).mp
  rw [task_iff v range]
  intro S T eq full x req
  by_contra absent
  have sub : T ⊆ ({x}ᶜ : Set X) := fun y hy e => absent ((Set.mem_singleton_iff.mp e) ▸ hy)
  have atom : view {x} ⊆ view T := (pool.mono (Set.singleton_subset_iff.mpr
    (full req))).trans eq.subset
  have same : view Set.univ = view {x}ᶜ := by
    rw [← Set.union_compl_self ({x} : Set X), pool _ _]
    exact Set.union_eq_right.mpr (atom.trans (pool.mono sub))
  have yes := (optimal_iff_responsive range _ _).mp all
  have no := (optimal_iff_responsive range _ _).mp (miss x req)
  rw [same] at yes
  exact Reply.noConfusion (yes.symm.trans no)

end Immediacy

/-! ## What the decision implies when the objects of awareness are specified -/

namespace Immediacy
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

variable {L : Type} (F : Family W X P) (u v : W)

/-- A basic object is an actual token under the relevant description.
Reports, if available, are tokens of their own. This is a model of
acquaintance. A signal coextensive with a token need not be that token. -/
def presented (access facts : Set X) : Set X := facts ∩ access

def direct (access : Set X) (x : X) : Prop := x ∈ presented access (F.facts u)

theorem stage_pool {view : Set X → Set L} (pool : Pools view) :
    Pools (view ∘ F.stage u v) := by
  intro S T
  have eq : F.stage u v (S ∪ T) = F.stage u v S ∪ F.stage u v T := by
    ext x
    simp only [Family.stage,Set.mem_union,Set.mem_inter_iff]
    tauto
  exact (congrArg view eq).trans (pool _ _)

theorem presented_pool (access : Set X) : Pools (presented access) := by
  intro S T
  ext x
  simp only [presented,Set.mem_inter_iff,Set.mem_union]
  tauto

/-- A basic distinction for x cannot be furnished by an independent
background object or by a different first occurrence. -/
theorem direct_iff (access : Set X) {x : X} (start : x ∈ F.first u v) :
    Specific (presented access ∘ F.stage u v) x ↔ direct F u access x := by
  constructor
  · rintro ⟨y,read⟩
    have here : y ∈ F.stage u v {x} ∩ access := (read {x}).mpr rfl
    rcases here.1 with common | changed
    · have bad : x ∈ (∅ : Set X) :=
        (read ∅).mp (show y ∈ F.stage u v ∅ ∩ access from ⟨.inl common,here.2⟩)
      exact bad.elim
    · have eq := Set.mem_singleton_iff.mp changed.2
      exact ⟨start.1.1, eq ▸ here.2⟩
  · intro hit
    refine ⟨x, fun S => ?_⟩
    exact (and_iff_left hit.2).trans (F.stage_mem u v S start)

/-- The reply is constrained only by the value of partnership and the
cost of imposition. This equivalence quantifies over possible personal
policies, not knowledge of all true propositions. -/
theorem access_iff {val : Valuation} (range : val.InRange) (access : Set X) :
    CanRespond val false (F.first u v) (presented access ∘ F.stage u v) ↔
      ∀ x ∈ F.first u v, direct F u access x := by
  rw [one_decision range _ (stage_pool _ _ _ (presented_pool _))]
  exact forall_congr' fun x => forall_congr' fun start => direct_iff F u v access start

/-- The price for a universal statement is coverage of every free
contrast by a test. A single decision about a single group cannot do it. -/
theorem universal_iff {val : Valuation} (range : val.InRange) (access : Set X) :
    (∀ a b, CanRespond val false (F.first a b) (presented access ∘ F.stage a b)) ↔
      ∀ a x, (∃ b, x ∈ F.first a b) → direct F a access x := by
  constructor
  · rintro all a x ⟨b,h⟩
    exact (access_iff F a b range access).mp (all a b) x h
  · exact fun all a b => (access_iff F a b range access).mpr fun x h => all a x ⟨b,h⟩

/-- Applying the two origins theorem locates a directly presented free
origin above each positive change. The mediated effects can remain unseen. -/
theorem first_acquaintance {val : Valuation} (range : val.InRange)
    (ground : F.Grounded) {choices : Set X} (law : F.SettledOutside choices)
    (trace : ∃ T, Solves (F.contrast u v) T)
    {access : Set X}
    (skill : CanRespond val false (F.first u v) (presented access ∘ F.stage u v))
    {y : X} (changed : y ∈ F.facts u \ F.facts v) :
    ∃ x ∈ choices, direct F u access x ∧ x ∉ F.facts v ∧
      TransGen F.order.prior F.source x ∧ ReflTransGen F.order.prior x y ∧
      ¬ ∃ rule : Set X → Prop, ∀ w,
        rule {z | TransGen F.order.prior z x ∧ z ∈ F.facts w} ↔ x ∈ F.facts w := by
  obtain ⟨x,first,path⟩ := (solvable_iff _).mp trace y changed
  exact ⟨x,F.first_at_choices u v ground law first,
    (access_iff F u v range access).mp skill x first, first.1.2,
    F.rooted ground first.1.1 first.1.2,path,F.no_earlier_rule u v ground first⟩

end Immediacy

/-! ## Sharp cost of a missing distinction, even with randomized replies -/

namespace Immediacy.Cost

open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open scoped Classical

variable {L : Type}

/-- The losses are the strict utility gaps between the right and wrong
replies. Only the response is randomized. The available basis is fixed. -/
noncomputable def imposition (v : Valuation) : ℝ := (v.intrusion : ℝ) - v.benefit
noncomputable def refusal (v : Valuation) : ℝ := (v.benefit : ℝ) + v.partnership

theorem margins {v : Valuation} (h : v.InRange) :
    0 < imposition v ∧ 0 < refusal v := by
  obtain ⟨low,high⟩ := h
  unfold imposition refusal
  constructor
  · exact sub_pos.mpr (by exact_mod_cast high)
  · have lo : -(v.partnership : ℝ) < v.benefit := by exact_mod_cast low
    linarith

noncomputable def price (v : Valuation) : ℝ :=
  imposition v * refusal v / (imposition v + refusal v)

noncomputable def mix (v : Valuation) : ℝ :=
  refusal v / (imposition v + refusal v)

noncomputable def loss (v : Valuation) (D S : Set X) (p : ℝ) : ℝ :=
  if D ⊆ S then refusal v * (1 - p) else imposition v * p

def Budget (v : Valuation) (D : Set X) (view : Set X → Set L) (b : ℝ) : Prop :=
  ∃ plan : Set L → ℝ, ∀ S, plan (view S) ∈ Set.Icc (0 : ℝ) 1 ∧
    loss v D S (plan (view S)) ≤ b

theorem equalize {v : Valuation} (h : v.InRange) :
    mix v ∈ Set.Icc (0 : ℝ) 1 ∧ imposition v * mix v = price v ∧
      refusal v * (1 - mix v) = price v := by
  obtain ⟨i,r⟩ := margins h
  have pos := add_pos i r
  unfold mix price
  refine ⟨⟨(div_pos r pos).le,(div_le_one pos).mpr (by linarith)⟩,?_,?_⟩
  · rw [← mul_div_assoc]
  · field_simp
    ring

theorem bound {v : Valuation} (h : v.InRange) {p b : ℝ}
    (yes : refusal v * (1-p) ≤ b) (no : imposition v * p ≤ b) :
    price v ≤ b := by
  obtain ⟨i,r⟩ := margins h
  apply (div_le_iff₀ (add_pos i r)).mpr
  linarith only [mul_le_mul_of_nonneg_left yes i.le, mul_le_mul_of_nonneg_left no r.le]

/-- Without any pooling law, the worst-case optimum is either zero or
the constant mixture. The one hidden pair suffices for the lower bound. -/
theorem exact_budget {v : Valuation} (h : v.InRange)
    (D : Set X) (view : Set X → Set L) {b : ℝ} (nonneg : 0 ≤ b) :
    Budget v D view b ↔ CanRespond v false D view ∨ price v ≤ b := by
  constructor
  · rintro ⟨plan, good⟩
    by_cases right : CanRespond v false D view
    · exact Or.inl right
    rw [task_iff v h] at right
    push Not at right
    obtain ⟨S,T,same,all,part⟩ := right
    have yes := (good S).2
    have no := (good T).2
    simp only [loss,all,↓reduceIte,same] at yes
    simp only [loss,part,↓reduceIte] at no
    exact Or.inr (bound h yes no)
  · rintro (⟨plan,good⟩ | high)
    · refine ⟨fun labels => if plan labels = .grant then 1 else 0,fun S => ?_⟩
      have answer := (optimal_iff_responsive h _ _).mp (good S)
      by_cases all : D ⊆ S <;>
        simp [answer,invitation,responsive,loss,all,nonneg]
    · obtain ⟨valid,left,right⟩ := equalize h
      refine ⟨fun _ => mix v, fun S => ⟨valid,?_⟩⟩
      unfold loss
      split
      · exact right.le.trans high
      · exact left.le.trans high

/-- Any strict improvement over the constant mixture forces direct
individual access on these trials. Perfect performance is unnecessary. -/
theorem better_than_mix {v : Valuation} (h : v.InRange)
    (F : Family W X P) (u w : W) (access : Set X) {b : ℝ}
    (nonneg : 0 ≤ b) (better : b < price v) :
    Budget v (F.first u w) (presented access ∘ F.stage u w) b ↔
      ∀ x ∈ F.first u w, direct F u access x := by
  rw [exact_budget h _ _ nonneg, or_iff_left better.not_ge, access_iff F u w h]

end Immediacy.Cost

/-! ## Controls for inference, joint information and delegated action -/

namespace Immediacy

open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open DDF.Foundations.ModalAndOntology (KripkeFrame)

/-- The only basic content is that all have assented. -/
def collective (s : Set Bool) : Set Unit := {z | z = () ∧ Set.univ ⊆ s}

theorem holistic {v : Valuation} (range : v.InRange) :
    CanRespond v false Set.univ collective ∧
    (∀ i, ¬ Specific collective i) ∧ ¬ Pools collective := by
  have skilled : CanRespond v false Set.univ collective := by
    rw [task_iff v range]
    intro S T same full
    have yes : () ∈ collective S := ⟨rfl,full⟩
    rw [same] at yes
    exact yes.2
  have misses (i : Bool) : ¬ Specific collective i := by
    rintro ⟨k,reads⟩
    have impossible : (!i) ∈ ({i} : Set Bool) :=
      ((reads {i}).mpr rfl).2 (Set.mem_univ _)
    cases i <;> contradiction
  exact ⟨skilled,misses,fun pool =>
    misses true ((one_decision range _ pool).mp skilled true trivial)⟩

/-- An external conditional can do the selecting. An evaluator who sees
the final reply would wrongly attribute the discrimination to the issuer. -/
theorem delegated {v : Valuation} (range : v.InRange) :
    (∃ instruction : Unit → Petition → Reply,
      ∀ p, v.Optimal p (instruction () p)) ∧
    ¬ CanRespond v false (Set.univ : Set Bool) (fun _ => (∅ : Set Unit)) := by
  refine ⟨⟨fun _ => responsive,fun p => (optimal_iff_responsive range p _).mpr rfl⟩,?_⟩
  rw [task_iff v range]
  intro separates
  exact separates Set.univ ∅ rfl Set.Subset.rfl (Set.mem_univ true)

/-- A pair of possible decisions with no single-person omissions need
not identify either member of a group. -/
theorem coupled {v : Valuation} (range : v.InRange) :
    ∃ read : Set Bool → Set Unit, Pools read ∧ (∀ x, ¬ Specific read x) ∧
      ∃ plan : Set Unit → Reply, ∀ s, s = ∅ ∨ s = Set.univ →
        v.Optimal (invitation Set.univ s) (plan (read s)) := by
  classical
  let read : Set Bool → Set Unit := fun S => {_z : Unit | S.Nonempty}
  refine ⟨read,?_,?_,fun obs => if () ∈ obs then .grant else .withhold,?_⟩
  · intro S T
    ext k
    change (S ∪ T).Nonempty ↔ S.Nonempty ∨ T.Nonempty
    constructor
    · rintro ⟨x,hx | hx⟩
      · exact .inl ⟨x,hx⟩
      · exact .inr ⟨x,hx⟩
    · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
      · exact ⟨x,.inl hx⟩
      · exact ⟨x,.inr hx⟩
  · rintro x ⟨l,yes⟩
    have other : l ∈ read {!x} := ⟨!x,rfl⟩
    have bad := (yes _).mp other
    cases x <;> contradiction
  · rintro s (rfl|rfl) <;> apply (optimal_iff_responsive range _ _).mpr
    · have no : () ∉ read ∅ := by rintro ⟨x,hx⟩; exact hx
      have miss : ¬ (Set.univ : Set Bool) ⊆ ∅ := fun le => le (Set.mem_univ true)
      simp only [no,invitation,miss,↓reduceIte,responsive]
    · have hit : () ∈ read Set.univ := ⟨true,trivial⟩
      have all : (Set.univ : Set Bool) ⊆ Set.univ := Set.Subset.rfl
      simp only [hit,invitation,all,↓reduceIte,responsive]

end Immediacy

namespace Episode

open Immediacy
open Site
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

/-- The only basic contacts are with the subsequent invocations. -/
def later : Set Site := {x | ∃ i, x = invokes i}

def byContact (access : Set Site) : KripkeFrame Selection :=
  ⟨fun s t => presented access (frame.facts s) = presented access (frame.facts t)⟩

theorem final_record (s : Selection) :
    (∀ Q : Set Selection, s ∈ (byContact later).box Q ↔ s ∈ Q) ∧
    ∀ i, ¬ direct frame s later (settles i) := by
  refine ⟨fun Q => ⟨fun known => known s rfl, fun truth t eq => ?_⟩,?_⟩
  · have same : s = t := by
      ext i
      have hit : invokes i ∈ later := ⟨i,rfl⟩
      have same := Set.ext_iff.mp (show presented later (frame.facts s) =
        presented later (frame.facts t) from eq) (invokes i)
      change (i ∈ s ∧ invokes i ∈ later) ↔ (i ∈ t ∧ invokes i ∈ later) at same
      simpa only [hit,and_true] using same
    exact same ▸ truth
  · rintro i ⟨_, j, bad⟩
    contradiction

/-- Even if every immediate dependent of the source is among the basic
contacts, every choice can be missing. -/
theorem unchanged_source (i : Person) :
    (∀ x, frame.order.prior source x → x ∈ insert speaker later) ∧
    (∀ Q : Set Selection, ({i} : Selection) ∈ (byContact later).box Q ↔ ({i} : Selection) ∈ Q) ∧
    ¬ direct frame {i} (insert speaker later) (settles i) := by
  refine ⟨?_,(final_record _).1,?_⟩
  · intro x prior
    change parent x = some source at prior
    cases x <;> simp [parent] at prior
    exact Set.mem_insert _ _
  · rintro ⟨_,bad | ⟨j,eq⟩⟩ <;> contradiction

theorem first_settling (i : Person) :
    settles i ∈ frame.first {i} ∅ ∧ invokes i ∉ frame.first {i} ∅ := by
  refine ⟨⟨⟨rfl,Set.notMem_empty i⟩,?_⟩,?_⟩
  · intro y path hy
    change TransGen frame.order.prior y (settles i) at path
    obtain ⟨z, prefixPath, last⟩ := TransGen.tail'_iff.mp path
    have zEq : speaker = z := Option.some.inj last
    subst z
    apply hy.2
    have backwards : ∀ a b, ReflTransGen frame.order.prior a b →
        b ∈ frame.facts ∅ → a ∈ frame.facts ∅ := by
      intro a b walk
      induction walk with
      | refl => exact id
      | tail _ step ih => exact fun on => ih (grounded.back ∅ step on)
    exact backwards _ speaker prefixPath trivial
  · exact fun hx => hx.2 (settles i) (.single rfl) ⟨rfl,Set.notMem_empty i⟩

/-- Removing the invocation leaves the grounds closed, but the earlier
model never has a choice without its invocation. Grounding consistency
cannot by itself make this a trial the agent faces. -/
theorem no_original_history (i : Person) :
    (frame.trials {i} ∅).Grounded ∧
    ¬ ∃ s, frame.facts s = frame.stage {i} ∅ Set.univ := by
  refine ⟨frame.trials_grounded _ _ grounded,?_⟩
  rintro ⟨s,eq⟩
  have here : settles i ∈ frame.facts s := by
    rw [eq]
    exact (frame.stage_mem _ _ _ (first_settling i).1).mpr trivial
  have there : invokes i ∈ frame.facts s := here
  rw [eq] at there
  rcases there with common | front
  · exact common.2
  · exact (first_settling i).2 front.1

theorem trials_separate {v : Valuation} (range : v.InRange) (i : Person) :
    CanRespond v false (frame.first {i} ∅) (presented choices ∘ frame.stage {i} ∅) ∧
    ¬ CanRespond v false (frame.first {i} ∅) (presented later ∘ frame.stage {i} ∅) := by
  rw [access_iff frame _ _ range,access_iff frame _ _ range]
  exact ⟨fun _ hx => ⟨hx.1.1,frame.first_at_choices _ _ grounded local_law hx⟩,
    fun all => (final_record {i}).2 i (all _ (first_settling i).1)⟩

end Episode

/-!
## A fixed-history argument. No hypothetical removal of effects is needed.

The order R is explanatory priority for this response. The symbol none
names the source's particular stance, some x an occurrence. We never
identify R with the order of existential dependence.
-/

namespace Immediacy.Reasons
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

variable {F : Family W X P} {u v : W} {c : X}
    {R : Option X → Option X → Prop} {basis : Set X}

/-- A response cannot depend as a reason on an event whose realization
already requires this very response. This applies equally to a timeless
order of explanation. -/
def PriorBasis (R : Option X → Option X → Prop) (basis : Set X) : Prop :=
  (¬ TransGen R none none) ∧ ∀ x ∈ basis, TransGen R (some x) none

/-- A response that varies must use either the act or an independently
available consequence, when this act is the sole positive first change.
The inclusion holds for an omission, not an arbitrary exchange of acts. -/
theorem origin_or_relay (trace : ∃ T, Solves (F.contrast u v) T)
    (single : F.first u v = {c}) (omission : F.facts v ⊆ F.facts u)
    (prior : PriorBasis R basis)
    {Y : Type} (stance : Set X → Y)
    (different : stance (presented basis (F.facts u)) ≠ stance (presented basis (F.facts v))) :
    direct F u basis c ∨
      ∃ x ∈ basis, x ∈ F.facts u \ F.facts v ∧ TransGen F.order.prior c x ∧
        ¬ TransGen R none (some x) := by
  have miss : ¬ presented basis (F.facts u) ⊆ presented basis (F.facts v) := by
    intro le
    exact different (congrArg stance (Set.Subset.antisymm le
      (fun _ hx => ⟨omission hx.1,hx.2⟩)))
  obtain ⟨x,seen,no⟩ := Set.not_subset.mp miss
  have outside : x ∉ F.facts v := fun h => no ⟨h,seen.2⟩
  by_cases eq : x = c
  · subst x
    exact Or.inl seen
  have removed : x ∉ F.stage u v Set.univ := by
    rintro (common | h)
    · exact outside common.2
    · exact eq (Set.mem_singleton_iff.mp (single.subset h.1))
  obtain ⟨y,start,path⟩ := F.removed_downstream u v trace (x := x) ⟨seen.1,removed⟩
  have root := Set.mem_singleton_iff.mp (single.subset start)
  subst y
  exact Or.inr ⟨x,seen.2,⟨seen.1,outside⟩,path,
    fun post => prior.1 (post.trans (prior.2 x seen.2))⟩

/-- The joint invitation test is not required here. This is a single
petition, with no standing authorization. The source need only beat the
best common randomization on the two actual cases. -/
theorem immediate_or_price {val : Valuation} (h : val.InRange)
    (trace : ∃ T, Solves (F.contrast u v) T)
    (single : F.first u v = {c}) (omission : F.facts v ⊆ F.facts u)
    (prior : PriorBasis R basis)
    (needsStance : ∀ x, x ∈ F.facts u \ F.facts v →
      TransGen F.order.prior c x → TransGen R none (some x))
    (grant : Set X → ℝ) {b : ℝ}
    (accept : Cost.refusal val * (1 - grant (presented basis (F.facts u))) ≤ b)
    (decline : Cost.imposition val * grant (presented basis (F.facts v)) ≤ b) :
    direct F u basis c ∨ Cost.price val ≤ b := by
  by_cases same : grant (presented basis (F.facts u)) = grant (presented basis (F.facts v))
  · rw [same] at accept
    exact Or.inr (Cost.bound h accept decline)
  rcases origin_or_relay trace single omission prior grant same with direct | relay
  · exact Or.inl direct
  obtain ⟨x,_,diff,path,no⟩ := relay
  exact (no (needsStance x diff path)).elim

/-- Whichever stance is taken, identifying the basic act as a reason
with an effect of that same stance forces a cycle. -/
theorem no_self_authorization (prior : PriorBasis R basis)
    (uses : direct F u basis c) : ¬ TransGen R none (some c) :=
  fun reverse => prior.1 (reverse.trans (prior.2 c uses.2))

end Immediacy.Reasons

/-! ## Two ways of knowing the same prayer -/

namespace Episode

open Site
open Immediacy Immediacy.Reasons
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

theorem one_change (i : Person) :
    frame.first {i} ∅ = {settles i} ∧ frame.facts ∅ ⊆ frame.facts {i} := by
  constructor
  · apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (first_settling i).1)
    intro x onset
    obtain ⟨j,rfl⟩ := frame.first_at_choices _ _ grounded local_law onset
    have eq : j = i := onset.1.1
    exact Set.mem_singleton_iff.mpr (congrArg settles eq)
  · intro x h
    change occurs ∅ x at h
    change occurs {i} x
    cases x <;> simp_all [occurs]

/-- In the first comparison the response precedes the invocation's
manifestation. In the other the invocation can be used as evidence.
The choice and all realized events stay fixed. -/
def rank (early : Bool) : Option Site → ℕ
  | none => if early then 1 else 3
  | some (invokes _) => 2
  | some _ => 0

def precedes (early : Bool) (x y : Option Site) : Prop := rank early x < rank early y

theorem increasing {b : Bool} {x y : Option Site} (path : TransGen (precedes b) x y) :
    rank b x < rank b y := by
  induction path with
  | single e => exact e
  | tail _ e ih => exact lt_trans ih e

theorem admissible :
    PriorBasis (precedes true) choices ∧ PriorBasis (precedes false) later ∧
    ¬ PriorBasis (precedes true) later := by
  refine ⟨⟨fun path => lt_irrefl _ (increasing path), ?_⟩,
    ⟨fun path => lt_irrefl _ (increasing path), ?_⟩, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact .single (by simp [precedes,rank])
  · rintro _ ⟨i,rfl⟩
    exact .single (by simp [precedes,rank])
  · intro bad
    have absurdity := increasing (bad.2 _ ⟨0,rfl⟩)
    simp [rank] at absurdity

theorem invocation_requires_stance (i : Person) (x : Site)
    (_diff : x ∈ frame.facts {i} \ frame.facts ∅)
    (path : TransGen frame.order.prior (settles i) x) :
    TransGen (precedes true) none (some x) := by
  have step : ∀ {y z}, frame.order.prior y z → depth y < depth z := by
    intro y z edge
    change parent z = some y at edge
    cases z <;> simp [parent] at edge <;> subst y <;> simp [depth]
  have inc : ∀ {y z}, TransGen frame.order.prior y z → depth y < depth z := by
    intro y z walk
    induction walk with
    | single edge => exact step edge
    | tail _ edge ih => exact lt_trans ih (step edge)
  have higher := inc path
  cases x <;> simp [depth] at higher
  exact .single (by simp [precedes,rank])

/-- An actual basis for a personal response before the manifestation must
include the inward settling. Neither all histories nor perfect scores
are premises of this result. -/
theorem early_response (i : Person) {val : Valuation} (h : val.InRange)
    (basis : Set Site) (early : PriorBasis (precedes true) basis)
    (grant : Set Site → ℝ) {b : ℝ} (better : b < Cost.price val)
    (yes : Cost.refusal val * (1 - grant (presented basis (frame.facts {i}))) ≤ b)
    (no : Cost.imposition val * grant (presented basis (frame.facts ∅)) ≤ b) :
    direct frame {i} basis (settles i) :=
  (immediate_or_price h (frame.contrast_of_wf wf {i} ∅) (one_change i).1
    (one_change i).2 early (invocation_requires_stance i) grant yes no).resolve_right
    better.not_ge

end Episode

/-! ## The silent case as an extension of an arbitrary grounded family -/

namespace Quiet

open Immediacy

variable (F : Family W X P) (person : X)

/-- Only the added choice (none) is new. It has the designated creature
as its ground. It supplies no new input to any of the old facts. -/
def extend : Family (W × Bool) (Option X) P where
  source := some F.source
  facts w := {x | match x with
    | none => w.2 = true
    | some y => y ∈ F.facts w.1}
  order := {
    present := fun _ => True
    subsists := fun x => match x with
      | none => False
      | some y => F.order.subsists y
    prior := fun x y => match x,y with
      | some p, some q => F.order.prior p q
      | some p, none => p = person
      | none, _ => False
    properPrinciple := fun x y => match x,y with
      | some p, some q => F.order.properPrinciple p q
      | _, _ => False
    passive := fun x i => match x with
      | some y => F.order.passive y i
      | none => False }

theorem lifted {x y : X} (h : ReflTransGen F.order.prior x y) :
    ReflTransGen (extend F person).order.prior (some x) (some y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih e

theorem grounding (h : F.Grounded) (lives : ∀ u, person ∈ F.facts u) :
    (extend F person).Grounded := by
  let G := extend F person
  have unique (w : W × Bool) (x : Option X) :
      Aseity (G.atWorld w) x ↔ x = G.source := by
    cases x with
    | none =>
      exact ⟨fun a => (a.2 (some person) rfl).elim, fun eq => by
        change (none : Option X) = some F.source at eq
        cases eq⟩
    | some y =>
      constructor
      · intro a
        have orig : Aseity (F.atWorld w.1) y := ⟨a.1,fun z => a.2 (some z)⟩
        exact congrArg some ((h.unique w.1 y).mp orig)
      · intro eq
        have orig := (h.unique w.1 y).mpr (Option.some.inj eq)
        refine ⟨orig.1,?_⟩
        rintro (_|z)
        · exact id
        · exact orig.2 z
  refine ⟨?_,?_,unique⟩
  · intro w x y edge here
    cases x with
    | none => exact (show False from edge).elim
    | some p =>
      cases y with
      | some q => exact h.back w.1 (x := p) (y := q) edge here
      | none =>
        change p = person at edge
        subst p
        exact lives w.1
  · intro w
    obtain ⟨T,sol⟩ := h.solvable w.1
    rw [identifies (F.atWorld w.1) (h.back w.1) sol] at sol
    have orig (x) (live : x ∈ F.facts w.1) :
        ReflTransGen G.order.prior G.source (some x) := by
      obtain ⟨g,root,path⟩ := (covers_iff_locate _).mp ((aseity_solves_iff _).mp sol) x live
      have eq := (h.unique w.1 g).mp root
      subst g
      exact lifted _ _ path
    refine ⟨Aseity (G.atWorld w), (aseity_solves_iff _).mpr ((covers_iff_locate _).mpr ?_)⟩
    intro x live
    refine ⟨G.source,(unique w _).mpr rfl,?_⟩
    cases x with
    | some x => exact orig x live
    | none => exact .tail (orig person (lives w.1)) rfl

theorem no_outgoing (x : Option X) : ¬ (extend F person).order.prior none x := by
  cases x <;> exact id

theorem still_settled {choices : Set X} (law : F.SettledOutside choices) :
    (extend F person).SettledOutside (insert none (some '' choices)) := by
  intro u v x outside same
  cases x with
  | none => exact (outside (Set.mem_insert _ _)).elim
  | some x =>
    exact law u.1 v.1 x (fun hx => outside (.inr ⟨x,hx,rfl⟩))
      (fun y edge => same (some y) edge)

/-- All old concrete facts can be present to the source in both cases. -/
def old : Set (Option X) := Set.range some

theorem old_view (w : W × Bool) :
    presented old ((extend F person).facts w) = some '' F.facts w.1 := by
  ext x
  cases x with
  | none =>
    constructor
    · rintro ⟨_,y,bad⟩
      contradiction
    · rintro ⟨y,_,bad⟩
      contradiction
  | some y =>
    constructor
    · exact fun z => ⟨y,z.1,rfl⟩
    · rintro ⟨z,hz,eq⟩
      have e := Option.some.inj eq
      subst z
      exact ⟨hz,y,rfl⟩

/-- The sole first change is grounded through the person. No function
of all the old facts can recover its occurrence. -/
theorem invisible (h : F.Grounded) (lives : ∀ u, person ∈ F.facts u) (u : W) :
    let G := extend F person
    G.first (u,true) (u,false) = {none} ∧
    TransGen G.order.prior G.source none ∧
    ¬ direct G (u,true) old none ∧
    ¬ ∃ decideAct : Set (Option X) → Bool, ∀ b : Bool,
      decideAct (presented old (G.facts (u,b))) = b := by
  have rooted := grounding F person h lives
  have change : none ∈ (extend F person).facts (u,true) \
      (extend F person).facts (u,false) := ⟨rfl,Bool.false_ne_true⟩
  have only (x) (diff : x ∈ (extend F person).facts (u,true) \
      (extend F person).facts (u,false)) : x = none := by
    cases x with
    | none => rfl
    | some x => exact (diff.2 diff.1).elim
  refine ⟨Set.Subset.antisymm (fun x start => only x start.1)
    (Set.singleton_subset_iff.mpr ⟨change,?_⟩),(extend F person).rooted rooted change.1 change.2,?_,?_⟩
  · intro y path hy
    have eq := only y hy
    subst y
    obtain ⟨z,edge,_⟩ := TransGen.head'_iff.mp path
    exact no_outgoing F person z edge
  · rintro ⟨_,x,bad⟩
    contradiction
  · rintro ⟨d,work⟩
    have no := work false
    have yes := work true
    rw [old_view] at no yes
    exact Bool.noConfusion (no.symm.trans yes)

/-- Every policy task whose standard concerns the original history is
preserved and reflected, regardless of its number of possible replies. -/
theorem all_old_tasks {A : Type} (fit : W → A → Prop) :
    (∃ policy : Set (Option X) → A, ∀ w : W × Bool,
      fit w.1 (policy (presented old ((extend F person).facts w)))) ↔
    ∃ policy : Set X → A, ∀ u, fit u (policy (F.facts u)) := by
  constructor
  · rintro ⟨policy,good⟩
    refine ⟨fun s => policy (some '' s),fun u => ?_⟩
    have works := good (u,false)
    rw [old_view] at works
    exact works
  · rintro ⟨policy,good⟩
    refine ⟨fun s => policy (some ⁻¹' s),fun w => ?_⟩
    rw [old_view]
    have recover : some ⁻¹' (some '' F.facts w.1) = F.facts w.1 := by
      ext x
      simp
    change fit w.1 (policy (some ⁻¹' (some '' F.facts w.1)))
    rw [recover]
    exact good _

end Quiet

/-! ## Which other acts does one successful comparison reach? -/

namespace Immediacy

open Reasons DDF.Theology.PrayerPetitionAndProvidentialInteraction
open scoped Classical

/-- A comparison specified independently of what is visible or how the
giver responds. The order ranges over occurrences and the response. -/
structure Test (F : Family W X P) where
  yes : W
  no : W
  act : X
  order : Option X → Option X → Prop
  trace : ∃ T, Solves (F.contrast yes no) T
  single : F.first yes no = {act}
  omission : F.facts no ⊆ F.facts yes
  acyclic : ¬ TransGen order none none
  canPrecede : TransGen order (some act) none
  requiresReply : ∀ x, x ∈ F.facts yes \ F.facts no →
    TransGen F.order.prior act x → TransGen order none (some x)

variable {F : Family W X P} {val : Valuation}

/-- Available objects need not all be used in a given response.
The giver can beat the best uninformed mixture on this comparison. -/
def Test.passes (t : Test F) (v : Valuation) (access : Set X) : Prop :=
  ∃ basis ⊆ access, PriorBasis t.order basis ∧
    ∃ grant : Set X → ℝ, (∀ s, grant s ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ b : ℝ, b < Cost.price v ∧
      Cost.refusal v * (1 - grant (presented basis (F.facts t.yes))) ≤ b ∧
      Cost.imposition v * grant (presented basis (F.facts t.no)) ≤ b

theorem Test.passes_iff (t : Test F) (h : val.InRange) (access : Set X) :
    t.passes val access ↔ t.act ∈ access := by
  constructor
  · rintro ⟨basis,sub,early,g,_,b,low,yes,no⟩
    have seen := (immediate_or_price h t.trace t.single t.omission early
      t.requiresReply g yes no).resolve_right low.not_ge
    exact sub seen.2
  · intro visible
    have diff : t.act ∈ F.facts t.yes \ F.facts t.no :=
      (F.first_change _ _ (x := t.act) (t.single.symm ▸ Set.mem_singleton _))
    have positive : 0 < Cost.price val := by
      obtain ⟨a,b⟩ := Cost.margins h
      exact div_pos (mul_pos a b) (add_pos a b)
    refine ⟨{t.act},Set.singleton_subset_iff.mpr visible,
      ⟨t.acyclic,fun x hx => (Set.mem_singleton_iff.mp hx).symm ▸ t.canPrecede⟩,
      fun s => if t.act ∈ s then 1 else 0,?_,0,positive,?_,?_⟩
    · intro s
      by_cases a : t.act ∈ s <;> simp [a]
    · simp [presented,diff.1]
    · simp [presented,diff.2]

/-- The profile is specified on the side of the powers exercised.
Uniformity constrains eligibility for direct access, not attention,
judgment, what occurs, or which meaning the agent selects. -/
def Uniform (acts : Set X) (profile : X → M) (access : Set X) : Prop :=
  ∀ x ∈ acts, ∀ y ∈ acts, profile x = profile y → (x ∈ access ↔ y ∈ access)

def supports (G : Family W X P) (x : X) : Set X := {y | G.order.prior y x}

/-- Exactly which positive acts have to be directly available?
One test per profile suffices. A missing profile can always be hidden,
even while every offered test can be answered without error. -/
theorem covered_iff (h : val.InRange) (acts : Set X) (profile : X → M)
    (tests : Set (Test F)) (eligible : ∀ t ∈ tests, t.act ∈ acts)
    {u : W} {x : X} (here : x ∈ F.facts u) (choice : x ∈ acts) :
    (∀ access, Uniform acts profile access → (∀ t ∈ tests, t.passes val access) →
      direct F u access x) ↔ ∃ t ∈ tests, profile t.act = profile x := by
  constructor
  · intro forced
    let least : Set X := {y | ∃ t ∈ tests, profile t.act = profile y}
    have unif : Uniform acts profile least := by
      intro a _ b _ same
      change (∃ t ∈ tests, profile t.act = profile a) ↔
        ∃ t ∈ tests, profile t.act = profile b
      rw [same]
    have pass : ∀ t ∈ tests, t.passes val least :=
      fun t ht => (t.passes_iff h least).mpr ⟨t,ht,rfl⟩
    exact (forced least unif pass).2
  · rintro ⟨t,ht,same⟩ access unif pass
    exact ⟨here,(unif _ (eligible t ht) x choice same).mp
      ((t.passes_iff h access).mp (pass t ht))⟩

/-- Without uniformity the very same tests force only the acts they use. -/
theorem separate_iff (h : val.InRange) (tests : Set (Test F))
    {u : W} {x : X} (here : x ∈ F.facts u) :
    (∀ access, (∀ t ∈ tests, t.passes val access) → direct F u access x) ↔
      ∃ t ∈ tests, t.act = x := by
  constructor
  · intro forced
    exact (forced (Test.act '' tests) (fun t ht =>
      (t.passes_iff h _).mpr ⟨t,ht,rfl⟩)).2
  · rintro ⟨t,ht,rfl⟩ access pass
    exact ⟨here,(t.passes_iff h _).mp (pass t ht)⟩

end Immediacy

/-! ## A public invitation and a private exercise of the same power -/

namespace Episode

open Site Immediacy
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

def invitationTest (i : Person) : Test frame where
  yes := {i}
  no := ∅
  act := settles i
  order := precedes true
  trace := frame.contrast_of_wf wf {i} ∅
  single := (one_change i).1
  omission := (one_change i).2
  acyclic := admissible.1.1
  canPrecede := .single (by simp [precedes,rank])
  requiresReply := invocation_requires_stance i

abbrev expanded := Quiet.extend frame speaker

def exercises : Set (Option Site) := insert none (some '' choices)

/-- All three directed exercises and the new private exercise depend
immediately on the speaker. Their consequences can be quite different. -/
theorem same_support (x : Option Site) (hx : x ∈ exercises) :
    supports expanded x = {some speaker} := by
  rcases hx with eq | ⟨y,⟨i,rfl⟩,rfl⟩
  · change x = none at eq
    subst x
    ext z
    cases z with
    | none => exact iff_of_false id (by simp)
    | some z => exact ⟨fun h => congrArg some h,fun h => Option.some.inj h⟩
  · ext z
    cases z with
    | none => exact iff_of_false id (by simp)
    | some z =>
      change some speaker = some z ↔ some z = some speaker
      exact eq_comm

/-- Restrict the available objects to old sites for the invitation.
The new intention is never a reason used to answer this invitation. -/
def canAnswer (v : Valuation) (i : Person) (access : Set (Option Site)) : Prop :=
  (invitationTest i).passes v (some ⁻¹' access)

/-- A single invitation suffices for every exercise of this power,
including in histories with no invitation or manifestation at all. -/
theorem all_exercises {v : Valuation} (h : v.InRange) {i : Person}
    {access : Set (Option Site)} (openByPower : Uniform exercises (supports expanded) access)
    (passes : canAnswer v i access) (w : Selection × Bool)
    (x : Option Site) (hx : x ∈ exercises) (here : x ∈ expanded.facts w) :
    direct expanded w access x := by
  have eligible : some (settles i) ∈ exercises := .inr ⟨_,⟨i,rfl⟩,rfl⟩
  have seen : some (settles i) ∈ access := ((invitationTest i).passes_iff h _).mp passes
  exact ⟨here,(openByPower _ eligible x hx
    ((same_support _ eligible).trans (same_support x hx).symm)).mp seen⟩

/-- The same comparison is passable under either regime. Uniform access
can exclude all of the outward manifestations. Selective access can
include every old fact and miss the private exercise. -/
theorem private_boundary {v : Valuation} (h : v.InRange) (i : Person) :
    (Uniform exercises (supports expanded) exercises ∧
      canAnswer v i exercises ∧
      (∀ j, some (invokes j) ∉ exercises) ∧
      direct expanded (∅,true) exercises none) ∧
    (canAnswer v i Quiet.old ∧
      ¬ direct expanded (∅,true) Quiet.old none ∧
      ¬ Uniform exercises (supports expanded) Quiet.old) := by
  have uniform : Uniform exercises (supports expanded) exercises :=
    fun _ hx _ hy _ => iff_of_true hx hy
  have yes : canAnswer v i exercises :=
    ((invitationTest i).passes_iff h _).mpr (show some (settles i) ∈ exercises from
      .inr ⟨_,⟨i,rfl⟩,rfl⟩)
  have old : canAnswer v i Quiet.old := ((invitationTest i).passes_iff h _).mpr ⟨_,rfl⟩
  have blind : ¬ direct expanded (∅,true) Quiet.old none :=
    (Quiet.invisible frame speaker grounded (fun _ => trivial) ∅).2.2.1
  have quiet : none ∈ exercises := Set.mem_insert _ _
  refine ⟨⟨uniform,yes,?_,all_exercises h uniform yes (∅,true) none quiet rfl⟩,
    old,blind,fun same => blind (all_exercises h same old (∅,true) none quiet rfl)⟩
  rintro j (bad | ⟨_,⟨k,rfl⟩,bad⟩)
  · contradiction
  · cases Option.some.inj bad

end Episode

namespace Episode

open Site Immediacy
open DDF.Theology.PrayerPetitionAndProvidentialInteraction

/-- The same fixed access in every history can receive what is addressed
to one recipient, while failing to distinguish another address or a
private exercise of the very same power from mere rehearsal. -/
theorem selective {v : Valuation} (h : v.InRange) (i j : Person) (different : j ≠ i) :
    let access : Set (Option Site) := {some (settles i)}
    canAnswer v i access ∧
    presented access (expanded.facts ({j},true)) = presented access (expanded.facts (∅,false)) ∧
    ¬ Uniform exercises (supports expanded) access := by
  let access : Set (Option Site) := {some (settles i)}
  have pass : canAnswer v i access := ((invitationTest i).passes_iff h _).mpr rfl
  refine ⟨pass,?_,?_⟩
  · ext x
    change (x ∈ expanded.facts ({j},true) ∧ x = some (settles i)) ↔
      (x ∈ expanded.facts (∅,false) ∧ x = some (settles i))
    constructor
    · rintro ⟨yes,rfl⟩
      exact (different (show i = j from yes).symm).elim
    · rintro ⟨yes,rfl⟩
      exact (Set.notMem_empty i yes).elim
  · intro unif
    have hidden : (none : Option Site) ∉ access := by simp [access]
    exact hidden (all_exercises h unif pass (∅,true) none (Set.mem_insert _ _) rfl).2

end Episode

end DDF.Research.MeaningAndFreedom
