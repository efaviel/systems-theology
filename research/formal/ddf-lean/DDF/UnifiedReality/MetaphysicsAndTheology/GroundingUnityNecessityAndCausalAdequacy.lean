/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
import DDF.Interop.BenzmuellerModalUltrafilter
import DDF.Rivals.ClassicalThomisticSimplicity
import DDF.Foundations.ModalAndOntology
import DDF.Foundations.OrderAndLattices
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Grounding Unity, Necessity, and Causal Adequacy

All grounding arrows point from
a prior to its dependent. Each world supplies its own individuals and arrows.
The perfection order measures what a realization preserves. Causal capacity and
formal possession have separate interpretations on that order.

## For Mathematical & Formal-Methods Researchers
This module formalizes Rungs 0 through 6 of the divine-attribute ladder over
explicit multi-world grounding orders (`ModalGroundScope`) and perfection-ordered
domains (`gradedDomain`). Key structural results include well-foundedness and
connectedness-plus-local-joining characterizations of a unique necessary root,
exact equivalences linking cross-world grounding completeness to omnipotence
scope (`crossWorldGroundCompleteness_iff_omnipotence_scope`), separation of
formal possession from eminent causal adequacy on perfection lattices
(`formal_eminent_and_saturated_examples`), coordinatewise slack and all-world
regression tests (`coordinatewise_slack_mixed_and_allWorlds_regressions`), and
an explicit separation countermodel (`brute_impersonal_unique_necessary_foundation_countermodel`)
certifying via `no_readout_of_fiber_split` that Rungs 0 through 6 alone do not
logically entail personal agency or moral benevolence. All public theorems are
bundled into a universe-monomorphic master theorem with direct-pruned
`ConstraintTransfer` certification and non-vacuity checks.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
separates the metaphysical floor of classical theism from later personal and
moral attributes. Under well-founded grounding, causal connectedness, and
contingent-grounding adequacy, reality requires a unique, self-existent,
necessary, simple, pure-act source possessing formal or eminent causal adequacy
for every grounded perfection. At the same time, the framework remains rigorously
honest about its boundaries: pure ontological grounding unity establishes a
unique necessary foundation, yet an explicit countermodel proves that
metaphysical necessity by itself leaves open whether that foundation is personal
or morally benevolent until subsequent rungs are introduced.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Exodus 3:14** (*"I AM WHO I AM"*): Resonates with self-existent ungrounded
  aseity and necessity (`Aseity`, `NecessarySource`), characterizing the unique
  root that depends on no prior ground while grounding every contingent being.
- **John 5:26** (*"the Father has life in himself"*): Resonates with pure
  actuality (`ActusPurus`) and eminent causal adequacy: the source possesses
  in itself the plenitude of causal capacity for every perfection it communicates.
- **Acts 17:24-28** (*"nor is he served by human hands, as though he needed
  anything... in him we live and move and have our being"*): Resonates with
  asymmetric well-founded grounding (`GroundOrder`) and non-composition, in which
  all contingent beings depend on the source without any reciprocal ontological
  dependency cycle.
- **Colossians 1:17** (*"he is before all things, and in him all things hold
  together"*): Resonates with `crossWorldGroundCompleteness_iff_omnipotence_scope`,
  linking the priority and unity of the necessary root to the coherent sustaining
  of every accessible contingent order.
- **Deuteronomy 29:29** (*"The secret things belong to the LORD our God, but the
  things that are revealed belong to us"*): Resonates with the fiber-split
  epistemic boundary (`brute_impersonal_unique_necessary_foundation_countermodel`),
  marking cleanly where structural metaphysics stops and further revelation or
  higher-rung criteria enter.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy

open Relation (ReflTransGen TransGen)
open DDF.Rivals.ClassicalThomisticSimplicity
  (GroundOrder GroundLaws Aseity NonComposition ActusPurus simplicity_of_aseity
   accessible_reaches_pure_ground)
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (GroundingLink GroundingConnected GroundingLocalJoin unity_iff one_necessary_source
   ancestorCone ancestorSupport_iff_roots_godlike)
open DDF.Foundations.ModalAndOntology (KripkeFrame exists_root_of_acc_inv no_readout_of_fiber_split)
open DDF.Interop.BenzmuellerModalUltrafilter
  (PositivityFilter Property liftProposition PositivityRigid ModalCollapse
   modal_collapse_iff_positivity_rigidity)
open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse (Model)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

variable {W B K : Type}

/-! ## Grounding hypotheses and their independent failures -/

/-- An order with subsisting residents, no proper constituents, and no passive powers. -/
def simpleOrder (resident : B → Prop) (edge : B → B → Prop) : GroundOrder B Unit where
  present := resident
  subsists _ := True
  prior := edge
  properPrinciple _ _ := False
  passive _ _ := False

private theorem simpleOrder_laws {resident : B → Prop} {edge : B → B → Prop}
    (back : ∀ {a b}, edge a b → resident b → resident a) :
    GroundLaws (simpleOrder resident edge) :=
  ⟨fun h => back h, False.elim, False.elim, fun _ => Or.inl trivial⟩

def descendingOrder := simpleOrder (fun _ : ℕ => True) (fun a b => a = b + 1)

def circularOrder := simpleOrder (fun _ : Fin 2 => True) (· ≠ ·)

def disjointOrder := simpleOrder (fun _ : Bool => True) (fun _ _ => False)

def jointOrder := simpleOrder (fun _ : Fin 3 => True)
  (fun a b => (a = 0 ∨ a = 1) ∧ b = 2)

private theorem join_of_unique_predecessor (G : GroundOrder B K)
    (unique : ∀ x a b, G.prior a x → G.prior b x → a = b) : GroundingLocalJoin G := by
  intro x a b _ ha hb
  obtain rfl := unique x a b ha hb
  exact ⟨a, .refl, .refl⟩

def RegressWithoutRoot (G : GroundOrder B K) : Prop :=
  GroundingConnected G ∧ GroundingLocalJoin G ∧ (∀ g, ¬ Aseity G g) ∧ ¬ WellFounded G.prior

private theorem not_wellFounded_of_no_root (G : GroundOrder B K) {x : B} (hx : G.present x)
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a) (none : ∀ g, ¬ Aseity G g) :
    ¬ WellFounded G.prior := by
  intro wf
  obtain ⟨g, hg, independent, _⟩ := exists_root_of_acc_inv
    (R := G.prior) (Inv := G.present) (fun e h => back e h) (wf.apply x) hx
  exact none g ⟨hg, independent⟩

private theorem descending_regress : RegressWithoutRoot descendingOrder := by
  have paths (n : ℕ) : ReflTransGen (GroundingLink descendingOrder) 0 n ∧
      ReflTransGen (GroundingLink descendingOrder) n 0 := by
    induction n with
    | zero => exact ⟨.refl, .refl⟩
    | succ n ih =>
      exact ⟨ih.1.tail ⟨trivial, trivial, Or.inr rfl⟩, ih.2.head ⟨trivial, trivial, Or.inl rfl⟩⟩
  have none (g : ℕ) : ¬ Aseity descendingOrder g := fun h => h.2 (g + 1) rfl
  exact ⟨fun a b _ _ => (paths a).2.trans (paths b).1,
    join_of_unique_predecessor _ (fun _ _ _ ha hb => ha.trans hb.symm), none,
    not_wellFounded_of_no_root _ (x := 0) trivial (fun _ h => h) none⟩

private theorem circular_regress : RegressWithoutRoot circularOrder := by
  have none (g : Fin 2) : ¬ Aseity circularOrder g := by
    intro h
    fin_cases g
    · exact h.2 1 (by decide : (1 : Fin 2) ≠ 0)
    · exact h.2 0 (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨?_, join_of_unique_predecessor _ ?_, none,
    not_wellFounded_of_no_root _ (x := 0) trivial (fun _ h => h) none⟩
  · intro a b _ _
    by_cases h : a = b
    · subst b
      exact .refl
    · exact .single ⟨trivial, trivial, Or.inl h⟩
  · change ∀ x a b : Fin 2, a ≠ x → b ≠ x → a = b
    decide

def TwoRoots (G : GroundOrder B K) (a b : B) : Prop :=
  a ≠ b ∧ Aseity G a ∧ Aseity G b

private theorem two_roots_exclude_unity {G : GroundOrder B K} {a b : B} (h : TwoRoots G a b) :
    ¬ ∃! g, Aseity G g := by
  rintro ⟨g, _, unique⟩
  exact h.1 ((unique a h.2.1).trans (unique b h.2.2).symm)

private theorem joint_connected : GroundingConnected jointOrder := by
  have hub (a : Fin 3) : ReflTransGen (GroundingLink jointOrder) a 2 ∧
      ReflTransGen (GroundingLink jointOrder) 2 a := by
    fin_cases a
    · exact ⟨.single ⟨trivial, trivial, Or.inl ⟨Or.inl rfl, rfl⟩⟩,
        .single ⟨trivial, trivial, Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
    · exact ⟨.single ⟨trivial, trivial, Or.inl ⟨Or.inr rfl, rfl⟩⟩,
        .single ⟨trivial, trivial, Or.inr ⟨Or.inr rfl, rfl⟩⟩⟩
    · exact ⟨.refl, .refl⟩
  exact fun a b _ _ => (hub a).1.trans (hub b).2

/-- The PSR applies exactly to actual residents missing from at least one world. -/
def Explains (G : GroundOrder B K) (presentAt : W → B → Prop) (actual : W) : Prop :=
  ∀ x, presentAt actual x → (∃ w, ¬ presentAt w x) → ∃ a, G.prior a x

/-- A present dependent has present priors. -/
def BackwardPresence (G : GroundOrder B K) : Prop :=
  ∀ {a b}, G.prior a b → G.present b → G.present a

private theorem constant_roster_explains (G : GroundOrder B K) :
    Explains G (fun _ : Bool => G.present) false := by
  rintro x here ⟨w, missing⟩
  exact (missing here).elim

/-- The structural countermodels keep actual existence, backward presence
through the grounding laws, and contingent explanation on the same two rosters. -/
def ConstantRosterBackground (G : GroundOrder B K) : Prop :=
  GroundLaws G ∧ (∃ x, G.present x) ∧ Explains G (fun _ : Bool => G.present) false

private theorem total_roster_background (edge : B → B → Prop) (x : B) :
    ConstantRosterBackground (simpleOrder (fun _ => True) edge) :=
  ⟨simpleOrder_laws (fun _ h => h), ⟨x, trivial⟩, constant_roster_explains _⟩

def emptyActuality := simpleOrder (fun _ : Unit => False) (fun _ _ => False)

def arrowOrder (onlyDependent : Bool) : GroundOrder Bool Unit :=
  simpleOrder (fun x => onlyDependent = false ∨ x = true) (fun a b => a = false ∧ b = true)

/-- Both beings exist at actuality. The dependent survives in the alternative
where the unique actual foundation is absent. -/
def contingentOrder := arrowOrder false

def contingentPresence (w x : Bool) : Prop := w = false ∨ x = true

def mismatchedPresence (w x : Bool) : Prop := w = false ∧ x = true

def BackgroundAblations : Prop :=
  (WellFounded emptyActuality.prior ∧ BackwardPresence emptyActuality ∧
    GroundingConnected emptyActuality ∧ GroundingLocalJoin emptyActuality ∧
    Explains emptyActuality (fun _ : Bool => emptyActuality.present) false ∧
    (¬ ∃ x, emptyActuality.present x) ∧ ∀ g, ¬ Aseity emptyActuality g) ∧
  (WellFounded (arrowOrder true).prior ∧ (arrowOrder true).present true ∧
    GroundingConnected (arrowOrder true) ∧ GroundingLocalJoin (arrowOrder true) ∧
    Explains (arrowOrder true) (fun _ : Bool => (arrowOrder true).present) false ∧
    ¬ BackwardPresence (arrowOrder true) ∧ ∀ g, ¬ Aseity (arrowOrder true) g) ∧
  (WellFounded (arrowOrder false).prior ∧ BackwardPresence (arrowOrder false) ∧
    GroundingConnected (arrowOrder false) ∧ GroundingLocalJoin (arrowOrder false) ∧
    Aseity (arrowOrder false) false ∧ (∃! g, Aseity (arrowOrder false) g) ∧
    mismatchedPresence false true ∧ Explains (arrowOrder false) mismatchedPresence false ∧
    ¬ (∀ x, (arrowOrder false).present x ↔ mismatchedPresence false x) ∧
    ¬ ∃ g, Aseity (arrowOrder false) g ∧ ∀ w, mismatchedPresence w g)

private theorem background_ablations : BackgroundAblations := by
  have wf (flag : Bool) : WellFounded (arrowOrder flag).prior := by
    apply Subrelation.wf (r := (measure Bool.toNat).rel) _ (measure Bool.toNat).wf
    rintro a b ⟨rfl, rfl⟩
    exact Nat.zero_lt_succ 0
  have join (flag : Bool) := join_of_unique_predecessor (arrowOrder flag)
    (fun _ _ _ ha hb => ha.1.trans hb.1.symm)
  have back : BackwardPresence (arrowOrder false) := fun _ _ => Or.inl rfl
  have root : Aseity (arrowOrder false) false := ⟨Or.inl rfl, fun _ e => Bool.noConfusion e.2⟩
  have unique : ∃! g, Aseity (arrowOrder false) g := by
    refine ⟨false, root, ?_⟩
    intro g hg
    cases g with
    | false => rfl
    | true => exact (hg.2 false ⟨rfl, rfl⟩).elim
  have both := (unity_iff (arrowOrder false) (fun e h => back e h) (wf false) ⟨false, root.1⟩).mp unique
  have only {x} (hx : (arrowOrder true).present x) : x = true := hx.resolve_left Bool.noConfusion
  refine ⟨⟨⟨fun _ => .intro _ (fun _ => False.elim)⟩, (fun _ h => h), (fun _ _ h => h.elim),
      join_of_unique_predecessor _ (fun _ _ _ h => h.elim), constant_roster_explains _,
      (fun ⟨_, h⟩ => h), fun _ h => h.1⟩,
    ⟨wf true, Or.inr rfl, ?_, join true, constant_roster_explains _, ?_, ?_⟩,
    ⟨wf false, (fun e h => back e h), both.1, both.2, root, unique, ⟨rfl, rfl⟩,
      (fun _ hx _ => ⟨false, rfl, hx.2⟩), ?_, ?_⟩⟩
  · intro a b ha hb
    rw [only ha, only hb]
  · intro preserve
    exact Bool.noConfusion (only (preserve (a := false) (b := true) ⟨rfl, rfl⟩ (Or.inr rfl)))
  · intro g hg
    exact hg.2 false ⟨rfl, only hg.1⟩
  · intro aligned
    exact Bool.noConfusion ((aligned false).mp root.1).2
  · rintro ⟨_, _, allWorlds⟩
    exact Bool.noConfusion (allWorlds true).1

def GroundingAblations : Prop :=
  RegressWithoutRoot descendingOrder ∧ RegressWithoutRoot circularOrder ∧
  (WellFounded disjointOrder.prior ∧ GroundingLocalJoin disjointOrder ∧
    ¬ GroundingConnected disjointOrder ∧ TwoRoots disjointOrder false true) ∧
  (WellFounded jointOrder.prior ∧ GroundingConnected jointOrder ∧ ¬ GroundingLocalJoin jointOrder ∧
    TwoRoots jointOrder 0 1 ∧ jointOrder.prior 0 2 ∧ jointOrder.prior 1 2) ∧
  (WellFounded contingentOrder.prior ∧ GroundingConnected contingentOrder ∧
    GroundingLocalJoin contingentOrder ∧ BackwardPresence contingentOrder ∧ (∃! g, Aseity contingentOrder g) ∧
    Aseity contingentOrder false ∧ contingentOrder.prior false true ∧
    (∀ x, contingentOrder.present x ↔ contingentPresence false x) ∧
    contingentPresence true true ∧ ¬ contingentPresence true false ∧
    ¬ Explains contingentOrder contingentPresence false) ∧ BackgroundAblations ∧
  ConstantRosterBackground descendingOrder ∧ ConstantRosterBackground circularOrder ∧
  ConstantRosterBackground disjointOrder ∧ ConstantRosterBackground jointOrder

/-- The two convergent regresses lose existence. The two finite pluralities
lose uniqueness by different routes. The last root disappears at the alternative. -/
theorem grounding_unity_necessity_ablation_suite : GroundingAblations := by
  have dwf : WellFounded disjointOrder.prior := ⟨fun _ => .intro _ (fun _ => False.elim)⟩
  have dj := join_of_unique_predecessor disjointOrder (fun _ _ _ h => h.elim)
  have dr : TwoRoots disjointOrder false true := ⟨by decide, ⟨trivial, fun _ => id⟩,
    ⟨trivial, fun _ => id⟩⟩
  have jw : WellFounded jointOrder.prior := by
    apply Subrelation.wf (r := (measure Fin.val).rel) _ (measure Fin.val).wf
    intro a b edge
    change a.val < b.val
    rcases edge with ⟨rfl | rfl, rfl⟩ <;> decide
  have jr : TwoRoots jointOrder 0 1 :=
    ⟨by decide, ⟨trivial, fun _ e => (by decide : (0 : Fin 3) ≠ 2) e.2⟩,
      ⟨trivial, fun _ e => (by decide : (1 : Fin 3) ≠ 2) e.2⟩⟩
  obtain ⟨cw, back, _, _, cr, cu, _⟩ := background_ablations.2.2
  have cj := (unity_iff contingentOrder (fun e h => back e h) cw ⟨false, cr.1⟩).mp cu
  have absent : ¬ contingentPresence true false := fun h => h.elim Bool.noConfusion Bool.noConfusion
  refine ⟨descending_regress, circular_regress, ⟨dwf, dj, ?_, dr⟩,
    ⟨jw, joint_connected, ?_, jr, ⟨Or.inl rfl, rfl⟩, ⟨Or.inr rfl, rfl⟩⟩,
    ⟨cw, cj.1, cj.2, (fun e h => back e h), cu, cr, ⟨rfl, rfl⟩, (fun _ => Iff.rfl),
      Or.inr rfl, absent, ?_⟩, background_ablations, total_roster_background _ 0,
    total_roster_background _ 0, total_roster_background _ false, total_roster_background _ 2⟩
  · exact fun connected => two_roots_exclude_unity dr
      ((unity_iff disjointOrder (fun _ h => h) dwf ⟨false, trivial⟩).mpr ⟨connected, dj⟩)
  · exact fun join => two_roots_exclude_unity jr
      ((unity_iff jointOrder (fun _ h => h) jw ⟨2, trivial⟩).mpr ⟨joint_connected, join⟩)
  · intro psr
    obtain ⟨a, edge⟩ := psr false (Or.inl rfl) ⟨true, absent⟩
    exact cr.2 a edge

/-! ## What changes when the grounding order varies across worlds -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Accessible worlds enumerate coherent possibilities. A world's own order
specifies its residents and its grounding edges. -/
structure ModalGroundScope (W B K : Type) where
  frame : KripkeFrame W
  actual : W
  order : W → GroundOrder B K

namespace ModalGroundScope

variable (S : ModalGroundScope W B K)

abbrev actualOrder := S.order S.actual

def NecessarySource (g : B) : Prop :=
  Aseity S.actualOrder g ∧ (∀ w, (S.order w).present g) ∧
    ∀ x, S.actualOrder.present x → ReflTransGen S.actualOrder.prior g x

def StructuralPremises : Prop :=
  GroundLaws S.actualOrder ∧ WellFounded S.actualOrder.prior ∧
  (∃ x, S.actualOrder.present x) ∧ GroundingConnected S.actualOrder ∧
  GroundingLocalJoin S.actualOrder ∧ Explains S.actualOrder (fun w => (S.order w).present) S.actual

def CoherentCreature (w : W) (g x : B) : Prop := (S.order w).present x ∧ x ≠ g

/-- Local explanation asks for a strict prior in the creature's own world. -/
def WorldwiseExplanation (g : B) : Prop :=
  ∀ w, S.frame.access S.actual w → ∀ x, S.CoherentCreature w g x → ∃ a, (S.order w).prior a x

/-- The designated source lies in the ancestor cone of every resident of
every accessible world, including residents absent from actuality. -/
def CrossWorldGroundCompleteness (g : B) : Prop :=
  ∀ w, S.frame.access S.actual w → ∀ x, (S.order w).present x → g ∈ ancestorCone (S.order w) x

/-- Creative sovereignty over this frame means that the same independent source
reaches each coherent creature by a positive-length path in that creature's world. -/
def OmnipotenceScope (g : B) : Prop :=
  ∀ w, S.frame.access S.actual w → Aseity (S.order w) g ∧
    ∀ x, S.CoherentCreature w g x → TransGen (S.order w).prior g x

def GroundedActualCreature (g x : B) : Prop :=
  S.CoherentCreature S.actual g x ∧ TransGen S.actualOrder.prior g x

/-- A coherent creature in world `w` reached from source `g` by a positive-length
grounding chain in that same world. -/
def GroundedCreatureAt (w : W) (g x : B) : Prop :=
  S.CoherentCreature w g x ∧ TransGen (S.order w).prior g x

end ModalGroundScope

/-- The structural premises give the same unique source all three actual
attributes. Simplicity and pure act use the constitutive grounding laws. -/
theorem unique_necessary_simple_source (S : ModalGroundScope W B K) (h : S.StructuralPremises) :
    ∃! g, S.NecessarySource g ∧ NonComposition S.actualOrder g ∧ ActusPurus S.actualOrder g := by
  obtain ⟨laws, wf, inhabited, connected, join, explains⟩ := h
  obtain ⟨g, hg, one⟩ := one_necessary_source S.actualOrder (fun w => (S.order w).present)
    S.actual (fun _ => Iff.rfl) (fun e h => laws.sustains e h) wf inhabited connected join explains
  exact ⟨g, ⟨hg, simplicity_of_aseity laws hg.1⟩, fun r hr => one r hr.1⟩

/-- Termination and backward presence locate a resident root in each world.
Local explanation identifies it with the designated source. -/
theorem worldwise_explanation_iff_crossWorldGroundCompleteness (S : ModalGroundScope W B K) (g : B)
    (wf : ∀ w, S.frame.access S.actual w → WellFounded (S.order w).prior)
    (back : ∀ w, S.frame.access S.actual w → ∀ {a b},
      (S.order w).prior a b → (S.order w).present b → (S.order w).present a) :
    S.WorldwiseExplanation g ↔ S.CrossWorldGroundCompleteness g := by
  constructor
  · intro explains w hw x hx
    obtain ⟨r, hr, root, path⟩ := exists_root_of_acc_inv
      (R := (S.order w).prior) (Inv := (S.order w).present)
      (fun e h => back w hw e h) ((wf w hw).apply x) hx
    have eq : r = g := by
      by_contra ne
      obtain ⟨a, edge⟩ := explains w hw r ⟨hr, ne⟩
      exact root a edge
    exact eq ▸ path
  · intro complete w hw x hx
    have path : ReflTransGen (S.order w).prior g x := complete w hw x hx.1
    obtain ⟨a, _, last⟩ := path.cases_tail.resolve_left hx.2
    exact ⟨a, last⟩

/-- Completeness identifies the independent source on each alternative. Every
other resident then has a positive-length path from that same source. -/
theorem crossWorldGroundCompleteness_iff_omnipotence_scope (S : ModalGroundScope W B K) {g : B}
    (source : S.NecessarySource g)
    (wf : ∀ w, S.frame.access S.actual w → WellFounded (S.order w).prior)
    (back : ∀ w, S.frame.access S.actual w → ∀ {a b},
      (S.order w).prior a b → (S.order w).present b → (S.order w).present a) :
    S.CrossWorldGroundCompleteness g ↔ S.OmnipotenceScope g := by
  constructor
  · intro complete w hw
    obtain ⟨r, hr, root, _⟩ := exists_root_of_acc_inv
      (R := (S.order w).prior) (Inv := (S.order w).present)
      (fun e h => back w hw e h) ((wf w hw).apply g) (source.2.1 w)
    have toRoot : ReflTransGen (S.order w).prior g r := complete w hw r hr
    obtain rfl := toRoot.cases_tail.resolve_right (fun ⟨a, _, edge⟩ => root a edge)
    refine ⟨⟨hr, root⟩, ?_⟩
    intro x hx
    exact (Relation.reflTransGen_iff_eq_or_transGen.mp (complete w hw x hx.1)).resolve_left hx.2
  · intro scope w hw x hx
    by_cases eq : x = g
    · subst x
      exact ReflTransGen.refl
    · exact ((scope w hw).2 x ⟨hx, eq⟩).to_reflTransGen

/-- Individual 0 subsists in both worlds. Individual 1 belongs to actuality,
and individual 2 belongs to the alternative. -/
def resident : Bool → Fin 3
  | false => 1
  | true => 2

def worldOrder (extend w : Bool) : GroundOrder (Fin 3) Unit :=
  simpleOrder (fun x => x = 0 ∨ x = resident w)
    (fun a b => a = 0 ∧ b = resident w ∧ (w = false ∨ extend = true))

def twoWorldScope (extend : Bool) : ModalGroundScope Bool (Fin 3) Unit :=
  ⟨KripkeFrame.twoWorld, false, worldOrder extend⟩

private theorem resident_ne_zero (w : Bool) : resident w ≠ 0 := by cases w <;> decide

private theorem world_laws (extend w : Bool) : GroundLaws (worldOrder extend w) :=
  simpleOrder_laws (fun e _ => Or.inl e.1)

private theorem world_wf (extend w : Bool) : WellFounded (worldOrder extend w).prior := by
  apply Subrelation.wf (r := (measure Fin.val).rel) _ (measure Fin.val).wf
  intro a b edge
  change a.val < b.val
  rcases edge with ⟨rfl, rfl, _⟩
  cases w <;> decide

private theorem actual_aseity_iff (extend : Bool) (x : Fin 3) :
    Aseity (worldOrder extend false) x ↔ x = 0 := by
  constructor
  · rintro ⟨(h | h), root⟩
    · exact h
    · exact (root 0 ⟨rfl, h, Or.inl rfl⟩).elim
  · rintro rfl
    exact ⟨Or.inl rfl, fun _ e => resident_ne_zero false e.2.1.symm⟩

private theorem actual_premises (extend : Bool) : (twoWorldScope extend).StructuralPremises := by
  let G := worldOrder extend false
  have laws := world_laws extend false
  have wf := world_wf extend false
  have someone : ∃ x, G.present x := ⟨0, Or.inl rfl⟩
  have u : ∃! x, Aseity G x := ⟨0, (actual_aseity_iff _ _).mpr rfl,
    fun x h => (actual_aseity_iff _ x).mp h⟩
  obtain ⟨connected, join⟩ := (unity_iff G (fun e h => laws.sustains e h) wf someone).mp u
  refine ⟨laws, wf, someone, connected, join, ?_⟩
  rintro x (rfl | hx) ⟨w, absent⟩
  · exact (absent (Or.inl rfl)).elim
  · exact ⟨0, rfl, hx, Or.inl rfl⟩

def FoundationAt (S : ModalGroundScope W B K) (g : B) : Prop :=
  S.StructuralPremises ∧ (∃! r, S.NecessarySource r) ∧
  S.NecessarySource g ∧ NonComposition S.actualOrder g ∧ ActusPurus S.actualOrder g

private theorem twoWorld_foundation (extend : Bool) : FoundationAt (twoWorldScope extend) 0 := by
  have premises := actual_premises extend
  obtain ⟨g, ⟨source, simple, act⟩, _⟩ := unique_necessary_simple_source _ premises
  obtain rfl := (actual_aseity_iff _ _).mp source.1
  exact ⟨premises, ⟨0, source, fun r h => (actual_aseity_iff _ r).mp h.1⟩, source, simple, act⟩

def ActualOnlyGrounder : Prop :=
  let S := twoWorldScope false
  FoundationAt S 0 ∧ S.actualOrder.prior 0 1 ∧ S.frame.access S.actual true ∧
  ¬ S.actualOrder.present 2 ∧ S.CoherentCreature true 0 2 ∧ Aseity (S.order true) 2 ∧
  ¬ ReflTransGen (S.order true).prior 0 2 ∧ ¬ S.CrossWorldGroundCompleteness 0 ∧
  ¬ S.OmnipotenceScope 0

theorem actual_only_grounder_countermodel : ActualOnlyGrounder := by
  let S := twoWorldScope false
  have h := twoWorld_foundation false
  have free : Aseity (S.order true) 2 :=
    ⟨Or.inr rfl, fun _ e => e.2.2.elim Bool.noConfusion Bool.noConfusion⟩
  have creature : S.CoherentCreature true 0 2 := ⟨free.1, by decide⟩
  have noPath : ¬ ReflTransGen (S.order true).prior 0 2 := by
    intro p
    rcases p.cases_tail with eq | ⟨a, _, edge⟩
    · exact (by decide : (2 : Fin 3) ≠ 0) eq
    · exact free.2 a edge
  have incomplete : ¬ S.CrossWorldGroundCompleteness 0 := fun allGrounded =>
    noPath (allGrounded true trivial 2 free.1)
  exact ⟨h, ⟨rfl, rfl, Or.inl rfl⟩, trivial, (by decide : ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1)),
    creature, free, noPath, incomplete,
    fun scope => incomplete ((crossWorldGroundCompleteness_iff_omnipotence_scope S h.2.2.1
      (fun w _ => world_wf false w) (fun w _ {_ _} e hx => (world_laws false w).sustains e hx)).mpr scope)⟩

/-- On the common being carrier, the ancestor filter condition costs exactly
the modal Godlikeness of the designated source at every world. -/
theorem ancestor_support_iff_source_godlike (S : ModalGroundScope W B K) (M : Model W B) {g : B}
    (source : S.NecessarySource g) (laws : GroundLaws S.actualOrder)
    (wf : WellFounded S.actualOrder.prior) :
    (∀ w x, S.actualOrder.present x → ancestorCone S.actualOrder x ∈ M.positivity.fiber w) ↔
      ∀ w, M.DeReGodlike w g := by
  rw [ancestorSupport_iff_roots_godlike S.actualOrder M laws wf]
  constructor
  · exact fun allRoots => allRoots g source.1
  · intro godlike r root
    have eq : r = g := (source.2.2 r root.1).cases_tail.resolve_right
      (fun ⟨a, _, e⟩ => root.2 a e)
    simpa only [eq] using godlike

/-! ## World-accidental and essential positivity -/

def earthFilter : PositivityFilter Bool (Fin 3) := .principal 0

private theorem earth_proper (w : Bool) : (earthFilter.fiber w).NeBot := by
  change (pure (0 : Fin 3) : Filter (Fin 3)).NeBot
  infer_instance

def EarthWitness : Prop :=
  {w | ((twoWorldScope true).order w).present 1} = ({false} : Set Bool) ∧
  earthFilter.IsModalUltrafilter ∧
  earthFilter.Positive false (liftProposition ({false} : Set Bool)) ∧
  ¬ earthFilter.Positive true (liftProposition ({false} : Set Bool))

/-- Earth's presence is the lifted proposition itself. Its opposite positive
verdicts come from properness of the two fibers. -/
theorem earth_existence_accidental_positivity_witness : EarthWitness := by
  refine ⟨?_, (PositivityFilter.principal_isPrincipalModalUltrafilter (0 : Fin 3)).1,
    (earthFilter.positive_lift_iff false (earth_proper false) _).mpr rfl, ?_⟩
  · ext w
    change ((1 : Fin 3) = 0 ∨ 1 = resident w) ↔ w = false
    cases w <;> decide
  · exact fun h => Bool.noConfusion ((earthFilter.positive_lift_iff true (earth_proper true) _).mp h)

/-- Each individual has the same truth value for this property at every world. -/
def WorldInvariantProperty {W B : Type*} (X : Property W B) : Prop :=
  ∀ u v x, X u x ↔ X v x

def EssentialPositive {W B : Type*} (P : PositivityFilter W B) (w : W) (X : Property W B) : Prop :=
  WorldInvariantProperty X ∧ P.Positive w X

def EssentialPositivityRigid (F : KripkeFrame W) (P : PositivityFilter W B) : Prop :=
  ∀ X : Property W B, {w | EssentialPositive P w X} ⊆ F.box {w | EssentialPositive P w X}

/-- The only lifted proposition with an essential positive verdict is truth
throughout the whole frame. This test also applies across disconnected worlds. -/
theorem essential_lift_iff_universal [Nonempty B] (P : PositivityFilter W B) (proper : ∀ w, (P.fiber w).NeBot)
    (w : W) (q : Set W) : EssentialPositive P w (liftProposition q) ↔ q = Set.univ := by
  constructor
  · rintro ⟨invariant, positive⟩
    obtain ⟨x⟩ := ‹Nonempty B›
    have hw := (P.positive_lift_iff w (proper w) q).mp positive
    exact Set.eq_univ_of_forall fun v => (invariant w v x).mp hw
  · rintro rfl
    exact ⟨fun _ _ _ => Iff.rfl, (P.positive_lift_iff w (proper w) Set.univ).mpr (Set.mem_univ w)⟩

def varyingFilter : PositivityFilter Bool (Fin 2) where
  fiber w := if w then pure 1 else pure 0

def EssentialSeparation : Prop :=
  let accidental : Property Bool (Fin 3) := fun v x => x = 0 ∨ (v = false ∧ x = 1)
  EssentialPositivityRigid KripkeFrame.twoWorld earthFilter ∧
  ¬ ModalCollapse KripkeFrame.twoWorld ∧ ¬ PositivityRigid KripkeFrame.twoWorld earthFilter ∧
  (∀ w, EssentialPositive earthFilter w (fun _ x => x = 0)) ∧
  (∀ w, ¬ EssentialPositive earthFilter w (fun _ x => x = 1)) ∧
  (∀ (q : Set Bool), (∃ u v, u ∈ q ∧ v ∉ q) →
    ∀ w, ¬ EssentialPositive earthFilter w (liftProposition q)) ∧
  (∀ w, earthFilter.Positive w accidental ∧ ¬ EssentialPositive earthFilter w accidental) ∧
  ¬ EssentialPositivityRigid KripkeFrame.twoWorld varyingFilter

theorem essential_positivity_avoids_modal_collapse : EssentialSeparation := by
  have earthRigid : EssentialPositivityRigid KripkeFrame.twoWorld earthFilter := by
    intro X w h v _
    exact ⟨h.1, (h.1 w v 0).mp h.2⟩
  have noncollapse : ¬ ModalCollapse KripkeFrame.twoWorld := fun collapse =>
    KripkeFrame.twoWorld_noncollapse.2 (collapse _ KripkeFrame.twoWorld_noncollapse.1)
  have ultra := (PositivityFilter.principal_isPrincipalModalUltrafilter (W := Bool) (0 : Fin 3)).1
  refine ⟨earthRigid, noncollapse,
    fun rigid => noncollapse ((modal_collapse_iff_positivity_rigidity _ _ ultra).mpr rigid),
    fun _ => ⟨fun _ _ _ => Iff.rfl, rfl⟩, fun _ h => (by decide : (0 : Fin 3) ≠ 1) h.2, ?_, ?_, ?_⟩
  · rintro q ⟨_, v, _, absent⟩ w h
    exact absent ((essential_lift_iff_universal earthFilter earth_proper w q).mp h ▸ Set.mem_univ v)
  · intro w
    refine ⟨Or.inl rfl, fun h => ?_⟩
    exact absurd ((h.1 false true 1).mp (Or.inr ⟨rfl, rfl⟩)) (by decide)
  · intro rigid
    let X : Property Bool (Fin 2) := fun _ x => x = 0
    have invariant : WorldInvariantProperty X := fun _ _ _ => Iff.rfl
    have atFalse : EssentialPositive varyingFilter false X := ⟨invariant, rfl⟩
    have atTrue := rigid X atFalse true trivial
    exact (by decide : (1 : Fin 2) ≠ 0) atTrue.2

/-! ## Which effects can bear qualities absent from their ground? -/

/-- A source sustains a constituent and a composite whole. The constituent
also grounds the whole. Only the whole has a passive power. -/
def compositeOrder : GroundOrder (Fin 3) Unit where
  present _ := True
  subsists _ := True
  prior a b := a < b
  properPrinciple a b := a = 1 ∧ b = 2
  passive b _ := b = 2

def HasProperPart (G : GroundOrder B K) (b : B) : Prop := ∃ a, G.properPrinciple a b

def ContingentAt (presentAt : W → B → Prop) (actual : W) (b : B) : Prop :=
  presentAt actual b ∧ ∃ w, ¬ presentAt w b

def compositePresence (w : Bool) (b : Fin 3) : Prop := w = false ∨ b = 0

def materialMass (b : Fin 3) : Option ℕ := if b = 0 then none else some b.val

def BoundedMaterialMass (b : Fin 3) : Prop := ∃ m, materialMass b = some m ∧ 0 < m ∧ m ≤ 2

def NaiveTransfer (G : GroundOrder B K) (P : B → Prop) : Prop :=
  ∀ a b, G.prior a b → P b → P a

def TransferFailure (G : GroundOrder B K) (a b : B) (P : B → Prop) : Prop :=
  P b ∧ ¬ P a ∧ ¬ NaiveTransfer G P

private theorem transfer_failure {G : GroundOrder B K} {a b : B} {P : B → Prop}
    (edge : G.prior a b) (has : P b) (lacks : ¬ P a) : TransferFailure G a b P :=
  ⟨has, lacks, fun allTraits => lacks (allTraits a b edge has)⟩

def NaiveTransferCounterexamples : Prop :=
  GroundLaws compositeOrder ∧ Aseity compositeOrder 0 ∧ NonComposition compositeOrder 0 ∧
  ActusPurus compositeOrder 0 ∧ compositeOrder.prior 0 2 ∧
  TransferFailure compositeOrder 0 2 (HasProperPart compositeOrder) ∧
  TransferFailure compositeOrder 0 2 (ContingentAt compositePresence false) ∧
  TransferFailure compositeOrder 0 2 BoundedMaterialMass ∧
  TransferFailure compositeOrder 0 2 (fun b => compositeOrder.passive b ())

theorem naive_property_transfer_refuted : NaiveTransferCounterexamples := by
  have laws : GroundLaws compositeOrder := by
    refine ⟨fun _ h => h, ?_, fun {x} {_} h => ⟨1, rfl, h⟩, fun _ => Or.inl trivial⟩
    rintro p x ⟨rfl, rfl⟩
    exact (by decide : (1 : Fin 3) < 2)
  have wf : WellFounded compositeOrder.prior := (measure Fin.val).wf
  obtain ⟨r, root, simple, act, _⟩ := accessible_reaches_pure_ground laws (wf.apply 2) trivial
  have eq : r = 0 := by
    fin_cases r
    · rfl
    · exact (root.2 0 (by decide : (0 : Fin 3) < 1)).elim
    · exact (root.2 0 (by decide : (0 : Fin 3) < 2)).elim
  subst r
  have edge : compositeOrder.prior 0 2 := (by decide : (0 : Fin 3) < 2)
  refine ⟨laws, root, simple, act, edge,
    transfer_failure edge ⟨1, rfl, rfl⟩ (fun ⟨a, h⟩ => simple a h),
    transfer_failure edge ⟨Or.inl rfl, true, ?_⟩ (fun ⟨_, w, absent⟩ => absent (Or.inr rfl)),
    transfer_failure edge ⟨2, rfl, by decide, le_rfl⟩ ?_,
    transfer_failure edge rfl (act.2.2 ())⟩
  · exact (by decide : ¬ (true = false ∨ (2 : Fin 3) = 0))
  · rintro ⟨m, eq, _, _⟩
    simp [materialMass] at eq

/-! ## Formal possession and eminent causal capacity -/

variable {R C : Type}

/-- Weak dominance permits preserving a realization at its current level. -/
def BetterThan [Preorder R] (better baseline : R) : Prop := baseline ≤ better

/-- An upward-closed good can be gained from every starting point by an
improvement that preserves all previously realized upward-closed goods. -/
def PurePerfection [Preorder R] (P : R → Prop) : Prop :=
  Monotone P ∧ ∀ r, ∃ s, BetterThan s r ∧ P s

/-- The compatibility quantifier ranges over all upward-closed goods
simultaneously. Testing it on the upper cone of the baseline recovers dominance. -/
theorem purePerfection_iff_joint_realization [Preorder R] (P : R → Prop) :
    PurePerfection P ↔ (∀ r s, BetterThan s r → P r → P s) ∧
      ∀ r, ∃ s, P s ∧ ∀ Q : R → Prop, Monotone Q → Q r → Q s := by
  constructor
  · rintro ⟨up, gain⟩
    refine ⟨fun _ _ le => up le, fun r => ?_⟩
    obtain ⟨s, le, ps⟩ := gain r
    exact ⟨s, ps, fun _ mono => mono le⟩
  · rintro ⟨up, together⟩
    refine ⟨fun {r s} le => up r s le, fun r => ?_⟩
    obtain ⟨s, ps, preserve⟩ := together r
    exact ⟨s, preserve (fun t => r ≤ t) (fun {_ _} le h => le_trans h le) le_rfl, ps⟩

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Realizations share a directed preorder of improvements. The order embedding
interprets a formal standard on the capacity scale and reflects comparisons
back to realizations. Each being has capacity for its own formal profile. -/
structure PerfectionDomain (B R C : Type) [Preorder R] [Preorder C] where
  formalProfile : B → R
  capacity : B → C
  scale : R ↪o C
  coversFormal : ∀ b, scale (formalProfile b) ≤ capacity b
  commonImprovement : ∀ r s : R, ∃ t, r ≤ t ∧ s ≤ t

variable [Preorder R] [Preorder C]

private theorem upper_cone_is_pure (common : ∀ a b : R, ∃ c, a ≤ c ∧ b ≤ c) (r : R) :
    PurePerfection (fun t => r ≤ t) :=
  ⟨fun {_ _} le h => le_trans h le, fun t => common t r⟩

/-- Principal standards are pure tests, and every lesser formal standard is
within its bearer's capacity. Neither fact requires a ground for the bearer. -/
def PrincipalDemandBasis (D : PerfectionDomain B R C) : Prop :=
  (∀ r : R, PurePerfection (fun t => r ≤ t)) ∧
  ∀ b r, BetterThan (D.formalProfile b) r → D.scale r ≤ D.capacity b

/-- Coordinatewise payment of a demanded profile `r` by source `g`: on every axis `i`,
either `g` formally possesses at least `D.scale r i`, or `g` holds a strict causal
capacity margin above `D.scale r i`. This blocks cross-axis slack leaks where a surplus
on one coordinate masks saturation without formal possession on another. -/
def Paid {I α : Type} [Preorder α] (D : PerfectionDomain B R (I → α)) (g : B) (r : R) : Prop :=
  ∀ i : I, D.scale r i ≤ D.scale (D.formalProfile g) i ∨ D.scale r i < D.capacity g i

private theorem paid_antitone {I α : Type} [Preorder α]
    (D : PerfectionDomain B R (I → α)) (g : B) {r s : R} (hle : r ≤ s) (hs : Paid D g s) :
    Paid D g r := by
  intro i
  have hi : D.scale r i ≤ D.scale s i := D.scale.monotone hle i
  rcases hs i with hFormal | hStrict
  · exact Or.inl (le_trans hi hFormal)
  · exact Or.inr (lt_of_le_of_lt hi hStrict)

/-- Coordinatewise eminent pre-existence of a pure perfection `P` at source `g`:
there exists a single common realization `r` satisfying `P r` and `Paid D g r`. -/
def EminentPreExistence {I α : Type} [Preorder α]
    (D : PerfectionDomain B R (I → α)) (g : B) (P : R → Prop) : Prop :=
  ∃ r, P r ∧ Paid D g r

/-- Actual-world coordinatewise causal adequacy: source `g` pays coordinatewise for the
formal profile of every actual coherent creature. -/
def EminentAdequacy {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) (g : B) : Prop :=
  ∀ x, S.CoherentCreature S.actual g x → Paid D g (D.formalProfile x)

/-- Demand-relative pure-perfection transfer over actual grounded creatures, using the
coordinatewise `EminentPreExistence` witness. -/
def PurePerfectionTransfer {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) (g : B) : Prop :=
  ∀ x, S.GroundedActualCreature g x → ∀ P : R → Prop,
    PurePerfection P → P (D.formalProfile x) → EminentPreExistence D g P

/-- All-worlds coordinatewise causal adequacy: source `g` pays coordinatewise for the
formal profile of every coherent creature across every represented world `w`. -/
def AllWorldsEminentAdequacy {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) (g : B) : Prop :=
  ∀ w x, S.CoherentCreature w g x → Paid D g (D.formalProfile x)

/-- All-worlds pure-perfection transfer over grounded creatures across every represented world. -/
def AllWorldsPurePerfectionTransfer {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) (g : B) : Prop :=
  ∀ w x, S.GroundedCreatureAt w g x → ∀ P : R → Prop,
    PurePerfection P → P (D.formalProfile x) → EminentPreExistence D g P

/-- Generic transfer equivalence for any downward-closed payment predicate on a directed
perfection domain. Principal upper cones recover payment of each creature's profile,
while the creature's own profile serves as the witness for every realized pure perfection. -/
theorem purePerfection_transfer_iff_of_antitone_paid (S : ModalGroundScope W B K)
    (D : PerfectionDomain B R C) {g : B} (source : S.NecessarySource g)
    (pay : R → Prop) (hDown : ∀ {r s : R}, r ≤ s → pay s → pay r) :
    (∀ x, S.GroundedActualCreature g x → ∀ P : R → Prop,
      PurePerfection P → P (D.formalProfile x) → ∃ r, P r ∧ pay r) ↔
    (∀ x, S.CoherentCreature S.actual g x → pay (D.formalProfile x)) := by
  constructor
  · intro transfer x hx
    have path := (Relation.reflTransGen_iff_eq_or_transGen.mp (source.2.2 x hx.1)).resolve_left hx.2
    let demand : R → Prop := fun r => D.formalProfile x ≤ r
    have pureDemand : PurePerfection demand := upper_cone_is_pure D.commonImprovement (D.formalProfile x)
    obtain ⟨r, realizes, paid⟩ := transfer x ⟨hx, path⟩ demand pureDemand le_rfl
    exact hDown realizes paid
  · intro adequate x hx P _ realizes
    exact ⟨D.formalProfile x, realizes, adequate x hx.1⟩

/-- Coordinatewise transfer equivalence on actual grounded creatures: principal upper cones
recover coordinatewise `Paid` for every actual coherent creature, and the creature's own
formal profile supplies the common witness for any realized pure perfection. -/
theorem purePerfection_transfer_iff_eminent_adequacy {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) {g : B}
    (source : S.NecessarySource g) :
    PurePerfectionTransfer S D g ↔ EminentAdequacy S D g :=
  purePerfection_transfer_iff_of_antitone_paid S D source (Paid D g) (paid_antitone D g)

/-- All-worlds coordinatewise transfer equivalence: whenever source `g` grounds every
resident of every represented world `w`, all-worlds pure-perfection transfer holds if and
only if `AllWorldsEminentAdequacy S D g` holds. -/
theorem allWorlds_purePerfection_transfer_iff_eminent_adequacy {I α : Type} [Preorder α]
    (S : ModalGroundScope W B K) (D : PerfectionDomain B R (I → α)) {g : B}
    (allGrounded : ∀ w x, (S.order w).present x → ReflTransGen (S.order w).prior g x) :
    AllWorldsPurePerfectionTransfer S D g ↔ AllWorldsEminentAdequacy S D g := by
  constructor
  · intro transfer w x hx
    have path := (Relation.reflTransGen_iff_eq_or_transGen.mp (allGrounded w x hx.1)).resolve_left hx.2
    let demand : R → Prop := fun r => D.formalProfile x ≤ r
    have pureDemand : PurePerfection demand := upper_cone_is_pure D.commonImprovement (D.formalProfile x)
    obtain ⟨r, realizes, paid⟩ := transfer w x ⟨hx, path⟩ demand pureDemand le_rfl
    exact paid_antitone D g realizes paid
  · intro adequate w x hx P _ realizes
    exact ⟨D.formalProfile x, realizes, adequate w x hx.1⟩

/-! ## Concrete realizations of the perfection order -/

/-- A constitutive countermodel gives the independent source a distinct part
and a receptive power while preserving the actual graph and both world rosters. -/
def unregulatedOrder : GroundOrder (Fin 3) Unit :=
  { worldOrder true false with
    properPrinciple p x := p = 1 ∧ x = 0
    passive x _ := x = 0 }

def unregulatedScope : ModalGroundScope Bool (Fin 3) Unit :=
  ⟨KripkeFrame.twoWorld, false, fun w => if w then worldOrder true true else unregulatedOrder⟩

def ConstitutiveFailure : Prop :=
  (∃! g, unregulatedScope.NecessarySource g) ∧ unregulatedScope.NecessarySource 0 ∧
  unregulatedOrder.properPrinciple 1 0 ∧ unregulatedOrder.passive 0 () ∧
  ¬ GroundLaws unregulatedOrder ∧ ¬ NonComposition unregulatedOrder 0 ∧ ¬ ActusPurus unregulatedOrder 0

theorem constitutive_laws_ablation : ConstitutiveFailure := by
  have base := (twoWorld_foundation true).2.2.1
  have source : unregulatedScope.NecessarySource 0 :=
    ⟨base.1, fun w => by cases w <;> exact Or.inl rfl, base.2.2⟩
  have part : unregulatedOrder.properPrinciple 1 0 := ⟨rfl, rfl⟩
  exact ⟨⟨0, source, fun r h => (actual_aseity_iff true r).mp h.1⟩, source, part, rfl,
    fun laws => source.1.2 1 (laws.partPriority part), fun simple => simple 1 part,
    fun act => act.2.2 () rfl⟩

abbrev QualityProfile := Fin 3 → ℕ
abbrev QualityDomain := PerfectionDomain (Fin 3) QualityProfile QualityProfile

/-- The three coordinates vary independently in the profile space. The first
measures intelligence, the second intentionality, and the third moral goodness. -/
def Intelligent (r : QualityProfile) : Prop := 1 ≤ r 0
def Intentional (r : QualityProfile) : Prop := 1 ≤ r 1
def MorallyGood (r : QualityProfile) : Prop := 1 ≤ r 2

def PersonalAt (D : QualityDomain) (b : Fin 3) : Prop :=
  Intelligent (D.formalProfile b) ∧ Intentional (D.formalProfile b) ∧ MorallyGood (D.formalProfile b)

/-- Creatures have a unit on each coordinate. The source's formal level and
its additional causal capacity are independent parameters. -/
def gradedDomain (level surplus : ℕ) : QualityDomain where
  formalProfile b _ := if b = 0 then level else 1
  capacity b _ := if b = 0 then level + surplus else 1
  scale := (OrderIso.refl QualityProfile).toOrderEmbedding
  coversFormal := by
    intro b i
    by_cases h : b = 0 <;> simp [h]
  commonImprovement r s := ⟨r ⊔ s, le_sup_left, le_sup_right⟩

private theorem coordinate_pure (i : Fin 3) : PurePerfection (fun r : QualityProfile => 1 ≤ r i) := by
  refine ⟨fun {_ _} inc holds => holds.trans (inc i), fun r => ?_⟩
  exact ⟨fun j => max (r j) 1, fun j => le_max_left .., le_max_right ..⟩

def CrossWorldFoundation (S : ModalGroundScope W B K) (g : B) : Prop :=
  FoundationAt S g ∧ S.CrossWorldGroundCompleteness g ∧ S.OmnipotenceScope g

private theorem complete_crossWorld_foundation : CrossWorldFoundation (twoWorldScope true) 0 := by
  have foundation := twoWorld_foundation true
  have explains : (twoWorldScope true).WorldwiseExplanation 0 := by
    intro w _ x hx
    exact ⟨0, rfl, hx.1.resolve_left hx.2, Or.inr rfl⟩
  have complete := (worldwise_explanation_iff_crossWorldGroundCompleteness _ 0
    (fun w _ => world_wf true w) (fun w _ {_ _} e h => (world_laws true w).sustains e h)).mp explains
  exact ⟨foundation, complete, (crossWorldGroundCompleteness_iff_omnipotence_scope _
    foundation.2.2.1 (fun w _ => world_wf true w)
    (fun w _ {_ _} e h => (world_laws true w).sustains e h)).mp complete⟩

private theorem actual_creature : (twoWorldScope true).GroundedActualCreature 0 1 :=
  ⟨⟨Or.inr rfl, by decide⟩, .single ⟨rfl, rfl, Or.inl rfl⟩⟩

/-- These interpretations have identical structural data and carry all
structural proofs. A readout may inspect the entire modal grounding structure. -/
abbrev GroundedInterpretation :=
  {e : ModalGroundScope Bool (Fin 3) Unit × QualityDomain // CrossWorldFoundation e.1 0}

def ImpersonalCountermodel : Prop :=
  let S := twoWorldScope true
  let D := gradedDomain 0 0
  CrossWorldFoundation S 0 ∧ S.GroundedActualCreature 0 1 ∧
  (S.CoherentCreature true 0 2 ∧ TransGen (S.order true).prior 0 2) ∧
  (PurePerfection Intelligent ∧ PurePerfection Intentional ∧ PurePerfection MorallyGood) ∧
  PersonalAt D 1 ∧
  (¬ Intelligent (D.formalProfile 0) ∧ ¬ Intentional (D.formalProfile 0) ∧
    ¬ MorallyGood (D.formalProfile 0)) ∧
  ¬ EminentPreExistence D 0 Intelligent ∧ ¬ EminentAdequacy S D 0 ∧ ¬ PurePerfectionTransfer S D 0 ∧
  ¬ ∃ readout : ModalGroundScope Bool (Fin 3) Unit → Prop,
    ∀ e : GroundedInterpretation, readout e.val.1 ↔ PersonalAt e.val.2 0

/-- A personal completion has exactly the same structural reduct as the brute
completion. An actual intelligent creature witnesses failure of adequacy. -/
theorem brute_impersonal_unique_necessary_foundation_countermodel : ImpersonalCountermodel := by
  let S := twoWorldScope true
  let D := gradedDomain 0 0
  have foundation : CrossWorldFoundation S 0 := complete_crossWorld_foundation
  have lacks : ¬ (1 ≤ (0 : ℕ)) := by decide
  have mind : PersonalAt D 1 := ⟨le_rfl, le_rfl, le_rfl⟩
  have missing : ¬ EminentPreExistence D 0 Intelligent := by
    rintro ⟨r, intelligence, paid⟩
    rcases paid 0 with formal | strict
    · exact lacks (intelligence.trans formal)
    · exact lacks (intelligence.trans strict.le)
  have failed : ¬ PurePerfectionTransfer S D 0 :=
    fun transfer => missing (transfer 1 actual_creature Intelligent (coordinate_pure 0) mind.1)
  let personal : GroundedInterpretation := ⟨⟨S, gradedDomain 1 0⟩, foundation⟩
  let brute : GroundedInterpretation := ⟨⟨S, D⟩, foundation⟩
  refine ⟨foundation, actual_creature, ⟨⟨Or.inr rfl, by decide⟩, .single ⟨rfl, rfl, Or.inr rfl⟩⟩,
    ⟨coordinate_pure 0, coordinate_pure 1, coordinate_pure 2⟩,
    mind, ⟨lacks, lacks, lacks⟩, missing, ?_, failed, ?_⟩
  · exact fun adequate => failed
      ((purePerfection_transfer_iff_eminent_adequacy S D foundation.1.2.2.1).mpr adequate)
  · exact no_readout_of_fiber_split (observe := fun e : GroundedInterpretation => e.val.1)
      (P := fun e => PersonalAt e.val.2 0) (x := personal) (y := brute) rfl
      ⟨le_rfl, le_rfl, le_rfl⟩ (fun h => lacks h.1)

def AllThree (r : QualityProfile) : Prop := ∀ i, 1 ≤ r i

/-- Cross-axis slack regression domain: root `0` has formal profile `(0, 0, 0)` and
capacity `(1, 1, 2)`, while creatures have demand `(1, 1, 1)`. Under whole-product
ordering, `(1, 1, 1) < (1, 1, 2)`, yet axes `0` and `1` are saturated without formal
possession. Coordinatewise `Paid`, `EminentAdequacy`, and `PurePerfectionTransfer`
all reject this cross-axis slack leak. -/
def crossAxisSlackDomain : QualityDomain where
  formalProfile b _ := if b = 0 then 0 else 1
  capacity b i := if b = 0 then (if i = 2 then 2 else 1) else 1
  scale := (OrderIso.refl QualityProfile).toOrderEmbedding
  coversFormal := by
    intro b i
    by_cases h : b = 0 <;> fin_cases i <;> simp [h]
  commonImprovement r s := ⟨r ⊔ s, le_sup_left, le_sup_right⟩

/-- Legitimate mixed-realization regression domain: root `0` has formal profile
`(1, 0, 1)` and capacity `(1, 2, 1)`, while creatures have demand `(1, 1, 1)`.
Axes `0` and `2` are paid formally and axis `1` is paid eminently (`1 < 2`). -/
def mixedRealizationDomain : QualityDomain where
  formalProfile b i := if b = 0 then (if i = 1 then 0 else 1) else 1
  capacity b i := if b = 0 then (if i = 1 then 2 else 1) else 1
  scale := (OrderIso.refl QualityProfile).toOrderEmbedding
  coversFormal := by
    intro b i
    by_cases h : b = 0 <;> fin_cases i <;> simp [h]
  commonImprovement r s := ⟨r ⊔ s, le_sup_left, le_sup_right⟩

/-- Alternative-world over-demand regression domain: root `0` has formal `(0, 0, 0)`
and capacity `(2, 2, 2)`, actual creature `1` demands `(1, 1, 1)`, and alternative-world
creature `2` demands `(100, 100, 100)`. Actual-only `EminentAdequacy` passes while
`AllWorldsEminentAdequacy` and `AllWorldsPurePerfectionTransfer` reject it. -/
def altWorldOverdemandDomain : QualityDomain where
  formalProfile b _ := if b = 0 then 0 else if b = 1 then 1 else 100
  capacity b _ := if b = 0 then 2 else if b = 1 then 1 else 100
  scale := (OrderIso.refl QualityProfile).toOrderEmbedding
  coversFormal := by
    intro b i
    fin_cases b <;> simp
  commonImprovement r s := ⟨r ⊔ s, le_sup_left, le_sup_right⟩

def AdequacyExamples : Prop :=
  let S := twoWorldScope true
  let formal := gradedDomain 1 0
  let eminent := gradedDomain 0 2
  let saturated := gradedDomain 0 1
  PurePerfection AllThree ∧ AllThree (eminent.formalProfile 1) ∧
  (EminentAdequacy S formal 0 ∧ AllThree (formal.formalProfile 0) ∧
    ¬ ∃ r, AllThree r ∧ formal.scale r < formal.capacity 0) ∧
  (EminentAdequacy S eminent 0 ∧ ¬ AllThree (eminent.formalProfile 0) ∧
    EminentPreExistence eminent 0 AllThree) ∧
  (saturated.scale (saturated.formalProfile 1) = saturated.capacity 0 ∧
    ¬ EminentAdequacy S saturated 0)

/-- The equality case distinguishes strict excellence of capacity from a mere
match. Both successful branches have a realized, nonconstant pure perfection. -/
theorem formal_eminent_and_saturated_examples : AdequacyExamples := by
  let S := twoWorldScope true
  have pureAll : PurePerfection AllThree := by
    refine ⟨fun {_ _} le h i => (h i).trans (le i), fun r => ?_⟩
    exact ⟨fun j => max (r j) 1, fun _ => le_max_left .., fun _ => le_max_right ..⟩
  have formal : EminentAdequacy S (gradedDomain 1 0) 0 := by
    intro x _ i
    left
    change (if x = 0 then 1 else 1) ≤ 1
    simp
  have eminent : EminentAdequacy S (gradedDomain 0 2) 0 := by
    intro x hx i
    right
    change (if x = 0 then 0 else 1) < 2
    simp [hx.2]
  have absent : ¬ AllThree ((gradedDomain 0 2).formalProfile 0) := fun h =>
    (by decide : ¬ (1 ≤ (0 : ℕ))) (h 0)
  refine ⟨pureAll, fun _ => le_rfl, ⟨formal, fun _ => le_rfl, ?_⟩,
    ⟨eminent, absent, ?_⟩, rfl, ?_⟩
  · rintro ⟨r, realized, strict⟩
    exact strict.not_ge (fun i => realized i)
  · exact ((purePerfection_transfer_iff_eminent_adequacy S _ complete_crossWorld_foundation.1.2.2.1).mpr eminent)
      1 actual_creature AllThree pureAll (fun _ => le_rfl)
  · intro adequate
    rcases adequate 1 actual_creature.1 0 with hFormal | hStrict
    · exact (by decide : ¬ (1 ≤ (0 : ℕ))) hFormal
    · exact (by decide : ¬ (1 < (1 : ℕ))) hStrict

/-- Coordinatewise regression suite:
1. Cross-axis slack `(0, 0, 0)` / capacity `(1, 1, 2)` over creature `(1, 1, 1)` satisfies
   the product strict inequality `(1, 1, 1) < (1, 1, 2)` yet is rejected by coordinatewise
   `Paid`, `EminentAdequacy`, and `PurePerfectionTransfer`.
2. Legitimate mixed realization `(1, 0, 1)` / capacity `(1, 2, 1)` over creature `(1, 1, 1)`
   passes both actual-world and all-worlds adequacy and transfer.
3. Alternative-world over-demand `(100, 100, 100)` passes actual-only `EminentAdequacy`
   over root capacity `(2, 2, 2)` while failing `AllWorldsEminentAdequacy` and
   `AllWorldsPurePerfectionTransfer`. -/
theorem coordinatewise_slack_mixed_and_allWorlds_regressions :
    let S := twoWorldScope true
    (crossAxisSlackDomain.scale (crossAxisSlackDomain.formalProfile 1) <
        crossAxisSlackDomain.capacity 0 ∧
      ¬ Paid crossAxisSlackDomain 0 (crossAxisSlackDomain.formalProfile 1) ∧
      ¬ EminentAdequacy S crossAxisSlackDomain 0 ∧
      ¬ PurePerfectionTransfer S crossAxisSlackDomain 0) ∧
    (EminentAdequacy S mixedRealizationDomain 0 ∧
      PurePerfectionTransfer S mixedRealizationDomain 0 ∧
      AllWorldsEminentAdequacy S mixedRealizationDomain 0 ∧
      AllWorldsPurePerfectionTransfer S mixedRealizationDomain 0) ∧
    (EminentAdequacy S altWorldOverdemandDomain 0 ∧
      ¬ AllWorldsEminentAdequacy S altWorldOverdemandDomain 0 ∧
      ¬ AllWorldsPurePerfectionTransfer S altWorldOverdemandDomain 0) := by
  let S := twoWorldScope true
  have hFound := complete_crossWorld_foundation
  have hAllGrounded : ∀ w x, (S.order w).present x → ReflTransGen (S.order w).prior 0 x :=
    fun w x hx => hFound.2.1 w trivial x hx
  have hSlackLt :
      crossAxisSlackDomain.scale (crossAxisSlackDomain.formalProfile 1) <
        crossAxisSlackDomain.capacity 0 :=
    (DDF.Foundations.OrderAndLattices.paretoLt_iff_lt _ _).mp
      ⟨fun i => by fin_cases i <;> decide, ⟨2, by decide⟩⟩
  have hSlackNotPaid : ¬ Paid crossAxisSlackDomain 0 (crossAxisSlackDomain.formalProfile 1) := by
    intro hPaid
    rcases hPaid 0 with hFormal | hStrict
    · exact (by decide : ¬ (1 ≤ (0 : ℕ))) hFormal
    · exact (by decide : ¬ (1 < (1 : ℕ))) hStrict
  have hSlackNotAd : ¬ EminentAdequacy S crossAxisSlackDomain 0 :=
    fun hAd => hSlackNotPaid (hAd 1 actual_creature.1)
  have hSlackNotTr : ¬ PurePerfectionTransfer S crossAxisSlackDomain 0 :=
    fun hTr => hSlackNotAd
      ((purePerfection_transfer_iff_eminent_adequacy S crossAxisSlackDomain hFound.1.2.2.1).mp hTr)
  have hMixedAll : AllWorldsEminentAdequacy S mixedRealizationDomain 0 := by
    intro w x hx i
    fin_cases i
    · left; change (if x = 0 then 1 else 1) ≤ 1; simp
    · right; change (if x = 0 then 0 else 1) < 2; simp [hx.2]
    · left; change (if x = 0 then 1 else 1) ≤ 1; simp
  have hMixedAct : EminentAdequacy S mixedRealizationDomain 0 := fun x hx => hMixedAll S.actual x hx
  have hOverAct : EminentAdequacy S altWorldOverdemandDomain 0 := by
    intro x hx i
    have hx1 : x = 1 := hx.1.resolve_left hx.2
    subst hx1
    right
    change (1 : ℕ) < 2
    decide
  have hOverNotAll : ¬ AllWorldsEminentAdequacy S altWorldOverdemandDomain 0 := by
    intro hAll
    have h2 : S.CoherentCreature true 0 2 := ⟨Or.inr rfl, by decide⟩
    rcases hAll true 2 h2 0 with hFormal | hStrict
    · exact (by decide : ¬ (100 ≤ (0 : ℕ))) hFormal
    · exact (by decide : ¬ (100 < (2 : ℕ))) hStrict
  have hOverNotTr : ¬ AllWorldsPurePerfectionTransfer S altWorldOverdemandDomain 0 :=
    fun hTr => hOverNotAll
      ((allWorlds_purePerfection_transfer_iff_eminent_adequacy S altWorldOverdemandDomain
        hAllGrounded).mp hTr)
  exact ⟨⟨hSlackLt, hSlackNotPaid, hSlackNotAd, hSlackNotTr⟩,
    ⟨hMixedAct,
      (purePerfection_transfer_iff_eminent_adequacy S mixedRealizationDomain hFound.1.2.2.1).mpr hMixedAct,
      hMixedAll,
      (allWorlds_purePerfection_transfer_iff_eminent_adequacy S mixedRealizationDomain
        hAllGrounded).mpr hMixedAll⟩,
    ⟨hOverAct, hOverNotAll, hOverNotTr⟩⟩

/-! ## Transfer atlas and master -/

def wave13GroundingAdequacyTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W13GUA.STRUCTURAL_UNITY"
      .layer0Ground .r2_causalRole
      ``unity_iff ``grounding_unity_necessity_ablation_suite .forbids
      ["uniqueness from connectedness alone", "root existence from local joining alone"]
      "Two independent roots can sustain a common dependent."
      "The nature of each source." "Present dependence graphs."
  , ConstraintTransfer.ofNames "XFER.W13GUA.NECESSARY_SOURCE"
      .r2_causalRole .layer0Ground
      ``one_necessary_source ``unique_necessary_simple_source .prices
      ["a contingent unique source satisfying contingent explanation"]
      "Necessary presence uses explanation of actual contingent beings."
      "The reach of the source in other worlds." "Well-founded, connected, locally joining actuality."
  , ConstraintTransfer.ofNames "XFER.W13GUA.ANCESTOR_SUPPORT"
      .layer0Ground .r9_ultimateTelos
      ``ancestorSupport_iff_roots_godlike ``ancestor_support_iff_source_godlike .prices
      ["attributing modal Godlikeness solely from structural unity"]
      "Each world's filter must contain every actual ancestor cone."
      "Which independent reasons support that filter condition." "A common carrier of beings."
  , ConstraintTransfer.ofNames "XFER.W13GUA.EARTH_LIFT"
      .r1_disposition .layer0Ground
      ``PositivityFilter.positive_lift_iff ``earth_existence_accidental_positivity_witness .shapes
      ["a world-independent positive verdict on the lifted Earth proposition"]
      "The local fiber reads the existence of a particular creature."
      "Which qualities express intrinsic perfections." "Two mutually accessible worlds."
  , ConstraintTransfer.ofNames "XFER.W13GUA.ESSENTIAL_RIGIDITY"
      .layer0Ground .r1_disposition
      ``modal_collapse_iff_positivity_rigidity ``essential_positivity_avoids_modal_collapse .leavesOpen
      ["inferring collapse from rigidity on essential qualities"]
      "Full positivity still detects the accessible alternative."
      "Contingent creation with essential positive qualities." "A fixed principal ultrafilter."
  , ConstraintTransfer.ofNames "XFER.W13GUA.CAUSAL_TRANSFER"
      .r2_causalRole .layer0Ground
      ``accessible_reaches_pure_ground ``naive_property_transfer_refuted .forbids
      ["unrestricted inheritance of composition, contingency, mass, or passive potency"]
      "A simple source can sustain a bounded material composite."
      "Formal or eminent inheritance of pure perfections." "An actual grounding path."
  ]

/-- All general results retain their quantifiers. The concrete alternatives
refer to named orders, rosters, filters, and capacity profiles. -/
def GroundingAdequacyFrontier : Prop :=
  (GroundingAblations ∧ (type_of% @unique_necessary_simple_source) ∧
    (type_of% @worldwise_explanation_iff_crossWorldGroundCompleteness) ∧
    (type_of% @crossWorldGroundCompleteness_iff_omnipotence_scope) ∧ ActualOnlyGrounder ∧
    (type_of% @ancestor_support_iff_source_godlike) ∧ ConstitutiveFailure) ∧
  (EarthWitness ∧ (type_of% @essential_lift_iff_universal) ∧ EssentialSeparation) ∧
  (NaiveTransferCounterexamples ∧ (type_of% @purePerfection_iff_joint_realization) ∧
    (type_of% @purePerfection_transfer_iff_of_antitone_paid) ∧
    (type_of% @purePerfection_transfer_iff_eminent_adequacy) ∧
    (type_of% @allWorlds_purePerfection_transfer_iff_eminent_adequacy) ∧
    ImpersonalCountermodel ∧ AdequacyExamples ∧
    (type_of% coordinatewise_slack_mixed_and_allWorlds_regressions)) ∧
  (∀ {B R C : Type} [Preorder R] [Preorder C] (D : PerfectionDomain B R C), PrincipalDemandBasis D) ∧
  ConstraintTransfer.CatalogOk "XFER.W13GUA." 6 wave13GroundingAdequacyTransfers

theorem wave13_grounding_unity_necessity_and_causal_adequacy_master : GroundingAdequacyFrontier :=
  ⟨⟨grounding_unity_necessity_ablation_suite, @unique_necessary_simple_source,
    @worldwise_explanation_iff_crossWorldGroundCompleteness,
    @crossWorldGroundCompleteness_iff_omnipotence_scope, actual_only_grounder_countermodel,
    @ancestor_support_iff_source_godlike, constitutive_laws_ablation⟩,
   ⟨earth_existence_accidental_positivity_witness, @essential_lift_iff_universal,
    essential_positivity_avoids_modal_collapse⟩,
   ⟨naive_property_transfer_refuted, @purePerfection_iff_joint_realization,
    @purePerfection_transfer_iff_of_antitone_paid,
    @purePerfection_transfer_iff_eminent_adequacy,
    @allWorlds_purePerfection_transfer_iff_eminent_adequacy,
    brute_impersonal_unique_necessary_foundation_countermodel,
    formal_eminent_and_saturated_examples,
    coordinatewise_slack_mixed_and_allWorlds_regressions⟩,
   (fun D => ⟨upper_cone_is_pure D.commonImprovement,
     fun b _ le => (D.scale.monotone le).trans (D.coversFormal b)⟩),
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel)⟩

/-- A strictly eminent source, a concrete dependent, and a pure property of
that dependent jointly realize all premises of the coordinatewise transfer equivalence. -/
theorem wave13_grounding_unity_necessity_and_causal_adequacy_master_witness_nonvacuous :
    ∃ (S : ModalGroundScope Bool (Fin 3) Unit) (D : QualityDomain) (g x : Fin 3)
      (P : QualityProfile → Prop), CrossWorldFoundation S g ∧ S.GroundedActualCreature g x ∧
      PurePerfection P ∧ P (D.formalProfile x) ∧ ¬ P (D.formalProfile g) ∧
      (∃ r, P r ∧ Paid D g r) ∧ EminentAdequacy S D g ∧
      PurePerfectionTransfer S D g := by
  obtain ⟨_, _, ⟨_, _, _, iffAdequate, _, brute, examples, _⟩, _⟩ :=
    wave13_grounding_unity_necessity_and_causal_adequacy_master
  obtain ⟨pureP, realized, _, ⟨adequate, absent, preexists⟩, _⟩ := examples
  obtain ⟨foundation, creature, _⟩ := brute
  exact ⟨twoWorldScope true, gradedDomain 0 2, 0, 1, AllThree, foundation, creature,
    pureP, realized, absent, preexists, adequate,
    (iffAdequate _ _ foundation.1.2.2.1).mpr adequate⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Grounding Unity, Necessity, and Causal Adequacy"
  master := some ``wave13_grounding_unity_necessity_and_causal_adequacy_master
  bridgeIdPrefix := "XFER.W13GUA."
  expectedTransferCount := some 6
  requireAllFourKinds := true
  transfers := AuditTransfer.ofList wave13GroundingAdequacyTransfers
  reachabilityMode := .directPruned
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  requireMasterWitness := true
  requireMasterCoversPublic := true
  extraCouplings := [
    (``exists_root_of_acc_inv, ``crossWorldGroundCompleteness_iff_omnipotence_scope),
    (``no_readout_of_fiber_split, ``brute_impersonal_unique_necessary_foundation_countermodel),
    (``DDF.Foundations.OrderAndLattices.paretoLt_iff_lt, ``coordinatewise_slack_mixed_and_allWorlds_regressions)]
}

end DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy
