import Foundation.ProvabilityLogic.Formula
import Foundation.ProvabilityLogic.Logic
import DDF.Foundations.ModalAndOntology
import DDF.Meta.ModalCollapseMasterTaxonomy

/-!
# Normal modal derivations on accessibility frames

An atom names a set of worlds. Interpreting the Foundation connectives in the
powerset of a DDF frame makes validity meaningful even on an empty carrier.
One freely valued atom suffices to test reflection, persistence, and Löb's law.

The Löb test detects both transitivity and converse well-foundedness. On finite
frames the latter condition reduces to irreflexivity in the presence of
transitivity. Population observations give a separate test for persistence
when several worlds can share a population.
-/

namespace DDF.Groundings.FoundationModalProvabilityBridge

open FFL FFL.ProvabilityLogic
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Meta.ModalCollapseMasterTaxonomy

variable {W α β : Type*}

/-- Interpret Foundation syntax in the powerset algebra of an accessibility frame. -/
def truthSet (F : KripkeFrame W) (V : α → Set W) : Formula α → Set W
  | .atom a => V a
  | .falsum => ∅
  | .imp A B => {w | w ∈ truthSet F V A → w ∈ truthSet F V B}
  | .box A => F.box (truthSet F V A)

/-- Frame validity quantifies over every assignment of sets to the atoms. -/
def Valid (F : KripkeFrame W) (A : Formula α) : Prop :=
  ∀ (V : α → Set W) (w : W), w ∈ truthSet F V A

/-- The four Kripke forcing clauses determine the truth set uniquely.
The relation and valuation can be taken directly from a world-indexed model. -/
theorem forcing_iff_mem_truthSet (F : KripkeFrame W) (V : α → Set W)
    (forces : W → Formula α → Prop)
    (atom : ∀ w a, forces w (.atom a) ↔ w ∈ V a)
    (bot : ∀ w, ¬ forces w .falsum)
    (imp : ∀ w A B, forces w (.imp A B) ↔ (forces w A → forces w B))
    (box : ∀ w A, forces w (.box A) ↔ ∀ v, F.access w v → forces v A)
    (A : Formula α) (w : W) : forces w A ↔ w ∈ truthSet F V A := by
  induction A generalizing w with
  | atom a => exact atom w a
  | falsum => exact iff_false_intro (bot w)
  | imp A B ha hb => exact (imp w A B).trans (imp_congr (ha w) (hb w))
  | box A ha =>
    exact (box w A).trans (forall_congr' fun v => imp_congr_right fun _ => ha v)

theorem truthSet_dia (F : KripkeFrame W) (V : α → Set W) (A : Formula α) :
    truthSet F V A.dia = F.dia (truthSet F V A) := by
  ext w
  change (¬ ∀ v, F.access w v → v ∉ truthSet F V A) ↔ ∃ v, F.access w v ∧ v ∈ truthSet F V A
  classical
  simp only [not_forall, not_not, exists_prop]

theorem truthSet_and (F : KripkeFrame W) (V : α → Set W) (A B : Formula α) :
    truthSet F V (A.and B) = truthSet F V A ∩ truthSet F V B := by
  ext w
  change (¬ (w ∈ truthSet F V A → w ∉ truthSet F V B)) ↔ _
  classical
  simp only [Classical.not_imp, not_not, Set.mem_inter_iff]

/-- Uniform syntactic substitution is exactly revaluation by truth sets. -/
theorem truthSet_subst (F : KripkeFrame W) (V : β → Set W)
    (s : Formula.Substitution α β) (A : Formula α) :
    truthSet F V (Formula.subst s A) = truthSet F (fun a => truthSet F V (s a)) A := by
  induction A with
  | atom | falsum => rfl
  | imp A B ha hb => simp only [Formula.subst_imp, truthSet, ha, hb]
  | box A ha => exact congrArg F.box ha

/-- Add a self-loop at every world while retaining every original edge. -/
def reflexiveClosure (F : KripkeFrame W) : KripkeFrame W :=
  ⟨fun w v => w = v ∨ F.access w v⟩

/-- Foundation's boxdot translation internalizes reflexive closure, at every modal depth. -/
theorem truthSet_boxdotTranslate (F : KripkeFrame W) (V : α → Set W) (A : Formula α) :
    truthSet F V A.boxdotTranslate = truthSet (reflexiveClosure F) V A := by
  induction A with
  | atom | falsum => rfl
  | imp A B ha hb => simp only [Formula.boxdotTranslate_imp, truthSet, ha, hb]
  | box A ha =>
    change truthSet F V (A.boxdotTranslate.and A.boxdotTranslate.box) = _
    rw [truthSet_and]
    change _ ∩ F.box (truthSet F V A.boxdotTranslate) = _
    rw [ha]
    ext w
    constructor
    · rintro ⟨hw, hs⟩ v (rfl | hv)
      · exact hw
      · exact hs v hv
    · intro h
      exact ⟨h w (.inl rfl), fun v hv => h v (.inr hv)⟩

/-! ## Soundness of the official normal calculus -/

/-- A DDF frame with a fixed atom valuation, for Foundation's model interface. -/
structure ValuedFrame (W α : Type*) where
  frame : KripkeFrame W
  valuation : α → Set W

instance : Semantics (ValuedFrame W α) (Formula α) where
  Models M A := ∀ w, w ∈ truthSet M.frame M.valuation A

/-- Each Foundation derivation preserves validity in the fixed DDF model.
The valuation stays fixed through necessitation, while the induction hypothesis
ranges over all worlds. -/
theorem normalOf_sound_at (F : KripkeFrame W) (V : α → Set W) {S : Set (Formula α)}
    (premises : ∀ A ∈ S, ∀ w, w ∈ truthSet F V A) {A : Formula α}
    (proof : Logic.normalOf S ⊢ A) : ∀ w, w ∈ truthSet F V A := by
  change Logic.NormalOf S A at proof
  induction proof with
  | axm h => exact premises _ h
  | mdp _ _ himp harg => exact fun w => himp w (harg w)
  | nec _ h => exact F.necessitation h
  | axiomK => exact fun w => F.axiomK _ _ (a := w)
  | verum => exact fun _ h => h
  | implyK => exact fun _ ha _ => ha
  | implyS => exact fun _ habc hab ha => habc ha (hab ha)
  | andElimL => exact fun _ hab => Classical.byContradiction fun h => hab (fun ha _ => h ha)
  | andElimR => exact fun _ hab => Classical.byContradiction fun h => hab (fun _ hb => h hb)
  | andIntro => exact fun _ ha hb h => h ha hb
  | orIntroL => exact fun _ ha h => False.elim (h ha)
  | orIntroR => exact fun _ hb _ => hb
  | @orElim A _ _ =>
      intro w hac hbc hab
      by_cases ha : w ∈ truthSet F V A
      · exact hac ha
      · exact hbc (hab ha)
  | dne => exact fun _ => Classical.byContradiction

/-- A DDF model is sound for a normal closure precisely when it satisfies
the generating formulas in Foundation's sense of satisfaction of a theory. -/
theorem normalOf_sound_iff_models (M : ValuedFrame W α) (S : Set (Formula α)) :
    FFL.Sound (Logic.normalOf S) M ↔ M ⊧* S := by
  rw [Semantics.modelsSet_iff]
  exact ⟨fun h _ hA => h.sound (Logic.normalOf.axm hA),
    fun h => ⟨fun proof => normalOf_sound_at M.frame M.valuation (fun _ hA => h hA) proof⟩⟩

/-- Lift a derivable implication through any finite number of accessibility steps.
Each successor step uses Foundation's derived rule of box monotonicity. -/
theorem iterated_box_consequence (F : KripkeFrame W) (V : α → Set W) {S : Set (Formula α)}
    (premises : ∀ A ∈ S, ∀ w, w ∈ truthSet F V A) {A B : Formula α}
    (proof : Logic.normalOf S ⊢ A.imp B) (n : ℕ) :
    truthSet F V (Formula.boxItr n A) ⊆ truthSet F V (Formula.boxItr n B) := by
  have lifted : Logic.normalOf S ⊢ (Formula.boxItr n A).imp (Formula.boxItr n B) := by
    induction n with
    | zero => exact proof
    | succ n ih =>
      rw [Formula.boxItr_succ, Formula.boxItr_succ]
      exact Logic.normalOf.box_mono ih
  exact fun w => normalOf_sound_at F V premises lifted w

/-! ## Frame correspondences -/

abbrev letter : Formula Unit := .atom ()
abbrev reflection (A : Formula α) := A.box.imp A
abbrev persistence (A : Formula α) := A.imp A.box
abbrev four (A : Formula α) := A.box.imp A.box.box
abbrev loeb (A : Formula α) := (reflection A).box.imp A.box

private theorem all_letter_sets {p : Set W → Prop} :
    (∀ V : Unit → Set W, p (V ())) ↔ ∀ P, p P :=
  ⟨fun h P => h (fun _ => P), fun h V => h (V ())⟩

theorem valid_reflection_iff (F : KripkeFrame W) :
    Valid F (reflection letter) ↔ Std.Refl F.access :=
  (all_letter_sets (p := fun P => F.box P ⊆ P)).trans F.validT_iff_refl

theorem valid_persistence_iff (F : KripkeFrame W) :
    Valid F (persistence letter) ↔ F.access ≤ Eq :=
  (all_letter_sets (p := fun P => P ⊆ F.box P)).trans F.collapse_iff

theorem valid_four_iff (F : KripkeFrame W) :
    Valid F (four letter) ↔ IsTrans W F.access :=
  (all_letter_sets (p := fun P => F.box P ⊆ F.box (F.box P))).trans F.valid4_iff_trans

/-- At a successor, the boxed reflection premise supplies the induction step.
Transitivity keeps every later successor in the scope of the original premise. -/
private theorem box_loeb_of_wellFounded (F : KripkeFrame W) (trans : IsTrans W F.access)
    (wf : WellFounded (flip F.access)) (P : Set W) :
    F.box {v | v ∈ F.box P → v ∈ P} ⊆ F.box P := by
  intro w hw y
  induction y using wf.induction with
  | h y ih =>
    intro hwy
    exact hw y hwy (fun z hyz => ih z hyz (trans.trans w y z hwy hyz))

/-- Löb validity recovers transitivity by testing the complement of two worlds.
Testing accessibility for the reversed relation then recovers well-foundedness. -/
theorem valid_loeb_iff (F : KripkeFrame W) :
    Valid F (loeb letter) ↔ IsTrans W F.access ∧ WellFounded (flip F.access) := by
  let law (P : Set W) := F.box {v | v ∈ F.box P → v ∈ P} ⊆ F.box P
  change (∀ V : Unit → Set W, law (V ())) ↔ _
  rw [all_letter_sets]
  constructor
  · intro valid
    constructor
    · constructor
      intro w y z hwy hyz
      by_contra hwz
      let P : Set W := {t | t ≠ y ∧ t ≠ z}
      have step : w ∈ F.box {t | t ∈ F.box P → t ∈ P} := by
        intro t hwt ht
        refine ⟨?_, fun eq => hwz (eq ▸ hwt)⟩
        rintro rfl
        exact (ht z hyz).2 rfl
      exact (valid P step y hwy).1 rfl
    · let P : Set W := {t | Acc (flip F.access) t}
      have step (t : W) : t ∈ F.box P → t ∈ P := fun h => Acc.intro t h
      exact ⟨fun w => step w (valid P (fun t _ => step t))⟩
  · rintro ⟨trans, wf⟩ P
    exact box_loeb_of_wellFounded F trans wf P

/-- On finite carriers the single freely valued Löb instance detects precisely
the transitive, irreflexive frames. -/
theorem valid_loeb_finite_iff (F : KripkeFrame W) [Finite W] :
    Valid F (loeb letter) ↔ IsTrans W F.access ∧ Std.Irrefl F.access := by
  rw [valid_loeb_iff]
  constructor
  · rintro ⟨trans, wf⟩
    exact ⟨trans, ⟨fun w => wf.irrefl.irrefl w⟩⟩
  · rintro ⟨trans, irrefl⟩
    let : IsTrans W (flip F.access) := ⟨fun x y z hyx hzy => trans.trans z y x hzy hyx⟩
    let : Std.Irrefl (flip F.access) := ⟨irrefl.irrefl⟩
    exact ⟨trans, Finite.wellFounded_of_trans_of_irrefl _⟩

/-- A frame validates both reflection and Löb exactly when its carrier is empty. -/
theorem reflection_loeb_iff_isEmpty (F : KripkeFrame W) :
    Valid F (reflection letter) ∧ Valid F (loeb letter) ↔ IsEmpty W := by
  constructor
  · rintro ⟨reflectionValid, loebValid⟩
    have refl := (valid_reflection_iff F).mp reflectionValid
    have wf := ((valid_loeb_iff F).mp loebValid).2
    exact ⟨fun w => wf.irrefl.irrefl w (refl.refl w)⟩
  · intro empty
    exact ⟨fun _ w => (empty.false w).elim, fun _ w => (empty.false w).elim⟩

/-- The two families of extra formulas in the normal presentation of GL. -/
def fourLoebSchemes (α : Type*) : Set (Formula α) := Set.range four ∪ Set.range loeb

/-- Characterize frames sound for the entire Foundation normal closure of 4 and Löb.
The reverse direction needs just its one-atom Löb instance. -/
theorem fourLoeb_sound_iff (F : KripkeFrame W) :
    (∀ A : Formula Unit, (Logic.normalOf (fourLoebSchemes Unit) ⊢ A) → Valid F A) ↔
      IsTrans W F.access ∧ WellFounded (flip F.access) := by
  constructor
  · intro sound
    exact (valid_loeb_iff F).mp (sound _ (Logic.normalOf.axm (.inr ⟨letter, rfl⟩)))
  · rintro ⟨trans, wf⟩ A proof V
    apply normalOf_sound_at F V _ proof
    rintro _ (⟨B, rfl⟩ | ⟨B, rfl⟩) w
    · exact fun h => F.valid4_iff_trans.mpr trans (truthSet F V B) h
    · exact fun h => box_loeb_of_wellFounded F trans wf (truthSet F V B) h

/-! ## Population observations and separating frames -/

/-- Validity of one persistence formula tests every world proposition in L4. -/
theorem l4_iff_valid_persistence {C : Type*} (M : CreationModel W C) :
    M.L4 ↔ Valid M.frame (persistence letter) :=
  M.frame.collapse_iff.trans (valid_persistence_iff M.frame).symm

/-- L3 tests the same formula at the actual world, with atoms restricted to
predicates of the population. The restriction can identify distinct worlds. -/
theorem l3_iff_population_persistence {C : Type*} (M : CreationModel W C) (w : W) :
    M.L3 w ↔ ∀ Q : Set (Set C),
      w ∈ truthSet M.frame (fun _ : Unit => M.population ⁻¹' Q) (persistence letter) :=
  M.l3_iff_population_predicates w

/-- On every finite taxonomy row reflection holds. The unrestricted persistence
formula recovers exactly the global-collapse row. -/
theorem taxonomy_frame_tests (a : Level) :
    let F := (Countermodels.model a).toModel.frame
    Valid F (reflection letter) ∧ (Valid F (persistence letter) ↔ a = .globalCollapse) := by
  refine ⟨(valid_reflection_iff _).mpr ⟨(Countermodels.equivalence_access a).refl⟩, ?_⟩
  rw [← l4_iff_valid_persistence]
  exact (Countermodels.exact_row a .globalCollapse).trans (by simp [Level.Entails])

/-- A singleton valuation witnesses the failure of persistence on the reflexive
two-world frame even while every reflection instance holds there. -/
theorem twoWorld_separates :
    Valid KripkeFrame.twoWorld (reflection letter) ∧
      false ∉ truthSet KripkeFrame.twoWorld (fun _ : Unit => {false}) (persistence letter) := by
  obtain ⟨actual, missing⟩ := KripkeFrame.twoWorld_noncollapse
  exact ⟨(valid_reflection_iff _).mpr ⟨KripkeFrame.twoWorld_equivalence.refl⟩,
    fun h => missing (h actual)⟩

/-- A single strict edge with a terminal target. -/
def strictPair : KripkeFrame Bool := ⟨fun w v => w = false ∧ v = true⟩

/-- The strict pair refutes both reflection and persistence while validating Löb. -/
theorem strictPair_separates :
    Valid strictPair (loeb letter) ∧ ¬ Valid strictPair (reflection letter) ∧
      ¬ Valid strictPair (persistence letter) := by
  have irrefl : Std.Irrefl strictPair.access := ⟨fun w h => Bool.noConfusion (h.1.symm.trans h.2)⟩
  have trans : IsTrans Bool strictPair.access :=
    ⟨fun _ _ _ hxy hyz => Bool.noConfusion (hyz.1.symm.trans hxy.2)⟩
  refine ⟨(valid_loeb_finite_iff _).mpr ⟨trans, irrefl⟩, ?_, ?_⟩
  · exact fun h => irrefl.irrefl false (((valid_reflection_iff _).mp h).refl false)
  · exact fun h => Bool.noConfusion (((valid_persistence_iff _).mp h) false true ⟨rfl, rfl⟩)

/-- A single valuation refutes reflection at the terminal world and persistence
at its predecessor. Foundation's countermodel rule turns each failure into
underivability in the normal deduction system with 4 and Löb. -/
theorem fourLoeb_unprovable :
    ¬ (Logic.normalOf (fourLoebSchemes Unit) ⊢ reflection letter) ∧
      ¬ (Logic.normalOf (fourLoebSchemes Unit) ⊢ persistence letter) := by
  let M : ValuedFrame Bool Unit := ⟨strictPair, fun _ => {false}⟩
  have laws := (valid_loeb_iff _).mp strictPair_separates.1
  have : FFL.Sound (Logic.normalOf (fourLoebSchemes Unit)) M :=
    ⟨fun proof => (fourLoeb_sound_iff strictPair).mpr laws _ proof M.valuation⟩
  have absent : true ∉ M.valuation () := by decide
  constructor
  · apply Sound.not_provable_of_countermodel (𝓜 := M)
    intro h
    exact absent (h true (fun _ edge => Bool.noConfusion edge.1))
  · apply Sound.not_provable_of_countermodel (𝓜 := M)
    intro h
    exact absent (h false (Set.mem_singleton false) true ⟨rfl, rfl⟩)

end DDF.Groundings.FoundationModalProvabilityBridge
