import DDF.Reality.AseityCoverage
import DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy

/-!
# When does the same source ground every world?

All worlds share a carrier. Presence and explanatory priority can vary.
The candidate must actually be ungrounded, universally prior in actuality,
and present everywhere. Its role in the alternatives is the conclusion.
-/

namespace DDF.Reality.AseityTransport

open Relation
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Reality.AseityCoverage
open DDF.UnifiedReality.MetaphysicsAndTheology.GroundingUnityNecessityAndCausalAdequacy
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (GroundingConnected)
open DDF.Foundations.ModalAndOntology (KripkeFrame)

variable {W B K : Type} (S : ModalGroundScope W B K)

def Necessary (x : B) : Prop := ∀ w, (S.order w).present x

def Universal (G : GroundOrder B K) (g : B) : Prop :=
  Aseity G g ∧ ∀ x, G.present x → ReflTransGen G.prior g x

def ExplainsAt (w : W) : Prop :=
  Explains (S.order w) (fun v => (S.order v).present) w

/-- The explanation premise is exactly as strong as necessary presence
of every root at the designated world. -/
theorem explains_iff (w : W) :
    ExplainsAt S w ↔ ∀ r, Aseity (S.order w) r → Necessary S r := by
  constructor
  · exact fun h _ hr => necessary_presence_of_aseity S.order h hr
  · rintro all x px ⟨v, missing⟩
    by_contra none
    exact missing (all x ⟨px, fun a e => none ⟨a, e⟩⟩ v)

private theorem at_root {G : GroundOrder B K} {a r : B} (hr : Aseity G r)
    (p : ReflTransGen G.prior a r) : a = r := by
  rcases p.cases_tail with eq | ⟨x, _, e⟩
  · exact eq.symm
  · exact (hr.2 x e).elim

private theorem no_path {G : GroundOrder B K} {a r : B} (hr : Aseity G r)
    (p : TransGen G.prior a r) : False := by
  obtain ⟨x, _, e⟩ := TransGen.tail'_iff.mp p
  exact hr.2 x e

/-- Starting from the single loss guard removes the termination premise
from the construction of a necessary simple actual source. -/
theorem source_of_loss_equation {r : B}
    (laws : GroundLaws S.actualOrder) (connected : GroundingConnected S.actualOrder)
    (hr : Aseity S.actualOrder r) (joins : ¬ SplitFork S.actualOrder r)
    (solve : ∃! p, Solves {S.actualOrder with present := RootLoss S.actualOrder r} p)
    (ex : ExplainsAt S S.actual) :
    S.NecessarySource r ∧ NonComposition S.actualOrder r ∧ ActusPurus S.actualOrder r := by
  have all := (universal_iff_loss_equation _ (fun e p => laws.sustains e p)
    connected hr joins).mpr solve
  exact ⟨⟨hr, (explains_iff S _).mp ex r hr, all⟩, simplicity_of_aseity laws hr⟩

def CoveredWorlds : Prop := ∀ w, S.frame.access S.actual w → Covers (S.order w)

def RootedWorlds : Prop := ∀ w, S.frame.access S.actual w → ∃ h, Universal (S.order w) h

/-- A different candidate may be tested in each accessible world. -/
theorem rooted_of_loss_equations
    (back : ∀ w, S.frame.access S.actual w → BackwardPresence (S.order w))
    (connected : ∀ w, S.frame.access S.actual w → GroundingConnected (S.order w))
    (tests : ∀ w, S.frame.access S.actual w → ∃ h, Aseity (S.order w) h ∧
      ¬ SplitFork (S.order w) h ∧
      ∃! p, Solves {S.order w with present := RootLoss (S.order w) h} p) :
    RootedWorlds S := by
  intro w hw
  obtain ⟨h, root, joins, solve⟩ := tests w hw
  exact ⟨h, root, (universal_iff_loss_equation (S.order w) (fun e p => back w hw e p)
    (connected w hw) root joins).mpr solve⟩

def WorldExplanations : Prop := ∀ w, S.frame.access S.actual w → ExplainsAt S w

def Rigid (g : B) : Prop := ∀ w, S.frame.access S.actual w → Aseity (S.order w) g

/-- Both endpoints are necessarily present when g is a necessary source.
The intermediate points on the two paths may differ. -/
def Reversal (g : B) (w : W) : Prop :=
  ∃ h, Necessary S h ∧ TransGen S.actualOrder.prior g h ∧ TransGen (S.order w).prior h g

def NoReversal (g : B) : Prop := ∀ w, S.frame.access S.actual w → ¬ Reversal S g w

/-- This only asks about the alternative roots' relation to g. -/
def RootsReach (g : B) : Prop :=
  ∀ w, S.frame.access S.actual w → ∀ h, Aseity (S.order w) h →
    ReflTransGen (S.order w).prior h g

/-- Coverage suffices for the local explanation and cross-world completeness
equivalence. Even backward closure of presence can be omitted here. -/
theorem explanation_iff_complete (cover : CoveredWorlds S) (g : B) :
    S.WorldwiseExplanation g ↔ S.CrossWorldGroundCompleteness g := by
  constructor
  · intro ex w hw x hx
    obtain ⟨h, hh, path⟩ := (covers_iff_locate _).mp (cover w hw) x hx
    have eq : h = g := by
      by_contra ne
      obtain ⟨a, edge⟩ := ex w hw h ⟨hh.1, ne⟩
      exact hh.2 a edge
    exact eq ▸ path
  · intro complete w hw x hx
    have p : ReflTransGen (S.order w).prior g x := complete w hw x hx.1
    obtain ⟨a, _, edge⟩ := p.cases_tail.resolve_left hx.2
    exact ⟨a, edge⟩

theorem scope_iff_universal (g : B) : S.OmnipotenceScope g ↔
    ∀ w, S.frame.access S.actual w → Universal (S.order w) g := by
  constructor
  · intro scope w hw
    refine ⟨(scope w hw).1, fun x hx => ?_⟩
    by_cases eq : x = g
    · subst x
      exact .refl
    · exact ((scope w hw).2 x ⟨hx, eq⟩).to_reflTransGen
  · intro all w hw
    exact ⟨(all w hw).1, fun x hx =>
      (reflTransGen_iff_eq_or_transGen.mp ((all w hw).2 x hx.1)).resolve_left hx.2⟩

theorem scope_iff_coverage_and_completeness {g : B} (present : Necessary S g) :
    S.OmnipotenceScope g ↔ CoveredWorlds S ∧ S.CrossWorldGroundCompleteness g := by
  rw [scope_iff_universal]
  constructor
  · intro all
    exact ⟨fun w hw => (covers_iff_locate _).mpr
      (fun x hx => ⟨g, (all w hw).1, (all w hw).2 x hx⟩), fun w hw => (all w hw).2⟩
  · rintro ⟨cover, complete⟩ w hw
    obtain ⟨h, hh, _⟩ := (covers_iff_locate _).mp (cover w hw) g (present w)
    have eq := at_root hh (a := g) (complete w hw h hh.1)
    exact ⟨eq.symm ▸ hh, complete w hw⟩

/-- If a different necessary being precedes g in an alternative, g strictly
preceded it in actuality. The two directions use distinct world indices. -/
theorem reversal_of_competitor {g h : B} {w : W} (source : S.NecessarySource g)
    (ex : ExplainsAt S w) (hh : Aseity (S.order w) h)
    (hg : ReflTransGen (S.order w).prior h g) (ne : h ≠ g) : Reversal S g w := by
  have necessary := (explains_iff S w).mp ex h hh
  exact ⟨h, necessary,
    (reflTransGen_iff_eq_or_transGen.mp (source.2.2 h (necessary S.actual))).resolve_left ne,
    (reflTransGen_iff_eq_or_transGen.mp hg).resolve_left ne.symm⟩

/-- Exact decomposition even when the alternatives have multiple roots.
A disconnected rival can evade the reversal test, hence the middle clause. -/
theorem scope_iff_three_conditions {g : B} (source : S.NecessarySource g)
    (ex : WorldExplanations S) :
    S.OmnipotenceScope g ↔ CoveredWorlds S ∧ RootsReach S g ∧ NoReversal S g := by
  constructor
  · intro scope
    have all := (scope_iff_universal S g).mp scope
    refine ⟨((scope_iff_coverage_and_completeness S source.2.1).mp scope).1, ?_, ?_⟩
    · intro w hw h hh
      have eq := at_root hh ((all w hw).2 h hh.1)
      rw [eq]
    · rintro w hw ⟨_, _, _, p⟩
      exact no_path (all w hw).1 p
  · rintro ⟨cover, reach, noRev⟩
    apply (scope_iff_coverage_and_completeness S source.2.1).mpr
    refine ⟨cover, fun w hw x hx => ?_⟩
    obtain ⟨h, hh, p⟩ := (covers_iff_locate _).mp (cover w hw) x hx
    have eq : h = g := by
      by_contra ne
      exact noRev w hw (reversal_of_competitor S source (ex w hw) hh (reach w hw h hh) ne)
    exact eq ▸ p

/-- A single alternative admits a sharp diagnostic even when its choice
of universal source is given independently of the actual one. -/
theorem switch_iff_reversal {g h : B} {w : W} (source : S.NecessarySource g)
    (ex : ExplainsAt S w) (alt : Universal (S.order w) h) :
    h ≠ g ↔ Reversal S g w := by
  constructor
  · exact reversal_of_competitor S source ex alt.1 (alt.2 g (source.2.1 w))
  · rintro ⟨_, _, _, p⟩ rfl
    exact no_path alt.1 p

/-- Each world may have a different source a priori. -/
theorem scope_iff_no_reversal {g : B} (source : S.NecessarySource g)
    (ex : WorldExplanations S) (roots : RootedWorlds S) :
    S.OmnipotenceScope g ↔ NoReversal S g := by
  refine ⟨fun scope => ((scope_iff_three_conditions S source ex).mp scope).2.2, ?_⟩
  intro noRev
  apply (scope_iff_universal S g).mpr
  intro w hw
  obtain ⟨h, alt⟩ := roots w hw
  have eq : h = g := by
    by_contra ne
    exact noRev w hw ((switch_iff_reversal S source (ex w hw) alt).mp ne)
  exact eq ▸ alt

theorem rigid_iff_scope (roots : RootedWorlds S) (g : B) :
    Rigid S g ↔ S.OmnipotenceScope g := by
  rw [scope_iff_universal]
  refine ⟨fun rigid w hw => ?_, fun all w hw => (all w hw).1⟩
  obtain ⟨h, alt⟩ := roots w hw
  have hg := rigid w hw
  exact (at_root hg (alt.2 g hg.1)) ▸ alt

theorem necessary_attributes_iff_no_reversal {g : B} (source : S.NecessarySource g)
    (ex : WorldExplanations S) (roots : RootedWorlds S)
    (laws : ∀ w, S.frame.access S.actual w → GroundLaws (S.order w)) :
    (∀ w, S.frame.access S.actual w → Aseity (S.order w) g ∧
      NonComposition (S.order w) g ∧ ActusPurus (S.order w) g) ↔ NoReversal S g := by
  rw [← scope_iff_no_reversal S source ex roots, ← rigid_iff_scope S roots]
  exact ⟨fun all w hw => (all w hw).1,
    fun rigid w hw => ⟨rigid w hw, simplicity_of_aseity (laws w hw) (rigid w hw)⟩⟩

/-! ## Two finite tests of the reversal condition -/

namespace Switch

/-- The actual chain runs 0 to 1 to 2 to 3 to 4.
The alternative runs 2 to 3 to 0 to 1, with 4 absent. -/
def order (w : Bool) : GroundOrder (Fin 5) Unit :=
  simpleOrder (fun i => w = false ∨ i ≠ 4) fun i j =>
    if w then (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 0 ∧ j = 1)
    else i.val + 1 = j.val

def scope : ModalGroundScope Bool (Fin 5) Unit := ⟨KripkeFrame.twoWorld, false, order⟩

theorem laws (w : Bool) : GroundLaws (order w) := by
  refine ⟨?_, False.elim, False.elim, fun _ => Or.inl trivial⟩
  cases w <;> simp [order, simpleOrder]
  decide

private theorem actual : Universal (order false) 0 := by
  have step01 : ReflTransGen (order false).prior 0 1 := .single rfl
  have step02 : ReflTransGen (order false).prior 0 2 := step01.tail rfl
  have step03 : ReflTransGen (order false).prior 0 3 := step02.tail rfl
  refine ⟨⟨Or.inl rfl, fun a e => ?_⟩, fun x _ => ?_⟩
  · change a.val + 1 = 0 at e
    omega
  · fin_cases x
    · exact .refl
    · exact step01
    · exact step02
    · exact step03
    · exact step03.tail rfl

private theorem alt : Universal (order true) 2 := by
  have step23 : ReflTransGen (order true).prior 2 3 := .single (Or.inl ⟨rfl, rfl⟩)
  have step20 : ReflTransGen (order true).prior 2 0 := step23.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨⟨Or.inr (by decide), ?_⟩, fun x hx => ?_⟩
  · simp [order, simpleOrder]
  · fin_cases x
    · exact step20
    · exact step20.tail (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact .refl
    · exact step23
    · exact ((hx.resolve_left Bool.noConfusion) rfl).elim

theorem roots : RootedWorlds scope := by
  rintro (_ | _) _
  · exact ⟨0, actual⟩
  · exact ⟨2, alt⟩

theorem ex : WorldExplanations scope := by
  intro w _
  apply (explains_iff scope w).mpr
  intro x hx v
  cases w
  · have eq : 0 = x := at_root hx (actual.2 _ hx.1)
    exact Or.inr (eq ▸ (by decide : (0 : Fin 5) ≠ 4))
  · have eq : 2 = x := at_root hx (alt.2 _ hx.1)
    exact Or.inr (eq ▸ (by decide : (2 : Fin 5) ≠ 4))

theorem source : scope.NecessarySource 0 :=
  ⟨actual.1, fun _ => Or.inr (by decide), actual.2⟩

/-- The reversal between 0 and 2 has length two in both directions.
The constitutive attributes of 0 persist, and the explanation premise
has a genuine contingent case in 4. -/
theorem role_changes :
    RootedWorlds scope ∧ WorldExplanations scope ∧ scope.NecessarySource 0 ∧
    (∀ w, GroundLaws (scope.order w)) ∧
    scope.actualOrder.present 4 ∧ ¬ (scope.order true).present 4 ∧
    Necessary scope 2 ∧ Aseity (scope.order true) 2 ∧
    TransGen scope.actualOrder.prior 0 2 ∧ TransGen (scope.order true).prior 2 0 ∧
    (∀ x y, scope.actualOrder.prior x y → ¬ (scope.order true).prior y x) ∧
    (∀ w, NonComposition (scope.order w) 0 ∧ ActusPurus (scope.order w) 0) ∧
    ¬ scope.OmnipotenceScope 0 := by
  refine ⟨roots, ex, source, laws, Or.inl rfl, ?_, fun _ => Or.inr (by decide), alt.1,
    TransGen.tail (b := 1) (.single rfl) rfl,
    TransGen.tail (b := 3) (.single (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    ?_, fun w => ⟨fun _ => id, source.2.1 w, trivial, fun _ => id⟩, ?_⟩
  · simp [scope, order, simpleOrder]
  · simp only [ModalGroundScope.actualOrder, scope, order, simpleOrder]
    decide
  · intro all
    have rev := (switch_iff_reversal scope source (ex true trivial) alt).mp (by decide)
    exact (scope_iff_no_reversal scope source ex roots).mp all true trivial rev

end Switch

namespace Dependents

/-- A stable root and two always-present dependents exchanging priority. -/
def order (w : Bool) : GroundOrder (Fin 3) Unit :=
  simpleOrder (fun _ => True) fun i j =>
    (i = 0 ∧ j ≠ 0) ∨ (if w then i = 2 ∧ j = 1 else i = 1 ∧ j = 2)

def scope : ModalGroundScope Bool (Fin 3) Unit := ⟨KripkeFrame.twoWorld, false, order⟩

theorem harmless_reversal :
    scope.OmnipotenceScope 0 ∧ Necessary scope 1 ∧ Necessary scope 2 ∧
    scope.actualOrder.prior 1 2 ∧ (scope.order true).prior 2 1 := by
  refine ⟨?_, fun _ => trivial, fun _ => trivial, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  intro w _
  refine ⟨⟨trivial, ?_⟩, fun x hx => .single (Or.inl ⟨rfl, hx.2⟩)⟩
  cases w <;> simp [scope, order, simpleOrder]

end Dependents

/-- Infinite descent is compatible with all the cross-world conclusions. -/
def infiniteScope : ModalGroundScope Bool ℕ Unit :=
  ⟨KripkeFrame.twoWorld, false, fun _ => exampleG⟩

theorem infinite_rigid :
    (∀ w, ¬ WellFounded (infiniteScope.order w).prior) ∧
    infiniteScope.NecessarySource 0 ∧ infiniteScope.OmnipotenceScope 0 := by
  have hr : Aseity exampleG 0 := ⟨trivial, fun _ e => Nat.lt_irrefl 0 e.1⟩
  have above (x : ℕ) (_ : exampleG.present x) : ReflTransGen exampleG.prior 0 x := by
    by_cases h : x = 0
    · subst x
      exact .refl
    · exact .single ⟨Nat.pos_of_ne_zero h, Or.inl rfl⟩
  exact ⟨fun _ => infinite_example.1, ⟨hr, fun _ => trivial, above⟩,
    (scope_iff_universal infiniteScope 0).mpr (fun _ _ => ⟨hr, above⟩)⟩

end DDF.Reality.AseityTransport
