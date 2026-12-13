import DeckFork.ForkFutureDegree

/-! A sixteen-event example with matched branch degree pairs and disjoint
proper futures. Its extremal table uses the stem and depends on orientation. -/

namespace DeckFork.GuardExample
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckFork

def before (x y : Fin 16) : Prop :=
  (x = 0 ∧ x ≠ y) ∨ (y = 15 ∧ x ≠ y) ∨
  (1 ≤ x.val ∧ x.val ≤ 6 ∧ 10 ≤ y.val ∧ y.val ≤ 14 ∧
    ¬(x = 2 ∧ (y = 13 ∨ y = 14)) ∧ ¬((x = 5 ∨ x = 6) ∧ y = 11)) ∨
  (x = 1 ∧ (y = 7 ∨ y = 8 ∨ y = 9)) ∨ ((x = 2 ∨ x = 4 ∨ x = 7) ∧ y = 8) ∨
  ((x = 3 ∨ x = 4 ∨ x = 7) ∧ y = 9) ∨ (x = 7 ∧ (y = 10 ∨ y = 11 ∨ y = 12)) ∨
  (x = 8 ∧ y = 10) ∨ (x = 9 ∧ y = 11)

instance : DecidableRel before := fun x y => by unfold before; infer_instance

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

def exampleOrder : BoundedCausalSet (Fin 16) where
  before := before
  irrefl := by decide +kernel
  trans := by
    have all : ∀ x y z, before x y → before y z → before x z := by decide +kernel
    exact fun {x y z} => all x y z
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := 0
  top := 15
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel exampleOrder.before := inferInstanceAs (DecidableRel before)

def exampleFork : MiddleFork exampleOrder where
  stem := 7
  left := 8
  right := 9
  leftBranch := by decide
  rightBranch := by decide
  apart := by decide
  noLeft := by decide
  noRight := by decide
  exhaustive := by decide +kernel

private def isNeutral (t : ForkTag) : Bool := decide (∀ i, t i = (false,false,false))

private def table (t u : ForkTag) : Bool :=
  !((t 1).2.1 && !(t 2).2.1 && isNeutral u || isNeutral t && (u 2).2.2 && !(u 1).2.2)

private theorem armRequirements : OrientedBase exampleFork table := by
  unfold OrientedBase permitted
  decide +kernel

theorem tied_degrees : DeckLocal.Height.label exampleOrder.before exampleFork.left =
    DeckLocal.Height.label exampleOrder.before exampleFork.right := by decide +kernel

theorem disjoint_futures : ¬CommonUpper exampleFork := by unfold CommonUpper; decide +kernel

theorem no_leaf_table : ¬∃ T : ArmTable, OrientedBase exampleFork (fun t u => T (keepArms t) (keepArms u)) := by
  rintro ⟨T,base⟩
  have m2 : ¬IsMiddle exampleOrder.before 2 := by decide +kernel
  have m12 : ¬IsMiddle exampleOrder.before 12 := by decide +kernel
  have m13 : ¬IsMiddle exampleOrder.before 13 := by decide +kernel
  have hit := ((base 2 12 m2 m12).1 (by decide)).2
  have tags : keepArms (attachTag exampleOrder.before (exampleFork.order false) 12) =
      keepArms (attachTag exampleOrder.before (exampleFork.order false) 13) := by decide +kernel
  change T (keepArms (attachTag exampleOrder.before (exampleFork.order false) 2))
    (keepArms (attachTag exampleOrder.before (exampleFork.order false) 12)) = true at hit
  rw [tags] at hit
  have allow : permitted (layer exampleOrder 2) (layer exampleOrder 13) := by unfold permitted; decide +kernel
  exact (by decide : ¬exampleOrder.before 2 13) ((base 2 13 m2 m13).2 ⟨allow,hit⟩)

theorem no_symmetric_table : ¬∃ T : EdgeTable, TableBase exampleFork T := by
  rintro ⟨T,base⟩
  have m2 : ¬IsMiddle exampleOrder.before 2 := by decide +kernel
  have m3 : ¬IsMiddle exampleOrder.before 3 := by decide +kernel
  have m13 : ¬IsMiddle exampleOrder.before 13 := by decide +kernel
  have hit := ((base true 3 13 m3 m13).1 (by decide)).2
  have first : attachTag exampleOrder.before (exampleFork.order true) 3 =
      attachTag exampleOrder.before (exampleFork.order false) 2 := by decide +kernel
  have second : attachTag exampleOrder.before (exampleFork.order true) 13 =
      attachTag exampleOrder.before (exampleFork.order false) 13 := by decide +kernel
  rw [first,second] at hit
  have allow : permitted (layer exampleOrder 2) (layer exampleOrder 13) := by unfold permitted; decide +kernel
  exact (by decide : ¬exampleOrder.before 2 13) ((base false 2 13 m2 m13).2 ⟨allow,hit⟩)

theorem pivot : FuturePivot (m:=15) exampleFork :=
  futurePivot_of_distinct_indegrees (m:=15) exampleFork 10 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem determined_at_nine (Q : BoundedCausalSet (Fin 16)) [DecidableRel Q.before]
    (deck : SameDeck exampleOrder.before Q.before 9) (five : SameFiveInvariants exampleOrder Q) :
    Nonempty (exampleOrder.before ≃r Q.before) :=
  reconstruct_future_pivot (m:=15) exampleFork armRequirements pivot deck (by decide) (by decide) five

#print axioms no_leaf_table
#print axioms no_symmetric_table
#print axioms determined_at_nine
end DeckFork.GuardExample
