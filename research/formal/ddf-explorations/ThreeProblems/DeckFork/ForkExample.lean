import DeckFork.ForkHub

/-! A single sixteen-event causal set with unequal branches, disjoint proper
branch futures, and a genuinely partial rectangle in its extremal base. -/

namespace DeckFork.Example
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckFork

def before (x y : Fin 16) : Prop :=
  (x = 0 ∧ x ≠ y) ∨ (y = 15 ∧ x ≠ y) ∨
  (1 ≤ x.val ∧ x.val ≤ 6 ∧ 10 ≤ y.val ∧ y.val ≤ 14 ∧ ¬(x = 2 ∧ y = 14)) ∨
  (x = 1 ∧ (y = 7 ∨ y = 8 ∨ y = 9)) ∨
  ((x = 2 ∨ x = 5 ∨ x = 7) ∧ y = 8) ∨ ((x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 7) ∧ y = 9) ∨
  (x = 7 ∧ 10 ≤ y.val ∧ y.val ≤ 14) ∨ (x = 8 ∧ (y = 10 ∨ y = 11)) ∨ (x = 9 ∧ y = 12)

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

private theorem lower2 : layer exampleOrder 2 = .lower := by decide +kernel

private theorem singleton2 : ∀ x, attachTag exampleOrder.before (exampleFork.order false) x =
    attachTag exampleOrder.before (exampleFork.order false) 2 ↔ x = 2 := by decide +kernel

private theorem other_rows : ExceptRow exampleFork 2 (fun _ _ => true) := by
  unfold ExceptRow permitted
  decide +kernel

private theorem unequal : DeckLocal.Height.label exampleOrder.before exampleFork.left ≠
    DeckLocal.Height.label exampleOrder.before exampleFork.right := by decide +kernel

theorem disjoint_branch_futures : ¬CommonUpper exampleFork := by
  unfold CommonUpper
  decide +kernel

theorem no_attachment_table : ¬∃ T : EdgeTable, OrientedBase exampleFork T := by
  rintro ⟨T,base⟩
  have m2 : ¬IsMiddle exampleOrder.before 2 := by decide +kernel
  have m13 : ¬IsMiddle exampleOrder.before 13 := by decide +kernel
  have m14 : ¬IsMiddle exampleOrder.before 14 := by decide +kernel
  have hit := ((base 2 13 m2 m13).1 (by decide)).2
  have same : attachTag exampleOrder.before (exampleFork.order false) 13 =
      attachTag exampleOrder.before (exampleFork.order false) 14 := by decide +kernel
  rw [same] at hit
  have need : permitted (layer exampleOrder 2) (layer exampleOrder 14) := by unfold permitted; decide +kernel
  exact (by decide : ¬exampleOrder.before 2 14) ((base 2 14 m2 m14).2 ⟨need,hit⟩)

theorem determined_at_nine (Q : BoundedCausalSet (Fin 16)) [DecidableRel Q.before]
    (deck : SameDeck exampleOrder.before Q.before 9) (five : SameFiveInvariants exampleOrder Q) :
    Nonempty (exampleOrder.before ≃r Q.before) :=
  reconstruct_one_exceptional_row (m:=15) exampleFork 2 lower2 singleton2 other_rows (.inl unequal)
    deck (by decide) (by decide) five

#print axioms no_attachment_table
#print axioms determined_at_nine
end DeckFork.Example
