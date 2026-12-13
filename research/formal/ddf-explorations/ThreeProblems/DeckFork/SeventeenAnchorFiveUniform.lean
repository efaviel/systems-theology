import DeckFork.SeventeenAnchorFiveNormalize
import DeckLocal.RigidCoreSix

/-! When neither directed comparison block between the moving orbits is
partial, each of the orbits is a true twin class. The quotient then has
at most six vertices, including the four individually fixed points. -/

namespace DeckFork.SeventeenAnchor.FiveCycle
open DeckLocal.RigidCore
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def labelled (q : Fin 14→Fin 14→Prop) (x y : Label) := q (number x) (number y)

theorem labelled_turn {q : Fin 14→Fin 14→Prop}
    (cyc : ∀x y,q (ModFive.rotate x) (ModFive.rotate y) ↔ q x y) (x y : Label) :
    labelled q (turn x) (turn y) ↔ labelled q x y := by
  simpa only [labelled,number_turn] using cyc (number x) (number y)

def PartialBlock (R : Relation) := HasBlock R ∧ MissesBlock R

private theorem constant_block {R : Relation} (h : ¬PartialBlock R) (i j u v : G) :
    R (block false i) (block true j) ↔ R (block false u) (block true v) := by
  constructor <;> intro yes <;> by_contra no
  · exact h ⟨⟨i,j,yes⟩,u,v,no⟩
  · exact h ⟨⟨u,v,yes⟩,i,j,no⟩

theorem uniform_class_bound {q : Fin 14→Fin 14→Prop} (irr : ∀x,¬q x x)
    (tr : ∀{x y z},q x y → q y z → q x z) (cyc : ∀x y,q (ModFive.rotate x) (ModFive.rotate y) ↔ q x y)
    (forward : ¬PartialBlock (labelled q)) (backward : ¬PartialBlock (fun x y => labelled q y x)) :
    Fintype.card (Classes q) ≤ 6 := by
  classical
  let R := labelled q
  have isIrr (v : Label) : ¬R v v := irr _
  have isTr : ∀{x y z},R x y → R y z → R x z := fun h k => tr h k
  have perm := labelled_turn cyc
  have both (s t : Bool) (i j : G) : R (block s i) (block t j) ↔ R (block s 0) (block t 0) := by
    cases s <;> cases t
    · exact iff_of_false (block_antichain isIrr isTr perm _ _ _) (block_antichain isIrr isTr perm _ _ _)
    · exact constant_block forward i j 0 0
    · exact constant_block backward j i 0 0
    · exact iff_of_false (block_antichain isIrr isTr perm _ _ _) (block_antichain isIrr isTr perm _ _ _)
  have row (s : Bool) (i : G) (v : Label) :
      (R (block s 0) v ↔ R (block s i) v) ∧ (R v (block s 0) ↔ R v (block s i)) := by
    rcases v with j|j|x
    · exact ⟨(both s false 0 j).trans (both s false i j).symm,
        (both false s j 0).trans (both false s j i).symm⟩
    · exact ⟨(both s true 0 j).trans (both s true i j).symm,
        (both true s j 0).trans (both true s j i).symm⟩
    · exact ⟨(uniform perm s i x).1.symm,(uniform perm s i x).2.symm⟩
  have twin (s : Bool) (i : G) : classOf q (number (block s 0))=classOf q (number (block s i)) := by
    apply Subtype.ext
    funext w
    obtain ⟨v,rfl⟩ := number.surjective w
    exact Prod.ext (propext (row s i v).1) (propext (row s i v).2)
  let f : Bool ⊕ Fin 4 → Classes q := Sum.elim (fun s => classOf q (number (block s 0)))
    (fun x => classOf q (number (point x)))
  have onto : Function.Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := class_onto q c
    obtain ⟨v,rfl⟩ := number.surjective x
    rcases v with i|j|u
    · exact ⟨.inl false,twin false i⟩
    · exact ⟨.inl true,twin true j⟩
    · exact ⟨.inr u,rfl⟩
  simpa using Fintype.card_le_of_surjective f onto

#print axioms uniform_class_bound
end DeckFork.SeventeenAnchor.FiveCycle

