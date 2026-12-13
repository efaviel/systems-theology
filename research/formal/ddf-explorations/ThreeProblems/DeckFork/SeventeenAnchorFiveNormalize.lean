import DeckFork.SeventeenAnchorFiveModel

/-! A strict order invariant under two simultaneous five-cycles has
constant attachments to a fixed point. A nonempty incomplete comparison
from the first orbit to the second gives exactly five joint signs. -/

namespace DeckFork.SeventeenAnchor.FiveCycle
open Finset FourReversal
open scoped Fin.CommRing
abbrev Relation := Label→Label→Prop

def shift (t : G) : Label→Label
  | .inl i => .inl (i+t)
  | .inr (.inl j) => .inr (.inl (j+t))
  | .inr (.inr x) => .inr (.inr x)

theorem add_steps : ∀ t : G,shift t=turn^[t.val] := by decide +kernel
theorem shift_period : ∀t : G,(shift t)^[5]=id := by decide +kernel

private theorem iter_rel {R : Relation} {f : Label→Label} (pres : ∀x y,R (f x) (f y) ↔ R x y)
    (k : ℕ) (x y : Label) : R (f^[k] x) (f^[k] y) ↔ R x y := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply',pres] using ih

theorem move {R : Relation} (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (t : G) (x y : Label) :
    R (shift t x) (shift t y) ↔ R x y := by
  rw [add_steps]
  exact iter_rel cyc _ _ _

private theorem no_step {R : Relation} (irr : ∀x,¬R x x) (tr : ∀{x y z},R x y → R y z → R x z)
    (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (t : G) (x : Label) : ¬R x (shift t x) := by
  intro h
  let f := shift t
  have path (k : ℕ) : R x (f^[k+1] x) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      have next := (iter_rel (move cyc t) (k+1) x (f x)).2 h
      exact tr ih next
  have back := path 4
  rw [show f^[4+1]=id from shift_period t] at back
  exact irr x back

theorem block_antichain {R : Relation} (irr : ∀x,¬R x x) (tr : ∀{x y z},R x y → R y z → R x z)
    (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (s : Bool) (i j : G) : ¬R (block s i) (block s j) := by
  have same : shift (j-i) (block s i)=block s j := by cases s <;> simp [block,shift]
  simpa only [same] using no_step irr tr cyc (j-i) (block s i)

theorem uniform {R : Relation} (cyc : ∀x y,R (turn x) (turn y) ↔ R x y)
    (s : Bool) (i : G) (x : Fin 4) :
    (R (block s i) (point x) ↔ R (block s 0) (point x)) ∧
    (R (point x) (block s i) ↔ R (point x) (block s 0)) := by
  have ba : shift i (block s 0)=block s i := by cases s <;> simp [block,shift]
  have po : shift i (point x)=point x := rfl
  exact ⟨by simpa only [ba,po] using move cyc i (block s 0) (point x),
    by simpa only [ba,po] using move cyc i (point x) (block s 0)⟩

def HasBlock (R : Relation) := ∃ i j : G,R (block false i) (block true j)
def MissesBlock (R : Relation) := ∃ i j : G,¬R (block false i) (block true j)

private theorem below_each {R : Relation} (cyc : ∀x y,R (turn x) (turn y) ↔ R x y)
    (hit : HasBlock R) (j : G) : ∃i,R (block false i) (block true j) := by
  obtain ⟨u,v,h⟩ := hit
  have step := (move cyc (j-v) (block false u) (block true v)).2 h
  refine ⟨u+(j-v),?_⟩
  simpa [block,shift] using step

private theorem below_none {R : Relation} (irr : ∀x,¬R x x) (tr : ∀{x y z},R x y → R y z → R x z)
    (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (hit : HasBlock R) (i j : G) :
    ¬R (block true j) (block false i) := by
  obtain ⟨k,h⟩ := below_each cyc hit j
  exact fun rev => block_antichain irr tr cyc false k i (tr h rev)

private def Fits (R : Relation) (x : Fin 4) (d : Mark) :=
  (R (point x) (block false 0) ↔ leftSign d=0) ∧
  (R (block false 0) (point x) ↔ leftSign d=2) ∧
  (R (point x) (block true 0) ↔ rightSign d=0) ∧
  (R (block true 0) (point x) ↔ rightSign d=2)

private theorem has_mark {R : Relation} (irr : ∀x,¬R x x) (tr : ∀{x y z},R x y → R y z → R x z)
    (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (hit : HasBlock R) (miss : MissesBlock R) (x : Fin 4) :
    ∃d,Fits R x d := by
  have asym {v w : Label} (h : R v w) : ¬R w v := fun bad => irr v (tr h bad)
  obtain ⟨u,v,link⟩ := hit
  let A := block false 0
  let B := block true 0
  let z := point x
  have low (h : R z A) : R z B :=
    (uniform cyc true v x).2.1 (tr ((uniform cyc false u x).2.2 h) link)
  have high (h : R B z) : R A z :=
    (uniform cyc false u x).1.1 (tr link ((uniform cyc true v x).1.2 h))
  have gap (h : R z B) : ¬R A z := by
    obtain ⟨a,b,no⟩ := miss
    exact fun yes => no (tr ((uniform cyc false a x).1.2 yes) ((uniform cyc true b x).2.2 h))
  by_cases below : R z A
  · refine ⟨0,?_⟩
    change (R z A ↔ _) ∧ (R A z ↔ _) ∧ (R z B ↔ _) ∧ (R B z ↔ _)
    simp [below,asym below,low below,asym (low below),leftSign,rightSign]
  by_cases above : R B z
  · refine ⟨4,?_⟩
    change (R z A ↔ _) ∧ (R A z ↔ _) ∧ (R z B ↔ _) ∧ (R B z ↔ _)
    simp [below,above,high above,asym above,leftSign,rightSign]
  by_cases left : R z B
  · refine ⟨1,?_⟩
    change (R z A ↔ _) ∧ (R A z ↔ _) ∧ (R z B ↔ _) ∧ (R B z ↔ _)
    simp [below,above,left,gap left,leftSign,rightSign]
  by_cases right : R A z
  · refine ⟨3,?_⟩
    change (R z A ↔ _) ∧ (R A z ↔ _) ∧ (R z B ↔ _) ∧ (R B z ↔ _)
    simp [below,above,left,right,leftSign,rightSign]
  · refine ⟨2,?_⟩
    change (R z A ↔ _) ∧ (R A z ↔ _) ∧ (R z B ↔ _) ∧ (R B z ↔ _)
    simp [below,above,left,right,leftSign,rightSign]

theorem coordinate {R : Relation} (irr : ∀x,¬R x x) (tr : ∀{x y z},R x y → R y z → R x z)
    (cyc : ∀x y,R (turn x) (turn y) ↔ R x y) (hit : HasBlock R) (miss : MissesBlock R) :
    ∃ (d : Fin 4→Mark) (S : Finset G),R=raw (fun x y => R (point x) (point y)) d S := by
  classical
  choose d fits using has_mark irr tr cyc hit miss
  let S := univ.filter fun j : G => R (block false 0) (block true j)
  refine ⟨d,S,?_⟩
  have across (i j : G) : R (block false i) (block true j) ↔ j-i∈S := by
    have step := move cyc i (block false 0) (block true (j-i))
    simpa [S,block,shift] using step
  funext x y
  apply propext
  rcases x with i|j|u <;> rcases y with i'|j'|v
  · exact iff_false_intro (block_antichain irr tr cyc false _ _)
  · exact across _ _
  · exact (uniform cyc false _ _).1.trans (fits v).2.1
  · exact iff_false_intro (below_none irr tr cyc hit _ _)
  · exact iff_false_intro (block_antichain irr tr cyc true _ _)
  · exact (uniform cyc true _ _).1.trans (fits v).2.2.2
  · exact (uniform cyc false _ _).2.trans (fits u).1
  · exact (uniform cyc true _ _).2.trans (fits u).2.2.1
  · rfl

#print axioms coordinate
end DeckFork.SeventeenAnchor.FiveCycle

