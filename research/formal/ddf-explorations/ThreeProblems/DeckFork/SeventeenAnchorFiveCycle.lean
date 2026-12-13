import DeckFork.SeventeenAnchorFiveModel
import DeckFork.SeventeenAnchorFivePacketGlue

/-! A fourteen-point order with two cyclic blocks and four fixed points
has a reversal whenever its ordinary nine-deck is invariant under reversal.
The attachment signs describe a nonempty incomplete block of comparisons. -/

namespace DeckFork.SeventeenAnchor.FiveCycle
open Finset FourReversal DeckLocal.Deletion
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Fin.CommRing

private theorem slot_cmp (F : FRel) (d : Fin 4→Mark) (S : Finset G) (s b : Bool) (x y : Card) :
    flip (rel F d S) b (embedding s x) (embedding s y) ↔ flip (pointed F (sideSign s ∘ d)) b x y := by
  cases b <;> cases s <;> rcases x with i|t <;> rcases y with j|u <;>
    simp [flip,embedding,rel,slot,block,point,raw,sideSign,pointed]

private theorem restricted (F : FRel) (d : Fin 4→Mark) (S : Finset G) (s b : Bool) :
    shape (restrict (flip (rel F d S) b) (univ.map (embedding s))) =
      shape (flip (pointed F (sideSign s ∘ d)) b) :=
  shape_embedding _ _ _ (slot_cmp F d S s b)

private theorem packet_signs (F : FRel) (d : Fin 4→Mark) (S : Finset G) (b : Bool) :
    ModFive.packet (flip (rel F d S) b) =
      if b then reversedCards F d else signatureCards F d := by
  rw [ModFive.packet,←source_set,←target_set,restricted,restricted]
  cases b <;> rfl

private def reflect (g : Equiv.Perm (Fin 4)) : Label→Label
  | .inl i => .inr (.inl (-i))
  | .inr (.inl j) => .inl (-j)
  | .inr (.inr x) => .inr (.inr (g x))

private theorem reflection {F : FRel} {d : Fin 4→Mark} (S : Finset G) (g : Equiv.Perm (Fin 4))
    (anti : ∀x y,F (g y) (g x) ↔ F x y) (marks : ∀ x,d (g x)=reverseMark (d x)) :
    Nonempty (rel F d S ≃r (fun x y => rel F d S y x)) := by
  let f : Label ≃ Label := ⟨reflect g,reflect g.symm,
    by rintro (i|j|x) <;> simp [reflect],by rintro (i|j|x) <;> simp [reflect]⟩
  let e := number.symm.trans (f.trans number)
  refine ⟨⟨e,?_⟩⟩
  have left0 : ∀ a : Mark,leftSign (reverseMark a)=0 ↔ rightSign a=2 := by decide +kernel
  have left2 : ∀ a : Mark,leftSign (reverseMark a)=2 ↔ rightSign a=0 := by decide +kernel
  have right0 : ∀ a : Mark,rightSign (reverseMark a)=0 ↔ leftSign a=2 := by decide +kernel
  have right2 : ∀ a : Mark,rightSign (reverseMark a)=2 ↔ leftSign a=0 := by decide +kernel
  intro i j
  obtain ⟨x,rfl⟩ := number.surjective i
  obtain ⟨y,rfl⟩ := number.surjective j
  change raw F d S (number.symm (e (number y))) (number.symm (e (number x))) ↔ raw F d S (number.symm (number x)) (number.symm (number y))
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  change raw F d S (reflect g y) (reflect g x) ↔ raw F d S x y
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp [raw,reflect,marks,anti,left0,left2,right0,right2]
  rw [show -x+y=y-x by ring]

theorem no_chiral (F : FRel) [DecidableRel F] (irr : ∀x,¬F x x) (tr : ∀{x y z},F x y → F y z → F x z)
    (d : Fin 4→Mark) (S : Finset G)
    (deck : SameDeck (rel F d S) (fun x y => rel F d S y x) 9) :
    Nonempty (rel F d S ≃r (fun x y => rel F d S y x)) := by
  have same := ModFive.packet_of_reversal (preserved F d S) deck
  have l := packet_signs F d S false
  have r := packet_signs F d S true
  have two : signatureCards F d=reversedCards F d := l.symm.trans (same.trans r)
  obtain ⟨g,anti,marks⟩ := fixed_reversal irr tr d two
  exact reflection S g anti marks

#print axioms no_chiral
end DeckFork.SeventeenAnchor.FiveCycle

