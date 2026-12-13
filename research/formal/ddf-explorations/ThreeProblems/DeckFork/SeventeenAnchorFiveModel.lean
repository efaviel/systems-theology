import DeckFork.SeventeenAnchorModFive
import DeckFork.SeventeenAnchorFiveMarks
import Mathlib.Data.ZMod.Defs

/-! Coordinates for two five-cycles and four fixed points. Representatives
of the two invariant nine-cards record the two one-sided attachment signs. -/

namespace DeckFork.SeventeenAnchor.FiveCycle
open Finset DeckLocal.Deletion FourReversal
open scoped Fin.CommRing
abbrev G := Fin 5
abbrev Label := G ⊕ (G ⊕ Fin 4)
abbrev FRel := Fin 4→Fin 4→Prop

def number : Label ≃ Fin 14 :=
  ((Equiv.refl G).sumCongr (finSumFinEquiv (m:=5) (n:=4))).trans finSumFinEquiv

def raw (F : FRel) (d : Fin 4→Mark) (S : Finset G) : Label→Label→Prop
  | .inl i,.inr (.inl j) => j-i∈S
  | .inl _,.inr (.inr x) => leftSign (d x)=2
  | .inr (.inl _),.inr (.inr x) => rightSign (d x)=2
  | .inr (.inr x),.inl _ => leftSign (d x)=0
  | .inr (.inr x),.inr (.inl _) => rightSign (d x)=0
  | .inr (.inr x),.inr (.inr y) => F x y
  | _,_ => False

instance (F : FRel) [DecidableRel F] (d : Fin 4→Mark) (S : Finset G) : DecidableRel (raw F d S) := by
  rintro (i|j|x) (i'|j'|y) <;> unfold raw <;> infer_instance

def rel (F : FRel) (d : Fin 4→Mark) (S : Finset G) (i j : Fin 14) := raw F d S (number.symm i) (number.symm j)

instance (F : FRel) [DecidableRel F] (d : Fin 4→Mark) (S : Finset G) : DecidableRel (rel F d S) :=
  fun x y => inferInstanceAs (Decidable (raw F d S (number.symm x) (number.symm y)))

def turn : Label→Label
  | .inl i => .inl (i+1)
  | .inr (.inl j) => .inr (.inl (j+1))
  | .inr (.inr x) => .inr (.inr x)

theorem number_turn : ∀v,number (turn v)=ModFive.rotate (number v) := by decide +kernel

theorem preserved (F : FRel) (d : Fin 4→Mark) (S : Finset G) (x y : Fin 14) :
    rel F d S (ModFive.rotate x) (ModFive.rotate y) ↔ rel F d S x y := by
  obtain ⟨v,rfl⟩ := number.surjective x
  obtain ⟨w,rfl⟩ := number.surjective y
  simp only [←number_turn,rel,Equiv.symm_apply_apply]
  rcases v with i|j|t <;> rcases w with i'|j'|t' <;> simp [turn,raw]

def block (side : Bool) (i : G) : Label := if side then .inr (.inl i) else .inl i
def point (x : Fin 4) : Label := .inr (.inr x)
def slot (side : Bool) : G ⊕ Fin 4 → Label := Sum.elim (block side) point
def embedding (side : Bool) : G ⊕ Fin 4 ↪ Fin 14 :=
  ⟨fun z => number (slot side z),fun {x y} h => (show ∀ b u v,number (slot b u)=number (slot b v) → u=v by decide +kernel) side x y h⟩

theorem source_set : (univ.map (embedding false))=ModFive.first := by decide +kernel
theorem target_set : (univ.map (embedding true))=ModFive.second := by decide +kernel

theorem shape_embedding {I V : Type} [Fintype I] (p : I→I→Prop) (q : V→V→Prop) (e : I↪V)
    (cmp : ∀i j,q (e i) (e j) ↔ p i j) : shape (restrict q (univ.map e))=shape p := by
  let u (i : I) : ↥(univ.map e) := ⟨e i,mem_map_of_mem e (mem_univ _)⟩
  have on (v : ↥(univ.map e)) : ∃i,u i=v := by
    obtain ⟨i,_,h⟩ := mem_map.1 v.property
    exact ⟨i,Subtype.ext h⟩
  let g : p ≃r restrict q (univ.map e) :=
    ⟨Equiv.ofBijective u ⟨fun _ _ z => e.injective (congrArg Subtype.val z),on⟩,fun {_ _} => cmp _ _⟩
  exact shape_eq_iff.2 ⟨g.symm⟩

def sideSign (s : Bool) : Mark→ℕ := if s then rightSign else leftSign

def flip {V : Type} (r : V→V→Prop) (b : Bool) (x y : V) := if b then r y x else r x y

end DeckFork.SeventeenAnchor.FiveCycle

