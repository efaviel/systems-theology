import DeckLocal.OverlapsMoments
import DeckLocal.ComponentsBound

/-! A unique middle event can be named using one additional point whenever
the pattern already supplies a predecessor or a successor at its named input. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Overlaps DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

def BetweenSides (r : A → A → Prop) (x : A) : Prop := (∃ y,r y x) ∧ ∃ y,r x y

def Sole (r : A → A → Prop) (m : A) : Prop := BetweenSides r m ∧ ∀ x,BetweenSides r x → x=m

def side (incoming : Bool) (r : A → A → Prop) (x y : A) : Prop := if incoming then r y x else r x y

def mass (incoming : Bool) (r : A → A → Prop) (x : A) : ℕ :=
  (univ.filter (side incoming r x)).card

def pinned (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] (m : A) (i : I) :=
  ((copies H r).filter (fun a => a i=m)).card

def seen (incoming : Bool) (H : I → I → Bool) (i : I) : Prop :=
  ∃ j,(if incoming then H i j else H j i)=true

private def readSide (incoming : Bool) (i : I) (t : Tag I) : ℕ :=
  if (if incoming then (t i).2.2 else (t i).2.1) then 1 else 0

private theorem read_total {r : A → A → Prop} [DecidableRel r] [DecidableEq A]
    (m : A) (unique : Sole r m) (incoming : Bool) (H : I → I → Bool) (i : I) (hit : seen incoming H i) :
    (∑ a ∈ copies H r,∑ y,readSide incoming i (signature r a y))=pinned H r m i * mass incoming r m := by
  classical
  have value (a : I → A) (ha : a∈copies H r) :
      (∑ y,readSide incoming i (signature r a y))=if a i=m then mass incoming r m else 0 := by
    have eval : (∑ y,readSide incoming i (signature r a y))=mass incoming r (a i) := by
      cases incoming <;> simp [readSide,signature,mass,sum_boole] <;>
        apply congrArg Finset.card <;> ext x <;> simp [side]
    rw [eval]
    split_ifs with eq
    · rw [eq]
    · apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro z _ adj
      obtain ⟨j,hj⟩ := hit
      have cmp := (mem_copies.mp ha).2
      apply eq
      apply unique.2
      cases incoming with
      | true => exact ⟨⟨z,adj⟩,⟨a j,of_decide_eq_true ((cmp i j).trans hj)⟩⟩
      | false => exact ⟨⟨a j,of_decide_eq_true ((cmp j i).trans hj)⟩,⟨z,adj⟩⟩
  calc
    _ = ∑ a ∈ copies H r,if a i=m then mass incoming r m else 0 := sum_congr rfl value
    _ = _ := by
      simp [pinned,sum_ite]
      left
      apply congrArg Finset.card
      ext a
      simp

private theorem mass_pos {r : A → A → Prop} {m : A} (unique : Sole r m) (incoming : Bool) :
    0 < mass incoming r m := by
  apply card_pos.mpr
  cases incoming with
  | false =>
    obtain ⟨x,hx⟩ := unique.1.2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  | true =>
    obtain ⟨x,hx⟩ := unique.1.1
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

theorem pinned_eq {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (room : k≤n) {m h : Fin n} (mr : Sole r m) (ms : Sole s h)
    (matchMass : ∀ b,mass b r m=mass b s h) (H : I → I → Bool) (i : I)
    (hit : seen true H i ∨ seen false H i) (budget : Fintype.card I+1≤k) :
    pinned H r m i=pinned H s h i := by
  obtain ⟨b,seenAt⟩ : ∃ b,seen b H i := hit.elim (fun x => ⟨true,x⟩) (fun x => ⟨false,x⟩)
  have eq := one_point_eq deck room H (readSide b i) budget
  rw [read_total m mr b H i seenAt,read_total h ms b H i seenAt,matchMass b] at eq
  exact Nat.eq_of_mul_eq_mul_right (mass_pos ms b) eq

def surviving (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] (m : A) :=
  ((copies H r).filter (fun a => ∀ i,a i≠m)).card

private theorem partition (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] (m : A) :
    surviving H r m+(∑ i,pinned H r m i)=(copies H r).card := by
  classical
  have one (a : I → A) (ha : a∈copies H r) :
      (if ∀ i,a i≠m then 1 else 0) + (∑ i,if a i=m then 1 else 0)=1 := by
    by_cases hit : ∃ i,a i=m
    · obtain ⟨i,hi⟩ := hit
      have agree (j : I) : a j=m ↔ j=i := ⟨fun h => (mem_copies.mp ha).1 (h.trans hi.symm),fun e => e ▸ hi⟩
      simp [agree]
    · push Not at hit
      simp [hit]
  calc
    _ = (∑ a ∈ copies H r, if ∀ i,a i≠m then 1 else 0) +
        ∑ i,∑ a ∈ copies H r,if a i=m then 1 else 0 := by simp [surviving,pinned,sum_boole]
    _ = ∑ a ∈ copies H r,((if ∀ i,a i≠m then 1 else 0)+(∑ i,if a i=m then 1 else 0)) := by
      rw [sum_comm (s:=univ) (t:=copies H r),sum_add_distrib]
    _ = ∑ _a ∈ copies H r,1 := sum_congr rfl one
    _ = _ := by simp

theorem no_isolates {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (room : k≤n) {m h : Fin n} (mr : Sole r m) (ms : Sole s h)
    (matchMass : ∀ b,mass b r m=mass b s h) (H : I → I → Bool)
    (attached : ∀ i,seen true H i ∨ seen false H i) (budget : Fintype.card I+1≤k) :
    surviving H r m=surviving H s h := by
  have sumEq : (∑ i,pinned H r m i)=∑ i,pinned H s h i :=
    sum_congr rfl (fun i _ => pinned_eq deck room mr ms matchMass H i (attached i) budget)
  have total := copy_count_eq deck room H (by omega : Fintype.card I≤k)
  have left := partition H r m
  have right := partition H s h
  omega

#print axioms no_isolates

end
end DeckLocal.SeventeenCoverage.Middle

