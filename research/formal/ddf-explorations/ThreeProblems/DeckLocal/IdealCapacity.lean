import DeckLocal.IdealTwinData

/-! Two ambiguous principal ideals and the two ambient bounds are disjoint
from both exclusive predecessor classes. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type} [Fintype α] {r s : α → α → Prop} [DecidableRel r] [DecidableRel s] {a b c d : α}

def exclusive (r : α → α → Prop) [DecidableRel r] (c d : α) : Finset α :=
  univ.filter fun x => r x c ∧ ¬r x d

@[simp] theorem mem_exclusive {x : α} : x∈exclusive r c d ↔ r x c ∧ ¬r x d := by simp [exclusive]

theorem exclusive_same (eqn : inDeg r c=inDeg r d) : (exclusive r c d).card=(exclusive r d c).card := by
  classical
  let C := univ.filter (fun x => r x c)
  let D := univ.filter (fun x => r x d)
  have left : exclusive r c d=C\D := by ext x; simp [C,D]
  have right : exclusive r d c=D\C := by ext x; simp [C,D]
  rw [left,right]
  exact card_sdiff_comm (show C.card=D.card from eqn)

theorem TwoColumns.exclusive_parts (h : TwoColumns r s c d) :
    (exclusive r c d).card=(lost r s c).card+(kept r s c d).card ∧
    (exclusive r d c).card=(lost s r c).card+(kept r s d c).card := by
  classical
  have A : exclusive r c d = lost r s c ∪ kept r s c d := by
    ext x
    have p := h.places x
    by_cases rc : r x c <;> by_cases rd : r x d <;> by_cases sc : s x c <;>
      by_cases sd : s x d <;> simp_all [mark]
  have B : exclusive r d c = lost s r c ∪ kept r s d c := by
    ext x
    have p := h.places x
    by_cases rc : r x c <;> by_cases rd : r x d <;> by_cases sc : s x c <;>
      by_cases sd : s x d <;> simp_all [mark]
  rw [A,B]
  constructor
  · apply card_union_of_disjoint
    exact disjoint_left.mpr (fun x hx hy => (mem_lost.mp hx).2 (mem_kept.mp hy).2.2)
  · apply card_union_of_disjoint
    exact disjoint_left.mpr (fun _ hx hy => (h.swap.loss_data hx).2.1 (mem_kept.mp hy).2.2)

omit [Fintype α] in
theorem Crossing.target_apart (P : BoundedCausalSet α) {a b c d : α}
    (sq : Crossing P.before a b c d) : ¬P.before c d ∧ ¬P.before d c :=
  ⟨fun h => sq.ad (P.trans sq.ac h),fun h => sq.bc (P.trans sq.bd h)⟩

theorem exclusive_capacity (P : BoundedCausalSet α) [DecidableRel P.before]
    (sq : Crossing P.before a b c d) :
    (exclusive P.before c d).card+(exclusive P.before d c).card+4 ≤ Fintype.card α := by
  classical
  obtain ⟨cd,dc⟩ := sq.target_apart P
  have cb : c≠P.bot := fun e => cd (e ▸ P.bot_before d (e ▸ sq.cols.symm))
  have db : d≠P.bot := fun e => dc (e ▸ P.bot_before c (e ▸ sq.cols))
  have ct : c≠P.top := fun e => dc (e ▸ P.before_top d (e ▸ sq.cols.symm))
  have dt : d≠P.top := fun e => cd (e ▸ P.before_top c (e ▸ sq.cols))
  have bt := P.bot_ne_top_of_nontrivial ⟨c,cb⟩
  let A := exclusive P.before c d
  let B := exclusive P.before d c
  let K : Finset α := {c,d,P.bot,P.top}
  have size : K.card=4 := by simp [K,sq.cols,cb,db,ct,dt,bt]
  have ab : Disjoint A B := disjoint_left.mpr fun _ x y => (mem_exclusive.mp x).2 (mem_exclusive.mp y).1
  have avoids (x) (hx : x∈A∪B) : x∉K := by
    have ct' : ¬P.before P.top c := fun h => P.asymm h (P.before_top c ct)
    have dt' : ¬P.before P.top d := fun h => P.asymm h (P.before_top d dt)
    intro h
    simp only [K,mem_insert,mem_singleton] at h
    rcases h with hc|hd|hb|ht
    · rw [hc] at hx
      simp [A,B,P.irrefl,cd] at hx
    · rw [hd] at hx
      simp [A,B,P.irrefl,dc] at hx
    · rw [hb] at hx
      simp [A,B,P.bot_before c cb,P.bot_before d db] at hx
    · rw [ht] at hx
      simp [A,B,ct',dt'] at hx
  have h := card_le_univ ((A∪B)∪K)
  rw [card_union_of_disjoint (disjoint_left.mpr avoids),card_union_of_disjoint ab,size] at h
  exact h

#print axioms exclusive_capacity

end DeckLocal.Ideal

