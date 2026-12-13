import DeckLocal.Transfer
import Mathlib.Data.List.Permutation

namespace FastChiral.SharpFour

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def mask : Nat → Nat
  | 0 => 12540
  | 1 => 16140
  | 2 | 6 | 8 | 9 => 4096
  | 3 | 7 | 10 | 11 => 8192
  | 4 | 5 => 12288
  | _ => 0

def r (x y : Fin 14) : Prop := (mask x.val).testBit y.val=true
instance : DecidableRel r := fun x y => by unfold r; infer_instance

def reversed (x y : Fin 14) : Prop := r y x
instance : DecidableRel reversed := fun x y => by unfold reversed; infer_instance

private def relation (b : Bool) (x y : Fin 14) : Prop := if b then reversed x y else r x y
private instance (b : Bool) : DecidableRel (relation b) := fun x y => by unfold relation; infer_instance

private def upperCode (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] : List (Fin 14) → Nat
  | [a,b,c,d] => (decide (q a b)).toNat + 2*(decide (q a c)).toNat + 4*(decide (q a d)).toNat +
      8*(decide (q b c)).toNat + 16*(decide (q b d)).toNat + 32*(decide (q c d)).toNat
  | _ => 0

private def orders : Array Nat := #[0,11,15,19,3,7,3,3,20,22,22,23,10,23,23,23,
  8,10,11,11,10,11,11,11,8,10,22,22,10,10,10,11,12,15,14,15,14,15,15,15,
  16,18,17,18,18,18,18,18,16,21,17,17,17,23,19,19,20,21,17,21,21,22,22,23]

private def chooseOrder (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] (l : List (Fin 14)) :=
  (l.permutations'[orders[upperCode q l]!]?).getD l

private theorem choose_perm (q : Fin 14 → Fin 14 → Prop) [DecidableRel q] (l : List (Fin 14)) :
    (chooseOrder q l).Perm l := by
  unfold chooseOrder
  generalize h : (l.permutations'[orders[upperCode q l]!]?) = v
  cases v with
  | none => exact List.Perm.refl _
  | some w => exact List.mem_permutations'.mp (List.mem_of_getElem? h)

private def arrange (b : Bool) (l : List (Fin 14)) :=
  chooseOrder (relation b) (if b then l.reverse else l)

private theorem arranged (b : Bool) (l : List (Fin 14)) : (arrange b l).Perm l := by
  cases b
  · exact choose_perm _ _
  · exact (choose_perm _ _).trans l.reverse_perm

private def cards (b : Bool) :=
  (eventCards 14 4).map (fun l => cardMatrix (relation b) (arrange b l))

private abbrev Matrix := List (List Bool)

private def bump (a : Matrix) : List (Matrix × Nat) → List (Matrix × Nat)
  | [] => [(a,1)]
  | (b,n)::t => if a=b then (b,n+1)::t else (b,n)::bump a t

private def hist : List Matrix → List (Matrix × Nat)
  | [] => []
  | a::t => bump a (hist t)

private def readCount (a : Matrix) (h : List (Matrix × Nat)) : Nat :=
  (h.map (fun z => if z.1=a then z.2 else 0)).sum

private theorem addCount (a b : Matrix) (h : List (Matrix × Nat)) :
    readCount a (bump b h)=(if b=a then 1 else 0)+readCount a h := by
  induction h with
  | nil => by_cases e : b=a <;> simp [readCount,bump,e]
  | cons z t ih =>
    rcases z with ⟨c,n⟩
    by_cases e : b=c <;> by_cases f : b=a <;> by_cases g : c=a <;>
      simp_all [readCount,bump]; omega

private theorem histCount (a : Matrix) (l : List Matrix) : readCount a (hist l)=l.count a := by
  induction l with
  | nil => rfl
  | cons b t ih => simp [hist,addCount,ih,List.count_cons,Nat.add_comm]

#eval ((cards false).length,(hist (cards false)).length,(hist (cards false)).isPerm (hist (cards true)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
private theorem checked : (hist (cards false)).Perm (hist (cards true)) := by decide +kernel

theorem sameFour : SameDeck r reversed 4 := by
  refine ⟨arrange false,arrange true,arranged false,arranged true,?_⟩
  change (cards false).Perm (cards true)
  apply List.perm_iff_count.mpr
  intro m
  rw [←histCount,←histCount]
  exact (checked.map _).sum_eq

private def mark (q : Fin 14 → Fin 14 → Prop) : Prop :=
  ∃ x a b, a≠b ∧ q x a ∧ q x b ∧ ∃ u v, u≠v ∧ q a u ∧ q a v ∧ q b u ∧ q b v

private theorem rightClear : ¬mark reversed := by unfold mark; decide +kernel

theorem chiral : ¬Nonempty (r ≃r reversed) := by
  rintro ⟨e⟩
  apply rightClear
  refine ⟨e 0,e 4,e 5,e.injective.ne (by decide),e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide),
    e 12,e 13,e.injective.ne (by decide),e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide),
    e.map_rel_iff.mpr (by decide),e.map_rel_iff.mpr (by decide)⟩

theorem transitive : ∀ x y z,r x y → r y z → r x z := by decide +kernel
theorem irreflexive : ∀ x,¬r x x := by decide +kernel

#print axioms sameFour
#print axioms chiral

end FastChiral.SharpFour
