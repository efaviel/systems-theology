import FCNineCover.Facts
import FCNineCover.NineData
import FCNineCover.Degrees
import FCNineCover.Refined
import FCExact.EightData

/-! Invariants of block deletions for the last three eight-point layers. -/

namespace ThreeProblems.FCExact.Hereditary

open ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private theorem weights : ∀ i : Fin 256, nineWeight i = 32^(maskSet 8 i).card := by
  decide +kernel

def intersections : Invariant 8 :=
  intersectionInvariant 8 nineWeight (fun a b _ hb => weights ⟨a &&& b,Nat.and_lt_two_pow a hb⟩)

def deep : Invariant 8 :=
  deepInvariant 8 nineWeight (fun a b _ hb => weights ⟨a &&& b,Nat.and_lt_two_pow a hb⟩)

def pairDegrees (n : Nat) (A : List Nat) : Nat :=
  (List.ofFn fun i : Fin n => (List.ofFn fun j : Fin n =>
    32^((A.map fun a => if a.testBit i.val && a.testBit j.val then 1 else 0).sum)).sum).sum

private def pairValue {n : Nat} (H : Family (Fin n)) : Nat :=
  ∑ i : Fin n, ∑ j : Fin n, 32^(∑ a ∈ H, if i∈a ∧ j∈a then 1 else 0 : Nat)

private theorem pairValue_rename {n : Nat} (e : Equiv.Perm (Fin n)) (H : Family (Fin n)) :
    pairValue (rename e H) = pairValue H := by
  symm
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  have mem (v : Fin n) (a : Finset (Fin n)) : e v ∈ e.finsetCongr a ↔ v∈a := by simp
  simp only [rename,Finset.sum_map,Equiv.coe_toEmbedding,mem]

def pairs (n : Nat) : Invariant n where
  value := pairDegrees n
  agrees := by
    have exactValue {A : List Nat} (ha : Good n A) : pairDegrees n A = pairValue (unpack n A) := by
      unfold pairDegrees pairValue
      rw [Fin.sum_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_ofFn]
      apply Finset.sum_congr rfl
      intro j _
      have h := sum_masks A ha (fun a => if i∈a ∧ j∈a then 1 else 0)
      simpa using h
    intro A B ha hb q
    obtain ⟨e,h⟩ := q
    rw [exactValue ha,exactValue hb,←h,pairValue_rename]

private def forced (x : Nat) (f : Nat → Nat) :=
  match x with
  | 0 => f 0
  | v+1 => f (v+1)

private theorem forced_eq (x : Nat) (f : Nat → Nat) : forced x f = f x := by cases x <;> rfl

def refine (deepKeys pairKeys : List Nat) : Invariant 8 where
  value A := forced (intersections.value A) fun k =>
    if pairKeys.contains k then (pairs 8).value A + 2^70 * deep.value A
    else if deepKeys.contains k then deep.value A else k
  agrees := by
    intro A B ha hb q
    simp only [forced_eq,intersections.agrees ha hb q,deep.agrees ha hb q,(pairs 8).agrees ha hb q]

theorem complete_blocks (b : Finset (Fin 8)) (card : b.card=4) :
    ∃ g ∈ Eight.blocks, g<2^8 ∧ maskSet 8 g=b := by
  obtain ⟨g,h,eq⟩ := Eight.all_four b card
  have bound : Eight.blocks.all (fun z => decide (z<2^8)) := by decide +kernel
  exact ⟨g,h,of_decide_eq_true (List.all_eq_true.mp bound g h),eq⟩

theorem drop_positive {n k : Nat} {keep : List (List Nat)} {r : List Nat}
    (good : ¬ HasDeficientExtension (unpack n r)) (wide : Covers n k (keep++[r])) :
    Covers n k keep := by
  intro H uniform size bad
  obtain ⟨a,ha,e,eq⟩ := wide H uniform size bad
  rcases List.mem_append.mp ha with mem | single
  · exact ⟨a,mem,e,eq⟩
  · have he : a=r := by simpa using single
    subst a
    exact False.elim (good (eq ▸ deficient_rename e bad))

#print axioms pairs
#print axioms refine

end ThreeProblems.FCExact.Hereditary
