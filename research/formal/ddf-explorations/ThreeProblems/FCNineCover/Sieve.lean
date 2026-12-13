import FCNineCover.Two
import FCSeedEight.Sieve

/-!
# Monotone certificates for a fixed eight-point base

A clause consists of incident triples and a permutation into a positive
eight- or seven-point family or a thirteen-block representative. The
subset checker visits only increasing triples from the marked pool.
-/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment ThreeProblems.FCDual
open ThreeProblems.FCSeedEight

def selected (pool : Array Nat) (u : Nat) : List Nat :=
  ((List.range pool.size).filter fun i => u.testBit i).map (vertex pool)

def clause (pool : Array Nat) (base : List Nat) (pos keep : Array (List Nat)) (u w : Nat) : Bool :=
  twoAct pos keep (selected pool u ++ base) w

theorem row_by_scan {pool : Array Nat} {d : ℕ} (A : List Nat) (pos keep : Array (List Nat))
    (t : Table) (good : ∀ a∈A, a < 2^8)
    (pool_full : ∀ t : Finset (Fin 8), t.card = 3 →
      ∃ i < pool.size, maskSet 9 (vertex pool i) = markedBlock t)
    (red : ∀ r ∈ pos, ¬HasDeficientExtension (unpack 9 r))
    (words : t.cells.toList.all (genericCheckCell (clause pool A pos keep)))
    (verified : scanN pool.size t d 0 [0]) : Augment13 A d keep.toList := by
  intro T ht ut H size _ bad
  obtain ⟨L,hL,len,live⟩ := choose_indices pool pool_full (B := unpack 8 A) ut
  rw [ht] at len
  by_contra fail
  refine scanN_covered pool.size t d _ words verified
    (fun i => maskSet 9 (vertex pool i) ∈ H) ?_ L hL len live
  intro u w hw all
  refine fail (twoAct_sound (w:=w) (blocks:=selected pool u ++ A) ?_ size bad red hw)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp ha
  rcases List.mem_append.mp hb with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact all i (List.mem_filter.mp hi).2
  · exact old_in_restore good T h

theorem padded_positive {n : ℕ} (A : List ℕ) (good : ∀ a∈A, a < 2^n)
    (no : ¬HasDeficientExtension (unpack n A)) : ¬HasDeficientExtension (unpack (n+1) A) := by
  intro bad
  apply no (pullback_deficient Fin.castSuccEmb _ bad)
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp ht
  exact mem_maskFamily.mpr ⟨a,ha,(old_mask (good _ ha)).symm⟩

end ThreeProblems.FCNineCover
