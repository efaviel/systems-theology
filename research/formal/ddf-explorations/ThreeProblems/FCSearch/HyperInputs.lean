import FCSearch.Hyper

/-! Bounded evaluations of the pairs and positive cut witnesses. -/

namespace ThreeProblems.FCSearch.Hyper

open ThreeProblems.FCSearch.Screen ThreeProblems.FCSearch.Clique ThreeProblems.FCSearch.Augment

def RangePasses (p : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i = true

theorem passes_of_range {p : Nat → Bool} {lo hi : Nat}
    (tested : (List.range' lo (hi - lo)).all p = true) : RangePasses p lo hi := by
  intro i hlo hhi
  apply List.all_eq_true.mp tested
  apply List.mem_range'.mpr
  exact ⟨i-lo,by omega,by simp; omega⟩

theorem join_ranges {p : Nat → Bool} {lo mid hi : Nat}
    (l : RangePasses p lo mid) (r : RangePasses p mid hi) : RangePasses p lo hi := by
  intro i h1 h2
  by_cases h : i < mid
  · exact l i h1 h
  · exact r i (Nat.le_of_not_gt h) h2

def pairAt (db : Array Pattern) (n : Nat) (pool : Array Nat) (C : Anchor) (i : Nat) : Bool :=
  !C.allowed.testBit i || (List.range i).all fun j => !C.allowed.testBit j || pair C i j ||
    PackedWitness db n (vertex pool i :: vertex pool j :: C.base) (chunk (vertex C.pairs i) j)

def cutAt (db : Array Pattern) (n : Nat) (pool : Array Nat) (r : Record) (i : Nat) : Bool :=
  r.cuts[i]?.any (cutOK db n pool r.anchor.base)

theorem inputs_of_ranges {db : Array Pattern} {n : Nat} {pool : Array Nat} {r : Record}
    (singles : checkSingles db n pool r.anchor = true)
    (pairs : RangePasses (pairAt db n pool r.anchor) 0 pool.size)
    (cuts : RangePasses (cutAt db n pool r) 0 r.cuts.size) :
    (checkSingles db n pool r.anchor && checkPairs db n pool r.anchor &&
      r.cuts.all (cutOK db n pool r.anchor.base)) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨singles,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro i hi
    exact pairs i (Nat.zero_le _) (List.mem_range.mp hi)
  · apply Array.all_eq_true.mpr
    intro i hi
    have h := cuts i (Nat.zero_le i) hi
    simpa [cutAt,hi] using h

end ThreeProblems.FCSearch.Hyper
