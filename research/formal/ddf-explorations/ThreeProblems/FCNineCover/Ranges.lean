import FCNineCover.Facts

namespace ThreeProblems.FCNineCover.Double

def NumRange (P : Nat → Prop) (start count : Nat) : Prop :=
  ∀ i : Nat, start ≤ i → i < start + count → P i

def checkRange (f : Nat → Bool) (start count : Nat) : Bool :=
  (List.range count).all fun j => f (start+j)

theorem range_of_check {f : Nat → Bool} {start count : Nat} (h : checkRange f start count) :
    NumRange (fun i => f i=true) start count := by
  intro i lo hi
  have hj : i-start < count := by omega
  simpa only [Nat.add_sub_of_le lo] using List.all_eq_true.mp h (i-start) (List.mem_range.mpr hj)

theorem NumRange.join {P : Nat → Prop} {start a b : Nat}
    (hl : NumRange P start a) (hr : NumRange P (start+a) b) : NumRange P start (a+b) := by
  intro i lo hi
  by_cases h : i<start+a
  · exact hl i lo h
  · exact hr i (by omega) (by omega)

def AllOn {α : Type} (P : α → Prop) (xs : List α) : Prop := ∀ i∈xs, P i

theorem AllOn.one {α : Type} {P : α → Prop} {x : α} (h : P x) : AllOn P [x] := by
  simpa [AllOn] using h

theorem AllOn.join {α : Type} {P : α → Prop} {l r : List α} (h : AllOn P l) (k : AllOn P r) :
    AllOn P (l++r) := by
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact h _ m
  · exact k _ m

theorem all_join {α : Type} {f : α → Bool} {l r : List α} (hl : l.all f) (hr : r.all f) :
    (l++r).all f := by simp [hl,hr]

end ThreeProblems.FCNineCover.Double

