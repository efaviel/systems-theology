import FCSearch.Colors

/-! Cover a row of compatible right-hand tails by positive rectangles.
Each rectangle requires some left-hand and right-hand blocks. Its bitmap
lists right-hand tails on which all its required blocks occur. -/

namespace ThreeProblems.FCSearch.Rectangles

open ThreeProblems.FCSearch.Colors ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Hyper

structure Box where
  left : Nat
  right : List Nat
  rows : Nat

def columnAt (columns tails : Array Nat) (j : Nat) : Bool :=
  (List.range columns.size).all fun i =>
    !(vertex columns i).testBit j || (vertex tails j).testBit i

def boxOK (columns : Array Nat) (b : Box) : Bool :=
  b.right.all fun i => decide (i < columns.size) && subsetBits b.rows (vertex columns i)

def bank (boxes : Array Box) (x id : Nat) : Nat :=
  match boxes[id]? with
  | none => 0
  | some b => if subsetBits b.left x then b.rows else 0

def coveredBy (boxes : Array Box) (x : Nat) : List Nat → Nat
  | [] => 0
  | i::is => bank boxes x i ||| coveredBy boxes x is

theorem subset_of_bits {a b : Nat} (h : ∀ i, present a i → present b i) : subsetBits a b := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases hi : a.testBit i with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    exact h i hi

private theorem box_bits {columns tails : Array Nat} {b : Box} {j : Nat}
    (cols : columnAt columns tails j) (valid : boxOK columns b) (on : present b.rows j) :
    subsetBits (Fast.pack b.right) (vertex tails j) := by
  apply subset_of_bits
  intro i hi
  have checked := List.all_eq_true.mp valid i ((Fast.pack_bit _ _).mp hi)
  obtain ⟨bound,sub⟩ := Bool.and_eq_true_iff.mp checked
  have c := List.all_eq_true.mp cols i (List.mem_range.mpr (of_decide_eq_true bound))
  have bit := present_of_subset sub on
  change (vertex columns i).testBit j = true at bit
  change (vertex tails j).testBit i = true
  simpa only [bit,Bool.not_true,Bool.false_or] using c

private theorem locate {boxes : Array Box} {x j : Nat} (ids : List Nat)
    (bit : present (coveredBy boxes x ids) j) :
    ∃ b ∈ boxes, subsetBits b.left x ∧ present b.rows j := by
  induction ids with
  | nil => simp [present,coveredBy] at bit
  | cons i is ih =>
    simp only [coveredBy,present,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with first | later
    · cases h : boxes[i]? with
      | none => simp [bank,h] at first
      | some b =>
        by_cases yes : subsetBits b.left x = true
        · exact ⟨b,Array.mem_of_getElem? h,yes,by simpa [present,bank,h,yes] using first⟩
        · simp [bank,h,yes] at first
    · exact ih later

theorem witness {columns tails : Array Nat} {boxes : Array Box} {x guard j : Nat} {ids : List Nat}
    (cols : columnAt columns tails j) (valid : ∀ b ∈ boxes, boxOK columns b = true)
    (live : present guard j) (check : subsetBits guard (coveredBy boxes x ids)) :
    ∃ b ∈ boxes, subsetBits b.left x ∧ subsetBits (Fast.pack b.right) (vertex tails j) := by
  obtain ⟨b,hb,ok,on⟩ := locate ids (present_of_subset check live)
  exact ⟨b,hb,ok,box_bits cols (valid b hb) on⟩

#print axioms witness
end ThreeProblems.FCSearch.Rectangles
