import FCSearch.HyperShards

/-! Bitset evaluation for the branching tape. Each replay can be translated
back into the list evaluator used in the augmentation theorem. -/

namespace ThreeProblems.FCSearch.Hyper.Fast

open ThreeProblems.FCSearch.Screen ThreeProblems.FCSearch.Augment
set_option maxHeartbeats 1500000

def pack : List Nat → Nat
  | [] => 0
  | x::xs => 2^x ||| pack xs

theorem pack_bit (xs : List Nat) (i : Nat) : (pack xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    simp only [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def shortage : Nat → Nat → Bool
  | 0,_ => false
  | k+1,A => A == 0 || shortage k (A ^^^ 2^A.log2)

private theorem erase_bit {A x y : Nat} (ne : y ≠ x) :
    (A ^^^ 2^x).testBit y = A.testBit y := by
  simp [Nat.testBit_xor, Ne.symm ne]

theorem shortage_sound {k A : Nat} {s : Finset Nat}
    (fit : ∀ i ∈ s, A.testBit i = true) (few : shortage k A = true) : s.card < k := by
  induction k generalizing A s with
  | zero => simp [shortage] at few
  | succ k ih =>
    simp only [shortage,Bool.or_eq_true,beq_iff_eq] at few
    rcases few with rfl | few
    · have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i hi => by simpa using fit i hi)
      simp [empty]
    · let x := A.log2
      have smaller : (s.erase x).card < k := ih (fun i hi => by
        obtain ⟨ne,hin⟩ := Finset.mem_erase.mp hi
        exact (erase_bit ne).trans (fit i hin)) few
      by_cases hx : x ∈ s
      · rw [Finset.card_erase_of_mem hx] at smaller
        omega
      · rw [Finset.erase_eq_of_notMem hx] at smaller
        omega

def coherent (C : Anchor) (n : Nat) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    (vertex C.neighbors i).testBit j == pair C i j

private theorem coherent_at {C : Anchor} {n i j : Nat} (ok : coherent C n)
    (hi : i < n) (hj : j < n) : (vertex C.neighbors i).testBit j = pair C i j := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj))

def run (C : Anchor) (cuts : Array Cut) (tape : Array Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | fuel,k,Y,pc,A =>
    if shortage k A then true else
    let w := tapeAt tape pc
    if w.testBit 0 then cuts[w/2]?.any fun q => (q.key &&& Y) == q.key else
    match fuel,k with
    | f+1,j+1 =>
      let x := (A ^^^ (A-1)).log2
      let rest := A ^^^ 2^x
      A.testBit x && A % (2^x) == 0 &&
        run C cuts tape f j (Y ||| 2^x) (pc+1) (rest &&& vertex C.neighbors x) &&
        run C cuts tape f (j+1) Y (w/2) rest
    | _,_ => false

private theorem first_bit {A x z : Nat} {xs : List Nat}
    (order : (z::xs).Pairwise (· < ·))
    (bits : ∀ y, A.testBit y = true ↔ y ∈ z::xs)
    (on : A.testBit x = true) (low : A % 2^x = 0) : x = z := by
  have hx := (bits x).mp on
  rcases List.mem_cons.mp hx with e | hx
  · exact e
  · have lt := (List.pairwise_cons.mp order).1 x hx
    have hz := (bits z).mpr List.mem_cons_self
    have e := congrArg (fun u : Nat => u.testBit z) low
    simp [Nat.testBit_mod_two_pow,lt,hz] at e

private theorem tail_bits {A x : Nat} {xs : List Nat}
    (order : (x::xs).Pairwise (· < ·))
    (bits : ∀ y, A.testBit y = true ↔ y ∈ x::xs) (i : Nat) :
    (A ^^^ 2^x).testBit i = true ↔ i ∈ xs := by
  by_cases e : i = x
  · subst i
    have hx := (bits x).mpr List.mem_cons_self
    have hn : x ∉ xs := fun h => Nat.lt_irrefl x ((List.pairwise_cons.mp order).1 x h)
    simp [Nat.testBit_xor, hx, hn]
  · rw [erase_bit e, bits]
    simp [e]

theorem run_implies_replay {C : Anchor} {cuts : Array Cut} {tape : Array Nat} {n : Nat}
    (ok : coherent C n) {f k Y pc A : Nat} {xs : List Nat}
    (order : xs.Pairwise (· < ·)) (bound : ∀ i ∈ xs, i < n)
    (bits : ∀ i, A.testBit i = true ↔ i ∈ xs)
    (checked : run C cuts tape f k Y pc A = true) : replay C cuts tape f k Y pc xs = true := by
  induction f generalizing k Y pc A xs with
  | zero =>
    by_cases insufficient : xs.length < k
    · simp [replay,insufficient]
    have ns : shortage k A = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have z := shortage_sound (s := xs.toFinset)
        (fun i hi => (bits i).mpr (List.mem_toFinset.mp hi)) h
      exact insufficient (by simpa [List.toFinset_card_of_nodup order.nodup] using z)
    cases k <;> cases xs <;> simpa only [run,replay,ns,insufficient,Bool.false_eq_true,
      ↓reduceIte] using checked
  | succ f ih =>
    by_cases insufficient : xs.length < k
    · simp [replay,insufficient]
    have ns : shortage k A = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have z := shortage_sound (s := xs.toFinset)
        (fun i hi => (bits i).mpr (List.mem_toFinset.mp hi)) h
      exact insufficient (by simpa [List.toFinset_card_of_nodup order.nodup] using z)
    by_cases leaf : (tapeAt tape pc).testBit 0 = true
    · cases k <;> cases xs <;> simpa only [run,replay,ns,insufficient,leaf,Bool.false_eq_true,
        ↓reduceIte] using checked
    · cases k with
      | zero => simp [run,ns,leaf] at checked
      | succ k =>
        cases xs with
        | nil => simp at insufficient
        | cons x xs =>
          rw [run] at checked
          simp only [ns,leaf,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq] at checked
          obtain ⟨⟨⟨on,low⟩,left⟩,right⟩ := checked
          have first := first_bit order bits on low
          rw [first] at left right
          have ob := (List.pairwise_cons.mp order).2
          have xb := bound x List.mem_cons_self
          have tb (i) (hi : i ∈ xs) := bound i (List.mem_cons_of_mem x hi)
          have rr := ih ob tb (tail_bits order bits) right
          have ll := ih (ob.filter _) (fun i hi => tb i (List.mem_filter.mp hi).1)
            (fun i => by
              simp only [Nat.testBit_and,Bool.and_eq_true,tail_bits order bits,List.mem_filter]
              exact and_congr_right (fun hin => by rw [coherent_at ok xb (tb i hin)])) left
          rw [replay]
          simp only [insufficient,leaf,Bool.false_eq_true,↓reduceIte,ll,rr,Bool.and_self]

theorem certify {C : Anchor} {cuts : Array Cut} {tape : Array Nat} {n f k Y pc : Nat}
    {xs : List Nat} (ok : coherent C n) (order : xs.Pairwise (· < ·))
    (bound : xs.all (· < n) = true) (checked : run C cuts tape f k Y pc (pack xs) = true) :
    replay C cuts tape f k Y pc xs = true :=
  run_implies_replay ok order (fun i hi => of_decide_eq_true (List.all_eq_true.mp bound i hi))
    (pack_bit xs) checked

end ThreeProblems.FCSearch.Hyper.Fast
