import FCExact.Catalogue
import Std.Tactic.BVDecide.LRAT.Checker

/-! The cardinality clauses used by the direct eight-point SAT certificate. -/

namespace ThreeProblems.FCExact.CardSAT

abbrev Literal := Nat × Bool
abbrev RawClause := List Literal
abbrev LitTest := Nat → Nat → Bool

def counter (g i j : Nat) := 35 + 512*g + 8*i + j

def count (test : LitTest) (chosen : Nat → Bool) (g i : Nat) : Nat :=
  ((Finset.range i).filter (fun z => test g z && chosen z)).card

def assignment (test : LitTest) (chosen : Nat → Bool) (v : Nat) : Bool :=
  if v<35 then chosen v else
    decide ((v-35)%8 ≤ count test chosen ((v-35)/512) (((v-35)%512)/8))

theorem on_atom (test : LitTest) (a : Nat → Bool) {i : Nat} (hi : i<35) :
    assignment test a i = a i := by simp [assignment,hi]

theorem on_counter (test : LitTest) (a : Nat → Bool) (g : Nat) {i j : Nat}
    (hi : i<64) (hj : j<8) :
    assignment test a (counter g i j) = decide (j ≤ count test a g i) := by
  have one : (counter g i j-35)%8=j := by unfold counter; omega
  have two : (counter g i j-35)/512=g := by unfold counter; omega
  have three : ((counter g i j-35)%512)/8=i := by unfold counter; omega
  have large : ¬counter g i j<35 := by unfold counter; omega
  simp [assignment,large,one,two,three]

theorem count_succ (test : LitTest) (a : Nat → Bool) (g i : Nat) :
    count test a g (i+1) = count test a g i + (if test g i && a i then 1 else 0) := by
  rw [count,count,Finset.range_add_one,Finset.filter_insert]
  by_cases h : test g i && a i
  · rw [ite_eq_left h,ite_eq_left h,Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h,ite_eq_right h,Nat.add_zero]

def levels (low g : Nat) := low + (if g=0 then 1 else 0)

def gates (test : LitTest) (g i j : Nat) : List RawClause :=
  let old := counter g i j
  let next := counter g (i+1) j
  let first : RawClause := [(next,false),(old,true)] ++ if test g i then [(i,true)] else []
  let last : RawClause := (if j>1 then [(counter g i (j-1),false)] else []) ++ [(i,false),(next,true)]
  [first] ++
    (if j>1 then [[(next,false),(counter g i (j-1),true)]] else []) ++
    (if g=0 then [[(old,false),(next,true)],last] else [])

def group (test : LitTest) (g low : Nat) : List RawClause :=
  let n := levels low g
  (List.range n).map (fun j => [(counter g 0 (j+1),false)]) ++
  (List.range 35).flatMap (fun i => (List.range n).flatMap (fun j => gates test g i (j+1))) ++
  (if low=0 then [] else [[(counter g 35 low,true)]]) ++
  (if g=0 then [[(counter g 35 n,false)]] else [])

def keyClause (key : Nat) : RawClause :=
  ((List.range 35).filter (fun i => key.testBit i)).map (fun i => (i,false))

def body (test : LitTest) (threshold : Nat → Nat) : List RawClause :=
  (List.range 8).flatMap (fun g => group test g (threshold g))

def raw (test : LitTest) (threshold : Nat → Nat) (positions keys : List Nat) : List RawClause :=
  let counterClauses := (body test threshold).toArray
  positions.filterMap (fun i => counterClauses[i]?) ++ keys.map keyClause

def cnf (cs : List RawClause) : Std.Sat.CNF Nat :=
  ⟨(cs.map Std.Sat.CNF.Clause.ofLiterals).toArray⟩

def Holds (a : Nat → Bool) (c : RawClause) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

theorem satisfied {a : Nat → Bool} {cs : List RawClause} (ok : ∀ c∈cs, Holds a c) :
    (cnf cs).eval a = true := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  have member : c ∈ cs.map Std.Sat.CNF.Clause.ofLiterals := by simpa [cnf] using hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp member
  obtain ⟨l,hl,he⟩ := ok r hr
  simp only [Std.Sat.CNF.Clause.eval,Std.Sat.CNF.Clause.literals_ofLiterals]
  exact List.any_eq_true.mpr ⟨l,hl,beq_iff_eq.mpr he⟩

end ThreeProblems.FCExact.CardSAT

