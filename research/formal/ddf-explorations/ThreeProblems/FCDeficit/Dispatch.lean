import FCDeficit.Scan
import FCNineCover.DoubleData
import FCNineCover.CutData

/-! Connect a normalized pair class to its independent completion scan. -/

namespace ThreeProblems.FCDeficit.Dispatch

open ThreeProblems.FCNineCover.Double ThreeProblems.FCDeletePair
open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def stateAt (i : Nat) : Option (Nat × Gaps) :=
  (pairAt i).bind fun p => (marks[p.1]?).bind fun mark =>
    let C := mark.blocks cores
    if listOk C && listOk mark.marked && listOk p.2 then
      some (16-(C.length+mark.marked.length+p.2.length),initial C mark.marked p.2)
    else none

def checkAt (i : Nat) : Bool :=
  (stateAt i).any fun v => walk (cut i) (List.finRange 21) v.1 0 v.2

theorem from_state {i left : Nat} {v : Gaps} (eq : stateAt i = some (left,v))
    (h : walk (cut i) (List.finRange 21) left 0 v = true) : checkAt i=true := by
  simpa [checkAt,eq] using h

theorem safe_at (all : ∀ i, i<7955 → checkAt i=true)
    {i m : Nat} {X : List Nat} {mark : Mark} (hi : i<7955)
    (hp : pairAt i=some (m,X)) (hm : marks[m]?=some mark)
    (sound : ∀ u, cut i u=true → ¬HasDeficientExtension
      (pairFamily (unpack 7 (mark.blocks cores)) (unpack 7 mark.marked) (unpack 7 X) (chosen u))) :
    Safe (unpack 7 (mark.blocks cores)) (unpack 7 mark.marked) (unpack 7 X) := by
  have chk := all i hi
  have row : stateAt i =
      (if listOk (mark.blocks cores) && listOk mark.marked && listOk X then
        some (16-((mark.blocks cores).length+mark.marked.length+X.length),
          initial (mark.blocks cores) mark.marked X) else none) := by
    simp [stateAt,hp,hm]
  rw [checkAt,row] at chk
  by_cases ok : (listOk (mark.blocks cores) && listOk mark.marked && listOk X) = true
  · rw [ite_eq_left ok] at chk
    apply safe_of_scan _ sound
    rw [scan,ok]
    exact chk
  · rw [ite_eq_right ok] at chk
    cases chk

def window (start len : Nat) : Bool :=
  (List.range len).all fun j => checkAt (start+j)

theorem within_window {start len i : Nat} (checked : window start len=true)
    (lo : start ≤ i) (hi : i < start+len) : checkAt i=true := by
  have h := List.all_eq_true.mp checked (i-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using h

theorem one_window {i : Nat} (checked : checkAt i=true) : window i 1=true := by
  simpa [window] using checked

theorem concat_windows {s m n : Nat} (left : window s m=true) (right : window (s+m) n=true) :
    window s (m+n)=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have bound := List.mem_range.mp hj
  by_cases h : j < m
  · apply within_window left <;> omega
  · apply within_window right <;> omega

#print axioms safe_at

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The first root exercises the reflected scan and the stored leaf oracle. -/
theorem first_checked : window 0 1 = true :=
  one_window (from_state (left:=3) (v:=⟨0,0,0,1,1,1,2⟩) (by decide +kernel) (by decide +kernel))

#print axioms first_checked

end ThreeProblems.FCDeficit.Dispatch

