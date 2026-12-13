import FCDeficit.Basic

/-! Exhaustive search of the 21 possible two-mark blocks. Each additional edge
supplies one degree at both endpoints, so the seven remaining deficits have
individual capacity `left` and total capacity `2*left`. -/

namespace ThreeProblems.FCDeficit

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeletePair Finset

/-- Seven fields keep the small reflected arithmetic independent of enumeration
over finite types at each search node. -/
structure Gaps where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
deriving DecidableEq

def Gaps.make (p : Fin 7 → Nat) : Gaps := ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6⟩

def Gaps.atPoint (v : Gaps) (i : Fin 7) : Nat :=
  match i.val with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | 3 => v.d
  | 4 => v.e
  | 5 => v.f
  | _ => v.g

theorem Gaps.at_make (p : Fin 7 → Nat) (i : Fin 7) : (Gaps.make p).atPoint i = p i := by
  fin_cases i <;> rfl

def Gaps.total (v : Gaps) : Nat := v.a + v.b + v.c + v.d + v.e + v.f + v.g

def Gaps.admits (v : Gaps) (left : Nat) : Bool :=
  decide (v.total ≤ 2*left) && decide (v.a ≤ left) && decide (v.b ≤ left) &&
  decide (v.c ≤ left) && decide (v.d ≤ left) && decide (v.e ≤ left) &&
  decide (v.f ≤ left) && decide (v.g ≤ left)

private theorem Gaps.total_eq (v : Gaps) : v.total = ∑ i, v.atPoint i := by
  simp [Gaps.total,Fin.sum_univ_succ,Gaps.atPoint,Nat.add_assoc]

theorem Gaps.admits_of (v : Gaps) (S : Finset (Fin 21)) (feasible : ∀ i, v.atPoint i ≤ count S i) :
    v.admits S.card = true := by
  have total : v.total ≤ 2*S.card := by
    rw [v.total_eq,← count_total]
    exact sum_le_sum fun i _ => feasible i
  have cap (i : Fin 7) := (feasible i).trans (count_le S i)
  simp only [Gaps.admits,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨total,cap 0⟩,cap 1⟩,cap 2⟩,cap 3⟩,cap 4⟩,cap 5⟩,cap 6⟩

def Gaps.takeEdge (v : Gaps) (j : Fin 21) : Gaps :=
  Gaps.make fun i => v.atPoint i - hit j i

/-- Branching on an edge preserves the capacity of the target completion. -/
private theorem Gaps.feasible_erase {v : Gaps} {S : Finset (Fin 21)} {j : Fin 21}
    (feasible : ∀ i, v.atPoint i ≤ count S i) (mem : j ∈ S) (i : Fin 7) :
    (v.takeEdge j).atPoint i ≤ count (S.erase j) i := by
  rw [Gaps.takeEdge,Gaps.at_make]
  have h := feasible i
  have e := count_erase mem i
  omega

/-- At a leaf the oracle certifies the mathematical impossibility of exactly
the selected edges. Insufficient edges or degree capacity close a search node. -/
def walk (cut : Nat → Bool) : List (Fin 21) → Nat → Nat → Gaps → Bool
  | _, 0, selected, v => !(v.admits 0) || cut selected
  | [], _+1, _, _ => true
  | j :: js, left+1, selected, v =>
    !(v.admits (left+1)) || decide (js.length < left) ||
      (walk cut js (left+1) selected v &&
       walk cut js left (selected ||| 2^j.val) (v.takeEdge j))

private theorem walk_zero (cut : Nat → Bool) (js : List (Fin 21)) (u : Nat) (v : Gaps) :
    walk cut js 0 u v = (!(v.admits 0) || cut u) := by cases js <;> rfl

private theorem walk_covers (cut : Nat → Bool) (js : List (Fin 21)) (left selected : Nat) (v : Gaps)
    (S : Finset (Fin 21)) (sub : S ⊆ js.toFinset) (size : S.card=left)
    (feasible : ∀ i, v.atPoint i ≤ count S i) (ok : walk cut js left selected v = true) :
    ∃ u, cut u = true ∧ indices u = indices selected ∪ S := by
  induction js generalizing left S selected v with
  | nil =>
    have nilS : S=∅ := by simpa using sub
    subst S
    have zero : left=0 := by simpa using size.symm
    subst left
    refine ⟨selected,?_,by simp⟩
    have can := v.admits_of ∅ feasible
    simpa [walk_zero,show v.admits 0=true from can] using ok
  | cons j js ih =>
    have can : v.admits left=true := size ▸ v.admits_of S feasible
    cases left with
    | zero =>
      have empty := card_eq_zero.mp size
      exact ⟨selected,by simpa [walk_zero,can] using ok,by simp [empty]⟩
    | succ k =>
      have len : k ≤ js.length := by
        have h := (card_le_card sub).trans (List.toFinset_card_le _)
        simp only [List.length_cons] at h
        omega
      obtain ⟨skip,take⟩ := (show walk cut js (k+1) selected v = true ∧
        walk cut js k (selected ||| 2^j.val) (v.takeEdge j) = true from by
        simpa [walk,can,not_lt.mpr len] using ok)
      by_cases hj : j∈S
      · have rem : S.erase j ⊆ js.toFinset := by
          intro a ha
          have h := List.mem_toFinset.mp (sub (mem_of_mem_erase ha))
          exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left (mem_erase.mp ha).1)
        have cardR : (S.erase j).card=k := by rw [card_erase_of_mem hj,size]; omega
        obtain ⟨u,hu,eq⟩ := ih k (selected ||| 2^j.val) (v.takeEdge j) (S.erase j) rem
          cardR (Gaps.feasible_erase feasible hj) take
        refine ⟨u,hu,?_⟩
        rw [eq,indices_insert,insert_union,← union_insert,insert_erase hj]
      · have rem : S ⊆ js.toFinset := by
          intro a ha
          have h := List.mem_toFinset.mp (sub ha)
          exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left (fun eq => hj (eq ▸ ha)))
        exact ih (k+1) selected v S rem size feasible skip

def initial (C Y X : List Nat) : Gaps :=
  Gaps.make fun i => (16-(C.length+X.length)) - (column C i + column Y i + column X i)

def scan (C Y X : List Nat) (cut : Nat → Bool) : Bool :=
  listOk C && listOk Y && listOk X &&
    walk cut (List.finRange 21) (16-(C.length+Y.length+X.length)) 0 (initial C Y X)

/-- Every admissible completion reaches the oracle, independently of the
number of rejected nodes and of the numerical method used at an oracle leaf. -/
theorem safe_of_scan {C Y X : List Nat} {cut : Nat → Bool}
    (checked : scan C Y X cut = true)
    (sound : ∀ u, cut u = true → ¬HasDeficientExtension
      (pairFamily (unpack 7 C) (unpack 7 Y) (unpack 7 X) (chosen u))) :
    Safe (unpack 7 C) (unpack 7 Y) (unpack 7 X) := by
  obtain ⟨⟨⟨cOk,yOk⟩,xOk⟩,walked⟩ := (show ((listOk C = true ∧ listOk Y = true) ∧
    listOk X = true) ∧ _ from by simpa only [scan,Bool.and_eq_true] using checked)
  intro W two size degrees
  obtain ⟨S,eq,sc⟩ := represent W two
  simp only [list_card cOk,list_card yOk,list_card xOk] at size degrees
  have ssize : S.card = 16-(C.length+Y.length+X.length) := by omega
  have feasible (i : Fin 7) : (initial C Y X).atPoint i ≤ count S i := by
    have h := degrees i
    rw [degree_pair,list_degree cOk,list_degree yOk,list_degree xOk,← eq,degree_edges] at h
    rw [initial,Gaps.at_make]
    omega
  obtain ⟨u,hu,mask⟩ := walk_covers cut (List.finRange 21) _ 0 (initial C Y X) S
    (by simp) ssize feasible walked
  have recov : chosen u=W := by
    rw [chosen_eq,mask,indices_zero,empty_union,eq]
  exact recov ▸ sound u hu

#print axioms safe_of_scan

end ThreeProblems.FCDeficit

