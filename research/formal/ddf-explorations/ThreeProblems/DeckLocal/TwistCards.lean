import DeckGraphs.EdgeMoments

/-! A locally computable invariant of one directed card. The matrix
functional is independent of the ordering even when a list repeats points. -/

namespace DeckLocal.Twist

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

abbrev Degree := Nat × Nat

def localDegree {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) (x : Fin n) : Degree :=
  (l.countP (fun y => decide (r x y)), l.countP (fun y => decide (r y x)))

def degrees {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n)) : List Degree :=
  l.map (localDegree r l)

def matrixDegrees (M : List (List Bool)) : List Degree :=
  List.ofFn fun i : Fin M.length => ((M.get i).countP id, M.countP (fun row => row.getD i.val false))

private theorem matrix_degrees {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) : matrixDegrees (cardMatrix r l) = degrees r l := by
  apply List.ext_get
  · simp [matrixDegrees,degrees,cardMatrix]
  · intro i h j
    let a : Fin l.length := ⟨i,by simpa [matrixDegrees,cardMatrix] using h⟩
    change (matrixDegrees (cardMatrix r l))[i] = (degrees r l)[i]
    simp only [matrixDegrees,degrees,cardMatrix,List.getElem_ofFn,List.get_eq_getElem,
      List.getElem_map,List.countP_map,localDegree,Function.comp_apply]
    apply Prod.ext
    · rfl
    · apply List.countP_congr
      intro x _
      have d : (l.map fun y => decide (r x y)).getD i false = decide (r x (l.get a)) := by
        rw [List.getD_eq_getElem _ _ (by simpa using a.isLt),List.getElem_map]
        rfl
      exact (congrArg (fun b : Bool => b = true) d).to_iff

private theorem degree_perm {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l l' : List (Fin n)} (h : l.Perm l') : (degrees r l).Perm (degrees r l') := by
  have f : localDegree r l = localDegree r l' := funext fun x =>
    Prod.ext (h.countP_eq _) (h.countP_eq _)
  simpa only [degrees,f] using h.map (localDegree r l')

theorem cardsDegree_eq {n k : Nat} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s k) (test : List Degree → Bool) (sym : ∀ a b, a.Perm b → test a = test b) :
    (eventCards n k).countP (fun l => test (degrees r l)) =
      (eventCards n k).countP (fun l => test (degrees s l)) := by
  have e := same_deck_preserves_induced_counts r s h (fun M => test (matrixDegrees M))
    (fun q _ a b p => by
      simp only [matrix_degrees]
      exact sym _ _ (degree_perm q p))
  simpa only [matrix_degrees] using e

def degreeKey (v : List Degree) := (v.map (fun d => (10 : Nat)^(10*d.2+d.1))).sum

theorem degreeKey_perm (v w : List Degree) (p : v.Perm w) : degreeKey v=degreeKey w :=
  (p.map _).sum_eq

def degreeCount {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r] (k code : Nat) : Nat :=
  (eventCards n k).countP (fun l => degreeKey (degrees r l) == code)

theorem degreeCount_eq {n k : Nat} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s k) (code : Nat) : degreeCount r k code = degreeCount s k code :=
  cardsDegree_eq h _ (fun a b p => congrArg (· == code) (degreeKey_perm a b p))

#print axioms cardsDegree_eq

end DeckLocal.Twist
