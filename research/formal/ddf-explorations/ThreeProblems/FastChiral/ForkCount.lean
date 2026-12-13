import FastChiral.Squares
import DeckLocal.DeletionKelly

namespace FastChiral

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def degrees {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) : List Nat :=
  l.map (fun i => l.countP (fun j => decide (r i j)))

private def flag (d : List Nat) : Nat := if d.count 0=4 ∧ d.count 2=1 then 1 else 0

private def readRows (m : List (List Bool)) : Nat := flag (m.map (List.countP id))

private theorem rows_eq {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) : readRows (cardMatrix r l) = flag (degrees r l) := by
  simp [readRows,cardMatrix,degrees,List.countP_map,Function.comp_def]

private theorem perm_degrees {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l m : List (Fin n)} (h : l.Perm m) : (degrees r l).Perm (degrees r m) := by
  have h' (i : Fin n) : l.countP (fun j => decide (r i j)) = m.countP (fun j => decide (r i j)) :=
    h.countP_eq _
  simp only [degrees,h']
  exact h.map _

def forkCount {n : Nat} (r : Fin n → Fin n → Prop) [DecidableRel r] : Nat :=
  ((eventCards n 5).map (fun l => flag (degrees r l))).sum

theorem forkCount_agrees {n : Nat} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s 5) : forkCount r = forkCount s := by
  obtain ⟨f,g,hf,hg,hm⟩ := h
  have align (q : Fin n → Fin n → Prop) [DecidableRel q] (p : List (Fin n) → List (Fin n))
      (hp : ∀ l,(p l).Perm l) :
      ((eventCards n 5).map (fun l => readRows (cardMatrix q (p l)))).sum=forkCount q := by
    unfold forkCount
    congr 1
    apply List.map_congr_left
    intro l _
    have d := perm_degrees q (hp l)
    simp only [rows_eq,flag,d.count_eq]
  have eq := (hm.map readRows).sum_eq
  simp only [List.map_map,Function.comp_def] at eq
  exact (align r f hf).symm.trans (eq.trans (align s g hg))

#print axioms forkCount_agrees

end FastChiral
