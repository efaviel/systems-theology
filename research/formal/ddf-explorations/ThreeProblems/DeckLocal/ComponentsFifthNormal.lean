import DeckLocal.ComponentsFifthTable

namespace DeckLocal.Components

/-- Zero is the fifth point. The two disjoint chains have labels 1,2 and 3,4. -/
def fifthEdge (i j : Fin 6) (x y : Fin 5) : Bool :=
  let a := chainPosition i
  let b := chainPosition j
  match x.val,y.val with
  | 0,1 => a.1
  | 0,2 => a.2.1
  | 1,0 => a.2.2.1
  | 2,0 => a.2.2.2
  | 0,3 => b.1
  | 0,4 => b.2.1
  | 3,0 => b.2.2.1
  | 4,0 => b.2.2.2
  | 1,2 | 3,4 => true
  | _,_ => false

def fifthLabels (i j : Fin 6) : Equiv.Perm (Fin 5) :=
  let sort := if i≤j then Equiv.refl _ else (Equiv.swap 1 3).trans (Equiv.swap 2 4)
  let slide := if min i j=0 ∧ max i j=3 then (Equiv.swap 0 3).trans (Equiv.swap 3 4)
    else if min i j=0 ∧ max i j=5 then Equiv.swap 0 3 else Equiv.refl _
  sort.trans slide

def canonicalFifth (i j : Fin 6) : Fin 6 × Fin 6 :=
  let a := min i j
  let b := max i j
  (a,if a=0 ∧ (b=3 ∨ b=5) then 1 else b)

theorem fifth_to_normal : ∀ (i j : Fin 6) (x y : Fin 5),
    fifthEdge (canonicalFifth i j).1 (canonicalFifth i j).2 (fifthLabels i j x) (fifthLabels i j y) =
      fifthEdge i j x y := by decide +kernel

theorem same_fifth_normal_iso {i j u v : Fin 6} (h : canonicalFifth i j=canonicalFifth u v) :
    Nonempty ((fun x y => fifthEdge i j x y=true) ≃r (fun x y => fifthEdge u v x y=true)) := by
  let e := (fifthLabels i j).trans (fifthLabels u v).symm
  refine ⟨⟨e,?_⟩⟩
  intro x y
  rw [← fifth_to_normal u v, ← fifth_to_normal i j, h]
  simp [e]

#print axioms same_fifth_normal_iso

end DeckLocal.Components
