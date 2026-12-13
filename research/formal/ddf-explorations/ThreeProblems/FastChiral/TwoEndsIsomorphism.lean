import FastChiral.TwoEndsArithmetic

namespace FastChiral.TwoEnds



private theorem touchMap (p : Equiv.Perm Bool) (i : Bool) (a : Tag) :
    touches (p i) (a.map p)=touches i a := by
  cases a <;> simp [touches]

private def classes {T S : Table} (p : Equiv.Perm Bool)
    (h : ∀ a b,T a b=S (a.map p) (b.map p)) : Middle T ≃ Middle S :=
  Equiv.sigmaCongr (Equiv.optionCongr p) (fun a =>
    Equiv.sigmaCongr (Equiv.optionCongr p) (fun b => finCongr (h a b)))

private def align {T S : Table} {B C : Boundary} (p : Equiv.Perm Bool)
    (h : ∀ a b,T a b=S (a.map p) (b.map p))
    (hB : ∀ i j,B i j=C (p i) (p j)) : raw T B ≃r raw S C where
  toEquiv := Equiv.sumCongr p (Equiv.sumCongr (classes p h) p)
  map_rel_iff' := by
    rintro (i|(⟨a,b,i⟩|i)) (j|(⟨c,d,j⟩|j)) <;> try rfl
    · change touches (p i) (c.map p)=true ↔ touches i c=true
      rw [touchMap]
    · change C (p i) (p j)=true ↔ B i j=true
      rw [hB]
    · change touches (p j) (b.map p)=true ↔ touches j b=true
      rw [touchMap]

theorem reversalOfData {T : Table} {B : Boundary} (law : Lawful T B)
    (data : PairData (bothReach T) (row T B) (bothReach (Function.swap T))
      (row (Function.swap T) (Function.swap B))) :
    Nonempty (raw T B ≃r Function.swap (raw T B)) := by
  obtain ⟨s,mt,mb⟩ := mirrorData law data
  let g := align (T:=T) (S:=Function.swap T) (B:=B) (C:=Function.swap B) (turn s) mt mb
  exact ⟨g.trans (transpose T B).symm⟩

#print axioms reversalOfData

end FastChiral.TwoEnds
