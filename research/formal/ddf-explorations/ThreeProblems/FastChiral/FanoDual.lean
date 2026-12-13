import FastChiral.Fano

namespace FastChiral.Fano

private def dot (a b : Nat) : Nat := ((List.range 3).countP (a &&& b).testBit)%2

private def mat (a b c x : Nat) : Nat :=
  (if x.testBit 0 then a else 0) ^^^ (if x.testBit 1 then b else 0) ^^^ (if x.testBit 2 then c else 0)

private def back (a b c v : Nat) : Nat :=
  ((List.range 8).find? (fun w => dot a w==(v%2) && dot b w==((v/2)%2) && dot c w==((v/4)%2))).getD 0

/-- Check the projective correlations on this one marked Fano plane. -/
def correlation : Option (Nat × Nat × Nat) := Id.run do
  for a in [1:8] do
    for b in [1:8] do
      if a != b then
        for c in [1:8] do
          if c != a && c != b && c != (a^^^b) then
            if missing.all (fun (x,y) => missing.contains (back a b c y,mat a b c x)) then
              return some (a,b,c)
  return none

#eval correlation

private def flip : Fin 14 → Fin 14 := ![7,10,11,8,9,12,13,0,3,4,1,2,5,6]

private theorem twice : ∀ i,flip (flip i)=i := by decide +kernel

/-- Exchanging the second and third vector coordinates exchanges points
and lines and preserves all four missing flags. -/
theorem selfDual : Nonempty (examples ≃r Function.swap examples) := by
  let e : Equiv.Perm (Fin 14) := ⟨flip,flip,twice,twice⟩
  have good : ∀ i j,examples (flip j) (flip i) ↔ examples i j := by decide +kernel
  exact ⟨⟨e,fun {i j} => good i j⟩⟩

#print axioms selfDual

end FastChiral.Fano
