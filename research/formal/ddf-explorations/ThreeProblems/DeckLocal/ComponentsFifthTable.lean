import DeckLocal.ComponentsFifthPoint

namespace DeckLocal.Components

private abbrev L := Bool × Bool × Bool × Bool
private def occupiesBoth (x y : L) : Bool := (x.2.2.1 || x.2.2.2) && (y.1 || y.2.1)
private def fifthProfile (x y : L) : Nat :=
  let bin (o i : Nat) := 5*o+i
  let block (z : L) := [bin (1+z.2.2.1.toNat) z.1.toNat,bin z.2.2.2.toNat (1+z.2.1.toNat)]
  let out (z : L) := z.1.toNat+z.2.1.toNat
  let inn (z : L) := z.2.2.1.toNat+z.2.2.2.toNat
  (((bin (out x+out y) (inn x+inn y)) :: (block x ++ block y)).map (fun c => (8:Nat)^c)).sum
private def rankCase (i j : Fin 6) : Nat × Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a=0 ∧ (b=3 ∨ b=5) then (0,1) else (a,b)

/-- On the six possible chain attachments the five joint degrees determine
the unordered pair, identifying the three markings of a three-point chain. -/
theorem attachment_profile_rigid : ∀ i j u v : Fin 6,
    occupiesBoth (chainPosition i) (chainPosition j) = false →
    occupiesBoth (chainPosition j) (chainPosition i) = false →
    occupiesBoth (chainPosition u) (chainPosition v) = false →
    occupiesBoth (chainPosition v) (chainPosition u) = false →
    fifthProfile (chainPosition i) (chainPosition j) =
      fifthProfile (chainPosition u) (chainPosition v) → rankCase i j = rankCase u v := by
  decide +kernel

#print axioms attachment_profile_rigid

end DeckLocal.Components
