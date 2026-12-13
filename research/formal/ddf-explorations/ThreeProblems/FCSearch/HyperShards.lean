import FCSearch.Hyper

namespace ThreeProblems.FCSearch.Hyper

/-- Recombine independently computed parts of a branching tape. Definitional
reduction checks both child states, including their indices and pools. -/
theorem replay_join {C : Screen.Anchor} {cuts : Array Cut} {tape : Array Nat}
    {f k Y pc x : Nat} {xs : List Nat}
    (enough : k+1 ≤ (x::xs).length) (split : (tapeAt tape pc).testBit 0 = false)
    (left : replay C cuts tape f k (Y ||| 2^x) (pc+1) (xs.filter (Screen.pair C x)) = true)
    (right : replay C cuts tape f (k+1) Y (tapeAt tape pc / 2) xs = true) :
    replay C cuts tape (f+1) (k+1) Y pc (x::xs) = true := by
  rw [replay]
  simpa only [Nat.not_lt.mpr enough, split, Bool.false_eq_true, ↓reduceIte] using
    (Bool.and_eq_true_iff.mpr ⟨left,right⟩)

end ThreeProblems.FCSearch.Hyper

