import DeckLocal.SeventeenCoverageMachine

/-! A word records the forward Hasse edges along a path or around a cycle.
For a cycle the offset is the number of possible path words on the same carrier. -/

namespace DeckLocal.SeventeenCoverage

def wordBefore (n code : ℕ) (i j : Fin n) : Bool :=
  let cut := 2^(n-1)
  let cycle := cut≤code
  let w := if cycle then code-cut else code
  let upTest := fun (a b : ℕ) =>
    let mask := 2^b-2^a
    let around := (2^n-1)-mask
    ((w &&& mask) == mask) || (decide cycle && ((w &&& around) == 0))
  let downTest := fun (a b : ℕ) =>
    let mask := 2^b-2^a
    let around := (2^n-1)-mask
    ((w &&& mask) == 0) || (decide cycle && ((w &&& around) == around))
  if i < j then upTest i.val j.val else if j < i then downTest j.val i.val else false

def wordRel (n code : ℕ) (i j : Fin n) : Prop := wordBefore n code i j=true

instance (n code : ℕ) : DecidableRel (wordRel n code) :=
  fun _ _ => inferInstanceAs (Decidable (_=true))

def wordScore (n code : ℕ) : ℕ := computed (rows n (wordBefore n code)) 8

theorem wordScore_eq (n code : ℕ) : wordScore n code=walkMoment (wordRel n code) 8 :=
  computed_correct _ _

#print axioms wordScore_eq

end DeckLocal.SeventeenCoverage

