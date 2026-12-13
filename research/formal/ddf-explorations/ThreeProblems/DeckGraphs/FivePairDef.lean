import DeckParity.FiveDegrees

/-! Bounded-catalogue evaluation of the cubic pair moment using adjacency masks. -/

namespace DeckGraphs

open DeckParity.FiveDegrees (past pop11)

namespace PairEval

def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

def bits : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (bits n (fun j => f (j+1)))

structure Entry where
  future : ℕ
  past : ℕ
  degree : ℕ
  deriving Inhabited

def entry (m a i : ℕ) : Entry :=
  let p := past m a i
  let f := bits (m+2) (fun j => (past m a j).testBit i)
  ⟨f, p, pop11 f + 2*pop11 p⟩

def cube (i j : Entry) : ℕ :=
  (i.degree + j.degree + 3*pop11 (i.future &&& j.future) +
    5*pop11 (i.past &&& j.past) +
    7*(pop11 (i.future &&& j.past) + pop11 (i.past &&& j.future)))^3

end PairEval

/-- Evaluate each unordered pair once and include each diagonal term once. -/
def fastP (m a : ℕ) : ℕ :=
  let v := Array.ofFn (fun i : Fin (m+2) => PairEval.entry m a i.val)
  PairEval.total (m+2) fun i =>
    let row := v[i]!
    PairEval.cube row row + 2*PairEval.total i (fun j => PairEval.cube row v[j]!)

end DeckGraphs
