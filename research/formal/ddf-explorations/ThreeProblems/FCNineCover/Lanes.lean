import FCNineCover.Intersections

/-! # Packing all block-intersection sums into one natural number -/

namespace ThreeProblems.FCNineCover

def traceAt (w : Nat → Nat) (A : List Nat) (b : Nat) : Nat :=
  (A.map fun a => w (a &&& b)).sum

def lanes (w : Nat → Nat) (A : List Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => traceAt w A b + 2^25 * lanes w A bs

theorem lanes_add (w : Nat → Nat) (A B : List Nat) (bs : List Nat) :
    lanes w (A++B) bs = lanes w A bs + lanes w B bs := by
  induction bs with
  | nil => simp [lanes]
  | cons b bs ih =>
    simp only [lanes, traceAt, List.map_append, List.sum_append, ih]
    omega

theorem lanes_columns {w col : Nat → Nat} {bs A : List Nat}
    (h : ∀ a ∈ A, col a = lanes w [a] bs) :
    (A.map col).sum = lanes w A bs := by
  induction A with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    have eqn := lanes_add w [] [] bs
    simp only [List.nil_append] at eqn
    omega
  | cons a A ih =>
    rw [List.map_cons, List.sum_cons, h _ List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact (lanes_add w [a] A bs).symm

theorem lane_at {w : Nat → Nat} (A bs : List Nat) (i b : Nat)
    (hi : bs[i]? = some b) (small : ∀ c∈bs, traceAt w A c < 2^25) :
    ((lanes w A bs >>> (25*i)) % 2^25) = traceAt w A b := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc := small c List.mem_cons_self
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst c
      simpa [lanes, Nat.add_mod] using hc
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi
      have step : lanes w A (c::cs) >>> 25 = lanes w A cs := by
        rw [Nat.shiftRight_eq_div_pow, lanes, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hc, Nat.zero_add]
      rw [show 25*(j+1) = 25 + 25*j by omega, Nat.shiftRight_add, step]
      exact ih j hi (fun z hz => small z (List.mem_cons_of_mem _ hz))

def laneScore (width : Nat → Nat) (p : Nat) (A : List Nat) : Nat :=
  (A.map fun a => ((p >>> (25*width a)) % 2^25)^2).sum

theorem laneScore_correct {w col width : Nat → Nat} (A base : List Nat)
    (columns : ∀ a∈A, col a = lanes w [a] base)
    (small : ∀ c∈base, traceAt w A c < 2^25)
    (index : ∀ a∈A, base[width a]? = some a) :
    laneScore width (A.map col).sum A = intersectionCode w A := by
  rw [lanes_columns columns]
  unfold laneScore intersectionCode
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [lane_at _ _ _ _ (index b hb) small]
  rfl

end ThreeProblems.FCNineCover
