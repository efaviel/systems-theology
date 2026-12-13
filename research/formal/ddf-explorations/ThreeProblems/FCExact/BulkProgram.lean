import FCExact.BulkBits

/-! A checked sequence of conditional point transpositions acting on many
independent eight-point families in parallel. -/

namespace ThreeProblems.FCExact.BulkBits

open ThreeProblems.FCSeedEight.Fast

structure Stage where
  swapId : Nat
  gate : Gate

def stageOK (n : Nat) (s : Stage) : Bool :=
  decide (s.swapId<31) && swaps[s.swapId]?.any (fun t => periodic_gate n t s.gate)

private theorem advance {n inside flag i x : Nat} {s : Stage} {row : List Nat}
    (insideOK : periodic n (2^255-1) inside) (good : stageOK n s)
    (allowed : flat inside flag) (hi : i<n) (base : Realizes row (slice x i)) :
    Realizes row (slice (conditionalMove s.gate flag x) i) := by
  obtain ⟨sz,check⟩ := Bool.and_eq_true_iff.mp good
  cases lbl : swaps[s.swapId]? with
  | none => simp [lbl] at check
  | some t =>
    have ht : periodic_gate n t s.gate := by simpa [lbl] using check
    exact realizes_conditional insideOK allowed hi (of_decide_eq_true sz) lbl ht base

def withNat {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | v+1 => f (v+1)

@[simp] theorem withNat_eq {α : Type} (x : Nat) (f : Nat → α) : withNat x f = f x := by
  cases x <;> rfl
def execute (inside : Nat) (select : Nat → Nat) : List Stage → List Nat → Nat → Option Nat
  | [],_,x => some x
  | _::_,[],x => some x
  | s::ss,a::as,x =>
    if a=0 then execute inside select ss as x else
    withNat (select a) fun f =>
      if flat inside f then
        withNat (conditionalMove s.gate f x) fun y => execute inside select ss as y
      else none

theorem execute_sound {n inside i x y : Nat} {row : List Nat} (s : Nat → Nat)
    (stages : List Stage) (flags : List Nat) (insideOK : periodic n (2^255-1) inside)
    (good : stages.all (stageOK n)) (hi : i<n) (base : Realizes row (slice x i))
    (res : execute inside s stages flags x = some y) : Realizes row (slice y i) := by
  induction stages generalizing flags x with
  | nil =>
    change some x = some y at res
    exact Option.some.inj res ▸ base
  | cons st sts ih =>
    cases flags with
    | nil =>
      change some x = some y at res
      exact Option.some.inj res ▸ base
    | cons a as =>
      simp only [List.all_cons,Bool.and_eq_true] at good
      obtain ⟨head,tail⟩ := good
      by_cases zero : a=0
      · simp only [execute,zero,ite_true] at res
        exact ih _ tail base res
      · by_cases ok : flat inside (s a)
        · simp only [execute,zero,ite_false,withNat_eq,ok,ite_true] at res
          exact ih _ tail (advance insideOK head ok hi base) res
        · simp [execute,zero,ok] at res

def pack : List Nat → Nat
  | [] => 0
  | x :: xs => (x % 2^256) ||| (pack xs <<< 256)

theorem pack_bit (xs : List Nat) (i b x : Nat) (hb : b<256) (h : xs[i]?=some x) :
    (slice (pack xs) i).testBit b = x.testBit b := by
  rw [slice_bit _ _ _ hb]
  induction xs generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero =>
      have eq : a=x := by simpa using h
      simp only [pack,Nat.mul_zero,Nat.zero_add,Nat.testBit_or,Nat.testBit_mod_two_pow,hb,
        decide_true,Bool.true_and,Nat.testBit_shiftLeft,show ¬b≥256 by omega,decide_false,
        Bool.false_and,Bool.or_false,eq]
    | succ i =>
      have pos : 256 ≤ 256*(i+1)+b := by omega
      simp only [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,pos,
        decide_true,Bool.true_and,show ¬256*(i+1)+b<256 by omega,decide_false,
        Bool.false_and,Bool.false_or,show 256*(i+1)+b-256=256*i+b by omega]
      exact ih _ (by simpa using h)

def balance (n : Nat) := (2^(256*n)-1) / (2^256-1)

def sharedInside (n : Nat) := (2^255-1) * balance n

def makeStage (n j : Nat) : Stage :=
  let t := (swaps[j]?).getD default
  ⟨j,⟨t.offset,t.fixed*balance n,t.up*balance n,t.down*balance n⟩⟩

/-- Eight passes of the odd-even sorting network can route all eight points. -/
def network (n : Nat) : List Stage :=
  ([0,13,22,27,7,18,25,0,13,22,27,7,18,25,
    0,13,22,27,7,18,25,0,13,22,27,7,18,25] : List Nat).map (makeStage n)

#print axioms execute_sound
#print axioms pack_bit

end ThreeProblems.FCExact.BulkBits



