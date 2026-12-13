import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Branching

/-! Positive transfers along an implication preserve a lower bound on every
stable family's weighted share. A signed integer evaluates all vertex scores
in radix 2^40. The size bound rules out carries when a leaf reaches zero. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

abbrev TransferTree := ProofTree (List Nat) Unit

def radix : Int := 1099511627776

def price (i : Nat) : Int := ((1 : Nat) <<< (40*i) : Nat)

theorem price_eq (i : Nat) : price i = radix^i := by
  simp only [price, Nat.shiftLeft_eq, one_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rfl

def dot (N : Nat) (f x : Nat → Int) : Int := ∑ i ∈ Finset.range N, f i * x i

theorem code_zero (N : Nat) (f : Nat → Int) (lim : ∀ i < N, |f i| < radix)
    (zero : dot N f price = 0) : ∀ i < N, f i = 0 := by
  induction N generalizing f with
  | zero => simp
  | succ N ih =>
    have eq : dot (N+1) f price =
        f 0 + radix * dot N (fun k => f (k+1)) price := by
      simp only [dot, Finset.sum_range_succ', price_eq, pow_zero, mul_one,
        Finset.mul_sum, pow_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [eq] at zero
    have h := lim 0 (Nat.zero_lt_succ N)
    rw [abs_lt] at h
    have e : f 0 = 0 ∧ dot N (fun k => f (k+1)) price = 0 := by
      dsimp [radix] at h zero
      omega
    intro i hi
    cases i with
    | zero => exact e.1
    | succ i =>
      exact ih (fun k => f (k+1)) (fun k hk => lim _ (by omega)) e.2 i (by omega)

def advance (f : Nat → Int) (a b : Nat) (r : Int) (i : Nat) : Int :=
  f i + (if i=a then r else 0) - (if i=b then r else 0)

theorem dot_advance {N a b : Nat} (ha : a < N) (hb : b < N) (r : Int) (f x : Nat → Int) :
    dot N (advance f a b r) x = dot N f x + r * (x a - x b) := by
  simp only [dot, advance, sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, ha, hb, ite_true]
  ring

def bitValue (B : Nat → Bool) (i : Nat) : Int := if B i then 1 else 0

structure Balance where
  value : Int
  bound : Int

def lower (N : Nat) (B : Nat → Bool) (row : Int) (st : Balance) : Prop :=
  ∃ f : Nat → Int, (∀ i < N, |f i| ≤ st.bound) ∧ dot N f price = st.value ∧
    dot N f (bitValue B) ≤ row

def move (N gen : Nat) (ctx : Decisions) (st : Balance) (word : Nat) : Option Balance :=
  let a := word % N
  let q := word / N
  let u := q % N
  let k := q / N
  let shortcut := k % 2 == 1
  let b := if shortcut then u else a ||| u
  let r : Int := k / 2
  let allowed := if shortcut then ctx.no.testBit a || ctx.yes.testBit b
                 else gen.testBit u || ctx.yes.testBit u
  if a < N ∧ b < N ∧ allowed = true then
    some ⟨st.value + r * (price a - price b), st.bound + r⟩
  else none

theorem move_sound {n : Nat} {A w : List Nat} {ctx : Decisions} {x : Test n A}
    {st st' : Balance} {v : Nat} (hx : Fits ctx (member x))
    (h : lower (2^n) (member x) (cost w x) st)
    (ok : move (2^n) (maskOf A) ctx st v = some st') :
    lower (2^n) (member x) (cost w x) st' := by
  let N := 2^n
  let a := v%N
  let u := v/N%N
  let k := v/N/N
  let s := k%2 == 1
  let b := if s then u else a ||| u
  let r : Int := (k/2 : Nat)
  let allowed := if s then ctx.no.testBit a || ctx.yes.testBit b
                 else (maskOf A).testBit u || ctx.yes.testBit u
  change (if a < N ∧ b < N ∧ allowed = true then
    some ⟨st.value + r * (price a - price b), st.bound+r⟩ else none) = some st' at ok
  split at ok
  next hg =>
    obtain ⟨ha,hb,guard⟩ := hg
    cases ok
    have step (hit : member x a = true) : member x b = true := by
      cases hs : s with
      | true =>
        simp [allowed,hs] at guard
        rcases guard with neg | pos
        · exact (by simpa [hit] using hx.2 a neg : False).elim
        · exact hx.1 _ pos
      | false =>
        have e : b = a ||| u := by simp [b,hs]
        rw [e] at hb ⊢
        exact (test_model n A w ctx x hx).join a u ha hb hit (by simpa [allowed,hs,spec] using guard)
    obtain ⟨f,lim,val,score⟩ := h
    refine ⟨advance f a b r, ?_, ?_, ?_⟩
    · intro i hi
      have hi' := abs_le.mp (lim i hi)
      have rr : 0 ≤ r := Int.natCast_nonneg _
      rw [abs_le]
      simp only [advance]
      split <;> split <;> omega
    · rw [dot_advance ha hb, val]
    · rw [dot_advance ha hb]
      have diff : bitValue (member x) a ≤ bitValue (member x) b := by
        cases h1 : member x a with
        | true => simp [bitValue,h1,step h1]
        | false => cases h2 : member x b <;> simp [bitValue,h1,h2]
      have nr : 0 ≤ r := Int.natCast_nonneg _
      exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos nr (sub_nonpos.mpr diff))).trans score
  next => contradiction

def runMoves (N gen : Nat) (ctx : Decisions) (st : Balance) :
    List Nat → Option Balance
  | [] => some st
  | a :: l => (move N gen ctx st a).bind fun st' => runMoves N gen ctx st' l

theorem runMoves_sound {n : Nat} {A w : List Nat} {ctx : Decisions} {x : Test n A}
    {st st' : Balance} {vs : List Nat} (hx : Fits ctx (member x))
    (h : lower (2^n) (member x) (cost w x) st)
    (ok : runMoves (2^n) (maskOf A) ctx st vs = some st') :
    lower (2^n) (member x) (cost w x) st' := by
  induction vs generalizing st with
  | nil => cases ok; exact h
  | cons a vs ih =>
    simp only [runMoves, Option.bind_eq_some_iff] at ok
    obtain ⟨mid,hm,hn⟩ := ok
    exact ih (move_sound hx h hm) hn

def start (n : Nat) (w : List Nat) : Balance :=
  ⟨dot (2^n) (maskScore n w) price, ∑ i ∈ Finset.range (2^n), |maskScore n w i|⟩

theorem start_sound {n : Nat} {A w : List Nat} (x : Test n A) :
    lower (2^n) (member x) (cost w x) (start n w) := by
  refine ⟨maskScore n w,fun i hi => Finset.single_le_sum (f := fun k => |maskScore n w k|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi), rfl, ?_⟩
  rw [← initial_cut x, empty_potential]
  unfold target
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply le_of_eq
  change (∑ i ∈ Finset.range (2^n), _) = ∑ i ∈ Finset.range (2^n), _
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  rw [pos_spec hl, neg_spec hl]
  cases hv : member x i <;> simp [bitValue,hv]

def leafOK (_ : Decisions) (st : Balance) (_ : Unit) : Bool :=
  st.value == 0 && decide (st.bound < radix)

theorem leaf_sound {N : Nat} {B : Nat → Bool} {row : Int} {st : Balance} {ctx : Decisions}
    (h : lower N B row st) (ok : leafOK ctx st () = true) : 0 ≤ row := by
  obtain ⟨f,lim,value,score⟩ := h
  obtain ⟨hz,hb⟩ : st.value = 0 ∧ st.bound < radix := by simpa [leafOK] using ok
  have vanish := code_zero N f (fun i hi => (lim i hi).trans_lt hb) (value.trans hz)
  have e : dot N f (bitValue B) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [vanish i (Finset.mem_range.mp hi),zero_mul]
  rwa [e] at score

def transferCheck (n : Nat) (A w group : List Nat) (tr : TransferTree) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    group.all (groupOK n A w) &&
    verifyTree (2^n) (action n) (runMoves (2^n) (maskOf A)) leafOK
      (fun _ st => st) (fun _ st => st) tr {} group (start n w)

theorem transfer_forces {n : Nat} {A w group : List Nat} {tr : TransferTree}
    (ok : transferCheck n A w group tr = true) : ¬HasDeficientExtension (maskFamily n A) := by
  obtain ⟨⟨hn,hg⟩,ht⟩ : ((∃ i < n, 0 < pointWeight w i) ∧
      ∀ p ∈ group, groupOK n A w p = true) ∧ _ := by
    simpa [transferCheck, List.any_eq_true, List.all_eq_true] using ok
  apply forcesOfRows hn
  intro x
  apply verifyTree_sound (inv := fun _ y st => lower (2^n) (member y) (cost w y) st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hx h hm => runMoves_sound hx h hm)
    (fun _ _ _ _ _ h hl => leaf_sound h hl)
    (fun p hp => valid_sym (hg p hp)) (fun y _ => start_sound y) ht x (root_fits x)

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk
