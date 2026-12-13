import DeckGraphs.EdgeMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An ordinary directed deck through size k+2 gives every kth power
moment of a local integer score on the ordered ends of an edge.
In particular it measures the joint degree colors at both ends. -/

namespace DeckLocal.CoreBound

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

abbrev Score := Bool → Bool → Bool → Bool → ℕ

def localScore (H : Score) {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (x y z : α) : ℕ := H (decide (r x z)) (decide (r z x)) (decide (r y z)) (decide (r z y))

def edgeMoment (H : Score) {α : Type*} [Fintype α]
    (r : α → α → Prop) [DecidableRel r] (k : ℕ) : ℕ :=
  ∑ x, ∑ y, if r x y then (∑ z, localScore H r x y z)^k else 0

private def splitTuple (α : Type*) (k : ℕ) : (Fin (k+2) → α) ≃ α × α × (Fin k → α) where
  toFun f := (f 0, f 1, fun i => f i.succ.succ)
  invFun p := Fin.cons p.1 (Fin.cons p.2.1 p.2.2)
  left_inv f := funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  right_inv p := by rcases p with ⟨_,_,_⟩; rfl

private def pattern (H : Score) (k : ℕ) (A : Fin (k+2) → Fin (k+2) → Bool) : ℕ :=
  if A 0 1 then ∏ i : Fin k,
    H (A 0 i.succ.succ) (A i.succ.succ 0) (A 1 i.succ.succ) (A i.succ.succ 1) else 0

private theorem moment_as_tuples {n : ℕ} (H : Score)
    (r : Fin n → Fin n → Prop) [DecidableRel r] (k : ℕ) :
    (∑ f : Fin (k+2) → Fin n, pattern H k (fun i j => decide (r (f i) (f j)))) =
      edgeMoment H r k := by
  let term (p : Fin n × Fin n × (Fin k → Fin n)) :=
    if r p.1 p.2.1 then ∏ i, localScore H r p.1 p.2.1 (p.2.2 i) else 0
  calc
    _ = ∑ p, term p := Fintype.sum_equiv (splitTuple (Fin n) k) _ term (fun f => by
      simp only [pattern, term, splitTuple, Equiv.coe_fn_mk, decide_eq_true_eq, localScore])
    _ = _ := by
      simp only [Fintype.sum_prod_type, term, edgeMoment]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases xy : r x y
      · simp only [xy, ite_true]
        exact (Fintype.sum_pow (localScore H r x y) k).symm
      · simp [xy]

/-- Each auxiliary vertex contributes one factor to the kth power.
Repeated choices have smaller support and are covered by the smaller cards. -/
theorem edgeMoment_eq_of_sameDeck {n k : ℕ} (H : Score)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : ∀ j ≤ k+2, SameDeck r s j) : edgeMoment H r k = edgeMoment H s k :=
  (moment_as_tuples H r k).symm.trans
    ((DeckGraphs.tupleWeight_of_sameDeck (pattern H k) h).trans (moment_as_tuples H s k))

private def flag (b : Bool) : ℕ := if b then 1 else 0

/-- A mixed-radix name for the ordered degree profile at both ends.
Taking B greater than the order size makes all four digits unambiguous. -/
def degreeCode {α : Type*} [Fintype α] (B : ℕ) (r : α → α → Prop) [DecidableRel r]
    (x y : α) : ℕ :=
  outDeg r x + B * (inDeg r x + B * (outDeg r y + B * inDeg r y))

private def degreeScore (B : ℕ) : Score := fun a b c d =>
  flag a + B * (flag b + B * (flag c + B * flag d))

private theorem degreeScore_sum {α : Type*} [Fintype α] (B : ℕ) (r : α → α → Prop)
    [DecidableRel r] (x y : α) :
    ∑ z, localScore (degreeScore B) r x y z = degreeCode B r x y := by
  simp only [localScore, degreeScore, flag, decide_eq_true_eq, sum_add_distrib,
    ← mul_sum, sum_boole, Nat.cast_id, degreeCode, outDeg, inDeg]

/-- All initial power sums of the actual edge degree codes are observable. -/
theorem degreeCode_moment {n k : ℕ} (B : ℕ)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : ∀ j ≤ k+2, SameDeck r s j) :
    (∑ x, ∑ y, if r x y then degreeCode B r x y ^ k else 0) =
      ∑ x, ∑ y, if s x y then degreeCode B s x y ^ k else 0 := by
  simpa only [edgeMoment, degreeScore_sum] using edgeMoment_eq_of_sameDeck (degreeScore B) h

#print axioms degreeCode_moment

abbrev Color := ℕ × ℕ

def color {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r] (x : α) : Color :=
  (outDeg r x, inDeg r x)

/-- An integer affine function in the four degree coordinates of an ordered edge. -/
structure Affine where
  c : ℤ
  xOut : ℤ
  xIn : ℤ
  yOut : ℤ
  yIn : ℤ

def Affine.eval (F : Affine) (x y : Color) : ℤ :=
  F.c + F.xOut*x.1 + F.xIn*x.2 + F.yOut*y.1 + F.yIn*y.2

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def localAffine {β : Type*} (F : Affine) (n : ℕ) (A : β → β → Bool)
    (x y z : β) : ℤ :=
  F.c + (n:ℤ)*(F.xOut*bit (A x z) + F.xIn*bit (A z x) +
    F.yOut*bit (A y z) + F.yIn*bit (A z y))

private theorem localAffine_sum {n : ℕ} (F : Affine)
    (r : Fin n → Fin n → Prop) [DecidableRel r] (x y : Fin n) :
    ∑ z, localAffine F n (fun i j => decide (r i j)) x y z =
      (n:ℤ)*(F.eval (color r x) (color r y)) := by
  simp only [localAffine, bit, decide_eq_true_eq, sum_add_distrib, ← mul_sum, sum_boole,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Affine.eval, color, outDeg, inDeg]
  ring

private theorem integer_tuples {n k : ℕ} (W : (Fin k → Fin k → Bool) → ℤ)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : ∀ j ≤ k, SameDeck r s j) :
    (∑ f : Fin k → Fin n, W (fun i j => decide (r (f i) (f j)))) =
      ∑ f : Fin k → Fin n, W (fun i j => decide (s (f i) (f j))) := by
  let pos (A) := (W A).toNat
  let neg (A) := (-W A).toNat
  have split (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ f : Fin k → Fin n, W (fun i j => decide (q (f i) (f j)))) =
        Int.ofNat (∑ f : Fin k → Fin n, pos (fun i j => decide (q (f i) (f j)))) -
        Int.ofNat (∑ f : Fin k → Fin n, neg (fun i j => decide (q (f i) (f j)))) := by
    simp only [Int.ofNat_eq_natCast, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro f _
    dsimp [pos, neg]
    omega
  rw [split r, split s, DeckGraphs.tupleWeight_of_sameDeck pos hd,
    DeckGraphs.tupleWeight_of_sameDeck neg hd]

private def affinePattern {k : ℕ} (n : ℕ) (F : Fin k → Affine)
    (A : Fin (k+2) → Fin (k+2) → Bool) : ℤ :=
  if A 0 1 then ∏ i, localAffine (F i) n A 0 1 i.succ.succ else 0

def pairing {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (W : Color → Color → ℤ) : ℤ :=
  ∑ x, ∑ y, if r x y then W (color r x) (color r y) else 0

private theorem affine_as_tuples {n k : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (F : Fin k → Affine) :
    (∑ f : Fin (k+2) → Fin n, affinePattern n F (fun i j => decide (r (f i) (f j)))) =
      (n:ℤ)^k * pairing r (fun x y => ∏ i, (F i).eval x y) := by
  let A := fun x y => decide (r x y)
  let term (p : Fin n × Fin n × (Fin k → Fin n)) :=
    if r p.1 p.2.1 then ∏ i, localAffine (F i) n A p.1 p.2.1 (p.2.2 i) else 0
  calc
    _ = ∑ p, term p := Fintype.sum_equiv (splitTuple (Fin n) k) _ term (fun f => by
      simp only [affinePattern, term, A, splitTuple, Equiv.coe_fn_mk, decide_eq_true_eq,
        localAffine])
    _ = _ := by
      simp only [Fintype.sum_prod_type, term, pairing, mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases xy : r x y
      · simp only [xy, ite_true]
        rw [← Fintype.prod_sum (fun i z => localAffine (F i) n A x y z)]
        simp only [A, localAffine_sum, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      · simp [xy]

/-- A product of k independent affine tests on the two joint degree pairs is
observable on k+2 vertices. Coefficients and resulting weights may be signed. -/
theorem pairing_affine {n k : ℕ} (hn : 0 < n) (F : Fin k → Affine)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : ∀ j ≤ k+2, SameDeck r s j) :
    pairing r (fun x y => ∏ i, (F i).eval x y) =
      pairing s (fun x y => ∏ i, (F i).eval x y) := by
  have h := integer_tuples (affinePattern n F) hd
  rw [affine_as_tuples, affine_as_tuples] at h
  exact mul_left_cancel₀ (pow_ne_zero k (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)) h

def weight (L : List Affine) (u v : Color) : ℤ := (L.map fun F => F.eval u v).prod

theorem pairing_list {n k : ℕ} (hn : 0 < n) (L : List Affine) (budget : L.length + 2 ≤ k)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : ∀ j ≤ k, SameDeck r s j) : pairing r (weight L) = pairing s (weight L) := by
  have eq (x y) : (∏ i : Fin L.length, (L.get i).eval x y) = weight L x y := by
    rw [← List.prod_ofFn]
    calc
      _ = ((List.ofFn L.get).map (fun F : Affine => F.eval x y)).prod :=
        congrArg List.prod (List.map_ofFn ..).symm
      _ = _ := by simp [weight]
  simpa only [eq] using pairing_affine hn L.get (fun j hj => hd j (hj.trans budget))

#print axioms pairing_list

end DeckLocal.CoreBound
