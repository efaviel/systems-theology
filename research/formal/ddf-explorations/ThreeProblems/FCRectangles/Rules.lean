import FCRectangles.Moments

namespace ThreeProblems.FCRectangles

open ThreeProblems.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

inductive Rule
  | subset | frechet | join | excluded | present | absent | top | upper

structure Row where
  amount : Nat
  rule : Rule
  q : Nat
  a : Nat
  g : Nat

inductive Ref
  | one
  | pair (a b : Nat)

open Ref

def sides (r : Row) : List Ref × List Ref :=
  let q := r.q
  let a := r.a
  let g := r.g
  let t := a ||| g
  match r.rule with
  | .subset => ([pair a a], [pair q a])
  | .frechet => ([one,pair q a], [pair q q,pair a a])
  | .join => ([pair q (q ||| a)], [pair q a])
  | .excluded => ([one,pair q a,pair q g], [pair a a,pair g g,pair q q])
  | .present => ([pair q t], [pair q a])
  | .absent => ([pair t t,pair q a], [pair a a,pair q t])
  | .top => ([pair q q], [one])
  | .upper => ([one], [pair q q])

def license (n : Nat) (A : List Nat) (r : Row) : Bool :=
  decide (r.q < 2^n ∧ r.a < 2^n ∧ r.g < 2^n) &&
  match r.rule with
  | .present | .absent => A.contains r.g
  | .excluded => r.a ||| r.g == r.q
  | .top => r.q == 2^n-1
  | _ => true

def bulk (f : Ref → Int) (rs : List Ref) : Int := (rs.map f).sum

def point (B : Nat → Bool) : Ref → Int
  | one => 1
  | pair a b => bitPair B a b

noncomputable def expected {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) : Ref → Int
  | one => Fintype.card (Same w x)
  | pair a b => moment w x a b

theorem bulk_expected {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) (rs : List Ref) :
    bulk (expected w x) rs = ∑ t : Same w x, bulk (point (member t.1)) rs := by
  induction rs with
  | nil => simp [bulk]
  | cons a rs ih =>
    have term : expected w x a = ∑ t : Same w x, point (member t.1) a := by
      cases a <;> simp [point,expected,moment]
    simp only [bulk,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at ih ⊢
    rw [term,ih]

theorem row_point {n : Nat} {A : List Nat} (y : Test n A) (r : Row)
    (ok : license n A r = true) (ht : member y (2^n-1) = true) :
    bulk (point (member y)) (sides r).2 ≤ bulk (point (member y)) (sides r).1 := by
  obtain ⟨v,k,q,a,g⟩ := r
  obtain ⟨bounds,rule⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hq,ha,hg⟩ := of_decide_eq_true bounds
  cases k with
  | subset =>
    cases e : member y q <;> cases f : member y a <;> simp [sides,point,bitPair,bulk,e,f]
  | frechet =>
    cases e : member y q <;> cases f : member y a <;> simp [sides,point,bitPair,bulk,e,f]
  | join =>
    have j (e : member y q=true) (f : member y a=true) := join_bits y hq ha e (Or.inl f)
    cases e : member y q <;> cases f : member y a <;> cases u : member y (q ||| a) <;>
      simp_all [sides,point,bitPair,bulk]
  | excluded =>
    have eq : a ||| g = q := beq_iff_eq.mp rule
    have h (e : member y a=true) (f : member y g=true) : member y q = true :=
      eq ▸ join_bits y ha hg e (Or.inl f)
    cases e : member y q <;> cases f : member y a <;> cases u : member y g <;>
      simp_all [sides,point,bitPair,bulk]
  | present =>
    have mem : g ∈ A := by simpa using rule
    have h (e : member y a=true) := join_bits y ha hg e (Or.inr mem)
    cases e : member y q <;> cases f : member y a <;> cases u : member y (a ||| g) <;>
      simp_all [sides,point,bitPair,bulk]
  | absent =>
    have mem : g ∈ A := by simpa using rule
    have h (e : member y a=true) := join_bits y ha hg e (Or.inr mem)
    cases e : member y q <;> cases f : member y a <;> cases u : member y (a ||| g) <;>
      simp_all [sides,point,bitPair,bulk]
  | top =>
    have eq : q = 2^n-1 := beq_iff_eq.mp rule
    simp [sides,point,bitPair,bulk,eq,ht]
  | upper =>
    cases e : member y q <;> simp [sides,point,bitPair,bulk,e]

theorem row_expect {n : Nat} {A : List Nat} (w : List Nat) (x : Test n A) (r : Row)
    (ok : license n A r = true) (top : member x (2^n-1) = true) :
    bulk (expected w x) (sides r).2 ≤ bulk (expected w x) (sides r).1 := by
  rw [bulk_expected,bulk_expected]
  exact Finset.sum_le_sum fun t _ => row_point t.1 r ok (t.2.2.2.trans top)

end ThreeProblems.FCRectangles

