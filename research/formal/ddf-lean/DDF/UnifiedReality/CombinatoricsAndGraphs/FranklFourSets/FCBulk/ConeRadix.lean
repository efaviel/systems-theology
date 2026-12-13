import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeDigits
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.Cone

/-! A branch-free certificate compares the packed weighted price row with
the packed sum of its licensed inequalities. The strict bound on each
coefficient gives equality at each subset of the ground set. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

def termValue (width : Nat) (t : Term) : Int :=
  (t.k : Int) * (unitAt width (t.a ||| t.b) + unitAt width t.v -
    unitAt width t.a - unitAt width t.b)

def transferValue (width : Nat) (ts : List Term) := (ts.map (termValue width)).sum

def mass (ts : List Term) : Nat := (ts.map Term.k).sum

def bounded (n : Nat) (t : Term) : Bool :=
  decide (t.a < 2^n ∧ t.b < 2^n ∧ t.v < 2^n)

theorem value_atom {n width : Nat} {t : Term} (hb : bounded n t = true) :
    dot (2^n) (atom t) (unitAt width) = termValue width t := by
  obtain ⟨ha,hb,hv⟩ := of_decide_eq_true hb
  have hu := Nat.or_lt_two_pow ha hb
  simp only [dot,atom,termValue,sub_mul,add_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,ha,hb,hv,hu,ite_true]
  ring

theorem value_list {n width : Nat} {ts : List Term} (h : ∀ t ∈ ts, bounded n t = true) :
    dot (2^n) (coefficient ts) (unitAt width) = transferValue width ts := by
  induction ts with
  | nil => simp [dot,coefficient,transferValue]
  | cons t ts ih =>
    have et := value_atom (width := width) (h t (by simp))
    have er := ih (fun r hr => h r (by simp [hr]))
    simpa [dot,coefficient,transferValue,add_mul,Finset.sum_add_distrib] using
      congrArg₂ (·+·) et er

theorem coefficient_limit (ts : List Term) (i : Nat) :
    |coefficient ts i| ≤ 4*(mass ts : Int) := by
  induction ts with
  | nil => simp [coefficient,mass]
  | cons t ts ih =>
    have ht : |atom t i| ≤ 4*(t.k : Int) := by
      have hp : 0 ≤ (t.k : Int) := Int.natCast_nonneg _
      rw [abs_le]
      unfold atom
      split <;> split <;> split <;> split <;> omega
    change |atom t i + coefficient ts i| ≤ _
    have h := (abs_add_le (atom t i) (coefficient ts i)).trans (add_le_add ht ih)
    simpa [mass,mul_add] using h

def check (n width : Nat) (A w : List Nat) (ts : List Term) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    ts.all (fun t => legal n A t && bounded n t) &&
    decide (4*(mass ts : Int) + compactBound n w < (2 : Int)^width) &&
    (transferValue width ts == priceValue width n w)

theorem coefficient_checked {n width : Nat} {w : List Nat} {ts : List Term}
    (hb : ∀ t ∈ ts, bounded n t = true)
    (small : 4*(mass ts : Int) + compactBound n w < (2 : Int)^width)
    (equal : transferValue width ts = priceValue width n w) :
    ∀ i < 2^n, coefficient ts i = maskScore n w i := by
  have hval : dot (2^n) (fun i => coefficient ts i - maskScore n w i) (unitAt width)=0 := by
    have h := (value_list (width := width) hb).trans (equal.trans (price_value width n w).symm)
    simpa [dot,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr h
  have hz := zero_digits width (2^n) (fun i => coefficient ts i-maskScore n w i)
    (fun i _ => (abs_sub _ _).trans_lt <|
      (add_le_add (coefficient_limit ts i) (score_bound n w i)).trans_lt small) hval
  exact fun i hi => sub_eq_zero.mp (hz i hi)

/-- The coefficient test is independent of the source of its inequalities.
It can also be used at a node with additional membership decisions. -/
def balance (n width : Nat) (w : List Nat) (ts : List Term) : Bool :=
  ts.all (bounded n) &&
    decide (4*(mass ts : Int) + compactBound n w < (2 : Int)^width) &&
    (transferValue width ts == priceValue width n w)

theorem balance_sound {n width : Nat} {w : List Nat} {ts : List Term}
    (h : balance n width w ts = true) :
    ∀ i < 2^n, coefficient ts i = maskScore n w i := by
  simp only [balance,Bool.and_eq_true] at h
  exact coefficient_checked (List.all_eq_true.mp h.1.1) (of_decide_eq_true h.1.2)
    (beq_iff_eq.mp h.2)

theorem forces {n width : Nat} {A w : List Nat} {ts : List Term}
    (verified : check n width A w ts = true) : ¬ HasDeficientExtension (maskFamily n A) := by
  simp only [check,Bool.and_eq_true] at verified
  obtain ⟨⟨⟨hw,terms⟩,size⟩,value⟩ := verified
  obtain ⟨j,hj,pos⟩ := List.any_eq_true.mp hw
  have info (t : Term) (ht : t ∈ ts) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp terms t ht)
  apply DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone.positive
    (w := w) (ts := ts) ⟨j,List.mem_range.mp hj,of_decide_eq_true pos⟩
  · exact fun t ht => (info t ht).1
  · exact coefficient_checked (fun t ht => (info t ht).2) (of_decide_eq_true size)
      (beq_iff_eq.mp value)

open Lean Meta Elab Term

/-- Pack a sequence of three subset addresses and one natural multiplier
per term. The elaborator supplies ordinary data for the kernel checker. -/
elab "coneTerms% " n:num w:num entries:num data:num : term => do
  let bits := n.getNat
  let width := w.getNat
  let size := 2^bits
  let mut raw := data.getNat
  let mut terms := #[]
  for _ in [:entries.getNat] do
    let a := raw % size
    let b := (raw >>> bits) % size
    let v := (raw >>> (2*bits)) % size
    let k := (raw >>> (3*bits)) % (2^width)
    terms := terms.push <| mkAppN (mkConst ``Term.mk)
      #[mkNatLit a,mkNatLit b,mkNatLit v,mkNatLit k]
    raw := raw >>> (3*bits+width)
  if raw != 0 then throwError "trailing union-cone terms"
  return ← mkListLit (mkConst ``DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAnchors.UnionCone.Term) terms.toList


end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.ConeRadix
