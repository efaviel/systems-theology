module
public import Mathlib.Tactic.LinearCombination
public import DDF.UnifiedReality.QuantumAndRelativity.PanelInversion

/-!
# When can two detectors disagree on informational completeness?

Explicit three-bit qubit effects. A common scale cancels in the tests.
The nine-row witnesses keep every word active and agree even on the
full distribution of a maximally mixed input.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical

namespace Boundary

open Reflection
open _root_.DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Balanced

abbrev Detector := Bool → Fin 4 → P

def pos (x : P) := 0 ≤ x.a ∧ 0 ≤ det x
def cost (x : P) : ℕ := if x.a = 0 then 0 else if det x = 0 then 1 else 2
def sumCost (f : Detector) := (∑ i, cost (f false i)) + ∑ i, cost (f true i)
def normalized (f : Detector) (n : ℝ) :=
  (∀ s i, pos (f s i)) ∧ ∀ v, (∑ i, dot (f false i) v) + ∑ i, dot (f true i) v = n*v.a

def complete (f : Detector) : Prop :=
  ∀ v : P, (∀ s i, dot (f s i) v = 0) → v.a = 0 ∧ v.x = 0 ∧ v.y = 0 ∧ v.z = 0

def indistinguishable (f g : Detector) : Prop :=
  ∀ (j k : Fin 3) (u v : Bool) (x : P),
    ((∑ i ∈ select false j k u v, dot (f false i) x) +
      ∑ i ∈ select true j k u v, dot (f true i) x) =
    ((∑ i ∈ select false j k u v, dot (g false i) x) +
      ∑ i ∈ select true j k u v, dot (g true i) x)

def move (g : Detector) (h : P) (s : Bool) (i : Fin 4) :=
  Reflection.shift (g s i) (if s then -1 else 1) h

theorem same (g : Detector) (h : P) : indistinguishable (move g h) g := by
  intro j k u v x
  simp only [move,affine,ite_true,Bool.false_eq_true,ite_false,sum_add_distrib,
    sum_const,nsmul_eq_mul,parity j k u v]
  ring

theorem blind (g : Detector) (z : ∀ s i, (g s i).z = 0) : ¬ complete g := by
  intro h
  have l := h ⟨0,0,0,1⟩ (fun s i => by simp [dot,z])
  norm_num at l

theorem indices (p : Fin 4 → Prop) (a : p 0) (b : p 1) (c : p 2) (d : p 3) :
    ∀ i, p i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> assumption


def eight (s : Bool) (i : Fin 4) : P :=
  if s then
    if i = 0 then ⟨8,4,0,0⟩ else if i = 1 then ⟨8,-4,0,0⟩ else
    if i = 2 then ⟨8,0,4,0⟩ else ⟨8,0,-4,0⟩
  else ⟨0,0,0,0⟩

def eightFull := move eight ⟨3,0,0,3⟩

theorem eight_boundary :
    normalized eight 32 ∧ normalized eightFull 32 ∧ sumCost eight = 8 ∧
    sumCost eightFull = 8 ∧ indistinguishable eightFull eight ∧
    complete eightFull ∧ ¬ complete eight := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,same eight ⟨3,0,0,3⟩,?_,blind _ ?_⟩
  · intro s; cases s <;> apply indices <;> norm_num [pos,eight,det]
  · intro v; norm_num [Fin.sum_univ_succ,dot,eight]; ring
  · intro s; cases s <;> apply indices <;> norm_num [pos,eightFull,move,eight,Reflection.shift,det]
  · intro v; norm_num [Fin.sum_univ_succ,dot,eightFull,move,eight,Reflection.shift]; ring
  · norm_num [sumCost,Fin.sum_univ_succ,cost,eight,det]
  · norm_num [sumCost,Fin.sum_univ_succ,cost,eightFull,move,eight,Reflection.shift,det]
  · intro v h
    have a := h false 0
    have b := h true 0
    have c := h true 1
    have d := h true 2
    norm_num [dot,eightFull,move,eight,Reflection.shift] at a b c d
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro s; cases s <;> apply indices <;> norm_num [eight]

def nine (s : Bool) (i : Fin 4) : P :=
  if s then ⟨4,4,0,0⟩ else
    if i = 0 then ⟨7,-7,0,0⟩ else if i = 1 then ⟨5,-1,0,0⟩ else
    if i = 2 then ⟨5,-4,3,0⟩ else ⟨5,-4,-3,0⟩

def nineFull := move nine ⟨0,4,0,4⟩

theorem nine_boundary :
    normalized nine 38 ∧ normalized nineFull 38 ∧ sumCost nine = 9 ∧
    sumCost nineFull = 9 ∧ indistinguishable nineFull nine ∧
    complete nineFull ∧ ¬ complete nine ∧
    ∀ s i, 0 < (nine s i).a ∧ (nine s i).a = (nineFull s i).a := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,same nine ⟨0,4,0,4⟩,?_,blind _ ?_,?_⟩
  · intro s; cases s <;> apply indices <;> norm_num [pos,nine,det]
  · intro v; norm_num [Fin.sum_univ_succ,dot,nine]; ring
  · intro s; cases s <;> apply indices <;> norm_num [pos,nineFull,move,nine,Reflection.shift,det]
  · intro v; norm_num [Fin.sum_univ_succ,dot,nineFull,move,nine,Reflection.shift]; ring
  · norm_num [sumCost,Fin.sum_univ_succ,cost,nine,det]
  · norm_num [sumCost,Fin.sum_univ_succ,cost,nineFull,move,nine,Reflection.shift,det]
  · intro v h
    have a := h true 0
    have b := h false 0
    have c := h false 2
    have d := h false 3
    norm_num [dot,nineFull,move,nine,Reflection.shift] at a b c d
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro s; cases s <;> apply indices <;> norm_num [nine]
  · intro s; cases s <;> apply indices <;> norm_num [nineFull,nine,move,Reflection.shift]
end Boundary
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
