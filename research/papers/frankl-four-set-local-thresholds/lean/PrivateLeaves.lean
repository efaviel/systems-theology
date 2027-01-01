import Cylinder

/-!
Three triples each have six pairwise private leaves.
Only the five-, seven-, nine- and four-point local cubes are computed.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators
open Finset

namespace PaperSeven.Lifting.Cylinder

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

variable {n : ℕ}

def Valid (c : Chart n) : Prop := ∀ i, frequencyRow c.test i = c.score i

def twoCenter (p : Fin 5 → Fin n) : Chart n :=
  ⟨5, p, 0, blocks 5 [7,11,19], 1247,
    fun j => if j.val = 0 then -9 else if j.val = 1 then 7 else 1⟩

def oneCenter (p : Fin 7 → Fin n) : Chart n :=
  ⟨7, p, 0, blocks 7 [7,25,97], 370, fun j => if j.val = 0 then -27 else 9⟩

def tip (p : Fin 9 → Fin n) (m : ℕ) : Chart n :=
  ⟨9, p, 0, blocks 9 [15,23,39,71,135,263], m,
    fun j => if j.val = 0 then -193 else if j.val < 3 then 63 else 1⟩

def petal (p : Fin 4 → Fin n) : Chart n :=
  ⟨4, p, 0, blocks 4 [15], 1, fun j => if j.val = 0 then -7 else 1⟩

theorem twoCenter_valid (p : Fin 5 → Fin n) : Valid (twoCenter p) := by
  change ∀ i : Fin 5, frequencyRow (pointTest 0 (blocks 5 [7,11,19])) i =
    if i.val = 0 then -9 else if i.val = 1 then 7 else 1
  decide +kernel

theorem oneCenter_valid (p : Fin 7 → Fin n) : Valid (oneCenter p) := by
  change ∀ i : Fin 7, frequencyRow (pointTest 0 (blocks 7 [7,25,97])) i =
    if i.val = 0 then -27 else 9
  decide +kernel

theorem tip_valid (p : Fin 9 → Fin n) (m : ℕ) : Valid (tip p m) := by
  change ∀ i : Fin 9, frequencyRow (pointTest 0 (blocks 9 [15,23,39,71,135,263])) i =
    if i.val = 0 then -193 else if i.val < 3 then 63 else 1
  decide +kernel

theorem petal_valid (p : Fin 4 → Fin n) : Valid (petal p) := by
  change ∀ i : Fin 4, frequencyRow (pointTest 0 (blocks 4 [15])) i =
    if i.val = 0 then -7 else 1
  decide +kernel

def extensions (G : Family (Fin n)) (T : Finset (Fin n)) :=
  univ.filter fun x => x ∉ T ∧ insert x T ∈ G

def generate (T : Fin 3 → Finset (Fin n)) (l : Fin 3 → Fin 6 → Fin n) :
    Family (Fin n) :=
  (univ : Finset (Fin 3 × Fin 6)).image fun p => insert (l p.1 p.2) (T p.1)

/-- Enumerate the 18 given generators, regardless of the ambient size. -/
theorem all_generate (T : Fin 3 → Finset (Fin n)) (l : Fin 3 → Fin 6 → Fin n)
    (P : Finset (Fin n) → Prop) :
    (∀ g ∈ generate T l, P g) ↔ ∀ a b, P (insert (l a b) (T a)) := by
  constructor
  · intro h a b
    exact h _ (mem_image_of_mem _ (mem_univ (a,b)))
  · intro h g hg
    obtain ⟨⟨a,b⟩, _, rfl⟩ := mem_image.mp hg
    exact h a b

/-- The three cores have six leaves each and use separate leaf labels.
Every ambient point occurs in a generator. -/
def PrivateSix (G : Family (Fin n)) (T : Fin 3 → Finset (Fin n)) : Prop :=
  FourUniform G ∧ G.card = 18 ∧ (∀ x, ∃ g ∈ G, x ∈ g) ∧
  (∀ a, (T a).card = 3 ∧ (extensions G (T a)).card = 6) ∧
  (∀ a b, a ≠ b → T a ≠ T b ∧ Disjoint (extensions G (T a)) (extensions G (T b))) ∧
  (∀ a b, Disjoint (extensions G (T a)) (T b))

namespace M2

def label (a : ℕ) : Fin 23 := ⟨a % 23, Nat.mod_lt _ (by decide)⟩
def core (a : Fin 3) : Finset (Fin 23) := {0,1,label (2+a.val)}
def leaf (a : Fin 3) (b : Fin 6) : Fin 23 := label (5+6*a.val+b.val)
def family := generate core leaf

def chart (i : Fin 23) : Chart 23 :=
  if i.val < 2 then
    twoCenter fun j => if j.val = 0 then i else
      if j.val = 1 then label (1-i.val) else label j.val
  else if i.val < 5 then
    tip (fun j => if j.val = 0 then i else
      if j.val < 3 then label (j.val-1) else label (5+6*(i.val-2)+(j.val-3))) 208
  else
    petal fun j => if j.val = 0 then i else
      if j.val < 3 then label (j.val-1) else label (2+(i.val-5)/6)

theorem shape : PrivateSix family core ∧ ∀ a, (0 : Fin 23) ∈ core a ∧ (1 : Fin 23) ∈ core a := by
  simp only [PrivateSix, FourUniform, family, all_generate]
  decide +kernel

theorem rows (j : Fin 23) : Valid (chart j) := by
  unfold chart
  split
  · exact twoCenter_valid _
  · split
    · exact tip_valid _ _
    · exact petal_valid _

theorem margins : ∀ x : Fin 23,
    ∑ j, ((chart j).copies : ℤ) * (chart j).entry x =
      (if 2 ≤ x.val ∧ x.val < 5 then (-3 : ℤ) else -1) * 2^18 := by
  decide +kernel

theorem witness : HasStrictSeparator family ∧ HasDeficientExtension family := by
  apply cylinder_certificate family chart
  · decide +kernel
  · simp only [family, all_generate]
    decide +kernel
  · exact rows
  · intro x
    rw [margins]
    split <;> decide

end M2

namespace M5

def label (a : ℕ) : Fin 25 := ⟨a % 25, Nat.mod_lt _ (by decide)⟩
def core (a : Fin 3) : Finset (Fin 25) := {0,label (1+2*a.val),label (2+2*a.val)}
def leaf (a : Fin 3) (b : Fin 6) : Fin 25 := label (7+6*a.val+b.val)
def family := generate core leaf

def chart (i : Fin 25) : Chart 25 :=
  if i.val = 0 then
    oneCenter fun j => label j.val
  else if i.val < 7 then
    tip (fun j => if j.val = 0 then i else
      if j.val = 1 then 0 else
      if j.val = 2 then label (if i.val%2 = 0 then i.val-1 else i.val+1)
      else label (7+6*((i.val-1)/2)+(j.val-3))) 104
  else
    petal fun j => if j.val = 0 then i else
      if j.val = 1 then 0 else label ((j.val-1)+2*((i.val-7)/6))

theorem shape : PrivateSix family core ∧
    ∀ a b, a ≠ b → core a ∩ core b = {0} := by
  simp only [PrivateSix, FourUniform, family, all_generate]
  decide +kernel

theorem rows (j : Fin 25) : Valid (chart j) := by
  unfold chart
  split
  · exact oneCenter_valid _
  · split
    · exact tip_valid _ _
    · exact petal_valid _

theorem margins : ∀ x : Fin 25,
    ∑ j, ((chart j).copies : ℤ) * (chart j).entry x =
      (if x.val = 0 then (-18 : ℤ) else if x.val < 7 then -2 else -4) * 2^18 := by
  decide +kernel

theorem witness : HasStrictSeparator family ∧ HasDeficientExtension family := by
  apply cylinder_certificate family chart
  · decide +kernel
  · simp only [family, all_generate]
    decide +kernel
  · exact rows
  · intro x
    rw [margins]
    split_ifs <;> decide

end M5

#print axioms twoCenter_valid
#print axioms oneCenter_valid
#print axioms tip_valid
#print axioms petal_valid
#print axioms M2.shape
#print axioms M2.margins
#print axioms M2.witness
#print axioms M5.shape
#print axioms M5.margins
#print axioms M5.witness

end PaperSeven.Lifting.Cylinder
