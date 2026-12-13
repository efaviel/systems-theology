import Core.RootedExampleTrees

/-! A concrete fourteen-point order, specified as the intersection of two
linear orders. All arithmetic about the order is performed in Lean. -/

namespace ThreeProblems.Core.RootedExample.Fourteen

open scoped BigOperators

/-- Rank in the second order. The first order is the usual order on the labels. -/
def rank : Fin 14 → ℕ := ![3,0,8,1,5,11,2,9,6,13,4,12,7,10]

def before (x y : Fin 14) : Prop := x < y ∧ rank x < rank y

instance : DecidableRel before := fun x y =>
  inferInstanceAs (Decidable (x < y ∧ rank x < rank y))

theorem irrefl (x : Fin 14) : ¬ before x x := fun h => lt_irrefl _ h.1

theorem trans {x y z : Fin 14} (hxy : before x y) (hyz : before y z) :
    before x z := ⟨lt_trans hxy.1 hyz.1, lt_trans hxy.2 hyz.2⟩

abbrev d : Tree := .pred .one
abbrev u : Tree := .succ .one

/-- The fourteen selected rows contain no isolated-root test. -/
def feature : Fin 14 → Tree := ![
  d, u, .fork d d, .fork d u, .fork u u,
  .fork d (.fork d d), .fork d (.fork d u),
  .fork d (.fork u u), .fork u (.fork u u),
  .pred d, .pred u, .succ d, .succ u,
  .pred (.fork d d)]

def marker : Fin 3 → Tree := ![d, u, .pred d]

theorem feature_size : ∀ i, 0 < (feature i).free ∧ (feature i).free ≤ 3 := by decide +kernel

theorem marker_size : ∀ i, (marker i).free ≤ 2 := by decide +kernel

/-- A diagnostic within Lean. Its output is checked separately as an integer
identity before it is used to reconstruct a deck. -/
private def elimination (m : Array (Array ℚ)) (n : ℕ) : Array (Array ℚ) := Id.run do
  let mut a := m
  let mut j := 0
  for col in [:n] do
    if let some i := (List.range m.size).find? (fun i => j ≤ i && (a[i]!)[col]! != 0) then
      let input := a[i]!
      let row := input.map fun v => v / input[col]!
      a := (a.set! i a[j]!).set! j row
      for k in [:a.size] do
        if k != j then
          let source := a[k]!
          let c := source[col]!
          a := a.set! k (source.zipWith (fun z w => z-c*w) row)
      j := j+1
  return a

private def samples (t : Tree) : Array ℚ :=
  Array.ofFn fun x : Fin 14 => (t.value before x : ℚ)

private def proposedCertificate : Array (ℕ × Array ℤ) := Id.run do
  let values := Array.ofFn fun i : Fin 14 =>
    samples (feature i) ++ (Array.ofFn fun j : Fin 14 => if i=j then (1:ℚ) else 0)
  let inverse := elimination values 14
  return inverse.map fun row =>
    let coefficients : List ℚ := row.toList.drop 14
    let q := coefficients.foldl (fun a b => a.lcm b.den) 1
    (q,(coefficients.map fun b : ℚ => b.num * ((q/b.den : ℕ) : ℤ)).toArray)

private def certificate : Array (ℕ × Array ℤ) := eval% proposedCertificate

def scale (x : Fin 14) : ℤ := certificate[x.val]!.1

def coefficient (x i : Fin 14) : ℤ := (certificate[x.val]!.2)[i.val]!

private def table : Array (Array ℤ) := eval% Array.ofFn fun i : Fin 14 =>
  Array.ofFn fun x : Fin 14 => (feature i).value before x

private def entry (i x : Fin 14) : ℤ := (table[i.val]!)[x.val]!

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem table_checked : ∀ i x, (feature i).value before x = entry i x := by
  decide +kernel

theorem positive_scale : ∀ x, 0 < scale x := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
private theorem product_checked : ∀ x y : Fin 14, ∑ i, coefficient x i * entry i y =
    if x=y then scale x else 0 := by decide +kernel

/-- Every scaled point indicator is an explicit integer linear combination of
the fourteen small rooted-tree counts. Both factors are checked by the kernel. -/
theorem selectors (x y : Fin 14) : ∑ i, coefficient x i * (feature i).value before y =
    if x=y then scale x else 0 := by
  simpa only [table_checked] using product_checked x y

set_option maxRecDepth 40000 in
theorem separate : ∀ x y : Fin 14,
    (∀ a, (marker a).value before x = (marker a).value before y) → x=y := by decide +kernel

/-- These four points induce the two disjoint two-chains. -/
theorem induced_two_plus_two : ∀ i j : Fin 4,
    before (![0,2,3,6] i) (![0,2,3,6] j) ↔ (i=0 ∧ j=1) ∨ (i=2 ∧ j=3) := by decide +kernel

/-- These four points induce the N order, with three cross comparisons. -/
theorem induced_N : ∀ i j : Fin 4,
    before (![0,1,2,3] i) (![0,1,2,3] j) ↔ (i=0 ∧ j=2) ∨ (i=1 ∧ (j=2 ∨ j=3)) := by
  decide +kernel

theorem many_middle : 7 ≤ (Finset.univ.filter fun x : Fin 14 =>
    2 ≤ d.value before x ∧ 2 ≤ u.value before x).card := by decide +kernel

#print axioms selectors
#print axioms separate

end ThreeProblems.Core.RootedExample.Fourteen
