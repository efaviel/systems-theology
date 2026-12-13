import DeckLocal.CoreBoundDiscrepancy
import Mathlib.Tactic

/-! Reconstruction of the six edge masses of a tetrahedron when two or
three vertices have the same weighted degree. -/

namespace FastMoments

open Finset
open scoped BigOperators

structure Edges where
  ab : ℕ
  ac : ℕ
  ad : ℕ
  bc : ℕ
  bd : ℕ
  cd : ℕ
  deriving DecidableEq

namespace Edges

def row (u : Edges) : Fin 4 → ℕ :=
  ![u.ab + u.ac + u.ad, u.ab + u.bc + u.bd, u.ac + u.bc + u.cd, u.ad + u.bd + u.cd]

def moment (u : Edges) (d : ℕ) : ℤ :=
  (u.ab : ℤ)^d + (u.ac : ℤ)^d + (u.ad : ℤ)^d + (u.bc : ℤ)^d + (u.bd : ℤ)^d + (u.cd : ℤ)^d

def swapFirst (u : Edges) : Edges := ⟨u.ab, u.bc, u.bd, u.ac, u.ad, u.cd⟩

/-- If the first two vertices have equal strength, the second moment and
the two opposite masses recover the configuration up to swapping those vertices. -/
theorem pair_block (u v : Edges) (same : u.row = v.row) (tied : u.row 0 = u.row 1)
    (ab : u.ab = v.ab) (cd : u.cd = v.cd) (sq : u.moment 2 = v.moment 2) :
    u = v ∨ u = v.swapFirst := by
  rcases u with ⟨a,b,c,d,e,f⟩
  rcases v with ⟨A,B,C,D,E,F⟩
  change a = A at ab
  change f = F at cd
  subst A
  subst F
  have r (i : Fin 4) := congrFun same i
  have r0 := r 0
  have r1 := r 1
  have r2 := r 2
  change a+b+c = a+d+e at tied
  change a+b+c = a+B+C at r0
  change a+d+e = a+D+E at r1
  change b+d+f = B+D+f at r2
  simp only [moment] at sq
  have eqD : (d : ℤ) = B + D - b := by omega
  have eqC : (c : ℤ) = B + C - b := by omega
  have eqE : (e : ℤ) = C + b - D := by omega
  have eqEE : (E : ℤ) = B + C - D := by omega
  rw [eqD, eqC, eqE, eqEE] at sq
  have zero : ((b : ℤ) - B) * (b - D) = 0 := by nlinarith only [sq]
  rcases mul_eq_zero.mp zero with left | right
  · left
    have eq : b = B := by omega
    congr <;> omega
  · right
    have eq : b = D := by omega
    change Edges.mk a b c d e f = Edges.mk a D E B C f
    congr <;> omega

def spokes (u : Edges) : Fin 3 → ℕ := ![u.ad, u.bd, u.cd]
def opposite (u : Edges) : Fin 3 → ℕ := ![u.bc, u.ac, u.ab]

private theorem split_moment (u : Edges) (j : ℕ) :
    u.moment j = ∑ i, ((u.spokes i : ℤ)^j + (u.opposite i : ℤ)^j) := by
  simp [moment, spokes, opposite, Fin.sum_univ_succ]
  ring

private theorem common_offset (u : Edges) (h0 : u.row 0 = u.row 1) (h1 : u.row 1 = u.row 2) :
    ∀ i, (u.opposite i : ℤ) = u.spokes i + ((u.bc : ℤ) - u.ad) := by
  change u.ab + u.ac + u.ad = u.ab + u.bc + u.bd at h0
  change u.ab + u.bc + u.bd = u.ac + u.bc + u.cd at h1
  intro i
  fin_cases i <;> simp [opposite, spokes] <;> omega

private theorem offset_eq (u v : Edges) (same : u.row = v.row) :
    (u.bc : ℤ) - u.ad = (v.bc : ℤ) - v.ad := by
  have a := congrFun same 0
  have b := congrFun same 1
  have c := congrFun same 2
  have d := congrFun same 3
  change u.ab + u.ac + u.ad = v.ab + v.ac + v.ad at a
  change u.ab + u.bc + u.bd = v.ab + v.bc + v.bd at b
  change u.ac + u.bc + u.cd = v.ac + v.bc + v.cd at c
  change u.ad + u.bd + u.cd = v.ad + v.bd + v.cd at d
  omega

private theorem shifted_three {I : Type*} [Fintype I] (f g : I → ℤ) (c : ℤ)
    (mom : ∀ j ≤ 3, (∑ i : I, ((f i)^j + (f i + c)^j)) = ∑ i : I, ((g i)^j + (g i + c)^j)) :
    ∀ j ≤ 3, (∑ i, (f i)^j) = ∑ i, (g i)^j := by
  have h1 := mom 1 (by decide)
  simp only [pow_one, sum_add_distrib] at h1
  have e1 : (∑ i, f i) = ∑ i, g i := by omega
  have sq (a : ℤ) : (a+c)^2 = a^2 + a*(2*c) + c^2 := by ring
  have h2 := mom 2 (by decide)
  simp only [sq, sum_add_distrib, ←sum_mul, e1] at h2
  have e2 : (∑ i, (f i)^2) = ∑ i, (g i)^2 := by omega
  have cube (a : ℤ) : (a+c)^3 = a^3 + a^2*(3*c) + a*(3*c^2) + c^3 := by ring
  have h3 := mom 3 (by decide)
  simp only [cube, sum_add_distrib, ←sum_mul, e1, e2] at h3
  have e3 : (∑ i, (f i)^3) = ∑ i, (g i)^3 := by omega
  intro j hj
  interval_cases j
  · simp
  · simpa using e1
  · exact e2
  · exact e3

/-- Three tied strengths make all three opposite edges common translates
of the three spokes. Their first three moments recover both vectors
with the same permutation. -/
theorem triple_block (u v : Edges) (same : u.row = v.row)
    (h0 : u.row 0 = u.row 1) (h1 : u.row 1 = u.row 2)
    (mom : ∀ j ≤ 3, u.moment j = v.moment j) :
    ∃ e : Equiv.Perm (Fin 3), (∀ i, u.spokes i = v.spokes (e i)) ∧
      ∀ i, u.opposite i = v.opposite (e i) := by
  classical
  let c := (u.bc : ℤ) - u.ad
  have off (i) : (u.opposite i : ℤ) = u.spokes i + c := common_offset u h0 h1 i
  have off' (i) : (v.opposite i : ℤ) = v.spokes i + c := by
    dsimp [c]
    rw [offset_eq u v same]
    exact common_offset v (same ▸ h0) (same ▸ h1) i
  have poweq := shifted_three (fun i => (u.spokes i : ℤ)) (fun i => (v.spokes i : ℤ)) c
    (fun j hj => by simpa only [split_moment, off, off'] using mom j hj)
  have mult := DeckLocal.CoreBound.multiset_eq_of_powers u.spokes v.spokes rfl
    (fun j hj => by exact_mod_cast poweq j (by simpa using hj))
  have count (z : ℕ) : Fintype.card {i // u.spokes i = z} = Fintype.card {i // v.spokes i = z} := by
    have h := congrArg (Multiset.count z) mult
    simpa only [Fintype.card_subtype, Multiset.count, Multiset.countP_map,
      ← Finset.filter_val, Finset.card_val, Function.comp_def, eq_comm] using h
  let fe := fun z => Fintype.equivOfCardEq (count z)
  let e := Equiv.ofFiberEquiv fe
  have sp (i) : u.spokes i = v.spokes (e i) := (Equiv.ofFiberEquiv_map fe i).symm
  refine ⟨e, sp, fun i => ?_⟩
  have a := off i
  have b := off' (e i)
  rw [sp] at a
  omega

end Edges

#print axioms Edges.pair_block
#print axioms Edges.triple_block

end FastMoments
