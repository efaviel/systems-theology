import FCNineCover.Invariant
import Mathlib.Data.List.FinRange

/-! Four-bit point images and a necessary block test for a seven-point isomorphism. -/

namespace ThreeProblems.FCCorePerm

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual ThreeProblems.FCNineCover

def pack : List Nat → Nat
  | [] => 0
  | x::xs => x + 16 * pack xs

def digits (p : Equiv.Perm (Fin 7)) : List Nat := List.ofFn fun i => (p i).val

theorem digits_perm (p : Equiv.Perm (Fin 7)) : (digits p).Perm (List.range 7) := by
  have hr : List.ofFn (fun i : Fin 7 => i.val) = List.range 7 := by decide
  rw [←hr]
  exact p.ofFn_comp_perm Fin.val

private theorem point_tail (x w i : Nat) (hx : x < 16) :
    point (x+16*w) (i+1) = point w i := by
  simp only [point,Nat.shiftRight_eq_div_pow]
  rw [show 4*(i+1)=4+4*i by omega,pow_add,←Nat.div_div_eq_div_mul]
  have low : (x+16*w)/2^4 = w := by omega
  rw [low]

private theorem point_get (a : List Nat) (bounded : ∀ x∈a, x<16) (i : Nat) (hi : i<a.length) :
    point (pack a) i = a[i] := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := bounded x (by simp)
    cases i with
    | zero =>
      simp only [pack,point,Nat.mul_zero,Nat.shiftRight_zero,List.getElem_cons_zero]
      omega
    | succ i =>
      rw [pack,point_tail _ _ _ hx,List.getElem_cons_succ]
      exact ih (fun y hy => bounded y (List.mem_cons_of_mem _ hy)) i _

theorem point_digits (p : Equiv.Perm (Fin 7)) (i : Fin 7) :
    point (pack (digits p)) i.val = (p i).val := by
  have bd : ∀ x∈digits p, x<16 := by
    intro x hx
    have low := List.mem_range.mp ((digits_perm p).mem_iff.mp hx)
    omega
  have hi : i.val < (digits p).length := by rw [digits,List.length_ofFn]; exact i.isLt
  exact (point_get _ bd i.val hi).trans (List.getElem_ofFn (f := fun x : Fin 7 => (p x).val) hi)

theorem valid_digits (p : Equiv.Perm (Fin 7)) : valid 7 (pack (digits p)) := by
  unfold valid
  apply List.all_eq_true.mpr
  intro i hi
  let a : Fin 7 := ⟨i,List.mem_range.mp hi⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (show point (pack (digits p)) a.val < 7 from
    (point_digits p a).trans_lt (p a).isLt),List.all_eq_true.mpr (fun j hj => ?_)⟩
  have hji := List.mem_range.mp hj
  let b : Fin 7 := ⟨j,hji.trans a.isLt⟩
  apply decide_eq_true
  change point (pack (digits p)) b.val ≠ point (pack (digits p)) a.val
  rw [point_digits,point_digits]
  intro e
  have eq : b=a := p.injective (Fin.ext e)
  exact hji.ne (congrArg Fin.val eq)

theorem permutation_digits (p : Equiv.Perm (Fin 7)) : permutation (valid_digits p) = p := by
  ext i
  exact point_digits p i

private theorem pull_small (w a n : Nat) : pull w a n < 2^n := by
  induction n with
  | zero => simp [pull]
  | succ n ih =>
    rw [pull]
    apply Nat.or_lt_two_pow
    · split
      · exact Nat.pow_lt_pow_right (by decide) (by omega)
      · positivity
    · exact ih.trans (Nat.pow_lt_pow_right (by decide) (by omega))

def blocksFit (a b : List Nat) (w : Nat) : Bool :=
  b.all fun v => a.contains (pull w v 7)

theorem blocksFit_of_iso {a b : List Nat} (ga : Good 7 a) (p : Equiv.Perm (Fin 7))
    (h : rename p (unpack 7 a) = unpack 7 b) : blocksFit a b (pack (digits p)) := by
  apply List.all_eq_true.mpr
  intro v hv
  have mem : maskSet 7 v ∈ rename p (unpack 7 a) := h ▸ mem_maskFamily.mpr ⟨v,hv,rfl⟩
  obtain ⟨s,hs,he⟩ := Finset.mem_map.mp mem
  obtain ⟨u,hu,rfl⟩ := mem_maskFamily.mp hs
  have hh := image_pull (valid_digits p) v
  rw [permutation_digits] at hh
  have same := p.finsetCongr.injective (hh.trans he.symm)
  have q := (maskSet_bijective 7).injective
    (a₁ := ⟨_,pull_small _ _ _⟩) (a₂ := ⟨u,ga.2 u hu⟩) same
  have eu : pull (pack (digits p)) v 7 = u := congrArg Fin.val q
  exact List.contains_iff_mem.mpr (eu.symm ▸ hu)

end ThreeProblems.FCCorePerm
