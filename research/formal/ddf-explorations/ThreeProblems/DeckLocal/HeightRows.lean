import DeckLocal.HeightClasses
import Mathlib.Algebra.BigOperators.Fin

/-! Interpolation on sparse tables of unresolved degree classes. After a source
class is isolated, only target classes occurring in that source row cost factors. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n k : ℕ}

structure Line where
  intercept : ℤ
  outCoef : ℤ
  inCoef : ℤ

def Line.eval (l : Line) (p : Degree) : ℤ := l.intercept+l.outCoef*p.1+l.inCoef*p.2

def Line.left (l : Line) : Cut := ⟨l.intercept,l.outCoef,l.inCoef,0,0⟩
def Line.right (l : Line) : Cut := ⟨l.intercept,0,0,l.outCoef,l.inCoef⟩

def lineWeight {d : ℕ} (lines : Fin d → Line) (p : Degree) : ℤ := ∏ i,(lines i).eval p

private theorem one_line (p a : Degree) (diff : p≠a) :
    ∃ l : Line,l.eval p ≠ 0 ∧ l.eval a=0 := by
  by_cases eq : p.1=a.1
  · have diff2 : p.2≠a.2 := fun e => diff (Prod.ext eq e)
    exact ⟨⟨-(a.2:ℤ),0,1⟩,by simp [Line.eval] ; omega,by simp [Line.eval]⟩
  · exact ⟨⟨-(a.1:ℤ),1,0⟩,by simp [Line.eval] ; omega,by simp [Line.eval]⟩

theorem lines_for_fiber (S : Finset Degree) (p : Degree) (hp : p∈S) :
    ∃ d,d+1=S.card ∧ ∃ lines : Fin d → Line,
      lineWeight lines p ≠ 0 ∧ ∀ a∈S,a≠p → lineWeight lines a=0 := by
  classical
  let rest := S.erase p
  let enum : Fin rest.card ≃ {a // a∈rest} := (Fintype.equivFinOfCardEq (by simp)).symm
  have sep (i : Fin rest.card) := one_line p (enum i).val (Finset.mem_erase.mp (enum i).property).1.symm
  let lines (i : Fin rest.card) := Classical.choose (sep i)
  have spec (i : Fin rest.card) := Classical.choose_spec (sep i)
  refine ⟨rest.card,Finset.card_erase_add_one hp,lines,
    Finset.prod_ne_zero_iff.mpr (fun i _ => (spec i).1),?_⟩
  intro a ha diff
  have mem : a∈rest := Finset.mem_erase.mpr ⟨diff,ha⟩
  obtain ⟨i,hi⟩ := enum.surjective ⟨a,mem⟩
  have ident : (enum i).val=a := congrArg Subtype.val hi
  have zero : (lines i).eval (enum i).val = 0 := (spec i).2
  rw [ident] at zero
  exact Finset.prod_eq_zero (Finset.mem_univ i) zero

def joined {d e : ℕ} (left : Fin d → Line) (right : Fin e → Line) : Fin (d+e) → Cut :=
  Fin.append (fun i => (left i).left) (fun i => (right i).right)

theorem weight_joined {d e : ℕ} (left : Fin d → Line) (right : Fin e → Line) (p q : Degree) :
    weight (joined left right) p q=lineWeight left p * lineWeight right q := by
  unfold weight
  rw [Fin.prod_univ_add]
  simp [joined,lineWeight,Line.left,Line.right,Cut.eval,Line.eval]

def rowTargets (S : Finset (Degree × Degree)) (p : Degree) : Finset Degree :=
  (S.filter fun v => v.1=p).image Prod.snd

def rowCost (S : Finset (Degree × Degree)) (p : Degree) : ℕ :=
  (S.image Prod.fst).card + (rowTargets S p).card

def columnSources (S : Finset (Degree × Degree)) (q : Degree) : Finset Degree :=
  (S.filter fun v => v.2=q).image Prod.fst

def columnCost (S : Finset (Degree × Degree)) (q : Degree) : ℕ :=
  (S.image Prod.snd).card + (columnSources S q).card

/-- Either projection may be interpolated first. The second cost is confined to the chosen fiber. -/
theorem grid_cuts (S : Finset (Degree × Degree)) (t : Degree × Degree) (ht : t∈S)
    (budget : rowCost S t.1≤k ∨ columnCost S t.2≤k) :
    ∃ d,d+2≤k ∧ ∃ cuts : Fin d → Cut,
      weight cuts t.1 t.2 ≠ 0 ∧ ∀ u∈S,u ≠ t → weight cuts u.1 u.2=0 := by
  classical
  rcases budget with br|bc
  · have a : t.1∈S.image Prod.fst := Finset.mem_image_of_mem _ ht
    have b : t.2∈rowTargets S t.1 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,rfl⟩)
    obtain ⟨d,hd,left,pl,ol⟩ := lines_for_fiber _ _ a
    obtain ⟨e,he,right,pr,orr⟩ := lines_for_fiber _ _ b
    unfold rowCost at br
    refine ⟨d+e,by omega,joined left right,by simpa only [weight_joined] using mul_ne_zero pl pr,?_⟩
    intro u hu different
    by_cases fst : u.1=t.1
    · have snd : u.2≠t.2 := fun eq => different (Prod.ext fst eq)
      have mem : u.2∈rowTargets S t.1 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu,fst⟩)
      simp [weight_joined,orr _ mem snd]
    · simp [weight_joined,ol _ (Finset.mem_image_of_mem _ hu) fst]
  · have b : t.2∈S.image Prod.snd := Finset.mem_image_of_mem _ ht
    have a : t.1∈columnSources S t.2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht,rfl⟩)
    obtain ⟨d,hd,left,pl,ol⟩ := lines_for_fiber _ _ a
    obtain ⟨e,he,right,pr,orr⟩ := lines_for_fiber _ _ b
    unfold columnCost at bc
    refine ⟨d+e,by omega,joined left right,by simpa only [weight_joined] using mul_ne_zero pl pr,?_⟩
    intro u hu different
    by_cases snd : u.2=t.2
    · have fst : u.1≠t.1 := fun eq => different (Prod.ext eq snd)
      have mem : u.1∈columnSources S t.2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu,snd⟩)
      simp [weight_joined,ol _ mem fst]
    · simp [weight_joined,orr _ (Finset.mem_image_of_mem _ hu) snd]

/-- A 9-deck reconstructs any order constant on its unresolved class pairs when
each such entry has row-first or column-first interpolation cost at most nine. -/
theorem iso_of_nine_and_sparse_rows (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (constant : UniformClasses A.before)
    (budget : ∀ t ∈ unresolvedKeys A.before,
      rowCost (unresolvedKeys A.before) t.1≤9 ∨ columnCost (unresolvedKeys A.before) t.2≤9) :
    Nonempty (A.before ≃r B.before) := by
  apply reconstruct_class_cuts A B five.2.2.2.1 (momentData_of_sameDeck deck hn (by omega)) constant
  exact fun t ht => grid_cuts _ t ht (budget t ht)

#print axioms iso_of_nine_and_sparse_rows

end DeckLocal.Height
