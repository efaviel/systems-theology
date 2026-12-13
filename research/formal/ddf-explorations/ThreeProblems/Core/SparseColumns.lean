import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! A family of subsets consisting of empty, singleton, co-singleton and
full columns is determined by its column-size distribution and two local
statistics at each labeled row. With three rows these are all subsets. -/

namespace ThreeProblems.Core.SparseColumns

open Finset
open scoped Classical BigOperators
noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W] [DecidableEq I]
def count {T : Type*} [Fintype T] (P : T → Prop) : ℤ := ∑ x, if P x then 1 else 0

def bin (f : V → Finset I) (j : ℕ) := count (fun x => (f x).card=j)
def hit (f : V → Finset I) (i : I) (j : ℕ) := count (fun x => i∈f x ∧ (f x).card=j)
def degree (f : V → Finset I) (i : I) := count (fun x => i∈f x)
def mass (f : V → Finset I) (i : I) : ℤ := ∑ x, if i∈f x then ((f x).card:ℤ) else 0
def fiber (f : V → Finset I) (U : Finset I) := count (fun x => f x=U)
def Sparse (f : V → Finset I) (j : ℕ) : Prop :=
  ∀ x, (f x).card=0 ∨ (f x).card=1 ∨ (f x).card=j ∨ (f x).card=j+1

omit [DecidableEq I] in
private theorem eq_full (j : ℕ) (size : Fintype.card I=j+1) (U : Finset I) (h : U.card=j+1) :
    U=univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  simp [size,h]

private theorem two_stats (f : V → Finset I) (i : I) (j : ℕ) (large : 2≤j)
    (size : Fintype.card I=j+1) (ok : Sparse f j) :
    degree f i = hit f i 1 + hit f i j + bin f (j+1) ∧
    mass f i = hit f i 1 + (j:ℤ)*hit f i j + ((j:ℤ)+1)*bin f (j+1) := by
  have j0 : j≠0 := by omega
  have j1 : j≠1 := by omega
  have occupied (x : V) (hi : i∈f x) : (f x).card≠0 :=
    (Finset.card_pos.mpr ⟨i,hi⟩).ne'
  have full (x : V) (hi : i∉f x) : (f x).card≠j+1 := by
    intro h
    exact hi ((eq_full j size _ h).symm ▸ mem_univ _)
  constructor <;>
    simp only [degree,mass,hit,bin,count,Finset.mul_sum,← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x _ <;>
    by_cases present : i∈f x <;> rcases ok x with h|h|h|h <;>
    first | exact ((occupied x present) h).elim | exact ((full x present) h).elim |
      simp [present,h,j0,j1,Ne.symm j0,Ne.symm j1]

private theorem co_singleton (j : ℕ) (size : Fintype.card I=j+1) (U : Finset I) (i : I)
    (h : U.card=j) (missing : i∉U) : U=univ.erase i := by
  apply eq_of_subset_of_card_le
  · exact fun x hx => mem_erase.mpr ⟨fun e => missing (e ▸ hx),mem_univ _⟩
  · rw [card_erase_of_mem (mem_univ i),card_univ,size,h]; omega

private theorem co_fiber (f : V → Finset I) (j : ℕ) (size : Fintype.card I=j+1)
    (U : Finset I) (i : I) (h : U.card=j) (missing : i∉U) :
    fiber f U=bin f j-hit f i j := by
  simp only [fiber,bin,hit,count,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : f x=U
  · simp [eq,h,missing]
  · by_cases hc : (f x).card=j
    · have yes : i∈f x := by
        by_contra no
        exact eq ((co_singleton j size _ i hc no).trans (co_singleton j size U i h missing).symm)
      simp [eq,hc,yes]
    · simp [eq,hc]

/-- Equal size histograms and equal row degrees and masses determine
every exact labeled column multiplicity. -/
theorem fibers (f : V → Finset I) (g : W → Finset I) (j : ℕ) (large : 2≤j)
    (size : Fintype.card I=j+1) (okf : Sparse f j) (okg : Sparse g j)
    (bins : ∀ a, bin f a=bin g a) (degrees : ∀ i, degree f i=degree g i)
    (masses : ∀ i, mass f i=mass g i) (U : Finset I) : fiber f U = fiber g U := by
  classical
  have hits (i : I) : hit f i 1=hit g i 1 ∧ hit f i j=hit g i j := by
    obtain ⟨df,mf⟩ := two_stats f i j large size okf
    obtain ⟨dg,mg⟩ := two_stats g i j large size okg
    have a := degrees i
    have b := masses i
    rw [df,dg,bins] at a
    rw [mf,mg,bins] at b
    have E : ((j:ℤ)-1)*(hit f i j-hit g i j)=0 := by linear_combination b-a
    have nz : (j:ℤ)-1≠0 := by omega
    have eqj := sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left nz)
    exact ⟨by linarith,eqj⟩
  by_cases z : U.card=0
  · have empty := card_eq_zero.mp z
    simpa [fiber,bin,count,empty] using bins 0
  by_cases o : U.card=1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp o
    have single (T : Finset I) : (T={i}) ↔ (i∈T ∧ T.card=1) := by
      constructor
      · rintro rfl; simp
      · rintro ⟨hi,hc⟩
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simp [hc])).symm
    have same {X : Type} [Fintype X] (F : X → Finset I) : fiber F {i} = hit F i 1 := by
      unfold fiber hit
      congr 1
      funext x
      exact propext (single _)
    rw [same,same,(hits i).1]
  by_cases c : U.card=j
  · obtain ⟨i,_,missing⟩ := exists_mem_notMem_of_card_lt_card
      (s:=U) (t:=univ) (by simp [c,size])
    rw [co_fiber f j size U i c missing,co_fiber g j size U i c missing,bins,(hits i).2]
  by_cases a : U.card=j+1
  · have full (T : Finset I) : T=U ↔ T.card=j+1 := by
      constructor
      · rintro rfl; exact a
      · intro h; exact (eq_full j size T h).trans (eq_full j size U a).symm
    have same {X : Type} [Fintype X] (F : X → Finset I) : fiber F U = bin F (j+1) := by
      unfold fiber bin
      congr 1
      funext x
      exact propext (full _)
    rw [same,same,bins]
  · have esc {T : Finset I} (m : T.card=0 ∨ T.card=1 ∨ T.card=j ∨ T.card=j+1) : T≠U := by
      rintro rfl; tauto
    simp [fiber,count,fun x => esc (okf x),fun y => esc (okg y)]

theorem count_card {X : Type} [Fintype X] (P : X → Prop) :
    count P = (Fintype.card {x // P x} : ℤ) := by
  unfold count
  rw [Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp

omit [Fintype I] in
/-- Assemble the column bijection, including repeated and empty columns. -/
theorem match_columns (f : V → Finset I) (g : W → Finset I)
    (same : ∀ U, fiber f U=fiber g U) : ∃ e : V ≃ W, ∀ v, g (e v)=f v := by
  classical
  have cards (U : Finset I) : Fintype.card {v // f v=U} = Fintype.card {w // g w=U} := by
    have e := same U
    simp only [fiber,count_card] at e
    have h := Int.ofNat_inj.mp e
    convert! h using 1 <;> congr 1 <;> apply Subsingleton.elim
  let parts U := Fintype.equivOfCardEq (cards U)
  exact ⟨Equiv.ofFiberEquiv parts, Equiv.ofFiberEquiv_map parts⟩

#print axioms fibers
#print axioms match_columns

end
end ThreeProblems.Core.SparseColumns
