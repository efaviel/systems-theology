import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Columns
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.Transfer

/-! Packed permutations and an exact initial balance for the factored transfer checker. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

private theorem column_price (n : Nat) (q : Option Nat) :
    (column 40 n q : Int) =
      ∑ s ∈ Finset.range (2^n), (if flag s q then price s else 0) := by
  rw [← column_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  cases hb : flag s q <;> simp [hb,price,Nat.shiftLeft_eq]

private theorem one_price (n j : Nat) :
    ∑ i ∈ Finset.range (2^n), (if i.testBit j then (1 : Int) else -1) * price i =
      2*(column 40 n (some j) : Int) - (column 40 n none : Int) := by
  rw [column_price, column_price, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hb : i.testBit j <;> simp [flag,hb]
  ring

def compactValue (n : Nat) (w : List Nat) : Int :=
  ∑ j : Fin n, (pointWeight w j.val : Int) *
    (2*(column 40 n (some j.val) : Int) - (column 40 n none : Int))

def compactBound (n : Nat) (w : List Nat) : Int :=
  ∑ j : Fin n, (pointWeight w j.val : Int)

theorem compact_value (n : Nat) (w : List Nat) :
    dot (2^n) (maskScore n w) price = compactValue n w := by
  unfold dot maskScore compactValue
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← one_price, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem score_bound (n : Nat) (w : List Nat) (i : Nat) :
    |maskScore n w i| ≤ compactBound n w := by
  unfold maskScore compactBound
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  cases hb : i.testBit j.val <;> simp [hb]

theorem compact_lower {n : Nat} {A w : List Nat} {st : Balance}
    (hv : st.value = compactValue n w) (hb : compactBound n w ≤ st.bound) (x : Test n A) :
    lower (2^n) (member x) (cost w x) st := by
  refine ⟨maskScore n w, fun i _ => (score_bound _ _ i).trans hb,
    (compact_value _ _).trans hv.symm, ?_⟩
  rw [← initial_cut x, empty_potential]
  unfold target
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply le_of_eq
  change (∑ i ∈ Finset.range (2^n), _) = ∑ i ∈ Finset.range (2^n), _
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  rw [pos_spec hl,neg_spec hl]
  cases hv' : member x i <;> simp [bitValue,hv']

def fastGroup (n : Nat) (A w group : List Nat) (codes tables : Nat → Nat) : Bool :=
  group.all fun p => groupOK n A w (codes p) && tableColumns n (codes p) (tables p)

theorem tableSym {n : Nat} {A w group : List Nat} {codes tables : Nat → Nat}
    (hn : 0 < n) (ok : fastGroup n A w group codes tables = true) :
    ∀ p ∈ group, Symmetric (2^n) (member (n := n) (A := A)) (cost w) {}
      (fun j => readImage n (tables j)) p := by
  intro p hp
  obtain ⟨hmap,hcode⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have sym := valid_sym hmap
  refine ⟨fun s hs => ?_, ?_⟩
  · change readImage n (tables p) s < 2^n
    rw [tableColumns_sound hn hcode hs]
    exact sym.1 s hs
  · intro x hx
    obtain ⟨y,hy,hc,hm⟩ := sym.2 x hx
    refine ⟨y,hy,hc,fun s hs => ?_⟩
    change member y s = member x (readImage n (tables p) s)
    rw [tableColumns_sound hn hcode hs]
    exact hm s hs

def factoredCheck (n : Nat) (A w group : List Nat) (codes tables : Nat → Nat)
    (root : Balance) (tr : TransferTree) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    fastGroup n A w group codes tables &&
    (root.value == compactValue n w) && decide (compactBound n w ≤ root.bound) &&
    verifyTree (2^n) (fun j => readImage n (tables j)) (runMoves (2^n) (maskOf A)) leafOK
      (fun _ st => st) (fun _ st => st) tr {} group root

theorem factoredForces {n : Nat} {A w group : List Nat} {codes tables : Nat → Nat}
    {root : Balance} {tr : TransferTree} (ok : factoredCheck n A w group codes tables root tr = true) :
    ¬ HasDeficientExtension (maskFamily n A) := by
  simp only [factoredCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hweight,hgroup⟩,hvalue⟩,hbound⟩,checked⟩ := ok
  obtain ⟨i,hi,wi⟩ := List.any_eq_true.mp hweight
  have hit := List.mem_range.mp hi
  apply forcesOfRows ⟨i,hit,of_decide_eq_true wi⟩
  intro x
  apply verifyTree_sound (inv := fun _ y st => lower (2^n) (member y) (cost w y) st)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ hx h hm => runMoves_sound hx h hm)
    (fun _ _ _ _ _ h hl => leaf_sound h hl)
    (tableSym (by omega) hgroup) (fun y _ => compact_lower hvalue hbound y)
    checked x (root_fits x)

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
