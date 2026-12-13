import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tables

/-! Metadata checks joining packed replay results to semantic FC families. -/

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def tablesOK (n : Nat) (A w group : List Nat) (d : Inputs)
    (act : Nat → Nat → Nat) (codes : Nat → Nat) (need : Nat) : Bool :=
  (List.range n).any (fun i => 0 < pointWeight w i) &&
  decide (d.N = 2^n) &&
  decide (∀ i : Fin (2^n),
    d.neg i = (-(maskScore n w i)).toNat ∧
    d.pos i = (maskScore n w i).toNat ∧
    d.gen i = (maskOf A).testBit i) &&
  group.all (groupOK n A w ∘ codes) &&
  group.all (fun p => decide (∀ i : Fin (2^n), act p i = Residual.action n (codes p) i)) &&
  decide (need = target d)

theorem checkedTables {n : Nat} {A w group : List Nat} {d : Inputs}
    {act : Nat → Nat → Nat} {codes : Nat → Nat} {need : Nat} {tr : Tree}
    (ok : tablesOK n A w group d act codes need = true)
    (replayed : treeCheck d act tr {} group {} need = true) :
    ¬ HasDeficientExtension (maskFamily n A) := by
  simp only [tablesOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hw,hN⟩,tab⟩,sym⟩,maptab⟩,val⟩ := ok
  apply forcesOfTables (n := n) (A := A) (w := w) (d := d) (act := act) (codes := codes) ?_ hN ?_ ?_ ?_ val replayed
  · obtain ⟨i,hi,h⟩ := List.any_eq_true.mp hw
    exact ⟨i, List.mem_range.mp hi, of_decide_eq_true h⟩
  · intro i
    rw [neg_spec i.isLt, pos_spec i.isLt]
    exact tab i
  · exact fun p hp => List.all_eq_true.mp sym p hp
  · exact fun p hp => of_decide_eq_true (List.all_eq_true.mp maptab p hp)

end FCPositive

