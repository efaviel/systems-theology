import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.SignedCore
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.FactoredTables

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def signedMetadata (n : Nat) (A w group : List Nat)
    (codes tables : Nat → Nat) (root : Balance) : Bool :=
  (List.range n).any (fun i => decide (0 < pointWeight w i)) &&
    fastGroup n A w group codes tables &&
    (root.value == compactValue n w) && decide (compactBound n w ≤ root.bound)

theorem transferPositive {n : Nat} {A w group : List Nat} {codes tables : Nat → Nat}
    {seed : Balance} {tree : TransferTree}
    (metadata : signedMetadata n A w group codes tables seed = true)
    (root : (signedTableMachine n A tables).accept tree {} group seed = true) :
    ¬ HasDeficientExtension (maskFamily n A) :=
  factoredForces (Bool.and_eq_true_iff.mpr ⟨metadata, root⟩)

end FCPositive

