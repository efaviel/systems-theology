import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCPositive.Pieces
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Columns
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.Transfer

namespace FCPositive

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

deriving instance DecidableEq for DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCBulk.Balance

def signedTableMachine (n : Nat) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance (List Nat) Unit :=
  ⟨2^n, fun j => readImage n (tables j), runMoves (2^n) (maskOf A), leafOK,
    fun _ st => st, fun _ st => st⟩

def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % 2^width) :: words width k (x >>> width)

end FCPositive

