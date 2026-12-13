import FCPositive.Pieces
import FCDual.Columns
import FCBulk.Transfer

namespace FCPositive

open ThreeProblems.FCBulk
open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

deriving instance DecidableEq for ThreeProblems.FCBulk.Balance

def signedTableMachine (n : Nat) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance (List Nat) Unit :=
  ⟨2^n, fun j => readImage n (tables j), runMoves (2^n) (maskOf A), leafOK,
    fun _ st => st, fun _ st => st⟩

def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % 2^width) :: words width k (x >>> width)

end FCPositive

