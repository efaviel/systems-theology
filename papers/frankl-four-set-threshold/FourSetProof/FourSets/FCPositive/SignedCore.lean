import FourSets.FCPositive.Pieces
import FourSets.FCDual.Columns
import FourSets.FCBulk.Transfer

namespace FCPositive

open FourSets.FCBulk
open FourSets.FCDual
open FourSets.FCDual.Residual
open FourSets.Generators

deriving instance DecidableEq for FourSets.FCBulk.Balance

def signedTableMachine (n : Nat) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance (List Nat) Unit :=
  ⟨2^n, fun j => readImage n (tables j), runMoves (2^n) (maskOf A), leafOK,
    fun _ st => st, fun _ st => st⟩

def words (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % 2^width) :: words width k (x >>> width)

end FCPositive
