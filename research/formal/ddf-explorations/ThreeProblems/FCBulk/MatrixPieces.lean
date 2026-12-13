import FCBulk.MatrixPackets
import FCPositive.SignedCore

namespace ThreeProblems.FCBulk

open ThreeProblems.FCDual ThreeProblems.FCDual.Residual FCPositive
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def matrixMachine (c : RootMatrix) (A : List Nat) (tables : Nat → Nat) :
    Machine Balance Combined Unit :=
  ⟨2^c.n,fun j => readImage c.n (tables j),combinedStep c (maskOf A),leafOK,
    fun _ st => st,fun _ st => st⟩

theorem matrixOfPieces {c : RootMatrix} {A w group : List Nat} {codes tables : Nat → Nat}
    {seed : Balance} {tr : MatrixTree}
    (hmeta : matrixMetadata c A w group codes tables seed = true)
    (ok : (matrixMachine c A tables).accept tr {} group seed = true) :
    ¬HasDeficientExtension (maskFamily c.n A) :=
  matrix_forces hmeta ok

end ThreeProblems.FCBulk
