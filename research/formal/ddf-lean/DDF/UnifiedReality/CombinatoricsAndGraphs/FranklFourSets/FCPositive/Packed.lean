import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tree

/-!
# Packing flow certificates

Each path numeral starts with the length of the interior in six bits, the
positive amount in eight bits, two flags selecting forced terminal arcs,
and the starting subset in n bits. An interior step gives a generator in n
bits and a direction bit. A reversed step also supplies its earlier subset
in n bits. Forward steps recover the new subset by taking a union.
-/

namespace FCPositive.Packed

open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

def steps (n : Nat) (forcedEnd : Bool) : Nat → Nat → Nat → List Hop
  | 0, here, _ => [⟨true, if forcedEnd then .forceOut here else .baseSink here⟩]
  | k+1, here, x =>
    let g := x % 2^n
    let tail := x >>> (n+1)
    if x.testBit n then
      let a := tail % 2^n
      ⟨false, .join a g⟩ :: steps n forcedEnd k a (tail >>> n)
    else
      ⟨true, .join here g⟩ :: steps n forcedEnd k (here ||| g) tail

def unpack (n x : Nat) : Path :=
  let a := (x >>> 16) % 2^n
  let start : Hop := ⟨true, if x.testBit 14 then .forceIn a else .baseSource a⟩
  ⟨(x >>> 6) % 256,
   start :: steps n (x.testBit 15) (x % 64) a (x >>> (16+n))⟩

def paths (n : Nat) (xs : List Nat) (tail : Tree) : Tree :=
  xs.foldr (fun x t => .augment (unpack n x) t) tail

end FCPositive.Packed

