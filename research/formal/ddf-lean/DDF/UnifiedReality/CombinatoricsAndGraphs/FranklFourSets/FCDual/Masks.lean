import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.Core

/-! Ordinary subset masks use the least significant bit for vertex zero. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev maskSet (n k : Nat) : Finset (Fin n) := FCStructure.decode n k

def maskFamily (n : Nat) (A : List Nat) : Family (Fin n) :=
  A.toFinset.image (maskSet n)

@[simp] theorem mem_maskSet {n k : Nat} {i : Fin n} :
    i ∈ maskSet n k ↔ k.testBit i.val = true := by
  simp [maskSet, FCStructure.decode]

@[simp] theorem maskSet_or (n a b : Nat) :
    maskSet n (a ||| b) = maskSet n a ∪ maskSet n b :=
  FCStructure.decode_union n a b

theorem maskSet_bijective (n : Nat) :
    Function.Bijective (fun i : Fin (2^n) => maskSet n i.val) :=
  FCStructure.decode_bijective n

@[simp] theorem mem_maskFamily {n : Nat} {A : List Nat} {S : Finset (Fin n)} :
    S ∈ maskFamily n A ↔ ∃ a ∈ A, maskSet n a = S := by
  simp [maskFamily]

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
