import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCProjection.FiberCounting

/-! The forbidden intersection multiplicities are taken from the CUBIC
and PULAJ score tables, the linear claw, and the adjacent doubled edges.
Every multiplicity is compared in the specified source-mask order. -/

namespace FCProjection

open Finset

structure SourceModel where
  width : ℕ
  masks : List ℕ
  deriving DecidableEq

def SourceModel.row (M : SourceModel) (b : ℕ) : Finset (Fin M.width) :=
  univ.filter fun i => b.testBit i.val

def pairProfile {α} (w : α → α → ℕ) : List α → List ℕ
  | [] => []
  | a :: l => l.map (w a) ++ pairProfile w l

def SourceModel.profile (M : SourceModel) : List ℕ :=
  pairProfile (fun a b => (M.row a ∩ M.row b).card) M.masks

def sourceModels : List SourceModel := [
  ⟨5, [7, 11, 28]⟩,
  ⟨8, [7, 25, 50, 196]⟩,
  ⟨7, [7, 25, 50, 100]⟩,
  ⟨7, [7, 25, 26, 100]⟩,
  ⟨6, [7, 25, 44, 50]⟩,
  ⟨7, [7, 11, 52, 88]⟩,
  ⟨6, [7, 11, 52, 56]⟩,
  ⟨9, [7, 56, 67, 140, 304]⟩,
  ⟨9, [7, 35, 76, 152, 304]⟩,
  ⟨10, [7, 35, 76, 152, 784]⟩,
  ⟨9, [7, 25, 98, 388]⟩,
  ⟨7, [7, 28, 35, 88]⟩]

def AvoidsProfiles {α} (w : α → α → ℕ) : Prop :=
  ∀ M ∈ sourceModels, ∀ l : List α, l.Nodup → l.length = M.masks.length →
    pairProfile w l ≠ M.profile

end FCProjection
