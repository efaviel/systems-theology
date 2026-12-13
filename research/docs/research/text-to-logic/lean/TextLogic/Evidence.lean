import Lean.Data.Json

namespace TextLogic

open Lean

/-- Token identifiers are opaque. Leading zeroes and edition-specific IDs matter. -/
structure Anchor where
  editionId : String
  witnessId : String
  passageId : String
  startToken : String
  endToken : String
  sourceHash : String
  deriving Repr, DecidableEq, Inhabited, ToJson, FromJson

inductive EvidenceStatus where
  | extant | uncertain | reconstructed | lacuna
  deriving Repr, DecidableEq, ToJson, FromJson

structure WitnessSpan where
  anchor : Anchor
  text : String
  status : EvidenceStatus
  editionRef : String
  deriving Repr, DecidableEq, ToJson, FromJson

def WitnessSpan.isExtant (w : WitnessSpan) := w.status == .extant

def WitnessSpan.requiresReconstruction (w : WitnessSpan) :=
  w.status == .reconstructed || w.status == .lacuna

theorem extant_not_reconstructed (w : WitnessSpan) (h : w.isExtant = true) :
    w.requiresReconstruction = false := by
  simp [WitnessSpan.isExtant] at h
  simp [WitnessSpan.requiresReconstruction, h]

end TextLogic
