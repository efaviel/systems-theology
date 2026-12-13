import FCExact.Catalogue

/-! Combining checked consecutive portions of a catalogue layer. -/

namespace ThreeProblems.FCExact.Catalogue

theorem checkLayer_append {n : Nat} {keep red : Array (List Nat)} {blocks : List Nat}
    {parents witnesses more rest : List (List Nat)}
    (h : checkLayer n keep red blocks parents witnesses)
    (t : checkLayer n keep red blocks more rest) :
    checkLayer n keep red blocks (parents ++ more) (witnesses ++ rest) := by
  induction parents generalizing witnesses with
  | nil =>
    cases witnesses with
    | nil => exact t
    | cons w ws => simp [checkLayer] at h
  | cons a as ih =>
    cases witnesses with
    | nil => simp [checkLayer] at h
    | cons w ws =>
      obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨first,ih tail⟩

structure Segment (n : Nat) (keep red : Array (List Nat)) (blocks : List Nat) where
  parents : List (List Nat)
  witnesses : List (List Nat)
  checked : checkLayer n keep red blocks parents witnesses = true

def Segment.join {n keep red blocks} (s t : Segment n keep red blocks) :
    Segment n keep red blocks :=
  ⟨s.parents ++ t.parents,s.witnesses ++ t.witnesses,checkLayer_append s.checked t.checked⟩

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem Segment.next {n k keep red blocks parents}
    (s : Segment n keep red blocks) (hp : s.parents = parents)
    (base : Covers n k parents)
    (full : ∀ b : Finset (Fin n), b.card = 4 → ∃ g ∈ blocks, maskSet n g = b)
    (positive : ∀ row ∈ red, ¬ HasDeficientExtension (unpack n row)) :
    Covers n (k+1) keep.toList := by
  rw [← hp] at base
  exact next_layer base full positive s.checked
end ThreeProblems.FCExact.Catalogue

