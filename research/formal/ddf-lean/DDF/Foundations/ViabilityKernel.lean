import DDF.Foundations.CoalitionRigidity

namespace DDF.Foundations

/-- Loss persists for a step unless its input supplies a rescue at the current state. -/
structure ViabilityKernel (S I : Type*) where
  step : I → S → S
  Lost : S → Prop
  Rescue : S → I → Prop
  trap : ∀ s i, Lost s → ¬ Rescue s i → Lost (step i s)

namespace ViabilityKernel

variable {S I : Type*} (K : ViabilityKernel S I)

def run (inputs : ℕ → I) (start : S) : ℕ → S
  | 0 => start
  | n+1 => K.step (inputs n) (run inputs start n)

theorem lost_forever (inputs : ℕ → I) (s : S) (lost : K.Lost s) (n : ℕ)
    (absent : ∀ t < n, ¬ K.Rescue (K.run inputs s t) (inputs t)) : K.Lost (K.run inputs s n) := by
  induction n with
  | zero => exact lost
  | succ n ih => exact K.trap _ _ (ih fun t ht => absent t (by omega)) (absent n (by omega))

theorem recovery_requires_rescue (inputs : ℕ → I) (s : S) (lost : K.Lost s) (n : ℕ)
    (recovered : ¬ K.Lost (K.run inputs s n)) : ∃ t < n, K.Rescue (K.run inputs s t) (inputs t) := by
  by_contra! absent
  exact recovered (K.lost_forever inputs s lost n absent)

/-- Internal controls give a rescue-free instance of the loss dynamics. -/
def ofTrapBasin (B : CoalitionRigidity.TrapBasin S I) : ViabilityKernel S I where
  step := B.step
  Lost s := s ∈ B.inBasin
  Rescue _ i := i ∉ B.internal
  trap s i hs hi := B.closed s hs i (Classical.not_not.mp hi)

end ViabilityKernel

end DDF.Foundations
