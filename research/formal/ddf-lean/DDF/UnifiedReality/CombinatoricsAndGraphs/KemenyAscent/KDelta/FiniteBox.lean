import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Ranks

/-! # Parameter pairs checked by the separate two-rank argument -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

def Exceptional (R q : ℕ) : Prop :=
  (q = 4 ∧ (R = 12 ∨ R = 13)) ∨
  (q = 5 ∧ R = 15) ∨
  (q = 6 ∧ R = 18) ∨
  (q = 7 ∧ (R = 21 ∨ R = 22)) ∨
  (q = 8 ∧ 24 ≤ R ∧ R ≤ 26) ∨
  (q = 9 ∧ 27 ≤ R ∧ R ≤ 29)

instance (R q : ℕ) : Decidable (Exceptional R q) := by
  unfold Exceptional
  infer_instance

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta
