import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

namespace DeckGraphs

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

/-- Cubic moment of the directed degrees at both endpoints of each edge. -/
def edgeMoment {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : ℕ :=
  ∑ i, ∑ j, if r i j then
    (outDeg r i + 19 * inDeg r i + 233 * outDeg r j + 1009 * inDeg r j)^3 else 0

end DeckGraphs
