import DeckFour.FiveClassified8
import DeckFour.FiveAll9

namespace FiveCover

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

theorem cover9 : Covers 9 183231 FiveRows.get9 :=
  extend (cert := certs9) (perm := perms9) (Or.inr rfl) cover8
    (fun i => allRows9 i.val (Nat.zero_le _) i.isLt)

theorem bounded9 (A : BoundedCausalSet (Fin 11)) :
    ∃ i : Fin 183231, Nonempty (A.before ≃r addBoundsRel (triRel 9 (FiveRows.get9 i.val))) :=
  bounded cover9 A

end FiveCover

#print axioms FiveCover.bounded9
