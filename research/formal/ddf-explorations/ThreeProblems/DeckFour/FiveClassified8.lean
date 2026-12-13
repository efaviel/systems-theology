import DeckFour.FiveCover
import DeckFour.FiveAll8

namespace FiveCover

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

theorem cover8 : Covers 8 16999 FiveRows.get8 :=
  extend (cert := certs8) (perm := perms8) (Or.inl rfl) base7
    (fun i => allRows8 i.val (Nat.zero_le _) i.isLt)

theorem bounded {n count : ℕ} {get : ℕ → ℕ} (h : Covers n count get)
    (A : BoundedCausalSet (Fin (n+2))) :
    ∃ i : Fin count, Nonempty (A.before ≃r addBoundsRel (triRel n (get i.val))) := by
  obtain ⟨r,hu,ht,⟨e⟩⟩ := A.exists_iso_addBounds (m := n) (Fintype.card_fin _)
  obtain ⟨i,⟨f⟩⟩ := h r (fun x hxx => (lt_irrefl x) (hu x x hxx)) ht
  exact ⟨i,⟨e.trans (addBoundsRel_congr f)⟩⟩

theorem bounded8 (A : BoundedCausalSet (Fin 10)) :
    ∃ i : Fin 16999, Nonempty (A.before ≃r addBoundsRel (triRel 8 (FiveRows.get8 i.val))) :=
  bounded cover8 A

end FiveCover

#print axioms FiveCover.bounded8
