import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.Transport
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckAlgebra.GapSwap
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Directed decks for the bounded signed-face construction

Given two distinct labels and k < (t − 1)L, the two concrete bounded causal
sets have equal directed decks at every order j ≤ k. The enumeration in
`signed_decks` is arbitrary. The theorem `signed_decks_canonical` supplies
one, so that no size or ordering hypothesis on the carrier is needed.

This result establishes deck equality. The separate marked-core obstruction
requires recovery of the branch faces and their two kinds of links from the
full order before it can exclude order isomorphism and duality.
-/

namespace DeckParity

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {t L n k : ℕ} {ε : Bit}

def bounded (e : Carrier t L ε ≃ Fin n) : BoundedCausalSet (Fin n) where
  before i j := Before (e.symm i) (e.symm j)
  irrefl _ := before_irrefl _
  trans := before_trans
  finiteDiamond _ _ := Set.toFinite _
  bot := e (.inl false)
  top := e (.inl true)
  bot_before i hi := by
    rw [Equiv.symm_apply_apply]
    exact before_bot (fun h => hi (e.symm_apply_eq.mp h))
  before_top i hi := by
    rw [Equiv.symm_apply_apply]
    exact before_top (fun h => hi (e.symm_apply_eq.mp h))

noncomputable instance decBounded (e : Carrier t L ε ≃ Fin n) :
    DecidableRel (bounded e).before := Classical.decRel _

variable (ε) {c d : Fin t} (hcd : c ≠ d)

/-- Identify the two carriers by a fixed swap and then use the card's own swap. -/
private def changeAt (g : Fin L) (a b : Fin t) : Equiv.Perm (Carrier t L ε) :=
  if hab : a ≠ b then (across ε hab g).trans (align ε hcd L).symm else Equiv.refl _

private theorem changeAt_slot (g : Fin L) (a b : Fin t) (i : Fin L) (u : Fin t) :
    changeAt ε hcd g a b (slot ε (i, u)) =
      slot ε (i, if i < g then Equiv.swap a b u else u) := by
  by_cases hab : a = b
  · subst b
    simp [changeAt]
  · apply (align ε hcd L).injective
    simp only [changeAt, dite_eq_left hab, Equiv.trans_apply, Equiv.apply_symm_apply,
      across_slot, align_slot]

/-- Simultaneous full directed matrix-deck equality for any carrier enumeration. -/
theorem signed_decks (e : Carrier t L ε ≃ Fin n) (hk : k < (t - 1) * L) :
    ∀ j ≤ k, SameDeck (bounded e).before
      (bounded ((align ε hcd L).symm.trans e)).before j := by
  refine DeckAlgebra.sameDeck_of_gapSwap_all e (slot ε) (changeAt ε hcd) _ _
    (changeAt_slot ε hcd) ?_ hk
  intro g a b hab x y hxa hxb hya hyb
  change Before (align ε hcd L (e.symm (e (changeAt ε hcd g a b x))))
      (align ε hcd L (e.symm (e (changeAt ε hcd g a b y)))) ↔
      Before (e.symm (e x)) (e.symm (e y))
  simp only [Equiv.symm_apply_apply, changeAt, dite_eq_left hab, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact across_before ε hab g x y hxa hxb hya hyb

theorem carrier_finite (t L : ℕ) : Finite (Carrier t L ε) := by
  let f : Tail t L → Fin (L + t) × Fin t := fun p =>
    (⟨p.val.1, by have h := p.property; omega⟩, p.val.2)
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact Prod.ext (congrArg (fun x => x.1.val) h) (congrArg (fun x : Fin (L + t) × Fin t => x.2) h)
  let _ : Finite (Tail t L) := Finite.of_injective f hf
  unfold Carrier Interior Center Left Right Incidence Vertex Face
  infer_instance

noncomputable def numbering (t L : ℕ) :
    Carrier t L ε ≃ Fin (Nat.card (Carrier t L ε)) := by
  letI := carrier_finite ε t L
  exact Finite.equivFin _

theorem signed_decks_canonical (hk : k < (t - 1) * L) :
    ∀ j ≤ k, SameDeck (bounded (numbering ε t L)).before
      (bounded ((align ε hcd L).symm.trans (numbering ε t L))).before j :=
  signed_decks ε hcd (numbering ε t L) hk

end DeckParity
