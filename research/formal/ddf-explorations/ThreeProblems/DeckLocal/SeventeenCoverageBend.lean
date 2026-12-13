import DeckLocal.SeventeenCoverageOrdinal

/-! A pivot divides a Hasse path into two chains pointing away from it.
Allowing the pivot at an endpoint includes the linear order. -/

namespace DeckLocal.SeventeenCoverage

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical

def Bend {m : ℕ} (p i j : Fin m) : Prop := (p ≤ i ∧ i < j) ∨ (i ≤ p ∧ j < i)

private theorem bend_together {m : ℕ} (p i j : Fin m) (hi : i≠p) (hj : j≠p) :
    Together (Bend p) i j ↔ (i < p ↔ j < p) := by
  simp only [Together,Bend]
  omega

theorem bend_source {A : Type} {r : A → A → Prop} {m : ℕ} (p : Fin m) (e : r ≃r Bend p) (k : ℕ) :
    OrdinalChainSource r k := by
  classical
  let v := e.symm p
  let S : Set A := {v}
  have atRoot {x : A} : e x=p ↔ x=v := e.toEquiv.eq_symm_apply.symm
  have other (x : ↥(Sᶜ : Set A)) : e x.val≠p := by
    intro eq
    exact x.property (show x.val=v from atRoot.mp eq)
  have side (x y : ↥(Sᶜ : Set A)) : Together (restrict r Sᶜ) x y ↔ (e x.val < p ↔ e y.val < p) := by
    calc
      Together (restrict r Sᶜ) x y ↔ Together r x.val y.val := by simp [Together,restrict,Subtype.ext_iff]
      _ ↔ Together (Bend p) (e x.val) (e y.val) := by simp [Together,e.map_rel_iff]
      _ ↔ _ := bend_together p _ _ (other x) (other y)
  refine ⟨S,?_,?_,Or.inl ?_⟩
  · intro x hx y hy
    have atx : e x=p := atRoot.mpr hx
    have aty : e y≠p := fun eq => hy (atRoot.mp eq)
    have before : Bend p (e x) (e y) := by unfold Bend; omega
    have after : ¬Bend p (e y) (e x) := by unfold Bend; omega
    exact ⟨iff_true_intro (e.map_rel_iff.mp before),iff_false_intro (fun h => after (e.map_rel_iff.mpr h))⟩
  · intro x y
    have eq : x=y := Subtype.ext (x.property.trans y.property.symm)
    exact Or.inl fun z h => eq ▸ h
  · intro x y z xy yz
    exact (side x z).mpr (((side x y).mp xy).trans ((side y z).mp yz))

/-- Any bounded order with an interior Hasse path making at most one turn is
reconstructed against an arbitrary bounded competitor, at every order. -/
theorem bounded_bend {n m k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (size : n=m+2) (cap : k ≤ m) (low : 3≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (path : ∃ p : Fin m,Nonempty (inner P ≃r Bend p) ∨ Nonempty (flipRel (inner P) ≃r Bend p)) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨p,dis⟩ := path
  rcases dis with h|h
  · exact bounded_ordinal_chains P Q size cap low five deck (Or.inl (bend_source p h.some k))
  · exact bounded_ordinal_chains P Q size cap low five deck (Or.inr (bend_source p h.some k))

#print axioms bounded_bend

end DeckLocal.SeventeenCoverage

