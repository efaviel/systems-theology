import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.FoldSwitch
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck

/-! The first two tail rows supply exceptions for every chain and every antichain. -/

namespace DeckPaths.Fold

open DeckParity
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

variable {n t L : ℕ} {ε : Bit}

abbrev opposite (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (hab : a ≠ b) :=
  (align ε hab L).symm.trans e

def point (e : Carrier t L ε ≃ Fin n) (g : Fin L) (a : Fin t) := e (slot ε (g,a))

theorem point_opposite (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (hab : a ≠ b)
    (g : Fin L) (u : Fin t) : point (opposite e hab) g u = point e g u := by
  apply congrArg e
  exact (align ε hab L).symm_apply_eq.mpr (align_slot ε hab (g,u)).symm

private def cutMap (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t} (hab : a ≠ b)
    (hcd : c ≠ d) (g : Fin L) : Equiv.Perm (Fin n) :=
  (e.symm.trans (across ε hcd g)).trans (opposite e hab)

private theorem cutMap_point (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t}
    (hab : a ≠ b) (hcd : c ≠ d) (g i : Fin L) (u : Fin t) :
    cutMap e hab hcd g (point e i u) = point e i (if i < g then Equiv.swap c d u else u) := by
  change opposite e hab (across ε hcd g (e.symm (e _))) = _
  rw [Equiv.symm_apply_apply, across_slot]
  exact point_opposite e hab _ _

private def pair (e : Carrier t L ε ≃ Fin n) (g : Fin L) (u v : Fin t) : Finset (Fin n) :=
  {point e g u, point e g v}

private theorem cutMap_fixed (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t}
    (hab : a ≠ b) (hcd : c ≠ d) (g i : Fin L) (u v : Fin t)
    (h : ∀ x, x = u ∨ x = v → (if i < g then Equiv.swap c d x else x) = x) :
    ∀ x ∈ pair e i u v, cutMap e hab hcd g x = x := by
  intro x hx
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [cutMap_point, h u (Or.inl rfl)]
  · rw [cutMap_point, h v (Or.inr rfl)]

private theorem cutMap_rel (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t}
    (hab : a ≠ b) (hcd : c ≠ d) (g : Fin L) (x y : Fin n)
    (hx : x ∉ pair e g c d) (hy : y ∉ pair e g c d) :
    (bounded (opposite e hab)).before (cutMap e hab hcd g x) (cutMap e hab hcd g y) ↔
      (bounded e).before x y := by
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  simp only [pair, point, Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff,
    not_or] at hx hy
  change Before ((opposite e hab).symm ((opposite e hab) (across ε hcd g (e.symm (e u)))))
    ((opposite e hab).symm ((opposite e hab) (across ε hcd g (e.symm (e v))))) ↔
    Before (e.symm (e u)) (e.symm (e v))
  simp only [Equiv.symm_apply_apply]
  exact across_before ε hcd g u v hx.1 hx.2 hy.1 hy.2

private def rowCuts (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (z g : Fin L) (hz : z.val = 0) : TwoCuts (bounded e).before (bounded (opposite e hab)).before where
  exceptions := ![pair e z a b, pair e g c d]
  perm := ![cutMap e hab hab z, cutMap e hab hcd g]
  fixed i j := by
    fin_cases i <;> fin_cases j
    · apply cutMap_fixed
      simp
    · apply cutMap_fixed
      have hn : ¬g < z := by omega
      simp [hn]
    · apply cutMap_fixed
      rintro x (rfl | rfl) <;>
        simp [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    · apply cutMap_fixed
      simp
  rel i := by
    fin_cases i <;> exact cutMap_rel _ _ _ _

private theorem same_row (e : Carrier t L ε ≃ Fin n) (g : Fin L) (x y : Fin t) :
    ¬(bounded e).before (point e g x) (point e g y) := by
  change ¬Before (e.symm (e _)) (e.symm (e _))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact fun h => h.2.1 h.1

private theorem neighbors (e : Carrier t L ε ≃ Fin n) (z o : Fin L)
    (hz : z.val = 0) (ho : o.val = 1) {x y : Fin t} (hxy : x ≠ y) :
    (bounded e).before (point e o x) (point e z y) := by
  change Before (e.symm (e _)) (e.symm (e _))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change o.val % 2 = 1 ∧ ¬z.val % 2 = 1 ∧ ¬((o.val+1=z.val ∨ z.val+1=o.val) ∧ x=y)
  simp [hz,ho,hxy]

private theorem same_row_both (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (hab : a ≠ b)
    (q : Bool) (g : Fin L) (x y : Fin t) :
    ¬sideRel (bounded e).before (bounded (opposite e hab)).before q (point e g x) (point e g y) := by
  cases q with
  | false => exact same_row e _ _ _
  | true => simpa only [point_opposite,sideRel] using same_row (opposite e hab) g x y

private theorem neighbors_both (e : Carrier t L ε ≃ Fin n) {a b : Fin t} (hab : a ≠ b)
    (q : Bool) (z o : Fin L) (hz : z.val = 0) (ho : o.val = 1) {x y : Fin t} (hxy : x ≠ y) :
    sideRel (bounded e).before (bounded (opposite e hab)).before q (point e o x) (point e z y) := by
  cases q with
  | false => exact neighbors e z o hz ho hxy
  | true => simpa only [point_opposite,sideRel] using neighbors (opposite e hab) z o hz ho hxy

private theorem point_ne (e : Carrier t L ε ≃ Fin n) (g : Fin L) {x y : Fin t} (h : x ≠ y) :
    point e g x ≠ point e g y := fun he => h (Prod.mk.inj ((slot ε).injective (e.injective he))).2

/-- All homogeneous profiles, for arbitrary arm length and arbitrary enumeration. -/
theorem homogeneous (e : Carrier t L ε ≃ Fin n) {a b c d : Fin t} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hL : 2 ≤ L) (j : ℕ) :
    chainHistogram (bounded e).before j = chainHistogram (bounded (opposite e hab)).before j ∧
    antichainHistogram (bounded e).before j = antichainHistogram (bounded (opposite e hab)).before j := by
  let z : Fin L := ⟨0,by omega⟩
  let o : Fin L := ⟨1,by omega⟩
  have cross : ∀ u, u = a ∨ u = b → ∀ v, v = c ∨ v = d → u ≠ v := by
    rintro _ (rfl | rfl) _ (rfl | rfl) <;> assumption
  constructor
  · apply (rowCuts e hab hcd hac had hbc hbd z z rfl).chains
    · intro q
      cases q <;> exact ⟨fun _ _ _ => (bounded _).trans⟩
    · intro q x hx y hy
      change x ∈ pair e z a b at hx
      change y ∈ pair e z c d at hy
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have cf (i h : Fin t) (hi : i = a ∨ i = b) (hh : h = c ∨ h = d) :=
        And.intro (point_ne e z (cross i hi h hh))
          (And.intro (same_row_both e hab q z i h) (same_row_both e hab q z h i))
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> apply cf <;> simp
  · apply (rowCuts e hab hcd hac had hbc hbd z o rfl).antichains
    intro q x hx y hy
    change x ∈ pair e z a b at hx
    change y ∈ pair e o c d at hy
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
    right
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      apply neighbors_both e hab q z o rfl rfl <;> first | exact hac.symm | exact had.symm | exact hbc.symm | exact hbd.symm

theorem exact_homogeneous (ht : 4 ≤ t) (hL : 2 ≤ L) (j : ℕ) :
    chainHistogram (positiveOrder (by omega : 2 ≤ t) L).before j =
        chainHistogram (negativeOrder (by omega : 2 ≤ t) L).before j ∧
    antichainHistogram (positiveOrder (by omega : 2 ≤ t) L).before j =
        antichainHistogram (negativeOrder (by omega : 2 ≤ t) L).before j := by
  exact homogeneous (enumerate 0 (by omega) L) (first_ne_second (by omega))
    (c := ⟨2,by omega⟩) (d := ⟨3,by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) hL j

theorem exact_triples (ht : 4 ≤ t) (hL : 2 ≤ L) (c : Subposet3) :
    subposet3Count (positiveOrder (by omega : 2 ≤ t) L).before c =
      subposet3Count (negativeOrder (by omega : 2 ≤ t) L).before c := by
  apply sameDeck_three_preserves_subposet3Count _ _ _ c
  apply exact_decks (by omega : 2 ≤ t) (k := 3) _ 3 le_rfl
  have h := Nat.mul_le_mul (show 3 ≤ t-1 by omega) hL
  omega

end DeckPaths.Fold
