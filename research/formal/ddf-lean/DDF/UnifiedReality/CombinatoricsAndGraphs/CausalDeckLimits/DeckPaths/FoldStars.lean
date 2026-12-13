import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-! Local permutations of principal ideals and filters determine the degree and interval profiles. -/

namespace DeckPaths.Fold

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type*} [Fintype α]

/-- A separate comparison-preserving permutation around each fixed point. -/
structure Stars (P Q : BoundedCausalSet α) where
  atVertex : α → Equiv.Perm α
  bot_eq : P.bot = Q.bot
  top_eq : P.top = Q.top
  fix_bot : ∀ x, atVertex x P.bot = P.bot
  fix_top : ∀ x, atVertex x P.top = P.top
  bottom_map : ∀ y, atVertex P.bot y = y
  forward : ∀ x y, Q.before x (atVertex x y) ↔ P.before x y
  backward : ∀ x y, Q.before (atVertex x y) x ↔ P.before y x

namespace Stars

variable {P Q : BoundedCausalSet α} (H : Stars P Q) [DecidableRel P.before] [DecidableRel Q.before]

include H in
theorem degrees : degreeProfile P.before = degreeProfile Q.before := by
  unfold degreeProfile
  apply Multiset.map_congr rfl
  intro x _
  apply Prod.ext
  · apply Finset.card_equiv (H.atVertex x)
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (H.forward x y).symm
  · apply Finset.card_equiv (H.atVertex x)
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (H.backward x y).symm

omit [Fintype α] in
private theorem bot_iff (C : BoundedCausalSet α) (v : α) : C.before C.bot v ↔ v ≠ C.bot :=
  ⟨fun h he => C.irrefl _ (he ▸ h), C.bot_before v⟩

omit [Fintype α] in
private theorem top_iff (C : BoundedCausalSet α) (v : α) : C.before v C.top ↔ v ≠ C.top :=
  ⟨fun h he => C.irrefl _ (he ▸ h), C.before_top v⟩

private theorem empty_interval (C : BoundedCausalSet α) [DecidableRel C.before]
    (thin : ∀ x z y, C.before x z → C.before z y → x = C.bot ∨ y = C.top)
    (x y : α) (hx : x ≠ C.bot) (hy : y ≠ C.top) : intervalPoints C.before x y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hz).2
  exact (thin x z y h₁ h₂).elim hx hy

private theorem interval_card
    (hP : ∀ x z y, P.before x z → P.before z y → x = P.bot ∨ y = P.top)
    (hQ : ∀ x z y, Q.before x z → Q.before z y → x = Q.bot ∨ y = Q.top)
    (x y : α) : (intervalPoints P.before x y).card =
      (intervalPoints Q.before x (H.atVertex x y)).card := by
  by_cases hx : x = P.bot
  · subst x
    rw [H.bottom_map]
    apply Finset.card_equiv (H.atVertex y)
    intro z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr ?_ (H.backward y z).symm
    calc
      P.before P.bot z ↔ z ≠ P.bot := bot_iff P z
      _ ↔ H.atVertex y z ≠ H.atVertex y P.bot := (H.atVertex y).injective.ne_iff.symm
      _ ↔ H.atVertex y z ≠ Q.bot := by rw [H.fix_bot, H.bot_eq]
      _ ↔ Q.before P.bot (H.atVertex y z) := by rw [H.bot_eq, bot_iff]
  by_cases hy : y = P.top
  · subst y
    rw [H.fix_top]
    apply Finset.card_equiv (H.atVertex x)
    intro z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr (H.forward x z).symm ?_
    calc
      P.before z P.top ↔ z ≠ P.top := top_iff P z
      _ ↔ H.atVertex x z ≠ H.atVertex x P.top := (H.atVertex x).injective.ne_iff.symm
      _ ↔ H.atVertex x z ≠ Q.top := by rw [H.fix_top, H.top_eq]
      _ ↔ Q.before (H.atVertex x z) P.top := by rw [H.top_eq, top_iff]
  · rw [empty_interval P hP x y hx hy, empty_interval Q hQ]
    · exact hx ∘ (·.trans H.bot_eq.symm)
    · intro h
      apply hy
      apply (H.atVertex x).injective
      exact h.trans (H.top_eq.symm.trans (H.fix_top x).symm)

include H in
/-- An interior of height at most two makes all interior-to-interior intervals empty. -/
theorem intervals
    (hP : ∀ x z y, P.before x z → P.before z y → x = P.bot ∨ y = P.top)
    (hQ : ∀ x z y, Q.before x z → Q.before z y → x = Q.bot ∨ y = Q.top)
    (j : ℕ) : intervalAbundance P.before j = intervalAbundance Q.before j := by
  let e : Equiv.Perm (α × α) :=
    ⟨fun p => (p.1,H.atVertex p.1 p.2), fun p => (p.1,(H.atVertex p.1).symm p.2),
      by rintro ⟨x,y⟩; simp, by rintro ⟨x,y⟩; simp⟩
  apply Finset.card_equiv e
  rintro ⟨x,y⟩
  simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [H.forward, H.interval_card hP hQ]

end Stars
end DeckPaths.Fold
