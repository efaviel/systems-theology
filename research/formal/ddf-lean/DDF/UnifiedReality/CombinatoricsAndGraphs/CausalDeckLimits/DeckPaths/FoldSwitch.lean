import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckPaths.Guard

/-! Two partial isomorphisms suffice when every homogeneous set misses one of their exceptions. -/

namespace DeckPaths.Fold

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ}

def sideRel (r s : Fin n → Fin n → Prop) : Bool → Fin n → Fin n → Prop
  | false => r
  | true => s

instance (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] (b : Bool) :
    DecidableRel (sideRel r s b) := by
  cases b <;> assumption

/-- Both permutations fix all the exceptional points. Their comparison law is needed
only outside the exceptions for the permutation actually used. -/
structure TwoCuts (r s : Fin n → Fin n → Prop) where
  exceptions : Fin 2 → Finset (Fin n)
  perm : Fin 2 → Equiv.Perm (Fin n)
  fixed : ∀ i j x, x ∈ exceptions j → perm i x = x
  rel : ∀ i x y, x ∉ exceptions i → y ∉ exceptions i → (s (perm i x) (perm i y) ↔ r x y)

namespace TwoCuts

variable {r s : Fin n → Fin n → Prop} (C : TwoCuts r s)

private def move (b : Bool) (i : Fin 2) := if b then (C.perm i).symm else C.perm i

private theorem fixed_move (b : Bool) (i j : Fin 2) (x : Fin n) (h : x ∈ C.exceptions j) :
    C.move b i x = x := by
  cases b with
  | false => exact C.fixed i j x h
  | true => exact (C.perm i).symm_apply_eq.mpr (C.fixed i j x h).symm

private theorem outside (b : Bool) (i j : Fin 2) (x : Fin n) (h : x ∉ C.exceptions j) :
    C.move b i x ∉ C.exceptions j := by
  intro hm
  have he := (C.move b i).injective (C.fixed_move b i j _ hm)
  exact h (he ▸ hm)

private def schedule : Schedule (sideRel r s) 1 where
  omitSet := C.exceptions
  move := C.move
  keep b i := ⟨C.outside b i i, fun j hj =>
    ⟨j,hj,fun x hx => (C.fixed_move b i j x hx).symm ▸ hx⟩⟩
  compare b i x y hx hy := by
    cases b with
    | false => exact C.rel i x y hx hy
    | true =>
      have h := C.rel i _ _ (C.outside true i i x hx) (C.outside true i i y hy)
      simpa [move, sideRel] using h.symm

private theorem available (S : Finset (Fin n))
    (h : (∀ x ∈ S, x ∉ C.exceptions 0) ∨ (∀ x ∈ S, x ∉ C.exceptions 1)) :
    C.schedule.available S :=
  h.elim (fun h₀ => ⟨0,h₀⟩) (fun h₁ => ⟨1,h₁⟩)

variable [DecidableRel r] [DecidableRel s]

theorem antichains (cross : ∀ b, ∀ x ∈ C.exceptions 0, ∀ y ∈ C.exceptions 1,
      sideRel r s b x y ∨ sideRel r s b y x) (k : ℕ) :
    antichainHistogram r k = antichainHistogram s k := by
  apply C.schedule.antichains
  intro b S hS
  apply C.available
  by_cases h : ∀ x ∈ S, x ∉ C.exceptions 0
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx,hx₀⟩ := h
  exact Or.inr fun y hy hy₁ => (cross b x hx₀ y hy₁).elim (hS x hx y hy) (hS y hy x hx)

theorem chains (tr : ∀ b, IsTrans (Fin n) (sideRel r s b))
    (cross : ∀ b, ∀ x ∈ C.exceptions 0, ∀ y ∈ C.exceptions 1,
      x ≠ y ∧ ¬sideRel r s b x y ∧ ¬sideRel r s b y x) (k : ℕ) :
    chainHistogram r k = chainHistogram s k := by
  apply C.schedule.chains
  intro b w hw
  apply C.available
  by_cases h : ∀ x ∈ w.toFinset, x ∉ C.exceptions 0
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx,hx₀⟩ := h
  right
  intro y hy hy₁
  obtain ⟨hne,hxy,hyx⟩ := cross b x hx₀ y hy₁
  let _ := tr b
  have hp := List.isChain_iff_pairwise.mp hw
  have hall : ∀ ⦃u⦄, u ∈ w → ∀ ⦃v⦄, v ∈ w → ¬(u = x ∧ v = y) := by
    apply List.Pairwise.forall_of_forall_of_flip
    · rintro z _ ⟨rfl,he⟩
      exact hne he
    · exact hp.imp (by rintro _ _ h ⟨rfl,rfl⟩; exact hxy h)
    · exact hp.imp (by rintro _ _ h ⟨rfl,rfl⟩; exact hyx h)
  exact hall (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) ⟨rfl,rfl⟩

end TwoCuts
end DeckPaths.Fold
