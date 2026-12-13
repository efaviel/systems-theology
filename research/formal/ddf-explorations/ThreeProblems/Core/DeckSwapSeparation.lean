import Core.DeckSwap
import DeckLocal.ComponentsMargins

/-! Equal-size blocks in an ordinal sum can be read from the two ranges
of the incoming degree, independently of the internal ordering. -/

namespace ThreeProblems.Core.DeckSwap

open DeckLocal.Components Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open scoped Classical
noncomputable section

variable {m : ℕ}
abbrev R (m : ℕ) := Fin m → Fin m → Prop
abbrev J (a b : R m) := join True False a b

private theorem strict_indeg (a : R m) [DecidableRel a] (irr : ∀ x,¬a x x) (x : Fin m) :
    inDeg a x < m := by
  let S := univ.filter (fun i => a i x)
  have sub : S⊂univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun eqn =>
    irr x ((mem_filter.mp (show x∈S from eqn.symm ▸ mem_univ x)).2)⟩
  have lt := card_lt_card sub
  change S.card < m
  simpa only [card_univ,Fintype.card_fin] using lt

private theorem visible (a b : R m) [DecidableRel a] [DecidableRel b] (irr : ∀ x,¬a x x)
    (x : Fin m⊕Fin m) : x.isLeft ↔ inDeg (J a b) x < m := by
  cases x with
  | inl i =>
    simpa [J,in_left] using strict_indeg a irr i
  | inr i =>
    simp [J,in_right]

private def leftIso (a b : R m) :
    a ≃r restrict (J a b) {x | x.isLeft} := ⟨Equiv.sumIsLeft.symm,Iff.rfl⟩

private def rightIso (a b : R m) :
    b ≃r restrict (J a b) {x | x.isRight} := ⟨Equiv.sumIsRight.symm,Iff.rfl⟩

/-- An isomorphism of the two ordinal sums induces an isomorphism on
each corresponding block. The only hypotheses on the two lower blocks
are irreflexivity and equal finite cardinality. -/
theorem factors {a b c d : R m} [DecidableRel a] [DecidableRel b] [DecidableRel c] [DecidableRel d]
    (ia : ∀ x,¬a x x) (ic : ∀ x,¬c x x) (e : J a b ≃r J c d) :
    Nonempty (a ≃r c) ∧ Nonempty (b ≃r d) := by
  have l (x) : x.isLeft ↔ (e x).isLeft := by
    rw [visible a b ia,visible c d ic,inDeg_congr e]
  have r (x) : x.isRight ↔ (e x).isRight := by
    have h := l x
    cases x <;> cases v : e _ <;> simp_all
  let el : restrict (J a b) {x | x.isLeft} ≃r restrict (J c d) {x | x.isLeft} :=
    ⟨e.toEquiv.subtypeEquiv l,e.map_rel_iff⟩
  let er : restrict (J a b) {x | x.isRight} ≃r restrict (J c d) {x | x.isRight} :=
    ⟨e.toEquiv.subtypeEquiv r,e.map_rel_iff⟩
  exact ⟨⟨(leftIso a b).trans (el.trans (leftIso c d).symm)⟩,
    ⟨(rightIso a b).trans (er.trans (rightIso c d).symm)⟩⟩

private def reverseSwap (a b : R m) : flipRel (J b a) ≃r J (flipRel a) (flipRel b) :=
  ⟨Equiv.sumComm _ _,by rintro (x|x) (y|y) <;> rfl⟩

/-- The direct and time-reversing isomorphisms of the two block orders
have different exact obstructions. -/
theorem decide_swap (a b : R m) [DecidableRel a] [DecidableRel b]
    (ia : ∀ x,¬a x x) (ib : ∀ x,¬b x x) :
    (Nonempty (J a b ≃r J b a) ↔ Nonempty (a ≃r b)) ∧
    (Nonempty (J a b ≃r flipRel (J b a)) ↔ Nonempty (a ≃r flipRel a) ∧ Nonempty (b ≃r flipRel b)) := by
  constructor
  · exact ⟨fun ⟨e⟩ => (factors ia ib e).1, fun ⟨e⟩ => ⟨joinCongr True False e e.symm⟩⟩
  · constructor
    · rintro ⟨e⟩
      exact factors ia ia (e.trans (reverseSwap a b))
    · rintro ⟨⟨f⟩,⟨g⟩⟩
      exact ⟨(joinCongr True False f g).trans (reverseSwap a b).symm⟩

#print axioms factors
#print axioms decide_swap

end
end ThreeProblems.Core.DeckSwap
