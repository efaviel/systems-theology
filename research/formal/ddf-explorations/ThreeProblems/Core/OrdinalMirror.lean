import Core.OrdinalHalfDeck
import DeckLocal.ComponentsSmallOrdinal

/-! Cancel two ordinal end factors which are time reversals of one
another. The directed deck of the middle remains invariant under
reversal, and a reversal of the middle extends to the whole order. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {A B C V : Type}
abbrev sum3 (a : A → A → Prop) (c : C → C → Prop) (b : B → B → Prop) :=
  join True False a (join True False c b)

private def mirror (a : A → A → Prop) (c : C → C → Prop) (b : B → B → Prop) :
    flipRel (sum3 a c b) ≃r sum3 (flipRel b) (flipRel c) (flipRel a) where
  toFun
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr x) => .inl x
  invFun
    | .inl x => .inr (.inr x)
    | .inr (.inl x) => .inr (.inl x)
    | .inr (.inr x) => .inl x
  left_inv := by rintro (x|x|x) <;> rfl
  right_inv := by rintro (x|x|x) <;> rfl
  map_rel_iff' := by rintro (x|x|x) (y|y|y) <;> rfl

private def exchange {X Y : Type} (x : X → X → Prop) (y : Y → Y → Prop) :
    join True False x y ≃r join False True y x :=
  ⟨Equiv.sumComm _ _,by rintro (x|x) (y|y) <;> rfl⟩

theorem strip_mirror [Finite A] [Finite B] [Finite C] {k : ℕ} {a : A → A → Prop}
    {b : B → B → Prop} {c : C → C → Prop} (ends : a ≃r flipRel b)
    (counts : CountsThrough k (sum3 a c b) (flipRel (sum3 a c b)))
    (apart : ¬Nonempty (sum3 a c b ≃r flipRel (sum3 a c b))) :
    CountsThrough k c (flipRel c) ∧ ¬Nonempty (c ≃r flipRel c) := by
  let r := relIsoFlip ends.symm
  let align := (mirror a c b).trans (joinCongr True False ends.symm (joinCongr True False (RelIso.refl _) r.symm))
  have left : CountsThrough k (join True False c b) (join True False (flipRel c) b) :=
    cancel_left (counts_congr (RelIso.refl _) align counts)
  refine ⟨cancel_left (counts_congr (exchange c b) (exchange (flipRel c) b) left),?_⟩
  rintro ⟨g⟩
  exact apart ⟨(joinCongr True False ends (joinCongr True False g r)).trans (mirror a c b).symm⟩

abbrev Middle (L U : Set V) := {x // x∉L ∧ x∉U}

private def split (L U : Set V) (dis : Disjoint L U) : L ⊕ (Middle L U ⊕ U) ≃ V where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun x := if l : x∈L then .inl ⟨x,l⟩ else if u : x∈U then .inr (.inr ⟨x,u⟩) else .inr (.inl ⟨x,l,u⟩)
  left_inv := by
    rintro (x|x|x)
    · simp [x.2]
    · simp [x.2.1,x.2.2]
    · have no : x.1∉L := fun hx => Set.disjoint_left.mp dis hx x.2
      simp [x.2,no]
  right_inv x := by
    by_cases l : x∈L <;> by_cases u : x∈U <;> simp [l,u]

abbrev middleRel (r : V → V → Prop) (L U : Set V) : Middle L U → Middle L U → Prop :=
  fun x y => r x.1 y.1

private def splitIso {r : V → V → Prop} {L U : Set V} (low : matchesCut True False r L)
    (high : matchesCut False True r U) (dis : Disjoint L U) :
    sum3 (restrict r L) (middleRel r L U) (restrict r U) ≃r r := by
  refine ⟨split L U dis,?_⟩
  rintro (x|x|x) (y|y|y)
  · rfl
  · exact (low _ x.2 _ y.2.1).1
  · exact (low _ x.2 _ (fun h => Set.disjoint_left.mp dis h y.2)).1
  · exact (low _ y.2 _ x.2.1).2
  · rfl
  · exact (high _ y.2 _ x.2.2).2
  · exact (low _ y.2 _ (fun h => Set.disjoint_left.mp dis h x.2)).2
  · exact (high _ x.2 _ y.2.2).1
  · rfl

def reverseStrict {V : Type} [Finite V] (P : CausalSet V) : CausalSet V :=
  ⟨flipRel P.before,P.irrefl,fun h g => P.trans g h,fun _ _ => Set.toFinite _⟩

instance {V : Type} [Finite V] (P : CausalSet V) [d : DecidableRel P.before] :
    DecidableRel (reverseStrict P).before := fun x y => d y x

theorem middle_card [Fintype V] (L U : Set V) (dis : Disjoint L U) :
    L.ncard + (Fintype.card (Middle L U) + U.ncard) = Fintype.card V := by
  simpa only [Fintype.card_sum,Set.fintypeCard_eq_ncard] using Fintype.card_congr (split L U dis)

/-- A short initial segment automatically acquires a matching final
segment when the joint degree profile is reversal invariant. -/
theorem trim_short [Fintype V] {k : ℕ} (P : CausalSet V) [DecidableRel P.before]
    (symmDegree : degreeProfile P.before=degreeProfile (flipRel P.before))
    (counts : CountsThrough k P.before (flipRel P.before)) (apart : ¬Nonempty (P.before ≃r flipRel P.before))
    {L : Set V} (low : matchesCut True False P.before L) (short : L.ncard ≤ 4) (room : 2*L.ncard < Nat.card V) :
    ∃ U : Set V, U.ncard=L.ncard ∧ Disjoint L U ∧
      CountsThrough k (middleRel P.before L U) (flipRel (middleRel P.before L U)) ∧
      ¬Nonempty (middleRel P.before L U ≃r flipRel (middleRel P.before L U)) := by
  classical
  obtain ⟨U,rev,⟨ends⟩⟩ := match_four_lower P (reverseStrict P) symmDegree low short
  have high : matchesCut False True P.before U := fun x hx y hy => ⟨(rev x hx y hy).2,(rev x hx y hy).1⟩
  have eq : L.ncard=U.ncard := Nat.card_congr ends.toEquiv
  have ex : (L∪U)ᶜ.Nonempty := by
    apply Set.nonempty_compl.mpr
    intro all
    have le := Set.ncard_union_le L U
    rw [all,Set.ncard_univ,←eq] at le
    omega
  obtain ⟨w,hw⟩ := ex
  have off : w∉L ∧ w∉U := ⟨fun h => hw (Or.inl h),fun h => hw (Or.inr h)⟩
  have dis : Disjoint L U := Set.disjoint_left.mpr fun x xl xu =>
    (P.asymm ((low _ xl _ off.1).1.mpr trivial)) ((high _ xu _ off.2).2.mpr trivial)
  let g := splitIso low high dis
  have d := counts_congr g.symm (relIsoFlip g.symm) counts
  have no : ¬Nonempty (_ ≃r _) := fun ⟨e⟩ => apart ⟨g.symm.trans (e.trans (relIsoFlip g))⟩
  exact ⟨U,eq.symm,dis,strip_mirror ends d no⟩

#print axioms trim_short

end
end ThreeProblems.Core.OrdinalBlocks
