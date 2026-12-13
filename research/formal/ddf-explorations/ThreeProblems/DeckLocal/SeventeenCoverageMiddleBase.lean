import DeckLocal.SeventeenCoverageMiddle
import DeckLocal.Separation

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Overlaps DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

abbrev drop (r : A → A → Prop) (m : A) (x y : {v : A // v≠m}) : Prop := r x.val y.val

theorem drop_copies (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] (m : A) :
    (copies H (drop r m)).card=surviving H r m := by
  classical
  unfold surviving
  apply card_bij (fun f _ => fun i => (f i).val)
  · intro f hf
    have good := mem_copies.mp hf
    exact mem_filter.mpr ⟨mem_copies.mpr ⟨Subtype.val_injective.comp good.1,good.2⟩,fun i => (f i).property⟩
  · intro f _ g _ eq
    exact funext fun i => Subtype.ext (congrFun eq i)
  · intro f hf
    obtain ⟨orig,avoid⟩ := mem_filter.mp hf
    let g (i : I) : {v : A // v≠m} := ⟨f i,avoid i⟩
    have good := mem_copies.mp orig
    exact ⟨g,mem_copies.mpr ⟨fun {i j} eq => good.1 (congrArg Subtype.val eq),good.2⟩,rfl⟩

private theorem positive_iff {r : A → A → Prop} [DecidableRel r] (x : A) :
    BetweenSides r x ↔ 0 < inDeg r x ∧ 0 < outDeg r x := by
  simp [BetweenSides,inDeg,outDeg,Finset.card_pos,Finset.Nonempty]

private theorem in_mass (r : A → A → Prop) [DecidableRel r] (x : A) : mass true r x=inDeg r x := by
  apply congrArg Finset.card
  ext z
  simp [side]

private theorem out_mass (r : A → A → Prop) [DecidableRel r] (x : A) : mass false r x=outDeg r x := by
  apply congrArg Finset.card
  ext z
  simp [side]

theorem matching_middle {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (degree : degreeProfile r=degreeProfile s) {m : A} (marked : Sole r m) :
    ∃ h : B,Sole s h ∧ ∀ b,mass b r m=mass b s h := by
  obtain ⟨e,align⟩ := DeckLocal.Separation.degree_alignment r s degree
  have preserves (x : A) : BetweenSides s (e x) ↔ BetweenSides r x := by
    rw [positive_iff,positive_iff,(align x).1,(align x).2]
  refine ⟨e m,⟨(preserves m).mpr marked.1,?_⟩,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact congrArg e (marked.2 _ ((preserves x).mp hy))
  · rintro (_|_)
    · rw [out_mass,out_mass,(align m).1]
    · rw [in_mass,in_mass,(align m).2]

theorem card_embedding (p : I → I → Prop) [DecidableRel p] (r : A → A → Prop) [DecidableRel r] :
    Nat.card (p ↪r r)=(copies (fun i j => decide (p i j)) r).card := by
  classical
  let e : (p ↪r r) ≃ ↥(copies (fun i j => decide (p i j)) r) :=
    { toFun := fun f => ⟨f,mem_copies.mpr ⟨f.injective,fun _ _ => decide_eq_decide.mpr f.map_rel_iff⟩⟩
      invFun := fun f => ⟨⟨f.val,(mem_copies.mp f.property).1⟩,fun {i j} => decide_eq_decide.mp ((mem_copies.mp f.property).2 i j)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_coe])

#print axioms matching_middle
#print axioms drop_copies

end
end DeckLocal.SeventeenCoverage.Middle

