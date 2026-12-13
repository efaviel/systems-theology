import Core.ThreeRows
import DeckLocal.ComponentsBound
import DeckLocal.DeletionMargins
import DeckLocal.SeparationDual

/-! A raw causal-deck collision needs four interior events with outgoing
comparisons, and four with incoming comparisons, on each side. -/

namespace ThreeProblems.Core.SmallSource

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def countRows {V : Type} [Fintype V] (r : V → V → Prop) : ℕ := Fintype.card {x // ∃ y,r x y}

theorem countRows_fin {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    countRows r=(active r).card := by
  classical
  rw [countRows,Fintype.card_subtype]
  apply congrArg Finset.card
  ext x
  simp [active_iff]

theorem countRows_iso {V W : Type} [Fintype V] [Fintype W] {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) : countRows r=countRows s := by
  apply Fintype.card_congr
  exact e.toEquiv.subtypeEquiv fun x =>
    ⟨fun ⟨y,h⟩ => ⟨e y,e.map_rel_iff.mpr h⟩,fun ⟨y,h⟩ => by
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,e.map_rel_iff.mp h⟩⟩

private def rev {n : ℕ} (P : CausalSet (Fin n)) : CausalSet (Fin n) :=
  ⟨flipRel P.before,P.irrefl,fun h g => P.trans g h,fun _ _ => Set.toFinite _⟩

private instance {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] :
    DecidableRel (rev P).before := fun x y => inferInstanceAs (Decidable (P.before y x))

theorem either_side {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (cap : k≤n) (enough : 7≤k)
    (few : countRows P.before≤3 ∨ countRows (flipRel P.before)≤3) :
    Nonempty (P.before ≃r Q.before) := by
  rcases few with low|high
  · rw [countRows_fin] at low
    obtain ⟨e,h⟩ := at_most_three P Q profile deck cap low (by omega)
    exact ⟨⟨e,fun {_ _} => (h _ _).symm⟩⟩
  · have prof : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,profile]
    have few' : (active (rev P).before).card≤3 := by rwa [← countRows_fin]
    obtain ⟨e,h⟩ := at_most_three (rev P) (rev Q) prof (DeckLocal.Separation.sameDeck_flip deck)
      cap few' (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 few') 1) enough)
    exact ⟨⟨e,fun {x y} => (h y x).symm⟩⟩

/-- The condition concerns the actual interior, before selecting any labeling.
No property of the competitor's rows or columns is assumed. -/
theorem bounded {n m k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (enough : 7≤k) (cap : k ≤ m) (deck : SameDeck A.before B.before k)
    (degree : degreeProfile A.before=degreeProfile B.before)
    (few : countRows (DeckLocal.Components.inner A)≤3 ∨ countRows (flipRel (DeckLocal.Components.inner A))≤3) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨f⟩,⟨g⟩,decks⟩ := DeckLocal.Deletion.remove_bounds (k:=k) A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  have prof := DeckLocal.Deletion.degree_capped_iff.mp
    ((degreeProfile_congr f).symm.trans (degree.trans (degreeProfile_congr g)))
  let a := DeckLocal.Components.innerIso A f
  have h : countRows P.before≤3 ∨ countRows (flipRel P.before)≤3 := by
    rcases few with few|few
    · exact Or.inl ((countRows_iso a).symm ▸ few)
    · exact Or.inr ((countRows_iso (relIsoFlip a)).symm ▸ few)
  obtain ⟨e⟩ := either_side P Q prof (decks k (le_refl _)) cap enough h
  exact ⟨f.trans ((addBoundsRel_congr e).trans g.symm)⟩

theorem collision_floor {n m k : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (enough : 7≤k) (cap : k ≤ m) (deck : SameDeck A.before B.before k)
    (five : SameFiveInvariants A B) (apart : ¬IsoOrDual A.before B.before) :
    (4≤countRows (DeckLocal.Components.inner A) ∧ 4≤countRows (flipRel (DeckLocal.Components.inner A))) ∧
    (4≤countRows (DeckLocal.Components.inner B) ∧ 4≤countRows (flipRel (DeckLocal.Components.inner B))) := by
  have noA : ¬(countRows (DeckLocal.Components.inner A)≤3 ∨ countRows (flipRel (DeckLocal.Components.inner A))≤3) :=
    fun h => apart (Or.inl (bounded A B size enough cap deck five.2.2.2.1 h))
  have noB : ¬(countRows (DeckLocal.Components.inner B)≤3 ∨ countRows (flipRel (DeckLocal.Components.inner B))≤3) := by
    intro h
    obtain ⟨e⟩ := bounded B A size enough cap (DeckLocal.sameDeck_symm deck) five.2.2.2.1.symm h
    exact apart (Or.inl ⟨e.symm⟩)
  omega

#print axioms bounded
#print axioms collision_floor

end
end ThreeProblems.Core.SmallSource
