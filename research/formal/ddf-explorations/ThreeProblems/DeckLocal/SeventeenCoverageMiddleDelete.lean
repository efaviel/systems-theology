import DeckLocal.SeventeenCoverageMiddleBase
import DeckLocal.SeventeenCoverageFill
import DeckLocal.ComponentsMinimum

/-! Deleting the unique interior-rank event loses only one point of deck order. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Overlaps DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

private theorem active {I : Type} [Fintype I] (H : I → I → Bool) (full : Isolates.missing H=∅) (i : I) :
    seen true H i ∨ seen false H i := by
  by_contra! h
  have missing : i∈Isolates.missing H := by
    apply mem_filter.mpr ⟨mem_univ i,?_⟩
    intro j
    constructor
    · cases eq : H i j <;> simp_all [seen]
    · cases eq : H j i <;> simp_all [seen]
  simp only [full,notMem_empty] at missing

/-- Equality of the joint degrees identifies the unique middle event on the
other side. All induced labelled pattern counts through k agree after deletion. -/
theorem unique_middle_deleted {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s (k+1)) (room : k+1≤n) (degree : degreeProfile r=degreeProfile s)
    {m : Fin n} (marked : Sole r m) :
    ∃ h : Fin n,Sole s h ∧ CountsThrough k (drop r m) (drop s h) := by
  classical
  obtain ⟨h,mate,align⟩ := matching_middle degree marked
  refine ⟨h,mate,?_⟩
  intro I inst p small
  rw [card_embedding p _,card_embedding p _]
  apply Isolates.complete (k:=k) (by simp)
  · intro J inst M fits full
    have same := (drop_copies M r m).trans ((no_isolates deck room marked mate align M (active M full) (by omega)).trans (drop_copies M s h).symm)
    convert! same using 1 <;> congr! 2
  · exact small

theorem sole_congr {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) (m : A)
    (marked : Sole r m) : Sole s (e m) := by
  have equivSides (x : A) : BetweenSides s (e x) ↔ BetweenSides r x := by
    constructor
    · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
      obtain ⟨u,rfl⟩ := e.surjective p
      obtain ⟨v,rfl⟩ := e.surjective q
      exact ⟨⟨u,e.map_rel_iff.mp hp⟩,⟨v,e.map_rel_iff.mp hq⟩⟩
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      exact ⟨⟨e u,e.map_rel_iff.mpr hu⟩,⟨e v,e.map_rel_iff.mpr hv⟩⟩
  refine ⟨(equivSides m).mpr marked.1,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact congrArg e (marked.2 _ ((equivSides x).mp hy))

def dropIso {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) (m : A) :
    drop r m ≃r drop s (e m) :=
  ⟨e.toEquiv.subtypeEquiv (fun _ => not_congr e.injective.eq_iff.symm),fun {_ _} => e.map_rel_iff⟩

/-- For bounded orders, the unique middle event and the entire reduced deck
refer to the actual interiors. All arguments on the shape concern P alone. -/
theorem bounded_unique_middle {n t k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (size : n=t+2) (cap : k+1≤t)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before (k+1))
    {m : {x | IsInterior P x}} (marked : Sole (inner P) m) :
    ∃ h : {x | IsInterior Q x},Sole (inner Q) h ∧ CountsThrough k (drop (inner P) m) (drop (inner Q) h) := by
  classical
  obtain ⟨U,V,du,dv,⟨a⟩,⟨b⟩,ds⟩ := DeckLocal.Deletion.remove_bounds (m:=t) (k:=k+1) P Q size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso P a
  let g := innerIso Q b
  have dp := DeckLocal.Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans
    (five.2.2.2.1.trans (degreeProfile_congr b)))
  obtain ⟨w,sw,ct⟩ := unique_middle_deleted (ds (k+1) (le_refl _)) cap dp (sole_congr f m marked)
  exact ⟨g.symm w,sole_congr g.symm w sw,counts_congr (dropIso f m).symm (dropIso g.symm w) ct⟩

/-- Any indexings of the two reduced carriers give literal equality of their
ordinary directed k-decks. In particular a seventeen-event nine-deck gives
the fourteen-point bases' ordinary eight-decks. -/
theorem raw_after_middle {A B : Type} {r : A → A → Prop} {s : B → B → Prop} {m k : ℕ}
    {x : A} {y : B} (counts : CountsThrough k (drop r x) (drop s y))
    (e : Fin m ≃ {v : A // v≠x}) (f : Fin m ≃ {v : B // v≠y}) :
    SameDeck (fun a b => r (e a).val (e b).val) (fun a b => s (f a).val (f b).val) k := by
  classical
  let u : (fun a b => r (e a).val (e b).val) ≃r drop r x := ⟨e,Iff.rfl⟩
  let v : (fun a b => s (f a).val (f b).val) ≃r drop s y := ⟨f,Iff.rfl⟩
  exact raw_deck_of_counts (counts_congr u.symm v.symm counts) (le_refl _)

#print axioms bounded_unique_middle
#print axioms raw_after_middle

end
end DeckLocal.SeventeenCoverage.Middle

