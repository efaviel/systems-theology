import DeckLocal.ComponentsDeck
import DeckLocal.ComponentsMargins
import DeckLocal.SeparationOrder

/-! Reconstructing an ordinal factor with nested predecessor sets against an arbitrary competitor. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {A : Type} [Fintype A]

/-- A degree alignment preserves every ordinal cut. The maximal possible
number of comparisons entering its upper side forces all crossings again. -/
theorem ordinal_cut_forced {r s : A → A → Prop} [DecidableRel r] [DecidableRel s]
    {S : Set A} (cut : matchesCut True False r S) (out : ∀ x,outDeg s x=outDeg r x)
    (inn : ∀ x,inDeg s x=inDeg r x) : matchesCut True False s S := by
  classical
  let U := Sᶜ.toFinset
  have mem (x : A) : x∈U ↔ x∉S := Set.mem_toFinset
  have tight : Separation.Tight r U := by
    apply (Separation.tight_iff U).mpr
    intro y hy z hz a haz
    have yz := (mem y).mp hy
    have zs : z∈S := by by_contra h; exact hz ((mem z).mpr h)
    have ax := (mem_filter.mp haz).2
    have member : a∈S := by by_contra ha; exact (cut z zs a ha).2.mp ax
    exact mem_filter.mpr ⟨mem_univ _,(cut a member y yz).1.mpr trivial⟩
  have other := (Separation.tight_congr out inn U).mpr tight
  intro x hx y hy
  have big : U ⊆ Separation.future r x := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(cut x hx z ((mem z).mp hz)).1.mpr trivial⟩
  have small : Separation.future r y ⊆ U := by
    intro z hz
    apply (mem z).mpr
    exact fun member => (cut z member y hy).2.mp (mem_filter.mp hz).2
  have lo : U.card ≤ outDeg s x := (card_le_card big).trans_eq (out x).symm
  have hi : outDeg s y ≤ U.card := (out y).trans_le (card_le_card small)
  have yes := (Separation.cut_forces U other x).1 lo y ((mem y).mpr hy)
  have no : ¬s y x := fun h => (mem x).mp ((Separation.cut_forces U other y).2 hi x h) hx
  exact ⟨iff_true_intro yes,iff_false_intro no⟩

private theorem lower_margins {r : A → A → Prop} [DecidableRel r] {S : Set A}
    (cut : matchesCut True False r S) (x : S) :
    outDeg r x.val=outDeg (restrict r S) x+Sᶜ.ncard ∧ inDeg r x.val=inDeg (restrict r S) x := by
  classical
  have h := (outDeg_congr (cutIso cut) (.inl x)).symm
  have g := (inDeg_congr (cutIso cut) (.inl x)).symm
  refine ⟨h.trans ?_,g.trans ?_⟩
  · simp only [out_left,↓reduceIte,Set.fintypeCard_eq_ncard]
  · simp [in_left]

/-- The lower factor may be any order reconstructed by its internal joint
degrees. It may be arbitrarily large. The complementary factor may be any
directed order fitting on one card. -/
theorem reconstruct_degree_rigid_lower {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (cap : k ≤ n)
    (degree : degreeProfile r=degreeProfile s) {S : Set (Fin n)} (cut : matchesCut True False r S)
    (rigid : ∀ (t : S → S → Prop) [DecidableRel t],
      (∀ x,outDeg t x=outDeg (restrict r S) x ∧ inDeg t x=inDeg (restrict r S) x) →
      Nonempty (restrict r S ≃r t)) (budget : Sᶜ.ncard ≤ k) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degree
  let t (x y) := s (e x) (e y)
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have out (x) := (outDeg_congr iso x).trans (labels x).1
  have inn (x) := (inDeg_congr iso x).trans (labels x).2
  have right := ordinal_cut_forced cut out inn
  obtain ⟨localIso⟩ := rigid (restrict t S) (fun x =>
    ⟨Nat.add_right_cancel ((lower_margins right x).1.symm.trans ((out x.val).trans (lower_margins cut x).1)),
      (lower_margins right x).2.symm.trans ((inn x.val).trans (lower_margins cut x).2)⟩)
  obtain ⟨f⟩ := reconstruct_with_common cut right localIso
    (counts_congr (RelIso.refl r) iso.symm (counts_of_raw_deck deck cap)) rfl budget
  exact ⟨f.trans iso⟩

private theorem nested_lower_columns {r : A → A → Prop} [DecidableRel r] {S : Set A}
    (cut : matchesCut True False r S)
    (nested : ∀ y : S, Separation.ComparablePast (restrict r S) y) {y : A} (hy : y∈S) :
    Separation.ComparablePast r y := by
  classical
  have inside {x v : A} (hv : v∈S) (edge : r x v) : x∈S := by
    by_contra hx
    exact (cut v hv x hx).2.mp edge
  have transfer {v w : A} (hv : v∈S) (hw : w∈S)
      (small : Separation.past (restrict r S) ⟨v,hv⟩ ⊆ Separation.past (restrict r S) ⟨w,hw⟩) :
      Separation.past r v ⊆ Separation.past r w := by
    intro x hx
    have e := (mem_filter.mp hx).2
    have q : (⟨x,inside hv e⟩ : S)∈Separation.past (restrict r S) ⟨w,hw⟩ :=
      small (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp q).2⟩
  intro z
  by_cases hz : z∈S
  · exact (nested ⟨y,hy⟩ ⟨z,hz⟩).imp (transfer hz hy) (transfer hy hz)
  · right
    intro x hx
    have member := inside hy (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,(cut x member z hz).1.mpr trivial⟩

/-- An ordinal lower factor whose predecessors are nested is recognizable
inside the full host. Once its complementary upper factor fits on a card,
the entire directed order is reconstructed from the raw deck and joint degrees. -/
theorem reconstruct_ferrers_lower_counts {B : Type} [Fintype B] {k : ℕ} {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] (counts : CountsThrough k r s)
    (degree : degreeProfile r=degreeProfile s) {S : Set A} (cut : matchesCut True False r S)
    (nested : ∀ y : S, Separation.ComparablePast (restrict r S) y) (budget : Sᶜ.ncard ≤ k) :
    Nonempty (r ≃r s) := by
  classical
  obtain ⟨e,labels⟩ := Separation.degree_alignment r s degree
  let t (x y) := s (e x) (e y)
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have col (x y) (hy : y∈S) : t x y ↔ r x y :=
    Separation.entry_fixed e labels x y (Or.inr (nested_lower_columns cut nested hy))
  have row (x) (hx : x∈S) (y) : t x y ↔ r x y := by
    have sub : Separation.future t x ⊆ Separation.future r x := by
      intro z hz
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases member : z∈S
      · exact (col x z member).mp (mem_filter.mp hz).2
      · exact (cut x hx z member).1.mpr trivial
    have deg : outDeg t x=outDeg r x := (outDeg_congr iso x).trans (labels x).1
    have eq := eq_of_subset_of_card_le sub deg.ge
    have cmp := Finset.ext_iff.mp eq y
    simpa only [Separation.future,mem_filter,mem_univ,true_and] using cmp
  have matched : matchesCut True False t S := fun x hx y hy =>
    ⟨(row x hx y).trans (cut x hx y hy).1,(col y x hx).trans (cut x hx y hy).2⟩
  let left : restrict r S ≃r restrict t S := ⟨Equiv.refl _,fun {x y} => col x.val y.val y.property⟩
  have h := counts_congr (RelIso.refl r) iso.symm counts
  obtain ⟨f⟩ := reconstruct_with_common cut matched left h rfl budget
  exact ⟨f.trans iso⟩

theorem reconstruct_ferrers_lower {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (cap : k ≤ n)
    (degree : degreeProfile r=degreeProfile s) {S : Set (Fin n)} (cut : matchesCut True False r S)
    (nested : ∀ y : S, Separation.ComparablePast (restrict r S) y) (budget : Sᶜ.ncard ≤ k) :
    Nonempty (r ≃r s) := reconstruct_ferrers_lower_counts (counts_of_raw_deck deck cap) degree cut nested budget

private def reverseEmbeddings {I B : Type} (p : I → I → Prop) (r : B → B → Prop) :
    (p ↪r flipRel r) ≃ (flipRel p ↪r r) where
  toFun f := ⟨f.toEmbedding,fun {_ _} => f.map_rel_iff⟩
  invFun f := ⟨f.toEmbedding,fun {_ _} => f.map_rel_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype A] in
theorem counts_flip {B : Type} {k : ℕ} {r : A → A → Prop} {s : B → B → Prop}
    (h : CountsThrough k r s) : CountsThrough k (flipRel r) (flipRel s) := by
  intro I inst p hp
  exact (Nat.card_congr (reverseEmbeddings p r)).trans
    ((h I (flipRel p) hp).trans (Nat.card_congr (reverseEmbeddings p s)).symm)

theorem sameDeck_flip {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (cap : k ≤ n) : SameDeck (flipRel r) (flipRel s) k :=
  raw_deck_of_counts (counts_flip (counts_of_raw_deck deck cap)) (le_refl _)

theorem reconstruct_ferrers_upper {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (cap : k ≤ n)
    (degree : degreeProfile r=degreeProfile s) {S : Set (Fin n)} (cut : matchesCut False True r S)
    (nested : ∀ y : S, Separation.ComparableFuture (restrict r S) y) (budget : Sᶜ.ncard ≤ k) :
    Nonempty (r ≃r s) := by
  have cp : matchesCut True False (flipRel r) S := fun x hx y hy =>
    ⟨(cut x hx y hy).2,(cut x hx y hy).1⟩
  have prof := (degreeProfile_flip r).trans ((congrArg dualDegreeProfile degree).trans (degreeProfile_flip s).symm)
  obtain ⟨e⟩ := reconstruct_ferrers_lower (sameDeck_flip deck cap) cap prof cp nested budget
  exact ⟨relIsoFlip e⟩

#print axioms reconstruct_ferrers_lower
#print axioms reconstruct_ferrers_upper
#print axioms reconstruct_degree_rigid_lower

end DeckLocal.Components
