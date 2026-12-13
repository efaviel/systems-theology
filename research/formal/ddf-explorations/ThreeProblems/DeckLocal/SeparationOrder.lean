import DeckLocal.Separation

/-! A directed degree-profile collision can change an entry only between
a lower endpoint and an upper endpoint of induced disjoint two-chains.
In particular the joint degree data reconstruct every interval order
against arbitrary competitors. -/

namespace DeckLocal.Separation

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α β : Type*} [Fintype α] [Fintype β]
variable {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]

def ComparablePast (r : α → α → Prop) [DecidableRel r] (y : α) : Prop :=
  ∀ z, past r z ⊆ past r y ∨ past r y ⊆ past r z

def ComparableFuture (r : α → α → Prop) [DecidableRel r] (x : α) : Prop :=
  ∀ z, future r z ⊆ future r x ∨ future r x ⊆ future r z

/-- The comparison is forced if its source row or its target column is
comparable by inclusion with all the corresponding neighborhoods. -/
theorem entry_fixed (e : α ≃ β)
    (degrees : ∀ x, outDeg s (e x) = outDeg r x ∧ inDeg s (e x) = inDeg r x)
    (x y : α) (known : ComparableFuture r x ∨ ComparablePast r y) :
    s (e x) (e y) ↔ r x y := by
  let t := fun a b : α => s (e a) (e b)
  let _ : DecidableRel t := fun a b => inferInstanceAs (Decidable (s (e a) (e b)))
  let iso : t ≃r s := ⟨e,Iff.rfl⟩
  have out (a : α) : outDeg t a=outDeg r a := (outDeg_congr iso a).trans (degrees a).1
  have inn (a : α) : inDeg t a=inDeg r a := (inDeg_congr iso a).trans (degrees a).2
  rcases known with row | col
  · exact column_fixed (r := flipRel r) (s := flipRel t) inn out x row y
  · exact column_fixed out inn y col x

theorem ferrers_reconstruct (profile : degreeProfile r = degreeProfile s)
    (nested : ∀ y, ComparablePast r y) : Nonempty (r ≃r s) := by
  obtain ⟨e,he⟩ := degree_alignment r s profile
  exact ⟨⟨e,fun {x y} => entry_fixed e he x y (Or.inr (nested y))⟩⟩

/-- Four distinct events inducing the disjoint union of two directed pairs. -/
def ApartEvents (r : α → α → Prop) (x y : α) : Prop := x ≠ y ∧ ¬r x y ∧ ¬r y x

def Cross (r : α → α → Prop) (a b c d : α) : Prop :=
  r a b ∧ r c d ∧ ApartEvents r a c ∧ ApartEvents r a d ∧
    ApartEvents r b c ∧ ApartEvents r b d

def HasTwoPlusTwo (r : α → α → Prop) : Prop := ∃ a b c d, Cross r a b c d

omit [Fintype α] in
private theorem cross_of_edges (P : CausalSet α) {a b c d : α} (ab : P.before a b)
    (cd : P.before c d) (ad : ¬P.before a d) (cb : ¬P.before c b) : Cross P.before a b c d := by
  refine ⟨ab,cd,⟨?_,?_,?_⟩,⟨?_,ad,?_⟩,⟨?_,?_,cb⟩,⟨?_,?_,?_⟩⟩
  · rintro rfl
    exact cb ab
  · exact fun ac => ad (P.trans ac cd)
  · exact fun ca => cb (P.trans ca ab)
  · rintro rfl
    exact cb (P.trans cd ab)
  · exact fun da => cb (P.trans (P.trans cd da) ab)
  · rintro rfl
    exact ad (P.trans ab cd)
  · exact fun bc => ad (P.trans (P.trans ab bc) cd)
  · rintro rfl
    exact ad ab
  · exact fun bd => ad (P.trans ab bd)
  · exact fun db => cb (P.trans cd db)

/-- The exceptional columns are exactly the upper endpoints of induced
disjoint two-chains. The four points are actual events of the order. -/
theorem exceptional_column_iff (P : CausalSet α) [DecidableRel P.before] (y : α) :
    ¬ComparablePast P.before y ↔ ∃ a c d, Cross P.before a y c d := by
  classical
  constructor
  · intro h
    unfold ComparablePast at h
    push Not at h
    obtain ⟨d,dy,yd⟩ := h
    obtain ⟨a,ay,ad⟩ := not_subset.mp yd
    obtain ⟨c,cd,cy⟩ := not_subset.mp dy
    simp only [past,mem_filter,mem_univ,true_and] at ay ad cd cy
    exact ⟨a,c,d,cross_of_edges P ay cd ad cy⟩
  · rintro ⟨a,c,d,ay,cd,_,ad,cy,_⟩ comp
    have inY : a ∈ past P.before y := mem_filter.mpr ⟨mem_univ _,ay⟩
    have inD : c ∈ past P.before d := mem_filter.mpr ⟨mem_univ _,cd⟩
    rcases comp d with sub | sub
    · exact cy.2.2 (mem_filter.mp (sub inD)).2
    · exact ad.2.1 (mem_filter.mp (sub inY)).2

/-- The exceptional rows are exactly the lower endpoints of induced
disjoint two-chains. -/
theorem exceptional_row_iff (P : CausalSet α) [DecidableRel P.before] (x : α) :
    ¬ComparableFuture P.before x ↔ ∃ b c d, Cross P.before x b c d := by
  classical
  constructor
  · intro h
    unfold ComparableFuture at h
    push Not at h
    obtain ⟨c,cx,xc⟩ := h
    obtain ⟨b,xb,cb⟩ := not_subset.mp xc
    obtain ⟨d,cd,xd⟩ := not_subset.mp cx
    simp only [future,mem_filter,mem_univ,true_and] at xb cb cd xd
    exact ⟨b,c,d,cross_of_edges P xb cd xd cb⟩
  · rintro ⟨b,c,d,xb,cd,_,xd,bc,_⟩ comp
    have inX : b ∈ future P.before x := mem_filter.mpr ⟨mem_univ _,xb⟩
    have inC : d ∈ future P.before c := mem_filter.mpr ⟨mem_univ _,cd⟩
    rcases comp c with sub | sub
    · exact xd.2.1 (mem_filter.mp (sub inC)).2
    · exact bc.2.2 (mem_filter.mp (sub inX)).2

private theorem has_cross_of_noniso (P : CausalSet α) (Q : CausalSet β)
    [DecidableRel P.before] [DecidableRel Q.before]
    (d : degreeProfile P.before = degreeProfile Q.before) (niso : ¬Nonempty (P.before ≃r Q.before)) :
    HasTwoPlusTwo P.before := by
  by_contra h
  apply niso
  apply ferrers_reconstruct d
  intro y
  by_contra hy
  obtain ⟨a,c,t,cross⟩ := (exceptional_column_iff P y).mp hy
  exact h ⟨a,y,c,t,cross⟩

theorem collision_has_twoPlusTwo (A : CausalSet α) (B : CausalSet β)
    [DecidableRel A.before] [DecidableRel B.before]
    (prof : degreeProfile A.before = degreeProfile B.before)
    (different : ¬Nonempty (A.before ≃r B.before)) :
    HasTwoPlusTwo A.before ∧ HasTwoPlusTwo B.before :=
  ⟨has_cross_of_noniso A B prof different,
    has_cross_of_noniso B A prof.symm (fun ⟨e⟩ => different ⟨e.symm⟩)⟩

theorem five_invariant_obstruction [DecidableEq α] [DecidableEq β]
    (A : BoundedCausalSet α) (B : BoundedCausalSet β)
    [DecidableRel A.before] [DecidableRel B.before] (same : SameFiveInvariants A B)
    (apart : ¬IsoOrDual A.before B.before) :
    HasTwoPlusTwo A.before ∧ HasTwoPlusTwo B.before :=
  collision_has_twoPlusTwo A.toCausalSet B.toCausalSet same.2.2.2.1 (fun h => apart (Or.inl h))

#print axioms entry_fixed
#print axioms ferrers_reconstruct
#print axioms five_invariant_obstruction

end DeckLocal.Separation

