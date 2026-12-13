import DeckLocal.SeventeenCoverageTwoMiddle

/-! Applying the two-root correction to the full directed deck.
The target receives its middle-class data from the joint degree profile. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Overlaps DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

private theorem base_card (r : A → A → Prop) :
    Fintype.card {x : A // ¬BetweenSides r x}=Fintype.card A-(middles r).card := by
  rw [Fintype.card_subtype_compl]
  simp [Fintype.card_subtype,middles]

private theorem amass (r : A → A → Prop) [DecidableRel r] (b : Bool) (x : A) :
    mass b r x=(if b then inDeg r x else outDeg r x) := by
  cases b <;> apply congrArg Finset.card <;> ext y <;> simp [side]

private theorem sides_iff (r : A → A → Prop) [DecidableRel r] (x : A) :
    BetweenSides r x ↔ 0 < inDeg r x ∧ 0 < outDeg r x := by
  simp [BetweenSides,inDeg,outDeg,Finset.card_pos,Finset.Nonempty]

theorem uniform_transfer {r : A → A → Prop} {s : B → B → Prop} [DecidableRel r] [DecidableRel s]
    (deg : degreeProfile r=degreeProfile s) {d : Bool → ℕ} (ur : Uniform r d) :
    Uniform s d ∧ (middles r).card=(middles s).card := by
  classical
  obtain ⟨e,align⟩ := DeckLocal.Separation.degree_alignment r s deg
  have preserve (x : A) : BetweenSides s (e x) ↔ BetweenSides r x := by
    rw [sides_iff,sides_iff,(align x).1,(align x).2]
  refine ⟨⟨ur.1,?_⟩,?_⟩
  · intro y hy b
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [amass,(align x).1,(align x).2,←amass]
    exact ur.2 _ ((preserve x).mp hy) b
  · let t := e.subtypeEquiv (p:=BetweenSides r) (q:=BetweenSides s) (fun x => (preserve x).symm)
    simpa [Fintype.card_subtype,middles] using Fintype.card_congr t

private theorem choose_direction {I : Type} [Fintype I] (H : I → I → Bool) (full : Isolates.missing H=∅) (i : I) :
    ∃ b,seen b H i := by
  classical
  by_contra! fail
  have absent : i∈Isolates.missing H := by
    apply mem_filter.mpr ⟨mem_univ i,?_⟩
    intro j
    constructor
    · cases ht : H i j with
      | false => rfl
      | true => exact ((fail true) ⟨j,ht⟩).elim
    · cases ht : H j i with
      | false => rfl
      | true => exact ((fail false) ⟨j,ht⟩).elim
  simp only [full,notMem_empty] at absent

/-- A source with at most two middle events needs a common positive incoming
degree and a common positive outgoing degree on that class. The two numbers
may be different. No assumptions on the target class are required. -/
theorem two_middle_deleted {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s (k+2)) (cap : k+2≤n) (degree : degreeProfile r=degreeProfile s)
    {d : Bool → ℕ} (uniform : Uniform r d) (few : (middles r).card≤2) :
    Uniform s d ∧ (middles r).card=(middles s).card ∧ CountsThrough k (baseAll r) (baseAll s) := by
  classical
  obtain ⟨us,eq⟩ := uniform_transfer degree uniform
  refine ⟨us,eq,?_⟩
  intro I inst p small
  rw [card_embedding p _,card_embedding p _]
  apply Isolates.complete (k:=k) (by rw [base_card,base_card,eq])
  · intro J inst H fit full
    choose which hit using choose_direction H full
    have same := two_middle_active deck cap uniform us few (eq ▸ few) H which hit (by omega)
    convert! same using 1
  · exact small

omit [Fintype A] [Fintype B] in
theorem comparable_sides_iso {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) (x : A) :
    BetweenSides s (e x) ↔ BetweenSides r x := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    exact ⟨⟨a,e.map_rel_iff.mp hu⟩,⟨b,e.map_rel_iff.mp hv⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨⟨e u,e.map_rel_iff.mpr hu⟩,⟨e v,e.map_rel_iff.mpr hv⟩⟩

def baseAllIso {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) : baseAll r ≃r baseAll s :=
  ⟨e.toEquiv.subtypeEquiv (fun x => not_congr (comparable_sides_iso e x).symm),fun {_ _} => e.map_rel_iff⟩

/-- The bases are the genuine interiors with all middle events removed. -/
theorem bounded_two_middle {n t k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (size : n=t+2) (cap : k+2≤t)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before (k+2))
    {d : Bool → ℕ} (uniform : Uniform (inner P) d) (few : (middles (inner P)).card≤2) :
    Uniform (inner Q) d ∧ (middles (inner P)).card=(middles (inner Q)).card ∧
      CountsThrough k (baseAll (inner P)) (baseAll (inner Q)) := by
  classical
  obtain ⟨U,V,du,dv,⟨a⟩,⟨b⟩,ds⟩ := DeckLocal.Deletion.remove_bounds (m:=t) (k:=k+2) P Q size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso P a
  let g := innerIso Q b
  have dr := DeckLocal.Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans
    (five.2.2.2.1.trans (degreeProfile_congr b)))
  obtain ⟨ur,er⟩ := uniform_transfer (degreeProfile_congr f) uniform
  obtain ⟨_,_,cs⟩ := two_middle_deleted (ds (k+2) (le_refl _)) cap dr ur (er ▸ few)
  have di := (degreeProfile_congr f).trans (dr.trans (degreeProfile_congr g).symm)
  obtain ⟨us,eq⟩ := uniform_transfer di uniform
  exact ⟨us,eq,counts_congr (baseAllIso f).symm (baseAllIso g).symm cs⟩

/-- In the fourteen-point reversal test, two middle points yield a
twelve-point height-two base with the same ordinary directed seven-deck as its reversal. -/
theorem chiral_fourteen {r : Fin 14 → Fin 14 → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) 9) (degree : degreeProfile r=degreeProfile (flipRel r))
    {d : Bool → ℕ} (uniform : Uniform r d) (size : (middles r).card=2) :
    ∃ e : Fin 12 ≃ {x : Fin 14 // ¬BetweenSides r x},
      SameDeck (fun a b => r (e a).val (e b).val) (fun a b => r (e b).val (e a).val) 7 := by
  classical
  have baseSize : Fintype.card {x : Fin 14 // ¬BetweenSides r x}=12 := by rw [base_card,size,Fintype.card_fin]
  let e := Fintype.equivOfCardEq ((Fintype.card_fin 12).trans baseSize.symm)
  obtain ⟨_,_,cs⟩ := two_middle_deleted (k:=7) deck (by decide) degree uniform size.le
  let u : (fun a b : Fin 12 => r (e a).val (e b).val) ≃r baseAll r := ⟨e,Iff.rfl⟩
  have revSides (x : Fin 14) : BetweenSides r x ↔ BetweenSides (flipRel r) x :=
    ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  let rev := (Equiv.refl (Fin 14)).subtypeEquiv (p:=fun x => ¬BetweenSides r x)
    (q:=fun x => ¬BetweenSides (flipRel r) x) (fun x => not_congr (revSides x))
  let v : (fun a b : Fin 12 => r (e b).val (e a).val) ≃r baseAll (flipRel r) := ⟨e.trans rev,Iff.rfl⟩
  exact ⟨e,raw_deck_of_counts (counts_congr u.symm v.symm cs) (le_refl _)⟩

#print axioms two_middle_deleted
#print axioms bounded_two_middle
#print axioms chiral_fourteen

end
end DeckLocal.SeventeenCoverage.Middle

