import DeckLocal.SeparationCore
import DeckLocal.SeparationMoments
import DeckLocal.SeparationPalette

/-! The size of the induced two-chain obstruction core in a deck collision.
The source may have arbitrary height and arbitrarily many automorphisms. -/

namespace DeckLocal.Separation

open Finset DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ}

noncomputable def coreColors (r : Fin n → Fin n → Prop) [DecidableRel r] : Finset ℤ :=
  (crossCore r).image (degreeCode r)

private theorem core_four {α : Type*} [Fintype α] (P : CausalSet α)
    (inhabited : (crossCore P.before).Nonempty) : 4 ≤ (crossCore P.before).card := by
  classical
  obtain ⟨x,hx⟩ := inhabited
  obtain ⟨a,b,c,d,shape,_⟩ := mem_crossCore.mp hx
  have ab : a ≠ b := by rintro rfl; exact P.irrefl a shape.1
  have cd : c ≠ d := by rintro rfl; exact P.irrefl c shape.2.1
  have ac := shape.2.2.1.1
  have ad := shape.2.2.2.1.1
  have bc := shape.2.2.2.2.1.1
  have bd := shape.2.2.2.2.2.1
  let S : Finset α := {a,b,c,d}
  have sub : S ⊆ crossCore P.before := by
    intro z hz
    exact mem_crossCore.mpr ⟨a,b,c,d,shape,by simpa [S] using hz⟩
  have size : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  exact size ▸ card_le_card sub

/-- The palette of actual ambient joint degrees on the intrinsic core
can replace its cardinality in both interpolation budgets. -/
theorem core_palette_reconstruct (P : CausalSet (Fin n)) [DecidableRel P.before]
    (s : Fin n → Fin n → Prop) [DecidableRel s]
    (profile : degreeProfile P.before = degreeProfile s)
    (deck : SameDeck P.before s k) (hkn : k ≤ n)
    (bound : let t := (crossCore P.before).card; let d := (coreColors P.before).card
      t + max (2*d) (t*(d-1)) ≤ k) : Nonempty (P.before ≃r s) := by
  classical
  let I := ↥(crossCore P.before)
  let a₀ : I → Fin n := Subtype.val
  let H (i j : I) := decide (P.before i.1 j.1)
  let t := (crossCore P.before).card
  let D := coreColors P.before
  have cnt : Fintype.card I = t := Fintype.card_coe _
  change t + max (2*D.card) (t*(D.card-1)) ≤ k at bound
  have original (a : I → Fin n) (ha : a ∈ copies H P.before) (i : I) : degreeCode P.before (a i) ∈ D := by
    have copy := mem_copies.mp ha
    let e : CoreRel P.before ↪r P.before :=
      ⟨⟨a,copy.1⟩,fun {x y} => decide_eq_decide.mp (copy.2 x y)⟩
    exact mem_image_of_mem _ (core_image P.before e i)
  have start : a₀ ∈ copies H P.before := mem_copies.mpr ⟨Subtype.val_injective,fun _ _ => rfl⟩
  have moments (J : Type) [Fintype J] (pick : J → I) (cut : J → ℤ) (hj : Fintype.card J ≤ k-t) :=
    rooted_factors deck hkn H pick cut (by omega)
  obtain ⟨g,hg,matchDegree⟩ := transfer_colored_tuple (copies H P.before) (copies H s)
    (fun a i => degreeCode P.before (a i)) (fun b i => degreeCode s (b i)) D
    original a₀ start (k-t) (by omega) (by rw [cnt]; omega) moments
  have copy := mem_copies.mp hg
  exact iso_of_colored_core P s profile ⟨g,copy.1⟩
    (fun i => degreeCode_inj (congrFun matchDegree i))
    (fun i j => decide_eq_decide.mp (copy.2 i j))

/-- Every causal order whose two-chain obstruction core has size at
most the square root of k is reconstructed against arbitrary degree-profile
mates by the ordinary directed k-deck. -/
theorem small_core_reconstruct (P : CausalSet (Fin n)) [DecidableRel P.before]
    (s : Fin n → Fin n → Prop) [DecidableRel s]
    (profile : degreeProfile P.before = degreeProfile s)
    (deck : SameDeck P.before s k) (hkn : k ≤ n) (bound : (crossCore P.before).card^2 ≤ k) :
    Nonempty (P.before ≃r s) := by
  let t := (crossCore P.before).card
  let d := (coreColors P.before).card
  have le : d ≤ t := card_image_le
  have small : t^2 ≤ k := bound
  apply core_palette_reconstruct P s profile deck hkn
  change t + max (2*d) (t*(d-1)) ≤ k
  by_cases z : t=0
  · have : d=0 := by omega
    simp [z,this]
  · have ge : 4 ≤ t := core_four P (card_pos.mp (Nat.pos_of_ne_zero z))
    have one : t+2*d ≤ t^2 := by
      have h := Nat.mul_le_mul_left t (show 3 ≤ t by omega)
      nlinarith only [le,h]
    have diff : t-1+1=t := by omega
    have oneMore : t+t*(t-1)=t^2 := by
      calc _ = t*(t-1+1) := by ring
           _ = _ := by rw [diff,pow_two]
    have two : t+t*(d-1) ≤ t^2 := by
      rw [← oneMore]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left t (Nat.sub_le_sub_right le 1)) t
    omega

theorem collision_core_lower (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (same : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k) (hkn : k ≤ n)
    (apart : ¬IsoOrDual P.before Q.before) :
    k < (crossCore P.before).card^2 ∧ k < (crossCore Q.before).card^2 := by
  have profile := same.2.2.2.1
  constructor
  · by_contra! short
    exact apart (Or.inl (small_core_reconstruct P.toCausalSet Q.before profile deck hkn short))
  · by_contra! short
    obtain ⟨e⟩ := small_core_reconstruct Q.toCausalSet P.before profile.symm
      (DeckLocal.sameDeck_symm deck) hkn short
    exact apart (Or.inl ⟨e.symm⟩)

#print axioms core_palette_reconstruct
#print axioms small_core_reconstruct
#print axioms collision_core_lower

end DeckLocal.Separation

