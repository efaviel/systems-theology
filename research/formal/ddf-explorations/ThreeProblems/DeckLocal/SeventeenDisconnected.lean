import DeckLocal.SeventeenDisconnectedLeaf
import DeckLocal.SeventeenDisconnectedFactor
import Core.SeventeenReduction

/-! At the half-size reconstruction budget a minimum pair has neither an
isolated point nor an isolated comparison in either actual interior. -/

namespace DeckLocal.Seventeen

open DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open ThreeProblems.Core.CollisionExtension
open scoped Classical

theorem raw_leaf_transfer {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (fit : k ≤ m)
    (budget : m/2+2≤k) (deck : SameDeck A.before B.before k) (degree : degreeProfile A.before=degreeProfile B.before)
    (leaf : LeafEdge (inner A)) : LeafEdge (inner B) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,ds⟩ := Deletion.remove_bounds A B size
    (fun j hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  exact leaf_map g.symm (leaf_edge_transfer P Q deg (ds k (le_refl _)) fit budget (leaf_map f leaf))

theorem no_leaf_at_minimum {n m k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (size : n=m+2) (hk : 3≤k) (fit : k ≤ m)
    (budget : m/2+2≤k) (minimum : n=sInf (CollisionSizes k))
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before k)
    (apart : ¬IsoOrDual A.before B.before) : ¬LeafEdge (inner A) := by
  classical
  intro left
  have right := raw_leaf_transfer A B size fit budget deck five.2.2.2.1 left
  obtain ⟨S,non,cut,⟨f⟩⟩ := factor_of_leaf (onInterior A) left
  obtain ⟨T,_,other,⟨g⟩⟩ := factor_of_leaf (onInterior B) right
  exact no_common_parallel_at_minimum hk A B minimum five (fun _ hj => DeckLocal.sameDeck_down deck (by omega) hj)
    apart non cut other ⟨f.symm.trans g⟩

private theorem reverse_cut {A : Type} {r : A → A → Prop} {S : Set A}
    (cut : matchesCut False False r S) : matchesCut False False r Sᶜ := by
  intro x hx y hy
  have yp : y∈S := Classical.byContradiction hy
  exact ⟨(cut y yp x hx).2,(cut y yp x hx).1⟩

private theorem inside_cut {A : Type} {r : A → A → Prop} {S : Set A} {T : Set S}
    (cut : matchesCut False False r S) (part : matchesCut False False (restrict r S) T) :
    matchesCut False False r (Subtype.val '' T) := by
  rintro _ ⟨x,hx,rfl⟩ y hy
  by_cases ys : y∈S
  · exact part x hx ⟨y,ys⟩ (fun h => hy ⟨⟨y,ys⟩,h,rfl⟩)
  · exact cut x.1 x.2 y ys

private theorem cut_size_three {A : Type} [Fintype A] (P : CausalSet A) [DecidableRel P.before]
    (noiso : ∀ x,¬Isolated P.before x) (noleaf : ¬LeafEdge P.before) {S : Set A}
    (non : S.Nonempty) (cut : matchesCut False False P.before S) : 3≤S.ncard := by
  have pos : 0<S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr non
  by_contra! small
  by_cases unit : S.ncard=1
  · obtain ⟨x,rfl⟩ := Set.ncard_eq_one.mp unit
    apply noiso x
    intro z
    by_cases zx : z=x
    · simp [zx,P.irrefl]
    · exact ⟨(cut x (by simp) z (by simpa using zx)).1.mp,(cut x (by simp) z (by simpa using zx)).2.mp⟩
  · exact noleaf (leaf_of_two_point_factor P noiso (by omega) cut)

private theorem small_cut_connected {A : Type} [Fintype A] (P : CausalSet A) [DecidableRel P.before]
    (noiso : ∀ x,¬Isolated P.before x) (noleaf : ¬LeafEdge P.before) {S : Set A}
    (non : S.Nonempty) (cut : matchesCut False False P.before S) (small : S.ncard≤5) :
    Connected (restrict P.before S) := by
  classical
  let : Nonempty S := non.to_subtype
  obtain ⟨T,con,mx⟩ := exists_largest (restrict P.before S)
  by_cases whole : T=Set.univ
  · subst T
    exact connected_iso (show restrict (restrict P.before S) Set.univ ≃r restrict P.before S from
      ⟨Equiv.Set.univ _,Iff.rfl⟩) con
  have part := largest_cut con mx
  have lower (U : Set S) (ne : U.Nonempty) (h : matchesCut False False (restrict P.before S) U) : 3≤U.ncard := by
    have hit := cut_size_three P noiso noleaf (ne.image Subtype.val) (inside_cut cut h)
    rwa [Set.ncard_image_of_injective U Subtype.val_injective] at hit
  have a := lower T (Set.nonempty_coe_sort.mp con.1) part
  have b := lower Tᶜ (Set.ssubset_univ_iff_nonempty_compl.mp (Set.ssubset_univ_iff.mpr whole)) (reverse_cut part)
  have total := T.ncard_add_ncard_compl
  change T.ncard+Tᶜ.ncard=S.ncard at total
  omega

/-- Under connected seventeen-event exclusion, every surviving disconnected
interior is a parallel sum of exactly two connected orders. Their sizes are
12 and 3, 11 and 4, or 10 and 5. -/
theorem disconnected_two_components (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) (disconnected : ¬InteriorConnected A) :
    ∃ S,IsComponent (inner A) S ∧ IsComponent (inner A) Sᶜ ∧
      ((S.ncard=12 ∧ Sᶜ.ncard=3) ∨ (S.ncard=11 ∧ Sᶜ.ncard=4) ∨ (S.ncard=10 ∧ Sᶜ.ncard=5)) := by
  classical
  have decks (j : ℕ) (hj : j≤9) := DeckLocal.sameDeck_down nine (by decide) hj
  have pair : 17∈CollisionSizes 9 := ⟨A,B,inferInstance,inferInstance,five,
    fun j => decks j (Nat.le_of_lt_succ j.isLt),apart⟩
  have minimum := (minimal_after_connected_exclusion noConnected pair).symm
  have noiso := no_isolated_at_minimum (by decide) A B minimum five decks apart
  have noleaf := no_leaf_at_minimum A B (m:=15) rfl (by decide) (by decide) (by decide) minimum five nine apart
  obtain ⟨S,cs,large,low,small⟩ := disconnected_remainder noConnected A B five nine apart disconnected
  have other := reverse_cut cs.2
  have non : Sᶜ.Nonempty := (Set.ncard_pos (Set.toFinite Sᶜ)).mp (by omega)
  have three := cut_size_three (onInterior A) noiso noleaf non other
  have conn := small_cut_connected (onInterior A) noiso noleaf non other small
  have size := (actual_interior_full (m:=15) A B rfl (by decide) five decks apart).2.2.2.2.2.1
  have total := S.ncard_add_ncard_compl
  exact ⟨S,cs,⟨conn,other⟩,by omega⟩

#print axioms raw_leaf_transfer
#print axioms no_leaf_at_minimum
#print axioms disconnected_two_components

end DeckLocal.Seventeen
