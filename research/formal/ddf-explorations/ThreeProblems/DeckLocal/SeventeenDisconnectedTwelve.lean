import DeckLocal.SeventeenDisconnectedOpposite
import DeckLocal.SeventeenDisconnectedThree

/-! Two three-point parallel components guarantee some common factor at
nine cards. Hence both members of a minimum pair cannot have a 12+3 split. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open ThreeProblems.Core.CollisionExtension
open scoped Classical

private theorem fork_common {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (l : ForkHit P) (r : ForkHit Q) : Common P.before Q.before := by
  obtain ⟨S,c,⟨f⟩⟩ := factor_of_fork_hit P l
  obtain ⟨T,d,⟨g⟩⟩ := factor_of_fork_hit Q r
  exact ⟨S,T,⟨(f 0).val,(f 0).2⟩,c,d,⟨f.symm.trans g⟩⟩

private theorem chain_common {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (small : n≤15) (prof : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before 9)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (e : ChainRel 2 ≃r restrict P.before S) : Common P.before Q.before := by
  obtain ⟨T,ct,⟨g⟩⟩ := chain_factor P Q (by decide : 0<2) prof deck fit (by omega) (by decide) cut e
  exact ⟨S,T,⟨(e 0).val,(e 0).2⟩,cut,ct,⟨e.symm.trans g⟩⟩

private theorem three_choices {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] {S : Set (Fin n)}
    (cs : IsComponent P.before S) (size : S.ncard=3) :
    Nonempty (ChainRel 2 ≃r restrict P.before S) ∨ ForkHit P ∨ ForkHit (reversePoset P) := by
  classical
  have sz : Fintype.card S=3 := (Set.fintypeCard_eq_ncard S).trans size
  rcases three_shapes (portion P S) sz with ⟨z,h⟩|c|f|g
  · exact False.elim (connected_no_lone cs.1 (by omega) z h)
  · exact .inl c
  · exact .inr (.inl (fork_hit_of_factor P cs.2 f.some))
  · exact .inr (.inr (fork_hit_of_factor (reversePoset P) (cut_flip cs.2) g.some))

theorem common_three {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (small : n≤15) (deck : SameDeck P.before Q.before 9) (prof : degreeProfile P.before=degreeProfile Q.before)
    {S T : Set (Fin n)} (cs : IsComponent P.before S) (ds : IsComponent Q.before T) (sz : S.ncard=3) (tz : T.ncard=3) :
    Common P.before Q.before := by
  rcases three_choices P cs sz with ⟨c⟩|h
  · exact chain_common P Q fit small prof deck cs.2 c.some
  rcases three_choices Q ds tz with ⟨c⟩|j
  · exact common_symm (chain_common Q P fit small prof.symm (DeckLocal.sameDeck_symm deck) ds.2 c.some)
  rcases h with pv|pd <;> rcases j with qv|qd
  · exact fork_common P Q pv qv
  · rcases opposite_forks P Q fit small deck prof pv qd with newQ|newP
    · exact fork_common P Q pv newQ
    · exact common_flip (fork_common (reversePoset P) (reversePoset Q) newP qd)
  · rcases opposite_forks Q P fit small (DeckLocal.sameDeck_symm deck) prof.symm qv pd with newP|newQ
    · exact fork_common P Q newP qv
    · exact common_flip (fork_common (reversePoset P) (reversePoset Q) pd newQ)
  · exact common_flip (fork_common (reversePoset P) (reversePoset Q) pd qd)

theorem bounded_common_three {n m : ℕ} (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (size : n=m+2) (fit : 9 ≤ m) (small : m≤15) (deck : SameDeck A.before B.before 9)
    (degree : degreeProfile A.before=degreeProfile B.before)
    {S T} (cs : IsComponent (inner A) S) (ds : IsComponent (inner B) T) (sz : S.ncard=3) (tz : T.ncard=3) :
    Common (inner A) (inner B) := by
  classical
  obtain ⟨P,Q,dp,dq,⟨a⟩,⟨b⟩,decks⟩ := Deletion.remove_bounds A B size
    (fun _ hj => DeckLocal.sameDeck_down deck (by omega) hj)
  let f := innerIso A a
  let g := innerIso B b
  have deg := Deletion.degree_capped_iff.mp ((degreeProfile_congr a).symm.trans (degree.trans (degreeProfile_congr b)))
  have cf : IsComponent P.before (f '' S) := ⟨connected_iso (imageChart f S) cs.1,chart_cut f cs.2⟩
  have cg : IsComponent Q.before (g '' T) := ⟨connected_iso (imageChart g T) ds.1,chart_cut g ds.2⟩
  have zf := (Set.ncard_image_of_injective S f.injective).trans sz
  have zg := (Set.ncard_image_of_injective T g.injective).trans tz
  exact common_chart f.symm g.symm (common_three P Q fit small (decks 9 (le_refl _)) deg cf cg zf zg)

theorem no_two_three_components (noConnected : 17∉ConnectedCollisionSizes 9)
    (A B : BoundedCausalSet (Fin 17)) [DecidableRel A.before] [DecidableRel B.before]
    (five : SameFiveInvariants A B) (nine : SameDeck A.before B.before 9)
    (apart : ¬IsoOrDual A.before B.before) {S T} (cs : IsComponent (inner A) S) (ds : IsComponent (inner B) T)
    (sz : S.ncard=3) (tz : T.ncard=3) : False := by
  classical
  have decks (j : ℕ) (hj : j≤9) := DeckLocal.sameDeck_down nine (by decide) hj
  have pair : 17∈CollisionSizes 9 := ⟨A,B,inferInstance,inferInstance,five,fun j => decks j (by omega),apart⟩
  have min := (minimal_after_connected_exclusion noConnected pair).symm
  obtain ⟨U,V,non,uc,vc,eq⟩ := bounded_common_three A B (m:=15) rfl (by decide) (by decide) nine five.2.2.2.1 cs ds sz tz
  exact no_common_parallel_at_minimum (by decide) A B min five decks apart non uc vc eq

#print axioms common_three
#print axioms no_two_three_components

end DeckLocal.Seventeen
