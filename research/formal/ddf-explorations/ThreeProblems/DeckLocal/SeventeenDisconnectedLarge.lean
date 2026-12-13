import DeckLocal.SeventeenDisconnectedFringe
import DeckLocal.SeventeenDisconnectedCone

/-! A universal extreme in the large component eliminates a three-point
component against an arbitrary competitor. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {n : ℕ}

private theorem incoming_witness (P : CausalSet (Fin n)) [DecidableRel P.before] {x y : Fin n}
    (rel : P.before x y) : inDeg P.before y≠0 := (degree_in_pos rel).ne'

theorem large_minimum_triple (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (upper : n≤15) (deck : SameDeck P.before Q.before 9) (prof : degreeProfile P.before=degreeProfile Q.before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (sm : IsComponent P.before Sᶜ) (size : Sᶜ.ncard=3)
    (x : S) (least : ∀ z : S,z≠x → P.before x.val z.val) : Common P.before Q.before := by
  classical
  have total := S.ncard_add_ncard_compl
  rw [Nat.card_fin] at total
  have lcol : color P.before x.val=(n-4,0) := by
    have localCol := least_color (portion P S) (i:=x) least
    rw [Set.fintypeCard_eq_ncard] at localCol
    exact (cut_color P cut x).trans ((color_irrel x).trans (localCol.trans (Prod.ext (by omega) rfl)))
  have bigOnly {y : Fin n} (ys : y∈S) (cm : inDeg P.before y=0) : y=x.val := by
    by_contra ne
    exact incoming_witness P (least ⟨y,ys⟩ (fun eq => ne (congrArg Subtype.val eq))) cm
  have sz : Fintype.card (Sᶜ : Set (Fin n))=3 := (Set.fintypeCard_eq_ncard _).trans size
  rcases three_shapes (portion P Sᶜ) sz with ⟨w,iso⟩|c|f|g
  · exact False.elim (connected_no_lone sm.1 (by omega) w iso)
  · obtain ⟨c⟩ := c
    obtain ⟨T,ct,⟨v⟩⟩ := chain_factor P Q (by decide : 0<2) prof deck fit (by omega) (by decide) sm.2 c
    exact ⟨Sᶜ,T,⟨(c 0).val,(c 0).2⟩,sm.2,ct,⟨c.symm.trans v⟩⟩
  · obtain ⟨f⟩ := f
    let z := f 0
    have zc : color P.before z.val=(2,0) :=
      (cut_color P sm.2 z).trans ((color_irrel z).trans ((chart_color f 0).trans (by decide)))
    have root (y : (Sᶜ : Set (Fin n))) (ne : y≠z) : P.before z.val y.val := by
      obtain ⟨j,rfl⟩ := f.surjective y
      exact f.map_rel_iff.mpr ⟨rfl,fun eq => ne (congrArg f eq)⟩
    have only (y : Fin n) (eq : color P.before y=color P.before z.val) : y=z.val := by
      have ec := eq.trans zc
      have low : inDeg P.before y=0 := congrArg Prod.snd ec
      by_cases ys : y∈S
      · have p := bigOnly ys low
        rw [p,lcol] at ec
        have := congrArg Prod.fst ec
        change n-4=2 at this
        omega
      · by_contra diff
        exact incoming_witness P (root ⟨y,ys⟩ (fun h => diff (congrArg Subtype.val h))) low
    obtain ⟨T,ct,h⟩ := universal_factor P Q deck prof fit (by omega) sm.2 (by omega) z
      (fun y h => Or.inl (root y h)) only
    exact ⟨Sᶜ,T,⟨z.val,z.2⟩,sm.2,ct,h⟩
  · obtain ⟨g⟩ := g
    let a (j : Fin 3) := (g j).val
    have cs (j : Fin 3) : color P.before (a j)=(color ForkRel j).swap := by
      have cp : color (reversePoset P).before (a j)=color ForkRel j :=
        (cut_color (reversePoset P) (cut_flip sm.2) (g j)).trans ((color_irrel _).trans (chart_color g j))
      exact congrArg Prod.swap cp
    have h1 : color P.before (a 1)=(1,0) := (cs 1).trans (by decide)
    have h2 : color P.before (a 2)=(1,0) := (cs 2).trans (by decide)
    have minprof : TripleMinProfile P := by
      refine ⟨x.val,a 1,a 2,fun eq => (by decide : (1 : Fin 3)≠2) (g.injective (Subtype.ext eq)),lcol,h1,h2,?_⟩
      intro y low
      by_cases yes : y∈S
      · exact .inl (bigOnly yes low)
      · obtain ⟨j,hj⟩ := g.surjective ⟨y,yes⟩
        have jy : a j=y := congrArg Subtype.val hj
        fin_cases j
        · have h0 : color P.before (a 0)=(0,2) := (cs 0).trans (by decide)
          change a 0=y at jy
          rw [jy] at h0
          have inc : inDeg P.before y=2 := congrArg Prod.snd h0
          omega
        · exact .inr (.inl jy.symm)
        · exact .inr (.inr jy.symm)
    rcases three_point_fringe Q (by omega) (tripleMin_congr P Q prof minprof) with leaf|⟨T,ct,three⟩
    · have inP := leaf_edge_transfer Q P prof.symm (DeckLocal.sameDeck_symm deck) fit (by omega) leaf
      obtain ⟨U,nu,cu,⟨u⟩⟩ := factor_of_leaf P inP
      obtain ⟨V,_,cv,⟨v⟩⟩ := factor_of_leaf Q leaf
      exact ⟨U,V,nu,cu,cv,⟨u.symm.trans v⟩⟩
    · exact common_three P Q fit upper deck prof sm ct size three

theorem large_maximum_triple (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (fit : 9≤n) (upper : n≤15) (deck : SameDeck P.before Q.before 9) (prof : degreeProfile P.before=degreeProfile Q.before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (sm : IsComponent P.before Sᶜ) (size : Sᶜ.ncard=3)
    (x : S) (greatest : ∀ z : S,z≠x → P.before z.val x.val) : Common P.before Q.before := by
  have flipCon {A : Type} {r : A → A → Prop} (h : Connected r) : Connected (flipRel r) := by
    refine ⟨h.1,fun a b => ?_⟩
    have p := h.2 a b
    induction p with
    | rel a b ab => exact .symm _ _ (.rel _ _ ab)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  exact common_flip (large_minimum_triple (reversePoset P) (reversePoset Q) fit upper
    (Separation.sameDeck_flip deck) (reverse_profile P Q prof) (cut_flip cut) ⟨flipCon sm.1,cut_flip sm.2⟩ size x greatest)

#print axioms large_minimum_triple
#print axioms large_maximum_triple

end DeckLocal.Seventeen
