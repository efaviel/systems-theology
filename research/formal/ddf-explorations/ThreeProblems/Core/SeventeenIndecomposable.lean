import Core.SeventeenStructuralTest
import Core.OrdinalMirror

/-! A smallest reversal-invariant nine-deck obstruction through fourteen
points has connected incomparability graph. This removes decomposable
orders from both arms of the exact seventeen-event test. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks
open scoped Classical
noncomputable section

def IndecomposableChiral (m : ℕ) : Prop := ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before),
  SameDeck P.before (flipRel P.before) 9 ∧ ¬Nonempty (P.before ≃r flipRel P.before) ∧ Connected (incomparable P.before)

private theorem short_end {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (room : 9 ≤ m) (limit : m ≤ 14) (deck : SameDeck P.before (flipRel P.before) 9)
    (ne : ¬Nonempty (P.before ≃r flipRel P.before)) (split : ¬Connected (incomparable P.before)) :
    ∃ L,matchesCut True False P.before L ∧ 1 ≤ L.ncard ∧ L.ncard ≤ 4 := by
  classical
  let Q := reverseStrict P
  have deg := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P Q deck room (by omega)
  let c := level P.before
  have big : ∃ j,9 < Fintype.card (Cell c j) := by
    by_contra! small
    exact ne (half_reconstruct P Q (counts_of_raw_deck deck room) deg rfl (by simpa using room) (by simpa using (show m<2*9 by omega)) small)
  obtain ⟨j,big⟩ := big
  let S := {x | c x=j}
  let L := {x | c x<j}
  let U := {x | j<c x}
  have a := level_ordered P.before P.irrefl P.trans
  have low : matchesCut True False P.before L := by
    intro x hx y hy
    have h := a x y (lt_of_lt_of_le (show c x<j from hx) (le_of_not_gt hy))
    exact ⟨iff_true_intro h.1,iff_false_intro h.2⟩
  have hi : matchesCut True False Q.before U := by
    intro x hx y hy
    have h := a y x (lt_of_le_of_lt (le_of_not_gt hy) (show j<c x from hx))
    exact ⟨iff_true_intro h.1,iff_false_intro h.2⟩
  have comp : Sᶜ=L∪U := by ext x; exact ne_iff_lt_or_gt
  have dis : Disjoint L U := Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_gt (show c x<j from hx)) (show j<c x from hy))
  have size : S.ncard = Fintype.card (Cell c j) := Nat.card_eq_fintype_card
  have total := S.ncard_add_ncard_compl
  rw [comp,Set.ncard_union_eq dis,Nat.card_fin] at total
  have pos : L.Nonempty ∨ U.Nonempty := by
    by_contra no
    have nol : ¬L.Nonempty := fun h => no (.inl h)
    have nou : ¬U.Nonempty := fun h => no (.inr h)
    have whole : S=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact le_antisymm (le_of_not_gt (fun h => nou ⟨x,h⟩)) (le_of_not_gt (fun h => nol ⟨x,h⟩))
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (Cell c j) by omega)
    have cn : Connected (restrict (incomparable P.before) S) := (level_component P.before P.irrefl P.trans j v).1
    rw [whole] at cn
    exact split (connected_iso (show restrict (incomparable P.before) Set.univ ≃r incomparable P.before
      from ⟨Equiv.Set.univ _,Iff.rfl⟩) cn)
  rcases pos with pl|pu
  · exact ⟨L,low,(Set.ncard_pos (Set.toFinite _)).mpr pl,by omega⟩
  · obtain ⟨T,ct,card,_⟩ := match_ordinal_profile deg.symm hi
    have positive := (Set.ncard_pos (Set.toFinite _)).mpr pu
    exact ⟨T,ct,by omega,by omega⟩

private theorem descend {m : ℕ} (room : 9 ≤ m) (limit : m ≤ 14) (w : ChiralNine m) :
    IndecomposableChiral m ∨ ∃ d,9 ≤ d ∧ d < m ∧ ChiralNine d := by
  classical
  obtain ⟨P,dp,deck,ne⟩ := w
  by_cases connected : Connected (incomparable P.before)
  · exact .inl ⟨P,dp,deck,ne,connected⟩
  right
  obtain ⟨L,low,positive,small⟩ := short_end P room limit deck ne connected
  have deg := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P (reverseStrict P) deck room (by omega)
  obtain ⟨U,card,dis,ct,apart⟩ := trim_short P deg (counts_of_raw_deck deck room) ne low small
    (by rw [Nat.card_fin]; omega)
  let d := Fintype.card (Middle L U)
  let f : Fin d ≃ Middle L U := (Fintype.equivFin _).symm
  let T : CausalSet (Fin d) := ⟨fun i j => P.before (f i).1 (f j).1,fun i => P.irrefl _,fun h g => P.trans h g,fun _ _ => Set.toFinite _⟩
  let g : T.before ≃r middleRel P.before L U := ⟨f,Iff.rfl⟩
  have counts := counts_congr g.symm (relIsoFlip g.symm) ct
  have no : ¬Nonempty (T.before ≃r flipRel T.before) := fun ⟨q⟩ => apart ⟨g.symm.trans (q.trans (relIsoFlip g))⟩
  have lt : d < m := by
    have total := middle_card L U dis
    rw [Fintype.card_fin,card] at total
    change Fintype.card (Middle L U) < m
    omega
  have enough : 9 ≤ d := by
    by_contra! short
    exact no (reconstruct_full counts (by simpa using short.le) rfl)
  exact ⟨d,enough,lt,T,inferInstance,raw_deck_of_counts counts le_rfl,no⟩

theorem chiral_reduction {m : ℕ} (room : 9 ≤ m) (limit : m ≤ 14) (w : ChiralNine m) :
    ∃ d,9 ≤ d ∧ d ≤ m ∧ IndecomposableChiral d := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases descend room limit w with whole|⟨d,hd,lt,other⟩
    · exact ⟨m,room,le_rfl,whole⟩
    · obtain ⟨t,first,le,found⟩ := ih d lt hd (by omega) other
      exact ⟨t,first,le.trans lt.le,found⟩

theorem seventeen_indecomposable_iff :
    17∈CollisionSizes 9 ↔
    (∃ n,12 ≤ n ∧ n ≤ 17 ∧ IndecomposablePair n) ∨ (∃ d,9 ≤ d ∧ d ≤ 14 ∧ IndecomposableChiral d) := by
  rw [seventeen_iff]
  apply or_congr_right
  constructor
  · rintro ⟨m,lo,hi,w⟩
    obtain ⟨d,first,mid,whole⟩ := chiral_reduction lo hi w
    exact ⟨d,first,mid.trans hi,whole⟩
  · rintro ⟨d,lo,hi,P,dp,deck,ne,_⟩
    exact ⟨d,lo,hi,P,dp,deck,ne⟩

#print axioms chiral_reduction
#print axioms seventeen_indecomposable_iff

end
end ThreeProblems.Core.OrdinalBlocks
