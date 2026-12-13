import Core.SeventeenParallelChiral
import DeckLocal.SeventeenDisconnectedForkTransfer
import DeckFour.Coverage

/-! Mirror symmetry of the deck forces a three-point parallel component
to have a partner in the opposite orientation. A unique small component
can therefore never be a three-point chiral obstruction. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components DeckLocal.Seventeen
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

private def reads (r s : Fin 3 → Fin 3 → Prop) [DecidableRel r] [DecidableRel s] : Bool :=
  decide (∃ g : Equiv.Perm (Fin 3), ∀ x y,s (g x) (g y) ↔ r x y)

private theorem read_iso {r s : Fin 3 → Fin 3 → Prop} [DecidableRel r] [DecidableRel s]
    (h : reads r s=true) : Nonempty (r ≃r s) := by
  obtain ⟨g,ok⟩ := of_decide_eq_true h
  exact ⟨⟨g,fun {x y} => ok x y⟩⟩

private def kinds (z : ℕ) : Bool :=
  let r := DeckFour.rel 3 (DeckFour.code z)
  reads r (flipRel r) || reads ForkRel r || reads ForkRel (flipRel r)

set_option maxRecDepth 8192 in
private theorem all_three : DeckFour.table3.flatten.all kinds = true := by decide +kernel

theorem three_orientations {V : Type} [Fintype V] (P : CausalSet V) [DecidableRel P.before]
    (size : Fintype.card V=3) :
    Nonempty (P.before ≃r flipRel P.before) ∨ Nonempty (ForkRel ≃r P.before) ∨
      Nonempty (ForkRel ≃r flipRel P.before) := by
  obtain ⟨p,hu,ht,⟨e⟩⟩ := exists_upperTriangular_iso size P
  obtain ⟨a,ha,⟨u⟩⟩ := DeckFour.cover3 p hu ht
  let f := e.trans u
  have checked := List.all_eq_true.mp all_three a ha
  simp only [kinds,Bool.or_eq_true] at checked
  rcases checked with (h|h)|h
  · exact .inl ⟨f.trans ((read_iso h).some.trans (relIsoFlip f.symm))⟩
  · exact .inr (.inl ⟨(read_iso h).some.trans f.symm⟩)
  · exact .inr (.inr ⟨(read_iso h).some.trans (relIsoFlip f.symm)⟩)

private theorem inv_parallel {V : Type} {r : V → V → Prop} {T : Set V}
    (h : matchesCut False False (flipRel r) T) : matchesCut False False r T := fun a ha b hb =>
  ⟨(h a ha b hb).2,(h a ha b hb).1⟩

/-- A parallel factor too small to contain a connected block is
disjoint from that block. If it fills its complement, it is unique. -/
theorem unique_small_parallel {V : Type} [Fintype V] {r : V → V → Prop} {S T : Set V}
    (connected : Connected (restrict r S)) (cut : matchesCut False False r T)
    (smaller : T.ncard < S.ncard) (size : T.ncard = Sᶜ.ncard) : T=Sᶜ := by
  classical
  have step (a b : S) (h : restrict r S a b) : a.1∈T ↔ b.1∈T := by
    constructor
    · intro ha
      by_contra hb
      exact (cut a.1 ha b.1 hb).1.mp h
    · intro hb
      by_contra ha
      exact (cut b.1 hb a.1 ha).2.mp h
  have subset : T ⊆ Sᶜ := by
    intro x hx inside
    have sub : S ⊆ T := fun v hv =>
      (walk_keeps (fun a : S => a.1∈T) step (connected.2 ⟨x,inside⟩ ⟨v,hv⟩)).mp hx
    exact (not_le_of_gt smaller) (Set.ncard_le_ncard sub)
  exact Set.eq_of_subset_of_ncard_le subset size.ge

private def piece {V : Type} [Finite V] (P : CausalSet V) (S : Set V) : CausalSet S :=
  ⟨restrict P.before S,fun x => P.irrefl x.1,fun h g => P.trans h g,fun _ _ => Set.toFinite _⟩

private theorem mirror_component {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (lo : 9 ≤ m) (hi : m ≤ 15) (deck : SameDeck P.before (flipRel P.before) 9)
    {S : Set (Fin m)} (connected : Connected (restrict P.before S)) (large : 3 < S.ncard)
    (small : Sᶜ.ncard=3) (cut : matchesCut False False P.before Sᶜ)
    (fork : ForkRel ≃r restrict P.before Sᶜ) : Nonempty (restrict P.before Sᶜ ≃r flipRel (restrict P.before Sᶜ)) := by
  classical
  have deg := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P (DeckLocal.Seventeen.reversePoset P) deck lo hi
  obtain ⟨T,cutT,⟨g⟩⟩ := mirrored_fork P deck lo (by omega) deg cut fork
  have size := Nat.card_congr g.toEquiv
  change Nat.card (Fin 3)=T.ncard at size
  rw [Nat.card_fin] at size
  obtain rfl := unique_small_parallel connected (inv_parallel cutT) (by omega) (by omega)
  exact ⟨fork.symm.trans g⟩

private theorem reverse_conn {V : Type} {r : V → V → Prop} (h : Connected r) : Connected (flipRel r) := by
  refine ⟨h.1,fun x y => ?_⟩
  have w := h.2 x y
  induction w with
  | rel a b step => exact .symm _ _ (.rel _ _ step)
  | refl => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h g => exact .trans _ _ _ h g

/-- Direct or reverse fork orientation is detected in the unique small
piece. Thus it must be self-dual, for every qualifying 9-deck source. -/
theorem unique_three_selfdual {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (lo : 9 ≤ m) (hi : m ≤ 15) (deck : SameDeck P.before (flipRel P.before) 9)
    {S : Set (Fin m)} (connected : Connected (restrict P.before S)) (large : 3 < S.ncard)
    (small : Sᶜ.ncard=3) (cut : matchesCut False False P.before Sᶜ) :
    Nonempty (restrict P.before Sᶜ ≃r flipRel (restrict P.before Sᶜ)) := by
  classical
  rcases three_orientations (piece P Sᶜ) (by rwa [Set.fintypeCard_eq_ncard]) with same|f|f
  · exact same
  · exact mirror_component P lo hi deck connected large small cut f.some
  · let R := reverseStrict P
    obtain ⟨e⟩ := mirror_component R lo hi (DeckLocal.sameDeck_symm deck) (reverse_conn connected) large small
      (inv_parallel (r:=flipRel P.before) cut) f.some
    exact ⟨e.symm⟩

/-- If it is disconnected, a reduced chiral obstruction in this range
has exactly fourteen vertices with a ten-point and a four-point component. -/
theorem chiral_components {m : ℕ} (lo : 9 ≤ m) (hi : m ≤ 14) (h : ReducedChiral m) :
    ∃ (P : CausalSet (Fin m)) (_ : DecidableRel P.before),
      SameDeck P.before (flipRel P.before) 9 ∧ ¬Nonempty (P.before ≃r flipRel P.before) ∧
      Connected (incomparable P.before) ∧
      (Connected P.before ∨ (m=14 ∧ ∃ S,IsComponent P.before S ∧ IsComponent P.before Sᶜ ∧
        S.ncard=10 ∧ Sᶜ.ncard=4 ∧ ¬Nonempty (restrict P.before Sᶜ ≃r flipRel (restrict P.before Sᶜ)))) := by
  classical
  obtain ⟨P,dp,deck,ne,ord,parallel,base⟩ := h
  refine ⟨P,dp,deck,ne,ord,?_⟩
  rcases base with con|⟨S,cs,ct,large,lower,upper⟩
  · exact .inl con
  right
  have non := Set.nonempty_coe_sort.mp ct.1.1
  have no := parallel Sᶜ non ct.2
  have four : Sᶜ.ncard ≠ 3 := fun t => no (unique_three_selfdual P lo (by omega) deck cs.1 (by omega) t ct.2)
  have total := S.ncard_add_ncard_compl
  rw [Nat.card_fin] at total
  exact ⟨by omega,S,cs,ct,by omega,by omega,no⟩

#print axioms three_orientations
#print axioms unique_three_selfdual
#print axioms chiral_components

end ThreeProblems.Core.OrdinalBlocks
