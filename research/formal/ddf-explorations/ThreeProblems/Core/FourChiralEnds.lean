import Core.SeventeenChiralFork

/-! Every connected chiral order on four elements has a universal least
point and no greatest point, or the reverse configuration. -/

namespace ThreeProblems.Core.OrdinalBlocks

open DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

variable {V W : Type}
abbrev hasBase (r : V → V → Prop) := ∃ x, ∀ y,y≠x → r x y
abbrev hasTip (r : V → V → Prop) := hasBase (flipRel r)
abbrev lonely (r : V → V → Prop) := ∃ x, ∀ y, ¬r x y ∧ ¬r y x

private def fourKinds (z : ℕ) : Bool :=
  let r := DeckFour.rel 4 (DeckFour.code z)
  decide ((∃ g : Equiv.Perm (Fin 4), ∀ x y, r (g y) (g x) ↔ r x y) ∨
    lonely r ∨ (hasBase r ∧ ¬hasTip r) ∨ (hasTip r ∧ ¬hasBase r))

set_option maxRecDepth 8192 in
private theorem four_kinds : DeckFour.table4.flatten.all fourKinds=true := by decide +kernel

private theorem base_congr {r : V → V → Prop} {s : W → W → Prop} (e : r ≃r s) :
    hasBase r ↔ hasBase s := by
  have push {I J : Type} {a : I → I → Prop} {b : J → J → Prop} (f : a ≃r b) (h : hasBase a) : hasBase b := by
    obtain ⟨x,lo⟩ := h
    refine ⟨f x,?_⟩
    intro y ne
    obtain ⟨v,rfl⟩ := f.surjective y
    exact f.map_rel_iff.mpr (lo v (fun yes => ne (congrArg f yes)))
  exact ⟨push e,push e.symm⟩

private theorem excludes_lonely [Fintype V] {r : V → V → Prop} (size : 2 ≤ Fintype.card V)
    (conn : Connected r) : ¬lonely r := by
  rintro ⟨x,no⟩
  have step (v w) (vw : r v w) : v=x ↔ w=x := by
    constructor
    · rintro rfl
      exact ((no w).1 vw).elim
    · rintro rfl
      exact ((no v).2 vw).elim
  have sub : Subsingleton V := ⟨fun v w => ((walk_keeps (·=x) step (conn.2 x v)).mp rfl).trans
    ((walk_keeps (·=x) step (conn.2 x w)).mp rfl).symm⟩
  have le := Fintype.card_le_one_iff_subsingleton.mpr sub
  omega

theorem four_chiral_ends [Fintype V] (P : CausalSet V) [DecidableRel P.before]
    (size : Fintype.card V=4) (conn : Connected P.before) (chiral : ¬Nonempty (P.before ≃r flipRel P.before)) :
    (hasBase P.before ∧ ¬hasTip P.before) ∨ (hasTip P.before ∧ ¬hasBase P.before) := by
  obtain ⟨p,hu,ht,⟨e⟩⟩ := exists_upperTriangular_iso size P
  obtain ⟨a,ha,⟨u⟩⟩ := DeckFour.cover4 p hu ht
  let f := e.trans u
  have h := of_decide_eq_true (show fourKinds a=true from List.all_eq_true.mp four_kinds a ha)
  rcases h with ⟨g,rev⟩|isolated|⟨lo,nh⟩|⟨hi,nl⟩
  · let z : DeckFour.rel 4 (DeckFour.code a) ≃r flipRel (DeckFour.rel 4 (DeckFour.code a)) := ⟨g,fun {x y} => rev x y⟩
    exact (chiral ⟨f.trans (z.trans (relIsoFlip f.symm))⟩).elim
  · exact (excludes_lonely (by simp) (connected_iso f conn) isolated).elim
  · exact .inl ⟨(base_congr f).mpr lo,fun yes => nh ((base_congr (relIsoFlip f)).mp yes)⟩
  · exact .inr ⟨(base_congr (relIsoFlip f)).mpr hi,fun yes => nl ((base_congr f).mp yes)⟩

theorem unique_mirror_factor {m : ℕ} (P : CausalSet (Fin m)) {S T : Set (Fin m)}
    (connected : Connected (restrict P.before S)) (greater : Sᶜ.ncard < S.ncard)
    (cut : matchesCut False False (flipRel P.before) T)
    (g : restrict P.before Sᶜ ≃r restrict (flipRel P.before) T) :
    Nonempty (restrict P.before Sᶜ ≃r flipRel (restrict P.before Sᶜ)) := by
  classical
  have same : Sᶜ.ncard = T.ncard := Nat.card_congr g.toEquiv
  have par : matchesCut False False P.before T := fun a ha b hb => ⟨(cut a ha b hb).2,(cut a ha b hb).1⟩
  have eq := unique_small_parallel connected par (by omega) same.symm
  subst T
  exact ⟨g⟩

#print axioms four_chiral_ends
#print axioms unique_mirror_factor

end ThreeProblems.Core.OrdinalBlocks
