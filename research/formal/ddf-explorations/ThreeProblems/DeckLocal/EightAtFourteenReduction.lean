import DeckLocal.EightAtSeventeenNamed
import DeckLocal.EightAtSeventeenSeparate

/-! The connected eight-class quotient certificates hold at every carrier
size except for a single weight decoder on the eight-cycle. -/

namespace DeckLocal.EightAtFourteen

open DeckLocal.EightAtSeventeen DeckLocal.EightAtSeventeen.Evidence DeckLocal.RigidCore
open DeckLocal.Components Relation
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def ReconAt (n i : ℕ) : Prop :=
  ∀ {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s], SameDeck r s 9 →
  TwinFree (Rel (FiveRows.get8 i)) → ∀ c : Fin n → V, Function.Surjective c →
  (∀ x y, r x y ↔ Rel (FiveRows.get8 i) (c x) (c y)) → Nonempty (r ≃r s)

private theorem rigidAt {n i : ℕ} (hkn : 9 ≤ n) (rig : Rigid (Rel (FiveRows.get8 i))) : ReconAt n i := by
  intro r s _ _ deck free cr onto pull
  apply model_criterion deck hkn free cr onto pull (by decide)
  intro cs _ ps
  exact ⟨RelIso.refl _,fiber_counts deck hkn free rig (by decide) cr cs onto pull ps⟩

private def crownMap (x : V) : Fin 4 ⊕ Fin 4 :=
  if h : x.val < 4 then .inl ⟨x.val,h⟩ else .inr ⟨7-x.val,by omega⟩

private theorem crown_surj : Function.Surjective crownMap := by decide +kernel

private instance : DecidableRel (@pairedRelation (Fin 4) true) := fun x y => by
  cases x <;> cases y <;> dsimp only [pairedRelation,ite_true] <;> infer_instance

private theorem crown_rel : ∀ x y : V, Rel (FiveRows.get8 1312) x y ↔ pairedRelation true (crownMap x) (crownMap y) := by
  decide +kernel

private theorem crownAt {n : ℕ} (hkn : 9 ≤ n) : ReconAt n 1312 := by
  intro r s _ _ deck _ cr onto pull
  exact crown_reconstruct deck hkn (crownMap ∘ cr) (crown_surj.comp onto)
    (fun x y => (pull _ _).trans (crown_rel _ _)) (by decide)


namespace Double
open DeckLocal.EightAtSeventeen.DoubleMatching

private theorem partials : ∀ d : Fin 2, partialCheck shape 6 (base d) (selected d) group = true := by decide +kernel
private theorem verified : fullCover shape group = true ∧ group.all (valid shape) = true ∧
    Symmetry.tests 2 2 2 16434824 group = true := by decide +kernel
private theorem kept : ∀ d t j, (selected d).testBit (role d t j).val = true := by decide +kernel

theorem reconstruct {n : ℕ} (hkn : 9 ≤ n) : ReconAt n 7516 := by
  intro r s _ _ deck free cr onto pr
  apply model_criterion deck hkn free cr onto pr (by decide)
  intro cs _ ps
  let blocks : IndependentBlocks (Rel shape) role := Symmetry.blocks verified.1 verified.2.1 verified.2.2
  apply blocks.align_local
  intro d
  exact restricted_moments deck hkn (partial_of_check (partials d)) cr cs onto pr ps
    (pairedPort role d) (fun z => kept d z.1 z.2) (fun g z => blockMove blocks d g z)
    (fun g z => blocks.law g d z.1 z.2) (by decide)

end Double

private theorem short_checked : short.all Packets.accepted = true := by
  simp only [short,List.all_append,Packets.batch0_accepted,Packets.batch1_accepted,Packets.batch2_accepted,
    Packets.batch3_accepted,Packets.batch4_accepted,Bool.and_true]

private def roster := short.map Packets.Packet.index ++
  Symmetry.named.map (fun q => q.data.index) ++ [798,1312,7516]

private theorem roster_complete : Universe.names.all (fun i => roster.contains i) = true := by decide +kernel

private theorem namedAt {n : ℕ} (hkn : 9 ≤ n) (cycle : ReconAt n 798) {i : ℕ} (known : i ∈ Universe.names) : ReconAt n i := by
  have member : i ∈ roster := List.contains_iff_mem.mp ((List.all_eq_true.mp roster_complete) i known)
  simp only [roster,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (⟨p,hp,rfl⟩|⟨q,hq,rfl⟩)|h
  · intro r s _ _ deck free cr onto pr
    exact Packets.reconstruct deck hkn p ((List.all_eq_true.mp short_checked) _ hp) free cr onto pr
  · intro r s _ _ deck free cr onto pr
    exact Symmetry.reconstruct deck hkn q ((List.all_eq_true.mp Symmetry.named_ok) _ hq) free cr onto pr
  · rcases h with rfl|rfl|rfl
    · exact @cycle
    · exact @crownAt _ hkn
    · exact @Double.reconstruct _ hkn

private theorem free_image {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s)
    (free : TwinFree r) : TwinFree s := by
  intro x y obs
  apply e.symm.injective
  apply free
  funext z
  have atPoint (v : B) : profile r (e.symm v) z = profile s v (e z) := by
    simpa only [e.apply_symm_apply] using (profile_of_copy e (fun _ _ => e.map_rel_iff) (e.symm v) z).symm
  exact (atPoint x).trans ((congrFun obs _).trans (atPoint y).symm)

private theorem connected_image {A B : Type} {r : A → A → Prop} {s : B → B → Prop} (c : A → B)
    (sur : Function.Surjective c) (pull : ∀ x y, r x y → s (c x) (c y)) (conn : Connected r) :
    Connected s := by
  refine ⟨conn.1.map c,?_⟩
  have walk {x y} (h : EqvGen r x y) : EqvGen s (c x) (c y) := by
    induction h with
    | rel i j h => exact .rel _ _ (pull i j h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ lh rh => exact .trans _ _ _ lh rh
  intro i j
  obtain ⟨x,rfl⟩ := sur i
  obtain ⟨y,rfl⟩ := sur j
  exact walk (conn.2 x y)

theorem reconstruct_except_cycle {n : ℕ} (hkn : 9 ≤ n) (cycle : ReconAt n 798)
    {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (irr : ∀ x, ¬r x x) (trans : ∀ x y z, r x y → r y z → r x z)
    (eight : Fintype.card (Classes r) = 8) : Nonempty (r ≃r s) := by
  classical
  by_cases conn : Connected r
  case neg => exact Separate.disconnected_eight deck hkn irr (fun a b => trans _ _ _ a b) conn eight
  let e : Classes r ≃ V := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using eight)
  let H := fun i j : V => quotientRel r (e.symm i) (e.symm j)
  let ren : quotientRel r ≃r H :=
    ⟨e,@fun x y => by simp only [H,e.symm_apply_apply]⟩
  obtain ⟨i,⟨q⟩⟩ := FiveCover.cover8 H (fun x => irr (representative r (e.symm x)))
    (fun x y z => trans (representative r (e.symm x)) (representative r (e.symm y)) (representative r (e.symm z)))
  let f := ren.trans q
  let cr := f.toEquiv ∘ classOf r
  have onto : Function.Surjective cr := f.surjective.comp (class_onto r)
  have pull (x y : Fin n) : r x y ↔ Rel (FiveRows.get8 i.val) (cr x) (cr y) :=
    (quotient_pull r x y).symm.trans f.map_rel_iff.symm
  have free := free_image f (quotient_twinFree r)
  have connected := connected_image cr onto (fun x y => (pull x y).mp) conn
  rcases Universe.accounts_for i free connected with h|rig
  · exact namedAt hkn @cycle h deck free cr onto pull
  · exact rigidAt hkn rig deck free cr onto pull

#print axioms reconstruct_except_cycle

end DeckLocal.EightAtFourteen
