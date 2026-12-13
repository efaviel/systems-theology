import DeckLocal.EightAtSeventeenSeparateBlocks
import DeckLocal.EightAtSeventeenSeparateTransversal

namespace DeckLocal.EightAtSeventeen.Separate

open DeckLocal.RigidCore DeckLocal.Components Relation
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I A : Type} {H : I → I → Prop}

theorem connected_blowup {r : A → A → Prop} (c : A → I) (onto : Function.Surjective c)
    (pull : ∀x y, r x y ↔ H (c x) (c y)) (con : Connected H)
    (near : ∀i, ∃j, H i j ∨ H j i) : Connected r := by
  classical
  choose f hf using onto
  have lift {i j} (h : EqvGen H i j) : EqvGen r (f i) (f j) := by
    induction h with
    | rel x y h => exact .rel _ _ ((pull _ _).mpr (by simpa only [hf] using h))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ lh rh => exact .trans _ _ _ lh rh
  have short (x) : EqvGen r x (f (c x)) := by
    obtain ⟨j,h|h⟩ := near (c x)
    · have a : r x (f j) := (pull _ _).mpr (by simpa only [hf] using h)
      have b : r (f (c x)) (f j) := (pull _ _).mpr (by simpa only [hf] using h)
      exact .trans _ _ _ (.rel _ _ a) (.symm _ _ (.rel _ _ b))
    · have a : r (f j) x := (pull _ _).mpr (by simpa only [hf] using h)
      have b : r (f j) (f (c x)) := (pull _ _).mpr (by simpa only [hf] using h)
      exact .trans _ _ _ (.symm _ _ (.rel _ _ a)) (.rel _ _ b)
  exact ⟨con.1.map f,fun x y => .trans _ _ _ (short x) (.trans _ _ _ (lift (con.2 _ _)) (.symm _ _ (short y)))⟩

theorem quotient_connected [Fintype I] (non : Nonempty I) (one : Fintype.card (ComponentId H) ≤ 1) : Connected H := by
  let _ : Subsingleton (ComponentId H) := Fintype.card_le_one_iff_subsingleton.mp one
  exact ⟨non,fun x y => Quotient.exact (Subsingleton.elim (componentId H x) (componentId H y))⟩

theorem two_quotient_blocks [Fintype I] (two : Fintype.card (ComponentId H)=2) :
    ∃L, matchesCut False False H L ∧ Connected (restrict H L) ∧ Connected (restrict H Lᶜ) := by
  classical
  let e : ComponentId H ≃ Fin 2 := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using two)
  let p := e.symm 0
  let q := e.symm 1
  have compl : (block p)ᶜ = block q := by
    ext x
    change (¬componentId H x=e.symm 0) ↔ componentId H x=e.symm 1
    rw [e.eq_symm_apply,e.eq_symm_apply]
    omega
  exact ⟨block p,block_cut p,block_conn p,(congrArg (fun S : Set I => Connected (restrict H S)) compl).mpr (block_conn q)⟩

theorem size_two_of_incident [Fintype I] (irr : ∀x, ¬H x x) (near : ∀ x, ∃y, H x y ∨ H y x) (q : ComponentId H) :
    2 ≤ blockSize q := by
  obtain ⟨x⟩ := (block_conn q).1
  obtain ⟨y,h⟩ := near x.val
  have mem : componentId H y=q := by
    rcases h with h|h
    · exact (edge_id h).symm.trans x.property
    · exact (edge_id h).trans x.property
  have ne : x.val ≠ y := by
    rintro rfl
    exact irr _ (h.elim id id)
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  exact ⟨⟨x,⟨y,mem⟩,fun eq => ne (congrArg Subtype.val eq)⟩⟩

theorem isolated_recovers {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (budget : 9≤n) (irr : ∀x, ¬r x x) (tr : ∀{x y z}, r x y → r y z → r x z)
    [Fintype I] (free : TwinFree H) (c : Fin n → I) (onto : Function.Surjective c) (pull : ∀x y, r x y ↔ H (c x) (c y))
    (cap : Fintype.card I ≤ 8) (z : I) (iso : ∀y, ¬H z y ∧ ¬H y z) : Nonempty (r ≃r s) := by
  classical
  apply fixed_cut deck budget irr tr free c onto pull cap ({z} : Set I)
  · rintro x rfl y _
    exact ⟨iff_false_intro (iso y).1,iff_false_intro (iso y).2⟩
  · simp only [Fintype.card_compl_set,Fintype.card_unique]
    omega
  · intro i hi g
    have ei : i=z := hi
    subst i
    apply free
    funext y
    have f : ¬H (g z) y := fun h => (iso (g.symm y)).1
      (g.map_rel_iff.mp (show H (g z) (g (g.symm y)) by simpa only [g.apply_symm_apply] using h))
    have b : ¬H y (g z) := fun h => (iso (g.symm y)).2
      (g.map_rel_iff.mp (show H (g (g.symm y)) (g z) by simpa only [g.apply_symm_apply] using h))
    exact Prod.ext (propext (iff_of_false f (iso y).1)) (propext (iff_of_false b (iso y).2))

#print axioms isolated_recovers

end DeckLocal.EightAtSeventeen.Separate
