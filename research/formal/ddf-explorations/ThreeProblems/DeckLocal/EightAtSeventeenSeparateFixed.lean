import DeckLocal.EightAtSeventeenModel
import DeckLocal.ComponentsDeck
import DeckLocal.RigidCoreSevenAll

/-! A nonempty parallel factor fixed pointwise in the twin quotient can be
removed. The nine-deck then reconstructs an arbitrary remaining strict
order presented with at most seven classes. -/

namespace DeckLocal.EightAtSeventeen.Separate

open Finset DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem classes_le_labels {A I : Type*} [Fintype A] [Fintype I] {r : A → A → Prop} {H : I → I → Prop}
    (c : A → I) (pull : ∀ x y, r x y ↔ H (c x) (c y)) :
    Fintype.card (Classes r) ≤ Fintype.card I := by
  classical
  apply Fintype.card_le_of_injective (fun q : Classes r => c (representative r q))
  intro u v eq
  change c (representative r u) = c (representative r v) at eq
  rw [←class_rep r u,←class_rep r v]
  apply Subtype.ext
  funext y
  apply Prod.ext
  · apply propext
    change r (representative r u) y ↔ r (representative r v) y
    rw [pull,pull,eq]
  · apply propext
    change r y (representative r u) ↔ r y (representative r v)
    rw [pull,pull,eq]

theorem seven_from_counts {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    {r : A → A → Prop} {s : B → B → Prop} {H : I → I → Prop} (c : A → I)
    (pull : ∀ x y, r x y ↔ H (c x) (c y)) (irr : ∀ x, ¬r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (few : Fintype.card I ≤ 7)
    (same : Fintype.card A = Fintype.card B) (data : CountsThrough 9 r s) : Nonempty (r ≃r s) := by
  classical
  by_cases low : Fintype.card A ≤ 9
  · exact reconstruct_full data low same
  let n := Fintype.card A
  let e := (Fintype.equivFin A).symm
  let f : Fin n ≃ B := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using same)
  let R := fun x y : Fin n => r (e x) (e y)
  let S := fun x y : Fin n => s (f x) (f y)
  let u : R ≃r r := ⟨e,Iff.rfl⟩
  let v : S ≃r s := ⟨f,Iff.rfl⟩
  have m := raw_deck_of_counts (counts_congr u.symm v.symm data) (le_rfl : 9≤9)
  obtain ⟨g⟩ := seven_class_nine m (by dsimp [n]; omega) (fun x => irr (e x)) (fun h k => tr h k)
    ((classes_le_labels (c ∘ e) (fun x y => pull (e x) (e y))).trans few : Fintype.card (Classes R) ≤ 7)
  exact ⟨u.symm.trans (g.trans v)⟩

private noncomputable def fiberInside {A I : Type*} {c : A → I} {L : Set I} {i : I} (hi : i ∈ L) :
    {x : (c ⁻¹' L) // c x.val = i} ≃ {x : A // c x = i} :=
  { toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,by change c x.val ∈ L; rw [x.property]; exact hi⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private theorem restricted_fibers {A B I : Type*} [Finite A] [Finite B] (c : A → I) (d : B → I) (L : Set I)
    (equal : ∀ i ∈ L, fiberSize c i = fiberSize d i) (i : I) :
    Nat.card {x : (c ⁻¹' L) // c x.val = i} = Nat.card {x : (d ⁻¹' L) // d x.val = i} := by
  classical
  by_cases hi : i ∈ L
  · exact (Nat.card_congr (fiberInside (c:=c) hi)).trans ((equal i hi).trans (Nat.card_congr (fiberInside (c:=d) hi)).symm)
  · let _ : IsEmpty {x : (c ⁻¹' L) // c x.val = i} := ⟨fun x => hi (x.property ▸ x.val.property)⟩
    let _ : IsEmpty {y : (d ⁻¹' L) // d y.val = i} := ⟨fun y => hi (y.property ▸ y.val.property)⟩
    simp

theorem fixed_cut {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s 9) (budget : 9 ≤ n) (irr : ∀ x, ¬ r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    {I : Type} [Fintype I] {H : I → I → Prop} (free : TwinFree H)
    (cr : Fin n → I) (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (capacity : Fintype.card I ≤ 8) (L : Set I) (cut : matchesCut False False H L)
    (small : Fintype.card ↥(Lᶜ : Set I) ≤ 7) (fixed : ∀ i ∈ L, ∀ g : H ≃r H, g i = i) : Nonempty (r ≃r s) := by
  classical
  let e := quotient_model free cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck budget (by rw [Fintype.card_congr e.toEquiv]; omega)
  let cs := e.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans e.map_rel_iff.symm
  have weights (i : I) (hi : i∈L) : fiberSize cr i = fiberSize cs i := by
    have eq := orbit_moment deck budget free cr cs onto pr ps (fun _ : Fin 1 => i)
      (by rw [Fintype.card_fin]; omega)
    simp only [Fin.prod_univ_one,fixed i hi,sum_const,card_univ,nsmul_eq_mul] at eq
    exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨RelIso.refl H⟩) eq
  let X := cr ⁻¹' L
  let Y := cs ⁻¹' L
  have cuts {q : Fin n → Fin n → Prop} (c : Fin n → I) (model : ∀ x y, q x y ↔ H (c x) (c y)) :
      matchesCut False False q (c ⁻¹' L) := fun x hx y hy =>
    ⟨(model x y).trans (cut _ hx _ hy).1,(model y x).trans (cut _ hx _ hy).2⟩
  obtain ⟨left⟩ := isomorphic_of_fibers (r := restrict r X) (s := restrict s Y)
    (fun x => cr x.val) (fun y => cs y.val) (fun x y => pr x.val y.val) (fun x y => ps x.val y.val)
    (restricted_fibers cr cs L weights)
  have rem := strip_common (cuts cr pr) (cuts cs ps) left (counts_of_raw_deck deck budget)
  have equal : Fintype.card X = Fintype.card Y := Fintype.card_congr left.toEquiv
  have same : Fintype.card ↥(Xᶜ : Set (Fin n)) = Fintype.card ↥(Yᶜ : Set (Fin n)) := by
    simp only [Fintype.card_compl_set,equal]
  let color := fun x : ↥(Xᶜ : Set (Fin n)) => (⟨cr x.val,x.property⟩ : ↥(Lᶜ : Set I))
  obtain ⟨right⟩ := seven_from_counts (r := restrict r Xᶜ) (s := restrict s Yᶜ) (H := restrict H Lᶜ) color
    (fun x y => pr _ _) (fun x => irr x.val) (fun h k => tr h k) small same rem
  exact glue_iso (cuts cr pr) (cuts cs ps) left right

#print axioms fixed_cut

end DeckLocal.EightAtSeventeen.Separate
