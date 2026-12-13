import DeckLocal.EightAtSeventeenSeparateTransversal

namespace DeckLocal.EightAtSeventeen.Separate

open DeckLocal.RigidCore DeckLocal.Components Relation
open scoped Classical

private theorem connected_surjection {A B : Type} {r : A → A → Prop} {s : B → B → Prop}
    (c : A → B) (sur : Function.Surjective c) (pull : ∀ x y, r x y → s (c x) (c y)) (conn : Connected r) :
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

theorem quotient_cut {A : Type} [Fintype A] {r : A → A → Prop} {S : Set A}
    (cut : matchesCut False False r S) (left : Connected (restrict r S)) (right : Connected (restrict r Sᶜ))
    (large : 2 < Fintype.card A) :
    ∃ L : Set (Classes r), matchesCut False False (quotientRel r) L ∧
      Connected (restrict (quotientRel r) L) ∧ Connected (restrict (quotientRel r) Lᶜ) := by
  classical
  let c := classOf r
  let L := c '' S
  have side : 1 < Fintype.card S ∨ 1 < Fintype.card ↥(Sᶜ : Set A) := by
    have sizes := Fintype.card_le_of_injective (Subtype.val : S → A) Subtype.val_injective
    rw [Fintype.card_compl_set]
    omega
  have separate (x : S) (y : ↥(Sᶜ : Set A)) (eq : c x.val=c y.val) : False := by
    have same : profile r x.val = profile r y.val := congrArg Subtype.val eq
    rcases side with l|h
    · obtain ⟨z,hxz|hzx⟩ := has_neighbor left l x
      · have row : r x.val z.val ↔ r y.val z.val := Iff.of_eq (congrArg Prod.fst (congrFun same z.val))
        exact (cut _ z.property _ y.property).2.mp (row.mp hxz)
      · have row : r z.val x.val ↔ r z.val y.val := Iff.of_eq (congrArg Prod.snd (congrFun same z.val))
        exact (cut _ z.property _ y.property).1.mp (row.mp hzx)
    · obtain ⟨z,hyz|hzy⟩ := has_neighbor right h y
      · have row : r x.val z.val ↔ r y.val z.val := Iff.of_eq (congrArg Prod.fst (congrFun same z.val))
        exact (cut _ x.property _ z.property).1.mp (row.mpr hyz)
      · have row : r z.val x.val ↔ r z.val y.val := Iff.of_eq (congrArg Prod.snd (congrFun same z.val))
        exact (cut _ x.property _ z.property).2.mp (row.mpr hzy)
  have mem (x : A) : c x∈L ↔ x∈S := by
    constructor
    · rintro ⟨y,hy,eq⟩
      by_contra out
      exact separate ⟨y,hy⟩ ⟨x,out⟩ eq
    · exact fun h => ⟨x,h,rfl⟩
  have comp {N : Set A} {M : Set (Classes r)} (conn : Connected (restrict r N))
      (eq : ∀ x, c x∈M ↔ x∈N) : Connected (restrict (quotientRel r) M) := by
    let f := fun x : N => (⟨c x.val,(eq x.val).mpr x.property⟩ : M)
    apply connected_surjection f _ (fun x y h => (quotient_pull r x.val y.val).mpr h) conn
    intro u
    obtain ⟨x,hx⟩ := class_onto r u.val
    have hx' : c x=u.val := hx
    exact ⟨⟨x,(eq x).mp (hx' ▸ u.property)⟩,Subtype.ext hx'⟩
  refine ⟨L,?_,comp left mem,comp right (fun x => not_congr (mem x))⟩
  intro i hi j hj
  obtain ⟨x,rfl⟩ := class_onto r i
  obtain ⟨y,rfl⟩ := class_onto r j
  have sep := cut x ((mem x).mp hi) y (fun hy => hj ((mem y).mpr hy))
  exact ⟨(quotient_pull r x y).trans sep.1,(quotient_pull r y x).trans sep.2⟩

#print axioms quotient_cut

end DeckLocal.EightAtSeventeen.Separate
