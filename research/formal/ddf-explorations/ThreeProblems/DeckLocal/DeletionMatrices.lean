import DeckLocal.DeletionClasses
import DeckPaths.Rank

/-! Equivalence between the ordinary multiset of induced isomorphism classes
and the directed adjacency-matrix deck in Wave 14. -/

namespace DeckLocal.Deletion

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def matrixShape (M : List (List Bool)) : Shape :=
  shape fun i j : Fin M.length => (M.getD i.val []).getD j.val false = true

private theorem matrixShape_card {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) (hn : l.Nodup) :
    matrixShape (cardMatrix r l) = shape (restrict r l.toFinset) := by
  let len : (cardMatrix r l).length = l.length := by simp [cardMatrix]
  let idx := Fin.cast len
  let f (a : Fin (cardMatrix r l).length) : l.toFinset :=
    ⟨l.get (idx a),List.mem_toFinset.mpr (List.get_mem ..)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b h
      have he : idx a = idx b := hn.injective_get (congrArg Subtype.val h)
      exact Fin.ext (congrArg (fun i : Fin l.length => i.val) he)
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
      exact ⟨Fin.cast len.symm i,Subtype.ext hi⟩
  apply shape_eq_iff.mpr
  refine ⟨⟨Equiv.ofBijective f bij,?_⟩⟩
  intro a b
  change r (l.get (idx a)) (l.get (idx b)) ↔
    ((cardMatrix r l).getD (idx a).val []).getD (idx b).val false = true
  simp [cardMatrix]

private theorem card_nodup {n j : ℕ} {l : List (Fin n)} (hl : l ∈ eventCards n j) :
    l.Nodup := ((List.pairwise_lt_finRange n).sublist (List.mem_sublistsLen.mp hl).1).nodup

private theorem event_finsets (n j : ℕ) :
    ((eventCards n j : List _) : Multiset _).map List.toFinset =
      ((univ : Finset (Fin n)).powersetCard j).val := by
  apply Multiset.map_injective Finset.val_injective
  rw [Multiset.map_map,Finset.map_val_val_powersetCard,Finset.val_univ_fin,
    Multiset.powersetCard_coe,← Multiset.map_coe]
  apply Multiset.map_congr rfl
  intro l hl
  exact (congrArg Finset.val (List.toFinset_eq (card_nodup hl))).symm

theorem induced_of_sameDeck {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (h : SameDeck r s k) :
    induced r univ k = induced s univ k := by
  obtain ⟨f,g,hf,hg,perm⟩ := h
  have bridge (q : Fin n → Fin n → Prop) [DecidableRel q]
      (a : List (Fin n) → List (Fin n)) (ha : ∀ l, (a l).Perm l) :
      induced q univ k =
        (((eventCards n k).map (fun l => cardMatrix q (a l)) : List _) : Multiset _).map
          matrixShape := by
    rw [induced,← event_finsets,← Multiset.map_coe,Multiset.map_map,Multiset.map_map]
    apply Multiset.map_congr rfl
    intro l hl
    change shape (restrict q l.toFinset) = matrixShape (cardMatrix q (a l))
    rw [matrixShape_card _ _ ((ha l).nodup_iff.mpr (card_nodup hl)),
      List.toFinset_eq_of_perm _ _ (ha l)]
  rw [bridge r f hf,bridge s g hg,Multiset.coe_eq_coe.mpr perm]

private theorem card_fiber {α : Type} (S : Finset α) (f : α → Shape) (p : Shape)
    [DecidableEq Shape] [Fintype {a : S // f a.val = p}] :
    Fintype.card {a : S // f a.val = p} = (S.val.map f).count p := by
  classical
  let e : {a : S // f a.val = p} ≃ (S.filter fun v => p = f v) :=
    { toFun := fun a => ⟨a.val.val,mem_filter.mpr ⟨a.val.property,a.property.symm⟩⟩
      invFun := fun a => ⟨⟨a.val,(mem_filter.mp a.property).1⟩,(mem_filter.mp a.property).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe,Multiset.count_map]
  rfl

/-- Equality of the class multisets provides an actual bijection of subsets and
an ordinary relation isomorphism on every matched pair of subsets. -/
theorem matching {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {S : Finset α} {T : Finset β} {j : ℕ} (h : induced r S j = induced s T j) :
    ∃ e : S.powersetCard j ≃ T.powersetCard j, ∀ a, Nonempty
      (restrict r a.val ≃r restrict s (e a).val) := by
  classical
  let P (a : Finset α) := shape (restrict r a)
  let Q (b : Finset β) := shape (restrict s b)
  let p (a : S.powersetCard j) := P a.val
  let q (b : T.powersetCard j) := Q b.val
  have cc (u : Shape) : Fintype.card {a // p a = u} = Fintype.card {b // q b = u} :=
    ((card_fiber (S.powersetCard j) P u).trans (congrArg (Multiset.count u) h)).trans
      (card_fiber (T.powersetCard j) Q u).symm
  let E u := Fintype.equivOfCardEq (cc u)
  exact ⟨Equiv.ofFiberEquiv E,fun a => shape_eq_iff.mp (Equiv.ofFiberEquiv_map E a).symm⟩

private theorem image_extension {α : Type} [Fintype α] [DecidableEq α]
    {S T : Finset α} (e : S ≃ T) : S.image e.extendSubtype = T := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact e.extendSubtype_mem _ hy
  · intro hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨y.val,y.property,(e.extendSubtype_apply_of_mem _ y.property).trans
      (congrArg Subtype.val hy)⟩

theorem sameDeck_of_induced {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (h : induced r univ k = induced s univ k) :
    SameDeck r s k := by
  classical
  obtain ⟨E,hE⟩ := matching h
  let K := (univ : Finset (Fin n)).powersetCard k
  let item (S : Finset (Fin n)) (hS : S.card = k) : K := ⟨S,mem_powersetCard_univ.mpr hS⟩
  let iso (a : K) := Classical.choice (hE a)
  let f (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
    if hS : S.card = k then (iso (item S hS)).toEquiv.extendSubtype else Equiv.refl _
  have img (S : Finset (Fin n)) (hS : S.card = k) :
      S.image (f S) = (E (item S hS)).val := by
    simpa only [f,dite_eq_left hS] using image_extension (iso (item S hS)).toEquiv
  apply DeckPaths.sameDeck_of_injective_perms r s f
  · intro S T hS hT eq
    rw [img S hS,img T hT] at eq
    exact congrArg Subtype.val (E.injective (Subtype.ext eq))
  · intro S hS x hx y hy
    simp only [f,dite_eq_left hS,Equiv.extendSubtype_apply_of_mem _ _ hx,
      Equiv.extendSubtype_apply_of_mem _ _ hy]
    exact (iso (item S hS)).map_rel_iff

theorem sameDeck_iff_induced {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] :
    SameDeck r s k ↔ induced r univ k = induced s univ k :=
  ⟨induced_of_sameDeck,sameDeck_of_induced⟩

#print axioms matching
#print axioms sameDeck_iff_induced

end DeckLocal.Deletion
