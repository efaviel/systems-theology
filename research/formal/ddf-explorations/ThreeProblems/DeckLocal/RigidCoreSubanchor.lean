import DeckLocal.RigidCoreActions

/-! A recognizable proper subquotient can serve as the base for repeated
marks. The cost of its weight moments is its own size even when the
ambient twin quotient has additional classes. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I J T A : Type*}

/-- All copies of the smaller relation lie in its given image. Furthermore
each of its profiles, tested on that image, designates its own point. -/
structure InternalAnchor (H : I → I → Prop) (K : J → J → Prop) (inc : I ↪ J) : Prop where
  induced : ∀ i j, K (inc i) (inc j) ↔ H i j
  copies : ∀ f : Strong H K, ∀ i, ∃ j, f.val i = inc j
  profiles : ∀ z i, (∀ j, profile K z (inc j) = profile H i j) → z = inc i

private noncomputable def anchorAction [Finite I] {H : I → I → Prop} {K : J → J → Prop}
    {r : A → A → Prop} {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (col : A → J) (pull : ∀ x y, r x y ↔ K (col x) (col y)) (tag : T → I)
    (f : Strong (marked H tag) r) : {e : H ≃r H // ∀ i, col (f.val (.inl i)) = inc (e i)} := by
  let c : Strong H K := ⟨fun i => col (f.val (.inl i)),fun i j => (pull _ _).symm.trans (f.property (.inl i) (.inl j))⟩
  choose g hg using anchor.copies c
  have labels (i : I) : col (f.val (.inl i)) = inc (g i) := hg i
  have form (i j : I) : H (g i) (g j) ↔ H i j := by
    rw [← anchor.induced,← labels,← labels,← pull]
    exact f.property (.inl i) (.inl j)
  have inj := copy_injective free form
  let e : H ≃r H :=
    { toEquiv := Equiv.ofBijective g ⟨inj,Finite.surjective_of_injective inj⟩
      map_rel_iff' := @fun i j => form i j }
  exact ⟨e,labels⟩

private theorem anchor_label [Finite I] {H : I → I → Prop} {K : J → J → Prop}
    {r : A → A → Prop} {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (col : A → J) (pull : ∀ x y, r x y ↔ K (col x) (col y)) (tag : T → I)
    (f : Strong (marked H tag) r) (z : I ⊕ T) :
    col (f.val z) = inc ((anchorAction anchor free col pull tag f).val (port tag z)) := by
  let e := anchorAction anchor free col pull tag f
  apply anchor.profiles
  intro i
  obtain ⟨j,rfl⟩ := e.val.surjective i
  rw [← e.property j]
  apply Prod.ext
  · exact propext (((pull _ _).symm.trans (f.property z (.inl j))).trans e.val.map_rel_iff.symm)
  · exact propext (((pull _ _).symm.trans (f.property (.inl j) z)).trans e.val.map_rel_iff.symm)

private noncomputable def anchorEquiv [Finite I] {H : I → I → Prop} {K : J → J → Prop}
    {r : A → A → Prop} {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (col : A → J) (pull : ∀ x y, r x y ↔ K (col x) (col y)) (tag : T → I) :
    (Σ e : H ≃r H, ∀ z : I ⊕ T, {x : A // col x = inc (e (port tag z))}) ≃ Strong (marked H tag) r := by
  let make (p : Σ e : H ≃r H, ∀ z : I ⊕ T, {x : A // col x = inc (e (port tag z))}) :
      Strong (marked H tag) r :=
    ⟨fun z => (p.2 z).val,fun z y => (pull _ _).trans (by
      rw [(p.2 z).property,(p.2 y).property,anchor.induced]
      exact p.1.map_rel_iff)⟩
  apply Equiv.ofBijective make
  constructor
  · rintro ⟨u,x⟩ ⟨v,y⟩ eq
    have xy (z : I ⊕ T) : (x z).val = (y z).val := congrFun (congrArg Subtype.val eq) z
    have uv : u = v := by
      ext i
      apply inc.injective
      exact (x (.inl i)).property.symm.trans ((congrArg col (xy (.inl i))).trans (y (.inl i)).property)
    subst v
    exact congrArg (Sigma.mk u) (funext fun z => Subtype.ext (xy z))
  · intro f
    exact ⟨⟨(anchorAction anchor free col pull tag f).val,fun z => ⟨f.val z,anchor_label anchor free col pull tag f z⟩⟩,rfl⟩

theorem anchor_count [Fintype I] [Fintype T] [Finite A] {H : I → I → Prop} {K : J → J → Prop}
    {r : A → A → Prop} {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (col : A → J) (pull : ∀ x y, r x y ↔ K (col x) (col y)) (tag : T → I) :
    strongCount (marked H tag) r = (∏ i, fiberSize col (inc i)) *
      ∑ e : H ≃r H, ∏ j : T, fiberSize col (inc (e (tag j))) := by
  classical
  rw [strongCount,Nat.card_congr (anchorEquiv anchor free col pull tag).symm,Nat.card_sigma,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Nat.card_pi,Fintype.prod_sum_type]
  exact congrArg (fun b => b * ∏ j : T, fiberSize col (inc (e (tag j))))
    (Equiv.prod_comp e.toEquiv (fun i => fiberSize col (inc i)))

private theorem anchor_compare {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype T] {H : I → I → Prop} {K : J → J → Prop}
    {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (cr cs : Fin n → J) (pr : ∀ x y, r x y ↔ K (cr x) (cr y)) (ps : ∀ x y, s x y ↔ K (cs x) (cs y))
    (tag : T → I) (room : Fintype.card I + Fintype.card T ≤ k) :
    (∏ i, fiberSize cr (inc i)) * (∑ e : H ≃r H, ∏ j : T, fiberSize cr (inc (e (tag j)))) =
      (∏ i, fiberSize cs (inc i)) * ∑ e : H ≃r H, ∏ j : T, fiberSize cs (inc (e (tag j))) := by
  have card := strongCount_eq deck hkn (marked H tag) (by simpa only [Fintype.card_sum] using room)
  rwa [anchor_count anchor free cr pr,anchor_count anchor free cs ps] at card


theorem internal_anchor_moments {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] {H : I → I → Prop} {K : J → J → Prop}
    {inc : I ↪ J} (anchor : InternalAnchor H K inc) (free : TwinFree H)
    (cr cs : Fin n → J) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ K (cr x) (cr y)) (ps : ∀ x y, s x y ↔ K (cs x) (cs y))
    {b : ℕ} (size : Fintype.card I + b ≤ k) :
    HasMoments (fun (g : H ≃r H) i => g i) (fun i => fiberSize cr (inc i)) (fun i => fiberSize cs (inc i)) b := by
  classical
  let W := fun (col : Fin n → J) i => fiberSize col (inc i)
  have base : (∏ i, W cr i) = ∏ i, W cs i := by
    have c := anchor_compare deck hkn anchor free cr cs pr ps (Fin.elim0 : Fin 0 → I) (by rw [Fintype.card_fin,Nat.add_zero]; omega)
    simp only [Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at c
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.mpr ⟨RelIso.refl H⟩) c
  have pos : 0 < ∏ i, W cr i := by
    apply Finset.prod_pos
    intro i _
    obtain ⟨x,hx⟩ := onto (inc i)
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  intro d deg
  let Y := (i : I) × Fin (d i)
  let mark := fun p : Y => p.1
  have cy : Fintype.card Y = ∑ i, d i := by simp [Y,Fintype.card_sigma]
  have c := anchor_compare deck hkn anchor free cr cs pr ps mark (by omega)
  change (∏ i, W cr i) * (∑ e : H ≃r H, ∏ j : Y, W cr (e (mark j))) = (∏ i, W cs i) * ∑ e : H ≃r H, ∏ j : Y, W cs (e (mark j)) at c
  rw [← base] at c
  have bare := Nat.eq_of_mul_eq_mul_left pos c
  have product (f : I → ℕ) (g : H ≃r H) : (∏ j : Y, f (g (mark j))) = ∏ i, f (g i)^d i := by
    change (∏ j : (i : I) × Fin (d i), f (g j.1)) = _
    rw [Fintype.prod_sigma]
    simp
  change (∑ g : H ≃r H, ∏ i, W cr (g i)^d i) = ∑ g : H ≃r H, ∏ i, W cs (g i)^d i
  calc
    _ = ∑ g : H ≃r H, ∏ j : Y, W cr (g (mark j)) := sum_congr rfl (fun g _ => (product (W cr) g).symm)
    _ = ∑ g : H ≃r H, ∏ j : Y, W cs (g (mark j)) := bare
    _ = _ := sum_congr rfl (fun g _ => product (W cs) g)

#print axioms anchor_count
#print axioms internal_anchor_moments

end DeckLocal.RigidCore

