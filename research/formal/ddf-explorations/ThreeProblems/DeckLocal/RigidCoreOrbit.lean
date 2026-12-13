import DeckLocal.RigidCore

/-! Arbitrary automorphisms of the twin quotient permute the fiber sizes.
Ordinary decks recover their orbit moments from repeated marks. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I J A : Type*}

noncomputable instance autoFintype [Fintype I] (H : I → I → Prop) : Fintype (H ≃r H) := by
  classical exact Fintype.ofInjective (fun (e : H ≃r H) (i : I) => e i) (fun _ _ h => RelIso.ext (congrFun h))

def port (tag : J → I) : I ⊕ J → I := Sum.elim id tag

def marked (H : I → I → Prop) (tag : J → I) (x y : I ⊕ J) : Prop :=
  H (port tag x) (port tag y)

noncomputable def fiberSize (color : A → I) (i : I) : ℕ := Nat.card {x // color x = i}

private noncomputable def baseAction [Finite I] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (color : A → I) (pull : ∀ x y, r x y ↔ H (color x) (color y))
    (tag : J → I) (f : Strong (marked H tag) r) : H ≃r H := by
  let g := fun i : I => color (f.val (.inl i))
  have preserves (i j : I) : H (g i) (g j) ↔ H i j :=
    (pull _ _).symm.trans (f.property (.inl i) (.inl j))
  have hi := copy_injective free preserves
  exact { toEquiv := Equiv.ofBijective g ⟨hi,Finite.surjective_of_injective hi⟩
          map_rel_iff' := @fun i j => preserves i j }

private theorem marked_label [Finite I] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (color : A → I) (pull : ∀ x y, r x y ↔ H (color x) (color y))
    (tag : J → I) (f : Strong (marked H tag) r) (z : I ⊕ J) :
    color (f.val z) = baseAction free color pull tag f (port tag z) := by
  let e := baseAction free color pull tag f
  apply free
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  apply Prod.ext
  · apply propext
    change H (color (f.val z)) (color (f.val (.inl i))) ↔ H (e (port tag z)) (e i)
    exact ((pull _ _).symm.trans (f.property z (.inl i))).trans e.map_rel_iff.symm
  · apply propext
    change H (color (f.val (.inl i))) (color (f.val z)) ↔ H (e i) (e (port tag z))
    exact ((pull _ _).symm.trans (f.property (.inl i) z)).trans e.map_rel_iff.symm

private noncomputable def orbitEquiv [Finite I] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (color : A → I) (pull : ∀ x y, r x y ↔ H (color x) (color y))
    (tag : J → I) :
    (Σ e : H ≃r H, ∀ z : I ⊕ J, {x : A // color x = e (port tag z)}) ≃ Strong (marked H tag) r := by
  let make (p : Σ e : H ≃r H, ∀ z : I ⊕ J, {x : A // color x = e (port tag z)}) :
      Strong (marked H tag) r :=
    ⟨fun z => (p.2 z).val,fun z w => (pull _ _).trans (by
      rw [(p.2 z).property, (p.2 w).property]
      exact p.1.map_rel_iff)⟩
  apply Equiv.ofBijective make
  constructor
  · rintro ⟨u,x⟩ ⟨v,y⟩ eq
    have xy (z : I ⊕ J) : (x z).val = (y z).val := congrFun (congrArg Subtype.val eq) z
    have uv : u = v := by
      ext i
      exact (x (.inl i)).property.symm.trans ((congrArg color (xy (.inl i))).trans (y (.inl i)).property)
    subst v
    exact congrArg (Sigma.mk u) (funext fun z => Subtype.ext (xy z))
  · intro f
    exact ⟨⟨baseAction free color pull tag f,fun z => ⟨f.val z,marked_label free color pull tag f z⟩⟩,rfl⟩

theorem marked_count [Fintype I] [Fintype J] [Finite A] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (color : A → I) (pull : ∀ x y, r x y ↔ H (color x) (color y))
    (tag : J → I) :
    strongCount (marked H tag) r =
      (∏ i, fiberSize color i) *
        ∑ e : H ≃r H, ∏ j : J, fiberSize color (e (tag j)) := by
  classical
  rw [strongCount,Nat.card_congr (orbitEquiv free color pull tag).symm,Nat.card_sigma,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [Nat.card_pi,Fintype.prod_sum_type]
  change (∏ i, fiberSize color (e i)) * _ = _
  exact congrArg (fun b => b * ∏ j, fiberSize color (e (tag j))) (Equiv.prod_comp e.toEquiv (fiberSize color))

theorem base_product_eq {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (cr cs : Fin n → I)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (size : Fintype.card I ≤ k) : (∏ i, fiberSize cr i) = ∏ i, fiberSize cs i := by
  classical
  let no : Fin 0 → I := Fin.elim0
  have z := strongCount_eq deck hkn (marked H no) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.add_zero] using size)
  rw [marked_count free cr pr no,marked_count free cs ps no] at z
  simp only [Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at z
  have ga : 0 < Fintype.card (H ≃r H) := Fintype.card_pos_iff.mpr ⟨RelIso.refl H⟩
  exact Nat.eq_of_mul_eq_mul_right ga z

theorem orbit_moment {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] [Fintype J] {H : I → I → Prop}
    (free : TwinFree H) (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y)) (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (tag : J → I) (size : Fintype.card I + Fintype.card J ≤ k) :
    (∑ e : H ≃r H, ∏ j : J, fiberSize cr (e (tag j))) =
    (∑ e : H ≃r H, ∏ j : J, fiberSize cs (e (tag j))) := by
  classical
  have base := base_product_eq deck hkn free cr cs pr ps (by omega)
  have weighted := strongCount_eq deck hkn (marked H tag) (by simpa only [Fintype.card_sum] using size)
  rw [marked_count free cr pr tag,marked_count free cs ps tag,← base] at weighted
  have pos : 0 < ∏ i, fiberSize cr i := by
    apply Finset.prod_pos
    intro i _
    obtain ⟨x,hx⟩ := onto i
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  exact Nat.eq_of_mul_eq_mul_left pos weighted

#print axioms orbit_moment

end DeckLocal.RigidCore
