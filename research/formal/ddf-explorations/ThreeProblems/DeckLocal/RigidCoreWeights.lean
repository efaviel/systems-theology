import DeckLocal.RigidCoreRank
import DeckLocal.CardCount

/-! Rigid twin-free quotients name all fibers of a finite blow-up. One
additional mark measures any named fiber by a ratio of ordinary pattern counts. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I J A : Type*}

def Rigid (H : I → I → Prop) : Prop := ∀ e : H ≃r H, ∀ i, e i = i

def Strong (H : I → I → Prop) (r : A → A → Prop) :=
  {f : I → A // ∀ i j, r (f i) (f j) ↔ H i j}

noncomputable def strongCount (H : I → I → Prop) (r : A → A → Prop) : ℕ :=
  Nat.card (Strong H r)

theorem strongCount_eq {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I]
    (H : I → I → Prop) (size : Fintype.card I ≤ k) : strongCount H r = strongCount H s := by
  classical
  let W := fun (_eq ad : I → I → Bool) => if ∀ i j, (ad i j = true ↔ H i j) then 1 else 0
  have count (q : Fin n → Fin n → Prop) [DecidableRel q] :
      strongCount H q = ∑ f : I → Fin n,
        W (fun i j => decide (f i=f j)) (fun i j => decide (q (f i) (f j))) := by
    unfold strongCount Strong
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [W,Finset.sum_boole]
  exact (count r).trans ((DeckLocal.allMapWeight_eq deck hkn W size).trans (count s).symm)

theorem endo_fixed [Finite I] {H : I → I → Prop} (free : TwinFree H) (rigid : Rigid H)
    (f : I → I) (hf : ∀ i j, H (f i) (f j) ↔ H i j) : ∀ i, f i = i := by
  have hi := copy_injective free hf
  let e : H ≃r H := {
    toEquiv := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
    map_rel_iff' := @fun i j => hf i j }
  exact rigid e

theorem copy_colors [Finite I] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (rigid : Rigid H) (color : A → I)
    (models : ∀ x y, r x y ↔ H (color x) (color y))
    (u : J → I) (surj : Function.Surjective u) (f : J → A)
    (good : ∀ x y, r (f x) (f y) ↔ H (u x) (u y)) (j : J) : color (f j) = u j := by
  classical
  choose g hg using surj
  let sectionAt := fun i => if i = u j then j else g i
  have fix (i : I) : u (sectionAt i) = i := by
    by_cases h : i = u j <;> simp [sectionAt,h,hg]
  have he := endo_fixed free rigid (fun i => color (f (sectionAt i))) (fun i l =>
    ((models (f (sectionAt i)) (f (sectionAt l))).symm.trans
      (good (sectionAt i) (sectionAt l))).trans (by rw [fix,fix])) (u j)
  simpa [sectionAt] using he

noncomputable def strongEquiv [Finite I] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (rigid : Rigid H) (color : A → I)
    (models : ∀ x y, r x y ↔ H (color x) (color y))
    (u : J → I) (surj : Function.Surjective u) :
    Strong (fun x y => H (u x) (u y)) r ≃ (∀ j, {x : A // color x = u j}) where
  toFun f j := ⟨f.val j,copy_colors free rigid color models u surj f.val f.property j⟩
  invFun p := ⟨fun j => (p j).val,fun i j => by
    rw [models,(p i).property,(p j).property]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem strongCount_product [Fintype I] [Fintype J] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) (rigid : Rigid H) (color : A → I)
    (models : ∀ x y, r x y ↔ H (color x) (color y))
    (u : J → I) (surj : Function.Surjective u) :
    strongCount (fun x y => H (u x) (u y)) r =
      ∏ j, Nat.card {x : A // color x = u j} :=
  (Nat.card_congr (strongEquiv free rigid color models u surj)).trans Nat.card_pi

theorem fiber_counts {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k ≤ n) [Fintype I] {H : I → I → Prop}
    (free : TwinFree H) (rigid : Rigid H) (size : Fintype.card I < k)
    (cr cs : Fin n → I) (onto : Function.Surjective cr)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y)) :
    ∀ i, Nat.card {x // cr x = i} = Nat.card {x // cs x = i} := by
  classical
  let mr := fun i => Nat.card {x // cr x = i}
  let ms := fun i => Nat.card {x // cs x = i}
  have one (u : Fin n → I) (p : Fin n → Fin n → Prop)
      (h : ∀ x y, p x y ↔ H (u x) (u y)) :
      strongCount H p = ∏ i, Nat.card {x // u x = i} :=
    strongCount_product free rigid u h id Function.surjective_id
  have base : ∏ i, mr i = ∏ i, ms i :=
    (one cr r pr).symm.trans <| (strongCount_eq deck hkn H size.le).trans (one cs s ps)
  have pos : 0 < ∏ i, mr i := by
    apply prod_pos
    intro i _
    obtain ⟨x,hx⟩ := onto i
    have non : Nonempty {x // cr x = i} := ⟨x,hx⟩
    exact Nat.card_pos_iff.mpr ⟨non,inferInstance⟩
  intro i
  let tag := fun x : Option I => x.getD i
  have ontoTag : Function.Surjective tag := fun j => ⟨some j,rfl⟩
  have more := strongCount_eq deck hkn (fun x y => H (tag x) (tag y))
    (by simpa only [Fintype.card_option] using (show Fintype.card I + 1 ≤ k by omega))
  rw [strongCount_product free rigid cr pr tag ontoTag,
    strongCount_product free rigid cs ps tag ontoTag,Fintype.prod_option,Fintype.prod_option] at more
  change mr i * (∏ j, mr j) = ms i * (∏ j, ms j) at more
  rw [← base] at more
  exact Nat.eq_of_mul_eq_mul_right pos more

theorem isomorphic_of_fibers {A B : Type*} [Finite A] [Finite B]
    {r : A → A → Prop} {s : B → B → Prop} {H : I → I → Prop}
    (cr : A → I) (cs : B → I)
    (pr : ∀ x y, r x y ↔ H (cr x) (cr y))
    (ps : ∀ x y, s x y ↔ H (cs x) (cs y))
    (sizes : ∀ i, Nat.card {x // cr x = i} = Nat.card {x // cs x = i}) :
    Nonempty (r ≃r s) := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let each (i : I) : {x // cr x = i} ≃ {y // cs y = i} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using sizes i)
  let e := Equiv.ofFiberEquiv each
  have labels (x : A) : cs (e x) = cr x := Equiv.ofFiberEquiv_map each x
  exact ⟨{toEquiv := e, map_rel_iff' := @fun a b =>
    (ps (e a) (e b)).trans (by rw [labels,labels,← pr])}⟩

#print axioms strongCount_product
#print axioms fiber_counts

end DeckLocal.RigidCore
