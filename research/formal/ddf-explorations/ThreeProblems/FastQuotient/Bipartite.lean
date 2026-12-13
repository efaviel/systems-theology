import FastQuotient.Matrix
import FastQuotient.Bridge

/-! Directed height-two orders represented by their incidence matrices. -/

namespace FastQuotient
open Finset DeckLocal.RigidCore
open scoped Classical
noncomputable section

variable {X Y A B : Type*}

def bip (b : X → Y → Bool) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inr y => b x y = true
  | _, _ => False

def NoIsolate (r : A → A → Prop) := ∀ x, ∃ y, r x y ∨ r y x

def rowsUsed (b : X → Y → Bool) := ∀ x, ∃ y, b x y = true
def colsUsed (b : X → Y → Bool) := ∀ y, ∃ x, b x y = true

private theorem bool_of_prop {u v : Bool} (h : (u=true) = (v=true)) : u=v := by
  cases u <;> cases v <;> simp_all

theorem free_bip (b : X → Y → Bool) (rf : Function.Injective b) (cf : ColFree b)
    (used : rowsUsed b ∨ colsUsed b) : TwinFree (bip b) := by
  have apart (x : X) (y : Y) : profile (bip b) (.inl x) ≠ profile (bip b) (.inr y) := by
    intro eq
    rcases used with rows|cols
    · obtain ⟨v,h⟩ := rows x
      have q := congrArg Prod.fst (congrFun eq (.inr v))
      exact (Iff.of_eq q).mp h
    · obtain ⟨u,h⟩ := cols y
      have q := congrArg Prod.snd (congrFun eq (.inl u))
      exact (Iff.of_eq q).mpr h
  intro u v eq
  cases u with
  | inl x =>
    cases v with
    | inl y => exact congrArg Sum.inl (rf (funext fun i => bool_of_prop (congrArg Prod.fst (congrFun eq (.inr i)))))
    | inr y => exact False.elim (apart x y eq)
  | inr x =>
    cases v with
    | inl y => exact False.elim (apart y x eq.symm)
    | inr y => exact congrArg Sum.inr (cf (funext fun i => bool_of_prop (congrArg Prod.snd (congrFun eq (.inl i)))))

theorem used_of_noIsolate {b : X → Y → Bool} (h : NoIsolate (bip b)) : rowsUsed b ∧ colsUsed b := by
  constructor
  · intro x
    obtain ⟨v,hv⟩ := h (.inl x)
    cases v with
    | inl z => exact False.elim (hv.elim id id)
    | inr z => exact ⟨z,hv.elim id False.elim⟩
  · intro y
    obtain ⟨v,hv⟩ := h (.inr y)
    cases v with
    | inl z => exact ⟨z,hv.elim False.elim id⟩
    | inr z => exact False.elim (hv.elim id id)

theorem noIsolate_of_iso {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) (h : NoIsolate s) :
    NoIsolate r := by
  intro x
  obtain ⟨u,hu⟩ := h (e x)
  obtain ⟨y,rfl⟩ := e.surjective u
  exact ⟨y,hu.imp e.map_rel_iff.mp e.map_rel_iff.mp⟩

def numEdges [Fintype A] (r : A → A → Prop) : ℕ := ∑ x, ∑ y, if r x y then 1 else 0
def numLower [Fintype A] (r : A → A → Prop) : ℕ := ∑ x, if ∃ y, r x y then 1 else 0

theorem edges_iso [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) :
    numEdges r = numEdges s := by
  apply Fintype.sum_equiv e.toEquiv
  intro x
  apply Fintype.sum_equiv e.toEquiv
  intro y
  simp [e.map_rel_iff]

theorem lower_iso [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) :
    numLower r = numLower s := by
  apply Fintype.sum_equiv e.toEquiv
  intro x
  have eq : (∃ y, r x y) ↔ ∃ y, s (e x) y := by
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨e y,e.map_rel_iff.mpr hy⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,e.map_rel_iff.mp hy⟩
  exact if_congr eq rfl rfl

theorem lower_bip [Fintype X] [Fintype Y] (b : X → Y → Bool) (h : rowsUsed b) :
    numLower (bip b) = Fintype.card X := by
  unfold numLower
  rw [Fintype.sum_sum_type]
  have yes (x : X) : ∃ y, bip b (.inl x) y := by
    obtain ⟨y,hy⟩ := h x
    exact ⟨.inr y,hy⟩
  have no (y : Y) : ¬∃ z, bip b (.inr y) z := by rintro ⟨z,hz⟩; cases z <;> exact hz
  simp [yes,no]

theorem edges_cols [Fintype X] [Fintype Y] (b : X → Y → Bool) :
    numEdges (bip b) = ∑ j, degree b j := by
  simp [numEdges,Fintype.sum_sum_type,bip]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [degree,card_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : b x j = true <;> simp [h]

theorem edges_rows [Fintype X] [Fintype Y] (b : X → Y → Bool) :
    numEdges (bip b) = ∑ i, degree (Function.swap b) i := by
  simp [numEdges,Fintype.sum_sum_type,bip]
  apply sum_congr rfl
  intro i _
  rw [degree,card_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : b i y = true <;> simp [Function.swap,h]

def dropC (b : X → Y → Bool) (j : Y) := fun x (c : {y // y ≠ j}) => b x c.val
def dropR (b : X → Y → Bool) (i : X) := fun (u : {x // x ≠ i}) y => b u.val y

def embedBip {X' Y' : Type*} (b : X → Y → Bool) (f : X' ↪ X) (g : Y' ↪ Y) :
    bip (fun x y => b (f x) (g y)) ↪r bip b where
  toEmbedding := f.sumMap g
  map_rel_iff' := by intro i j; cases i <;> cases j <;> rfl

theorem free_dropC (b : X → Y → Bool) (cf : ColFree b) (used : colsUsed b) {j : Y}
    (good : ColGood b j) : TwinFree (bip (dropC b j)) := by
  apply free_bip
  · exact fun i h eq => good i h (fun y hy => congrFun eq ⟨y,hy⟩)
  · intro u v eq
    exact Subtype.ext (cf eq)
  · exact Or.inr (fun y => used y.val)

theorem free_dropR (b : X → Y → Bool) (rf : Function.Injective b) (used : rowsUsed b) {i : X}
    (good : RowGood b i) : TwinFree (bip (dropR b i)) := by
  apply free_bip
  · exact fun x y eq => Subtype.ext (rf eq)
  · exact fun a c eq => good a c (fun x hx => congrFun eq ⟨x,hx⟩)
  · exact Or.inl (fun x => used x.val)

theorem edges_dropC [Fintype X] [Fintype Y] (b : X → Y → Bool) (j : Y) :
    degree b j + numEdges (bip (dropC b j)) = numEdges (bip b) := by
  rw [edges_cols,edges_cols]
  exact (Fintype.sum_eq_add_sum_subtype_ne (degree b) j).symm

theorem edges_dropR [Fintype X] [Fintype Y] (b : X → Y → Bool) (i : X) :
    degree (Function.swap b) i + numEdges (bip (dropR b i)) = numEdges (bip b) := by
  rw [edges_rows,edges_rows]
  exact (Fintype.sum_eq_add_sum_subtype_ne (degree (Function.swap b)) i).symm

theorem one_less [Fintype X] (x : X) : Fintype.card {u // u ≠ x}+1 = Fintype.card X := by
  simpa [Nat.add_comm] using (Fintype.sum_eq_add_sum_subtype_ne (fun _ : X => (1:ℕ)) x).symm

theorem free_sides {b : X → Y → Bool} (free : TwinFree (bip b)) :
    Function.Injective b ∧ ColFree b := by
  constructor
  · intro i h eq
    apply Sum.inl.inj (β := Y)
    apply free
    funext z
    cases z with
    | inl q => rfl
    | inr q =>
      change ((b i q = true),False) = ((b h q = true),False)
      rw [congrFun eq q]
  · intro j l eq
    apply Sum.inr.inj (α := X)
    apply free
    funext z
    cases z with
    | inl q =>
      change (False,(b q j = true)) = (False,(b q l = true))
      exact congrArg (fun t : Bool => (False,t = true)) (congrFun eq q)
    | inr q => rfl

end
end FastQuotient

