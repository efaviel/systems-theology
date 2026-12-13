import FastMoments.RowCloud

/-! Label every active row. A common deck transfers all orbit averages
of affine-linear column statistics within the remaining card budget. -/

namespace FastMoments.Chart

open Finset RowCloud
open ThreeProblems.Core.SmallSource
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {I J : Type} [Fintype I] [Fintype J]

abbrev Labels (r : Fin n → Fin n → Prop) [DecidableRel r] (I : Type) := I ≃ ↥(active r)

def mask (r : Fin n → Fin n → Prop) [DecidableRel r] (l : Labels r I) (y : Fin n) : Finset I :=
  univ.filter fun i => r (l i).val y

def value (r : Fin n → Fin n → Prop) [DecidableRel r] (l : Labels r I) (w : Finset I → ℤ) : ℤ :=
  ∑ y, w (mask r l y)

private theorem tag_card (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n) (t : Tag J) :
    Fintype.card {x : ↥(active r) // tag r y x.val = t} = live r y t := by
  simp only [Fintype.card_subtype, live, hist, Finset.sum_boole, univ_eq_attach,
    filter_attach (fun x => tag r y x = t), card_map, card_attach, Nat.cast_id]

/-- The same bijection of column samples matches all named row tags in
each sample. The row bijection may depend on the sample. -/
theorem sample_rows (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (size : (active r).card = (active s).card)
    (room : Fintype.card J + (active r).card ≤ k) :
    ∃ e : (J → Fin n) ≃ (J → Fin n), ∀ y, ∃ f : ↥(active r) ≃ ↥(active s),
      ∀ x, tag r y x.val = tag s (e y) (f x).val := by
  classical
  cases isEmpty_or_nonempty J with
  | inl empty =>
    let f : ↥(active r) ≃ ↥(active s) := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
    exact ⟨Equiv.refl _, fun _ => ⟨f, fun _ => Subsingleton.elim _ _⟩⟩
  | inr inhabited =>
    obtain ⟨e, hm⟩ := tuple_equiv r s deck fit size (Classical.choice inhabited) room
    refine ⟨e, fun y => ?_⟩
    have same (t : Tag J) := (tag_card r y t).trans ((congrFun (hm y) t).trans (tag_card s (e y) t).symm)
    let parts := fun t => Fintype.equivOfCardEq (same t)
    exact ⟨Equiv.ofFiberEquiv parts, fun x => (Equiv.ofFiberEquiv_map parts x).symm⟩

private def transRight {A B C : Type} (f : B ≃ C) : (A ≃ B) ≃ (A ≃ C) where
  toFun l := l.trans f
  invFun l := l.trans f.symm
  left_inv l := by ext; simp
  right_inv l := by ext; simp

variable [DecidableEq I]

private theorem transpose_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (W : J → Finset I → ℤ) :
    (∑ l : Labels r I, ∏ j, value r l (W j)) =
      ∑ y : J → Fin n, ∑ l : Labels r I, ∏ j, W j (mask r l (y j)) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact Fintype.prod_sum (fun j q => W j (mask r l q))

theorem products (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (size : (active r).card = (active s).card)
    (room : Fintype.card J + (active r).card ≤ k) (W : J → Finset I → ℤ) :
    (∑ l : Labels r I, ∏ j, value r l (W j)) = ∑ l : Labels s I, ∏ j, value s l (W j) := by
  classical
  rw [transpose_sum, transpose_sum]
  obtain ⟨e, names⟩ := sample_rows r s deck fit size room
  apply Fintype.sum_equiv e
  intro y
  obtain ⟨f, tags⟩ := names y
  apply Fintype.sum_equiv (transRight f)
  intro l
  apply prod_congr rfl
  intro j _
  apply congrArg (W j)
  ext i
  simp only [mask, mem_filter, mem_univ, true_and]
  have eq := congrFun (tags (l i)) j
  change r (l i).val (y j) ↔ s (f (l i)).val (e y j)
  exact ⟨fun a => of_decide_eq_true ((eq.symm.trans (decide_eq_true a))),
    fun b => of_decide_eq_true (eq.trans (decide_eq_true b))⟩

/-- Every affine factor requires only one extra point. The integer
normalization cancels because both host sizes are equal and positive. -/
theorem affine_products (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (pos : 0<n) (size : (active r).card = (active s).card)
    (room : Fintype.card J + (active r).card ≤ k) (W : J → Finset I → ℤ) (c : J → ℤ) :
    (∑ l : Labels r I, ∏ j, (value r l (W j) - c j)) = ∑ l : Labels s I, ∏ j, (value s l (W j) - c j) := by
  let affine (j : J) (U : Finset I) := (n : ℤ) * W j U - c j
  have val (R : Fin n → Fin n → Prop) [DecidableRel R] (l : Labels R I) (j : J) :
      value R l (affine j) = (n : ℤ) * (value R l (W j) - c j) := by
    simp only [value, affine, sum_sub_distrib, ←mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]
  have eq := products r s deck fit size room affine
  simp only [val, prod_mul_distrib, prod_const, card_univ, ←mul_sum] at eq
  exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast (Nat.ne_of_gt pos))) eq

#print axioms sample_rows
#print axioms products
#print axioms affine_products

end
end FastMoments.Chart
