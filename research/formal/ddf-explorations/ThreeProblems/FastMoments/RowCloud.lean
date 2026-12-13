import DeckFork.Observations
import Core.SmallSourceMoments

/-! A small directed deck determines the multiset of all column-tuple
incidence matrices across every active row, up to permuting those rows. -/

namespace FastMoments.RowCloud

open Finset DeckFork
open ThreeProblems.Core.SmallSource
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

variable {n k : ℕ} {J K : Type} [Fintype J] [Fintype K]

abbrev Tag (J : Type) := J → Bool

omit [Fintype J] in
def tag (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n) (x : Fin n) : Tag J :=
  fun j => decide (r x (y j))

def hist (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n)
    (S : Finset (Fin n)) (t : Tag J) : ℕ :=
  ∑ x ∈ S, if tag r y x = t then 1 else 0

def live (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n) (t : Tag J) : ℕ :=
  hist r y (active r) t

private def weight (pin : J) (tags : K → Tag J) (c : K → ℤ) : Probe (J ⊕ K) :=
  fun E A => ∏ i, ((if (fun j => A (.inr i) (.inl j)) = tags i then (1 : ℤ) else 0) -
    if E (.inr i) (.inl pin) then c i else 0)

private theorem evaluate (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n)
    (pin : J) (tags : K → Tag J) (c : K → ℤ) :
    rooted r (weight pin tags c) y = ∏ i, ((hist r y univ (tags i) : ℤ) - c i) := by
  simp only [rooted, evalProbe, weight, Sum.elim_inr, Sum.elim_inl]
  change (∑ f : K → Fin n, ∏ i, ((if tag r y (f i) = tags i then (1 : ℤ) else 0) -
      if decide (f i = y pin) = true then c i else 0)) = _
  rw [← Fintype.prod_sum (fun (i : K) (x : Fin n) =>
    ((if tag r y x = tags i then (1 : ℤ) else 0) -
      if decide (x = y pin) = true then c i else 0))]
  apply prod_congr rfl
  intro i _
  simp [hist, sum_sub_distrib]

private theorem raw (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (pin : J) (tags : K → Tag J) (c : K → ℤ)
    (room : Fintype.card J + Fintype.card K ≤ k) :
    (∑ y : J → Fin n, ∏ i, ((hist r y univ (tags i) : ℤ) - c i)) =
      ∑ y : J → Fin n, ∏ i, ((hist s y univ (tags i) : ℤ) - c i) := by
  have eq := observes_of_sameDeck deck fit _ (weight pin tags c) (by simpa using room)
  rw [total_rooted, total_rooted] at eq
  simpa only [evaluate] using eq

theorem decompose (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n) (t : Tag J) :
    hist r y univ t = live r y t + if t = (fun _ => false) then n - (active r).card else 0 := by
  let v (x : Fin n) : ℕ := if tag r y x = t then 1 else 0
  have dead (x : Fin n) (hx : x ∈ (active r)ᶜ) : tag r y x = (fun _ => false) := by
    funext j
    apply decide_eq_false_iff_not.mpr
    intro h
    exact (mem_compl.mp hx) ((active_iff _ _).2 ⟨y j, h⟩)
  have z : (∑ x ∈ (active r)ᶜ, v x) = if t = (fun _ => false) then n - (active r).card else 0 := by
    rw [sum_congr rfl (fun x hx => show v x = if (fun _ : J => false) = t then 1 else 0 by
      simp only [v, dead x hx])]
    by_cases ht : t = (fun _ => false)
    · simp [ht, card_compl]
    · simp [ht, Ne.symm ht]
  change (∑ x, v x) = (∑ x ∈ active r, v x) + _
  rw [← z, sum_add_sum_compl]

/-- The exterior constant rows can be subtracted without spending a
place in the card when the number of active rows is known. -/
theorem affine (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (size : (active r).card = (active s).card)
    (pin : J) (tags : K → Tag J) (c : K → ℤ) (room : Fintype.card J + Fintype.card K ≤ k) :
    (∑ y : J → Fin n, ∏ i, ((live r y (tags i) : ℤ) - c i)) =
      ∑ y : J → Fin n, ∏ i, ((live s y (tags i) : ℤ) - c i) := by
  let extra (i : K) : ℕ := if tags i = (fun _ => false) then n - (active r).card else 0
  have a (y : J → Fin n) (i : K) : hist r y univ (tags i) = live r y (tags i) + extra i :=
    decompose r y _
  have b (y : J → Fin n) (i : K) : hist s y univ (tags i) = live s y (tags i) + extra i := by
    simpa only [extra, size] using decompose s y (tags i)
  simpa only [a, b, Nat.cast_add, add_sub_add_right_eq_sub] using
    raw r s deck fit pin tags (fun i => c i + (extra i : ℤ)) room

theorem mass (r : Fin n → Fin n → Prop) [DecidableRel r] (y : J → Fin n) :
    ∑ t, live r y t = (active r).card := by
  unfold live hist
  rw [sum_comm]
  simp

/-- A histogram of total population p is identified by a falling-factorial
product of degree p, even when the alphabet is arbitrarily large. -/
theorem histogram_count (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (size : (active r).card = (active s).card)
    (pin : J) (room : Fintype.card J + (active r).card ≤ k) (z : Tag J → ℕ) :
    Fintype.card {y : J → Fin n // live r y = z} = Fintype.card {y : J → Fin n // live s y = z} := by
  classical
  by_cases total : ∑ t, z t = (active r).card
  · let R := (t : Tag J) × Fin (z t)
    let pick : R → Tag J := Sigma.fst
    let roots (w : Tag J → ℕ) : ℤ := ∏ i : R, ((w i.1 : ℤ) - i.2.val)
    have nz : roots z ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro i _
      have less := i.2.isLt
      exact sub_ne_zero.mpr (by omega)
    have off (w : Tag J → ℕ) (hw : ∑ t, w t = (active r).card) (diff : w ≠ z) : roots w = 0 := by
      have miss : ∃ t, w t < z t := by
        by_contra! h
        have eq := (sum_eq_sum_iff_of_le (s := univ) (f := z) (g := w) (fun t _ => h t)).mp
          (total.trans hw.symm)
        exact diff (funext fun t => (eq t (mem_univ _)).symm)
      obtain ⟨t, ht⟩ := miss
      let i : R := ⟨t, ⟨w t, ht⟩⟩
      exact prod_eq_zero (mem_univ i) (sub_self _)
    have evaluate_hist (w : (J → Fin n) → Tag J → ℕ) (mw : ∀ y, ∑ t, w y t = (active r).card) :
        (∑ y, roots (w y)) = (Fintype.card {y // w y = z} : ℤ) * roots z := by
      calc
        (∑ y, roots (w y)) = ∑ y, if w y = z then roots z else 0 := by
          apply sum_congr rfl
          intro y _
          by_cases yes : w y = z
          · simp [yes]
          · simp [yes, off (w y) (mw y) yes]
        _ = _ := by rw [← sum_filter, sum_const, Fintype.card_subtype, nsmul_eq_mul]
    have cardR : Fintype.card R = (active r).card := by simpa only [R, Fintype.card_sigma, Fintype.card_fin] using total
    have m := affine r s deck fit size pin pick (fun i => (i.2.val : ℤ)) (by rw [cardR]; exact room)
    have mr := evaluate_hist (live r) (mass r)
    have ms := evaluate_hist (live s) (fun y => (mass s y).trans size.symm)
    change (∑ y, roots (live r y)) = ∑ y, roots (live s y) at m
    exact_mod_cast mul_right_cancel₀ nz (mr.symm.trans (m.trans ms))
  · have null (q : Fin n → Fin n → Prop) [DecidableRel q] (card : (active q).card = (active r).card) :
        Fintype.card {y : J → Fin n // live q y = z} = 0 := by
      rw [Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨y, hy⟩ => total ((hy ▸ mass q y).trans card)⟩
    exact (null r rfl).trans (null s size.symm).symm

/-- Matching all active-row profiles yields matching column samples. -/
theorem tuple_equiv (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (fit : k ≤ n) (size : (active r).card = (active s).card)
    (pin : J) (room : Fintype.card J + (active r).card ≤ k) :
    ∃ e : (J → Fin n) ≃ (J → Fin n), ∀ y, live r y = live s (e y) := by
  let fibers := fun z => Fintype.equivOfCardEq (histogram_count r s deck fit size pin room z)
  exact ⟨Equiv.ofFiberEquiv fibers, fun y => (Equiv.ofFiberEquiv_map fibers y).symm⟩

#print axioms affine
#print axioms histogram_count
#print axioms tuple_equiv

end
end FastMoments.RowCloud
