import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Singleton markers in a finite colored comparison structure

A marker must be unique in its current color and comparison profile. Choose
one precisely when its comparisons refine a cell. Each marker increases the
number of cells. At termination, every singleton has constant comparisons
on each cell, and the marker count plus the number of points in nontrivial
cells is at most twice the original excess of points over colors.
-/

namespace DeckTwins.Markers

open Finset

variable {α κ γ : Type*} (color : α → κ) (rel : α → α → γ)

/-- The comparisons are listed in reverse marker order. -/
def profile (M : List α) (x : α) : κ × List γ :=
  (color x, M.map fun v => rel x v)

def Fixed (M : List α) (v : α) : Prop :=
  ∀ x, profile color rel M x = profile color rel M v → x = v

def Splits (M : List α) (v : α) : Prop :=
  ∃ x y, profile color rel M x = profile color rel M y ∧ rel x v ≠ rel y v

def Stable (M : List α) : Prop :=
  ∀ v, Fixed color rel M v → ¬Splits color rel M v

/-- Each marker is uniquely determined by its color and the earlier markers. -/
def History : List α → Prop
  | [] => True
  | v :: M => History M ∧ Fixed color rel M v ∧ Splits color rel M v

/-- A self-map preserving the named marker pattern must fix each chosen marker. -/
theorem pins_unique (M : List α) (valid : History color rel M) (e : α → α)
    (hc : ∀ x ∈ M, color (e x) = color x)
    (hr : ∀ x ∈ M, ∀ y ∈ M, rel (e x) (e y) = rel x y) :
    ∀ x ∈ M, e x = x := by
  induction M with
  | nil => simp
  | cons v M ih =>
    obtain ⟨prev, fixed, _⟩ := valid
    have tail := ih prev (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => hr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have head : e v = v := by
      apply fixed
      apply Prod.ext (hc v (List.mem_cons_self ..))
      apply List.map_congr_left
      intro x hx
      have h := hr v (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx)
      rwa [tail x hx] at h
    intro x hx
    obtain rfl | hx := List.mem_cons.mp hx
    · exact head
    · exact tail x hx

variable [Fintype α]

noncomputable def cells (M : List α) : Finset (κ × List γ) := by
  classical
  exact univ.image (profile color rel M)

/-- Initially the color profiles are precisely the original colors. -/
theorem empty_cells_card [DecidableEq κ] :
    (cells color rel []).card = (univ.image color).card := by
  classical
  let lift (k : κ) : κ × List γ := (k, [])
  have img : cells color rel [] = (univ.image color).image lift := by
    rw [cells, image_image]
    ext point
    simp only [mem_image, mem_univ, true_and]
    exact Iff.rfl
  rw [img, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

noncomputable def repeated (M : List α) : Finset α := by
  classical
  exact univ.filter fun v => ¬Fixed color rel M v

private theorem cells_le (M : List α) : (cells color rel M).card ≤ Fintype.card α := by
  classical
  exact card_image_le.trans_eq (card_univ : (univ : Finset α).card = _)

private theorem grows {M : List α} {v : α} (witness : Splits color rel M v) :
    (cells color rel M).card < (cells color rel (v :: M)).card := by
  classical
  let drop (s : κ × List γ) : κ × List γ := (s.1, s.2.tail)
  have project (x : α) : drop (profile color rel (v :: M) x) = profile color rel M x := rfl
  have images : (cells color rel (v :: M)).image drop = cells color rel M := by
    rw [cells, cells, image_image]
    rfl
  rw [← images]
  refine lt_of_le_of_ne card_image_le ?_
  intro h
  have inj := card_image_iff.mp h
  obtain ⟨x,y,hxy,hne⟩ := witness
  have neweq := inj (mem_image_of_mem (profile color rel (v :: M)) (mem_univ x))
    (mem_image_of_mem (profile color rel (v :: M)) (mem_univ y))
    (by simpa only [project] using hxy)
  exact hne (List.cons.inj (congrArg Prod.snd neweq)).1

/-- A list of distinguishing markers spends one formerly repeated point per step. -/
theorem history_budget (M : List α) (h : History color rel M) :
    M.length + (cells color rel []).card ≤ (cells color rel M).card := by
  induction M with
  | nil => simp
  | cons v M ih =>
    obtain ⟨prev, _, split⟩ := h
    have first := ih prev
    have next := grows color rel split
    simp only [List.length_cons]
    omega

private theorem complete (M : List α) (h : History color rel M) :
    ∃ N, History color rel N ∧ Stable color rel N := by
  classical
  by_cases step : ∃ v, Fixed color rel M v ∧ Splits color rel M v
  · obtain ⟨v, fixed, split⟩ := step
    exact complete (v :: M) ⟨h, fixed, split⟩
  · exact ⟨M, h, fun v fixed split => step ⟨v, fixed, split⟩⟩
termination_by Fintype.card α - (cells color rel M).card
decreasing_by
  have a := grows color rel split
  have b := cells_le color rel (v :: M)
  omega

/-- Summing the size of every nontrivial cell costs at most twice the
number of points left after paying for one representative per cell. -/
theorem repeated_bound (M : List α) :
    (repeated color rel M).card + 2 * (cells color rel M).card ≤ 2 * Fintype.card α := by
  classical
  let f := profile color rel M
  let C := cells color rel M
  let R := repeated color rel M
  have on (x : α) : f x ∈ C := mem_image_of_mem _ (mem_univ x)
  have all := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := C) (f := f)
    (fun x _ => on x)
  have someRep := card_eq_sum_card_fiberwise (s := R) (t := C) (f := f)
    (fun x _ => on x)
  have each (k) (hk : k ∈ C) :
      (R.filter fun x => f x = k).card + 2 ≤ 2 * (univ.filter fun x => f x = k).card := by
    let F := univ.filter fun x => f x = k
    let T := R.filter fun x => f x = k
    change T.card + 2 ≤ 2 * F.card
    obtain ⟨v, _, hv⟩ := mem_image.mp hk
    have member (x : α) (hx : f x = k) : x ∈ F := by simpa [F] using hx
    have pos := (show F.Nonempty from ⟨v, member v hv⟩).card_pos
    by_cases hF : F.card = 1
    · obtain ⟨u, hu⟩ := card_eq_one.mp hF
      have collapse (x : α) (hx : f x = k) : x = u := by
        have hxu := member x hx
        simpa only [hu, mem_singleton] using hxu
      have empty : T = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hkx
        have rep := (mem_filter.mp hx).2
        apply rep
        intro y hy
        exact (collapse y (hy.trans hkx)).trans (collapse x hkx).symm
      simp [empty, hF]
    · have le : T.card ≤ F.card := card_le_card fun x hx => member x (mem_filter.mp hx).2
      omega
  have summed := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, ← someRep, ← all] at summed
  simpa [R, C, Nat.mul_comm] using summed

/-- The original colors that occur in the unresolved part. -/
noncomputable def residualColors (M : List α) : Finset κ := by
  classical
  exact (repeated color rel M).image color

/-- Every original color remaining unresolved has at least two unresolved points. -/
theorem residual_colors_cost (M : List α) :
    (residualColors color rel M).card + (cells color rel M).card ≤ Fintype.card α := by
  classical
  let R := repeated color rel M
  let S := residualColors color rel M
  have total := card_eq_sum_card_fiberwise (s := R) (t := S) (f := color)
    (fun _ hx => mem_image_of_mem color hx)
  have two (k : κ) (hk : k ∈ S) : 2 ≤ (R.filter fun x => color x = k).card := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp hk
    have hrep : ¬ Fixed color rel M x := (mem_filter.mp hx).2
    obtain ⟨y,hy,ne⟩ : ∃ y, profile color rel M y = profile color rel M x ∧ y ≠ x := by
      by_contra h
      apply hrep
      intro y hy
      by_contra ne
      exact h ⟨y,hy,ne⟩
    have hyr : y ∈ R := mem_filter.mpr
      ⟨mem_univ _, fun fixed => ne (fixed x hy.symm).symm⟩
    have ey : color y = k := (congrArg Prod.fst hy).trans ex
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨hx,ex⟩,y,mem_filter.mpr ⟨hyr,ey⟩,ne.symm⟩
  have charge := sum_le_sum two
  rw [← total] at charge
  have hcount : 2*S.card ≤ R.card := by simpa [Nat.mul_comm] using charge
  have hbound := repeated_bound color rel M
  change R.card + 2*(cells color rel M).card ≤ 2*Fintype.card α at hbound
  change S.card + (cells color rel M).card ≤ Fintype.card α
  omega

/-- The original colors sampled by the terminal comparison of the markers and residual cells. -/
noncomputable def sampledColors (M : List α) : Finset κ := by
  classical
  exact (M.toFinset.image color) ∪ residualColors color rel M

theorem sampled_colors_budget (M : List α) (h : History color rel M) :
    (sampledColors color rel M).card ≤ Fintype.card α - (cells color rel []).card := by
  classical
  have budget := history_budget color rel M h
  have residual := residual_colors_cost color rel M
  have bound : (M.toFinset.image color).card ≤ M.length :=
    card_image_le.trans (List.toFinset_card_le M)
  have union := card_union_le (M.toFinset.image color) (residualColors color rel M)
  change ((M.toFinset.image color) ∪ residualColors color rel M).card ≤ _
  omega

/-- The markers and the entire unresolved part fit within two initial excesses. -/
theorem exists_stable :
    ∃ M, History color rel M ∧ Stable color rel M ∧
      M.length + (Fintype.card α - (cells color rel M).card) ≤
        Fintype.card α - (cells color rel []).card ∧
      M.length + (repeated color rel M).card ≤ 2 * (Fintype.card α - (cells color rel []).card) := by
  obtain ⟨M, valid, stable⟩ := complete color rel [] trivial
  have budget := history_budget color rel M valid
  have cap := cells_le color rel M
  have cost := repeated_bound color rel M
  exact ⟨M, valid, stable, by omega, by omega⟩

#print axioms exists_stable
#print axioms sampled_colors_budget

end DeckTwins.Markers

