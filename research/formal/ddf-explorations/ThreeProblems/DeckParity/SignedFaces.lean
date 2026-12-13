import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.ZMod.Basic

/-!
# Parity transport for the signed face graph

Signs are exponents of −1 in the field with two elements. Relabeling a support
adds the parity of the inversions on that support. Removing one label changes
this parity by the sum of its old and new ranks. This proves compatibility with
the signed face incidence rule, including when a swap moves just one label of
a face. A swap reverses the sign on the full support and preserves the signs of
all singleton ports.
-/

namespace DeckParity

open Finset

variable {α : Type*} [LinearOrder α]

abbrev Bit := ZMod 2

/-- Parity of the zero-based position in the increasing list of labels. -/
def rankBit (s : Finset α) (i : α) : Bit :=
  ∑ j ∈ s, if j < i then 1 else 0

theorem rankBit_eq_card (s : Finset α) (i : α) :
    rankBit s i = ((s.filter (· < i)).card : Bit) := by
  simp [rankBit]

private def crossed (π : Equiv.Perm α) (i j : α) : Bit :=
  if i < j ∧ π j < π i then 1 else 0

/-- Parity of inversions of the restriction from a support to its image. -/
def inversions (π : Equiv.Perm α) (s : Finset α) : Bit :=
  ∑ i ∈ s, ∑ j ∈ s, crossed π i j

private theorem crossed_pair (π : Equiv.Perm α) {i j : α} (h : i ≠ j) :
    crossed π i j + crossed π j i =
      (if j < i then (1 : Bit) else 0) + (if π j < π i then 1 else 0) := by
  rcases h.lt_or_gt with h | h <;>
    rcases (π.injective.ne h.ne).lt_or_gt with h' | h' <;>
    simp [crossed, h, h.not_gt, h', h'.not_gt, CharTwo.add_self_eq_zero]

private theorem rankBit_insert {s : Finset α} {i : α} (hi : i ∉ s) (j : α) :
    rankBit (insert i s) j = (if i < j then 1 else 0) + rankBit s j :=
  sum_insert hi

theorem inversions_insert (π : Equiv.Perm α) {s : Finset α} {i : α} (hi : i ∉ s) :
    inversions π (insert i s) =
      inversions π s + (rankBit s i + rankBit (s.image π) (π i)) := by
  unfold inversions
  simp only [sum_insert hi, sum_add_distrib]
  have hzero : crossed π i i = 0 := by simp [crossed]
  rw [hzero, zero_add, add_comm _ (∑ x ∈ s, ∑ y ∈ s, crossed π x y), ← add_assoc,
    add_comm _ (∑ x ∈ s, ∑ y ∈ s, crossed π x y), add_assoc]
  congr 1
  unfold rankBit
  rw [sum_image π.injective.injOn, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j hj => crossed_pair π (fun he => hi (he ▸ hj))

theorem inversions_erase (π : Equiv.Perm α) {s : Finset α} {i : α} (hi : i ∈ s) :
    inversions π s =
      inversions π (s.erase i) + (rankBit s i + rankBit (s.image π) (π i)) := by
  have h := inversions_insert π (notMem_erase i s)
  rw [insert_erase hi] at h
  have h₁ : rankBit s i = rankBit (s.erase i) i := by
    simpa [insert_erase hi] using rankBit_insert (notMem_erase i s) i
  have h₂ : rankBit (s.image π) (π i) = rankBit ((s.erase i).image π) (π i) := by
    rw [image_erase π.injective]
    simpa [insert_erase (mem_image_of_mem π hi)] using
      rankBit_insert (notMem_erase (π i) (s.image π)) (π i)
  rw [h, h₁, h₂]

theorem inversions_symm (π : Equiv.Perm α) (s : Finset α) :
    inversions π.symm (s.image π) = inversions π s := by
  unfold inversions
  simp only [sum_image π.injective.injOn]
  rw [sum_comm]
  simp only [crossed, Equiv.symm_apply_apply, and_comm]

theorem inversions_fixed (π : Equiv.Perm α) {s : Finset α}
    (h : ∀ i ∈ s, π i = i) : inversions π s = 0 := by
  apply sum_eq_zero
  intro i hi
  apply sum_eq_zero
  intro j hj
  simp [crossed, h i hi, h j hj]
  exact le_of_lt

@[simp] theorem inversions_singleton (π : Equiv.Perm α) (i : α) :
    inversions π {i} = 0 := by
  simp only [inversions, sum_singleton, crossed, lt_self_iff_false, false_and, ite_false]

private theorem inversions_swap_insert {a b : α} (hab : a ≠ b) {s : Finset α}
    (ha : a ∉ s) (hb : b ∉ s) :
    inversions (Equiv.swap a b) (insert a (insert b s)) = 1 := by
  have fixed : ∀ i ∈ s, Equiv.swap a b i = i := fun _ hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hi)) (fun h => hb (h ▸ hi))
  have him : s.image (Equiv.swap a b) = s := (image_congr (g := id) fixed).trans image_id
  rw [inversions_insert _ (show a ∉ insert b s by simp [hab, ha]),
    inversions_insert _ hb, inversions_fixed _ fixed, image_insert, him,
    Equiv.swap_apply_left, Equiv.swap_apply_right, rankBit_insert hb, rankBit_insert ha,
    zero_add]
  have horder : (if b < a then (1 : Bit) else 0) + (if a < b then 1 else 0) = 1 := by
    rcases hab.lt_or_gt with h | h <;> simp [h, h.not_gt]
  calc
    _ = (rankBit s b + rankBit s b) + (rankBit s a + rankBit s a) +
        ((if b < a then 1 else 0) + (if a < b then 1 else 0)) := by ac_rfl
    _ = 1 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, horder, zero_add, zero_add]

/-- A transposition reverses every face containing both swapped labels. -/
theorem inversions_swap {s : Finset α} {a b : α} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    inversions (Equiv.swap a b) s = 1 := by
  have h := inversions_swap_insert hab (s := (s.erase a).erase b)
    (by simp) (by simp)
  rwa [insert_erase (mem_erase.mpr ⟨hab.symm, hb⟩), insert_erase ha] at h

abbrev Face (α : Type*) := Finset α × Bit

/-- The label must be present for an actual downward incidence. -/
def eraseAt (x : Face α) (i : α) : Face α :=
  (x.1.erase i, x.2 + rankBit x.1 i)

def Down (x y : Face α) : Prop :=
  ∃ i ∈ x.1, y = eraseAt x i

def Link (x y : Face α) : Prop := Down x y ∨ Down y x

def relabel (π : Equiv.Perm α) (x : Face α) : Face α :=
  (x.1.image π, x.2 + inversions π x.1)

@[simp] theorem relabel_singleton (π : Equiv.Perm α) (i : α) (b : Bit) :
    relabel π ({i}, b) = ({π i}, b) := by
  simp [relabel]

@[simp] theorem relabel_symm (π : Equiv.Perm α) (x : Face α) :
    relabel π.symm (relabel π x) = x := by
  rcases x with ⟨s, b⟩
  simp only [relabel, inversions_symm, CharTwo.add_cancel_right]
  simp [image_image, Function.comp_def]

def signedPerm (π : Equiv.Perm α) : Equiv.Perm (Face α) where
  toFun := relabel π
  invFun := relabel π.symm
  left_inv := relabel_symm π
  right_inv := relabel_symm π.symm

/-- Transport commutes with signed deletion, including deletions at the top. -/
theorem relabel_eraseAt (π : Equiv.Perm α) {x : Face α} {i : α} (hi : i ∈ x.1) :
    relabel π (eraseAt x i) = eraseAt (relabel π x) (π i) := by
  apply Prod.ext
  · exact image_erase π.injective _ _
  · change x.2 + rankBit x.1 i + inversions π (x.1.erase i) =
      x.2 + inversions π x.1 + rankBit (x.1.image π) (π i)
    rw [inversions_erase π hi, add_assoc, add_assoc x.2, add_assoc (inversions _ _),
      CharTwo.add_cancel_right, add_comm (rankBit x.1 i)]

theorem Down.relabelled (π : Equiv.Perm α) {x y : Face α} (h : Down x y) :
    Down (relabel π x) (relabel π y) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨π i, mem_image_of_mem π hi, relabel_eraseAt π hi⟩

@[simp] theorem down_relabel (π : Equiv.Perm α) (x y : Face α) :
    Down (relabel π x) (relabel π y) ↔ Down x y := by
  refine ⟨fun h => ?_, Down.relabelled π⟩
  simpa only [relabel_symm] using h.relabelled π.symm

@[simp] theorem link_relabel (π : Equiv.Perm α) (x y : Face α) :
    Link (relabel π x) (relabel π y) ↔ Link x y := by
  simp only [Link, down_relabel]

variable [Fintype α]

/-- Both signs occur on nonempty proper supports. Only ε occurs at the top. -/
def Core (ε : Bit) (x : Face α) : Prop :=
  x.1.Nonempty ∧ (x.1 = univ → x.2 = ε)

theorem core_swap_iff (ε : Bit) {a b : α} (hab : a ≠ b) (x : Face α) :
    Core ε x ↔ Core (ε + 1) (relabel (Equiv.swap a b) x) := by
  have him : x.1.image (Equiv.swap a b) = univ ↔ x.1 = univ := by
    rw [← (image_injective (Equiv.swap a b).injective).eq_iff (a := x.1) (b := univ),
      image_univ_equiv]
  simp only [Core, relabel, image_nonempty, him]
  apply and_congr_right
  intro _
  by_cases h : x.1 = univ
  · simp only [h, inversions_swap hab (mem_univ _) (mem_univ _), add_left_inj]
  · simp [h]

/-- A swap lifts to an explicit bijection of cores with opposite top signs. -/
def swapCore (ε : Bit) {a b : α} (hab : a ≠ b) :
    {x : Face α // Core ε x} ≃ {x : Face α // Core (ε + 1) x} :=
  (signedPerm (Equiv.swap a b)).subtypeEquiv (core_swap_iff ε hab)

theorem swapCore_link (ε : Bit) {a b : α} (hab : a ≠ b)
    (x y : {x : Face α // Core ε x}) :
    Link (swapCore ε hab x).val (swapCore ε hab y).val ↔ Link x.val y.val :=
  link_relabel (Equiv.swap a b) _ _

end DeckParity
