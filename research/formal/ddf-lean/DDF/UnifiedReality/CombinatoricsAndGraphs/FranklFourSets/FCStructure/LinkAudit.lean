import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.CubeAvoid
import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-!
# The holes of a stable test in its upward closure

An omitted cube vertex above a member has a root whose selected link
petals are all absent. Harris-Kleitman bounds each such event relative
to the upward closure. A disjoint triple costs the factor seven eighths.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
variable {α : Type} [DecidableEq α]

def LinkPacking (G : Family α) (x : α) (P : Family α) : Prop :=
  (∀ t ∈ P, t.card = 3 ∧ x ∉ t ∧ insert x t ∈ G) ∧
  ∀ t ∈ P, ∀ q ∈ P, t ≠ q → Disjoint t q

variable [Fintype α]

def upper (B : Family α) : Family α := univ.filter fun w => ∃ u ∈ B, u ⊆ w

@[simp] theorem mem_upper (w : Finset α) (B : Family α) :
    w ∈ upper B ↔ ∃ u ∈ B, u ⊆ w := by simp [upper]

theorem upper_isUpper (B : Family α) : IsUpperSet (upper B : Set (Finset α)) := by
  intro a b h ha
  obtain ⟨u,hu,ha'⟩ := (mem_upper _ _).mp ha
  exact (mem_upper _ _).mpr ⟨u,hu,ha'.trans h⟩

theorem avoid_isLower (P : Family α) : IsLowerSet (avoid univ P : Set (Finset α)) := by
  intro a b h hb
  obtain ⟨_,ha⟩ := mem_avoid.mp hb
  exact mem_avoid.mpr ⟨subset_univ _,fun t ht sub => ha t ht (sub.trans h)⟩

theorem hole_cover {G B : Family α} (st : StableTest G B) (P : α → Family α)
    (row : ∀ x, LinkPacking G x (P x)) :
    upper B \ B ⊆ univ.biUnion (fun x => upper B ∩ avoid univ (P x)) := by
  intro w hw
  obtain ⟨hwU,hwB⟩ := mem_sdiff.mp hw
  let inside := B.filter (· ⊆ w)
  obtain ⟨u,hu,huw⟩ := (mem_upper _ _).mp hwU
  have ne : inside.Nonempty := ⟨u,mem_filter.mpr ⟨hu,huw⟩⟩
  obtain ⟨m,hm,maximal⟩ := exists_max_image inside Finset.card ne
  obtain ⟨hmB,hmw⟩ := mem_filter.mp hm
  have gap : ¬ w ⊆ m := fun h => hwB ((Subset.antisymm h hmw) ▸ hmB)
  obtain ⟨x,hxw,hxm⟩ := not_subset.mp gap
  refine mem_biUnion.mpr ⟨x,mem_univ _,mem_inter.mpr ⟨hwU,mem_avoid.mpr ⟨subset_univ _,?_⟩⟩⟩
  intro t ht htw
  have block := (row x).1 t ht
  have inside' : m ∪ insert x t ∈ inside := mem_filter.mpr
    ⟨st.2 _ hmB _ block.2.2, union_subset hmw (insert_subset hxw htw)⟩
  have eq := eq_of_subset_of_card_le subset_union_left (maximal _ inside')
  exact hxm (eq.symm ▸ mem_union_right m (mem_insert_self x t))

theorem relative_holes {G B : Family α} (st : StableTest G B) (r : ℕ)
    (P : α → Family α) (row : ∀ x, LinkPacking G x (P x))
    (size : ∀ x, (P x).card = r) :
    (upper B \ B).card * 8^r ≤ Fintype.card α * (upper B).card * 7^r := by
  let C := fun x => upper B ∩ avoid univ (P x)
  have covered : (upper B \ B).card ≤ ∑ x, (C x).card :=
    (card_le_card (hole_cover st P row)).trans card_biUnion_le
  have one (x : α) : (C x).card*8^r ≤ (upper B).card*7^r := by
    have h := (upper_isUpper B).card_inter_le_finset (avoid_isLower (P x))
    have count := avoid_count univ (P x) (fun p hp => ((row x).1 p hp).1)
      (fun _ _ => subset_univ _) (row x).2
    rw [size,card_univ] at count
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^Fintype.card α)
    calc
      _ = (2^Fintype.card α * (C x).card)*8^r := by ring
      _ ≤ ((upper B).card*(avoid univ (P x)).card)*8^r := Nat.mul_le_mul_right _ h
      _ = (upper B).card*(2^Fintype.card α * 7^r) := by rw [Nat.mul_assoc,count]
      _ = _ := by ring
  calc
    _ ≤ (∑ x, (C x).card)*8^r := Nat.mul_le_mul_right _ covered
    _ = ∑ x, (C x).card*8^r := sum_mul ..
    _ ≤ ∑ _x : α, (upper B).card*7^r := sum_le_sum (fun x _ => one x)
    _ = _ := by simp [Nat.mul_assoc]

theorem quarter_holes {G B : Family α} (st : StableTest G B) (r : ℕ)
    (P : α → Family α) (row : ∀ x, LinkPacking G x (P x))
    (size : ∀ x, (P x).card = r) (threshold : 4*Fintype.card α*7^r ≤ 8^r) :
    4*(upper B \ B).card ≤ (upper B).card := by
  have count := relative_holes st r P row size
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^r)
  calc
    _ = 4*((upper B \ B).card * 8^r) := by ring
    _ ≤ 4*(Fintype.card α*(upper B).card*7^r) := Nat.mul_le_mul_left _ count
    _ = (upper B).card*(4*Fintype.card α*7^r) := by ring
    _ ≤ (upper B).card*8^r := Nat.mul_le_mul_left _ threshold
    _ = _ := by ring

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkAudit



