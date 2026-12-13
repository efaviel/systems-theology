import Mathlib

/-! # Satellite score as a sum over directed Boolean cube edges -/

namespace Core.CommonCube

open Finset

variable {β : Type} [Fintype β] [DecidableEq β]

private theorem at_coordinate (a : Finset β → ℤ) (y : β) :
    (∑ U : Finset β, if y ∈ U then a U else -a U) =
      ∑ U : Finset β, if y ∈ U then a U - a (U.erase y) else 0 := by
  classical
  let V := (univ : Finset β).erase y
  have hy : y ∉ V := notMem_erase _ _
  have all : insert y V = univ := insert_erase (mem_univ _)
  have cube : (univ : Finset (Finset β)) = (insert y V).powerset := by rw [all,powerset_univ]
  rw [cube,sum_powerset_insert hy,sum_powerset_insert hy]
  have skip (U : Finset β) (h : U ∈ V.powerset) : y ∉ U := fun hmem => hy (mem_powerset.mp h hmem)
  simp only [mem_insert_self,ite_true]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  simp [skip U hU,erase_insert (skip U hU)]
  ring

theorem edge_sum (a : Finset β → ℤ) :
    (∑ y : β, ∑ U : Finset β, if y ∈ U then a U else -a U) =
      ∑ U : Finset β, ∑ y ∈ U, (a U - a (U.erase y)) := by
  simp_rw [at_coordinate a]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [← sum_filter]
  simp

theorem singleton_sum (β : Type) [Fintype β] [DecidableEq β] :
    (∑ U : Finset β, if U.card = 1 then (1 : ℤ) else 0) = (Fintype.card β : ℤ) := by
  classical
  rw [← sum_filter]
  have eq : (univ.filter fun U : Finset β => U.card = 1) =
      (univ : Finset β).powersetCard 1 := by ext U; simp
  rw [eq]
  simp

#print axioms edge_sum
#print axioms singleton_sum

end Core.CommonCube
