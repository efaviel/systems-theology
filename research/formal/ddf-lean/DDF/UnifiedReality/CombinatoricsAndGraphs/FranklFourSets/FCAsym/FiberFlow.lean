import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCUpper.NinePetal

/-!
# Singleton boundaries on a three-dimensional cube

A missing vertex whose top is present can be routed to a singleton boundary.
The three-dimensional constant is seven thirds. The proof checks the eight
membership bits in one cube and sums over the outside traces.
-/

namespace FCAsym
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α : Type} [DecidableEq α]

private def entering (p q : Bool) : ℕ := if !p && q then 1 else 0

private theorem cube_bits (o a b c ab ac bc abc : Bool) :
    3 * (entering o abc + entering a abc + entering b abc + entering c abc +
      entering ab abc + entering ac abc + entering bc abc) ≤
    7 * (entering o a + entering o b + entering o c +
      entering a ab + entering a ac + entering b ab + entering b bc +
      entering c ac + entering c bc + entering ab abc + entering ac abc +
      entering bc abc) := by
  decide +revert

private theorem cube_flow (T : Finset α) (hT : T.card = 3) (f : Finset α → Bool) :
    3 * (∑ s ∈ T.powerset, entering (f s) (f T)) ≤
    7 * (∑ x ∈ T, ∑ s ∈ T.powerset, if x ∈ s then 0 else entering (f s) (f (insert x s))) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  have h := cube_bits (f ∅) (f {a}) (f {b}) (f {c}) (f {a,b}) (f {a,c}) (f {b,c}) (f {a,b,c})
  have self (p : Bool) : entering p p = 0 := by cases p <;> rfl
  have singleton (f : Finset α → ℕ) : (∑ s ∈ ({c} : Finset α).powerset, f s) = f ∅ + f {c} := by
    simpa only [powerset_empty,sum_singleton,insert_empty_eq] using sum_powerset_insert (notMem_empty c) f
  simp [sum_powerset_insert, singleton, hab,hac,hbc, Ne.symm hab, Ne.symm hac,
    Ne.symm hbc, insert_comm b a, insert_comm c a, pair_comm b a, pair_comm c a, pair_comm c b, self] 
  omega

variable [Fintype α]

private theorem split_cube (T : Finset α) (f : Finset α → ℕ) :
    (∑ a, f a) = ∑ o ∈ (univ \ T).powerset, ∑ s ∈ T.powerset, f (o ∪ s) := by
  rw [← sum_product']
  apply sum_bij' (fun a _ => (a \ T,a ∩ T)) (fun d _ => d.1 ∪ d.2)
  · intro a _
    exact mem_product.mpr ⟨mem_powerset.mpr ((fun _ hv => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩)),
      mem_powerset.mpr inter_subset_right⟩
  · exact fun _ _ => mem_univ _
  · intro a _
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  · rintro ⟨o,s⟩ h
    obtain ⟨ho,hs⟩ := mem_product.mp h
    have out := mem_powerset.mp ho
    have ins := mem_powerset.mp hs
    apply Prod.ext <;> ext x <;> simp only [mem_sdiff,mem_union,mem_inter]
    · have h' : x ∈ o → x ∉ T := fun hx => (mem_sdiff.mp (out hx)).2
      have h'' : x ∈ s → x ∈ T := fun hx => ins hx
      tauto
    · have h' : x ∈ o → x ∉ T := fun hx => (mem_sdiff.mp (out hx)).2
      have h'' : x ∈ s → x ∈ T := fun hx => ins hx
      tauto
  · intro a _
    congr 1
    ext x
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto

def singletonHigh (B : Family α) (x : α) : Family α :=
  univ.filter fun v => x ∉ v ∧ v ∉ B ∧ insert x v ∈ B

def singletonLow (B : Family α) (x : α) : Family α :=
  B.filter fun v => x ∉ v ∧ insert x v ∉ B

def topPresent (B : Family α) (T : Finset α) : Family α :=
  univ.filter fun v => v ∉ B ∧ v ∪ T ∈ B

/-- The entering singleton edges of the triple bound its missing lower traces. -/
theorem triple_boundary (B : Family α) (T : Finset α) (hT : T.card = 3) :
    3 * (topPresent B T).card ≤ 7 * ∑ x ∈ T, (singletonHigh B x).card := by
  let f (v : Finset α) := decide (v ∈ B)
  have lhs : (topPresent B T).card = ∑ v, entering (f v) (f (v ∪ T)) := by
    unfold topPresent
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    simp [f,entering]
  have rhs (x : α) : (singletonHigh B x).card =
      ∑ v, if x ∈ v then 0 else entering (f v) (f (insert x v)) := by
    unfold singletonHigh
    rw [card_filter]
    apply sum_congr rfl
    intro v _
    by_cases hx : x ∈ v <;> simp [hx,f,entering]
  rw [lhs,split_cube]
  simp_rw [rhs,split_cube T]
  rw [sum_comm (s := T),mul_sum,mul_sum]
  apply sum_le_sum
  intro o ho
  have out := mem_powerset.mp ho
  have h := cube_flow T hT (fun s => f (o ∪ s))
  convert h using 2
  · apply sum_congr rfl
    intro s hs
    rw [union_assoc,union_eq_right.mpr (mem_powerset.mp hs)]
  · apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro s _
    have hxo : x ∉ o := fun hxo => (mem_sdiff.mp (out hxo)).2 hx
    simp [hxo,union_insert]

end FCAsym
