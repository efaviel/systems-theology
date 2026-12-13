import DeckFork.SeventeenAnchorFew

/-! Repeated anchor tuples with one common nonzero marker weight.
Four marker moments recover the support in an arbitrary mate. The
number of marked tuples, rather than all possible witnesses to the
marker, is the budget for aligning the populations. -/

namespace ThreeProblems.Core.WeightedAnchors

open Finset DeckFork DeckFork.SeventeenAnchor DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {M V : Type} [Fintype M] [Fintype V] {n k : ℕ}
  {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private theorem poly {A : Type} [Fintype A] (f : A → ℤ) (c : ℤ) :
    (∑ x,(f x*(f x-c))^2)=(∑ x,f x^4)-2*c*(∑ x,f x^3)+c^2*(∑ x,f x^2) := by
  rw [Finset.mul_sum,Finset.mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  ring

private theorem quantized {A B : Type} [Fintype A] [Fintype B] (f : A → ℤ) (g : B → ℤ) (c : ℤ)
    (binary : ∀ x,f x=0 ∨ f x=c) (two : ∑ x,f x^2=∑ y,g y^2)
    (three : ∑ x,f x^3=∑ y,g y^3) (four : ∑ x,f x^4=∑ y,g y^4) :
    ∀ y,g y=0 ∨ g y=c := by
  have zero : (∑ y,(g y*(g y-c))^2)=0 := by
    rw [poly,←two,←three,←four,←poly]
    exact sum_eq_zero (fun x _ => by rcases binary x with h|h <;> simp [h])
  intro y
  have value := (sum_eq_zero_iff_of_nonneg (fun j (_ : j∈(univ : Finset B)) => sq_nonneg (g j*(g j-c)))).mp zero y (mem_univ _)
  simpa [sub_eq_zero] using value

private theorem magnitude (deck : SameDeck r s k) (room : k ≤ n) (G : Probe (M ⊕ V)) (c : ℤ)
    (four : Fintype.card M+4*Fintype.card V ≤ k)
    (source : ∀ a,rooted r G a=0 ∨ rooted r G a=c) : ∀ b,rooted s G b=0 ∨ rooted s G b=c := by
  have obs := observes_of_sameDeck deck room
  let D := glue G G
  have d2 := obs _ D (by simp only [Fintype.card_sum]; omega)
  have d3 := obs _ (glue G D) (by simp only [Fintype.card_sum]; omega)
  have d4 := obs _ (glue D D) (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted] at d2 d3 d4
  simp only [D,rooted_glue] at d2 d3 d4
  apply quantized _ _ c source
  · simpa only [pow_two] using d2
  · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using d3
  · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using d4

def selected (q : Fin n → Fin n → Prop) [DecidableRel q] (G : Probe (M ⊕ V)) (c : ℤ) :=
  univ.filter (fun a => rooted q G a=c)

private theorem take_mass {A : Type} [Fintype A] (f t : A → ℤ) (c : ℤ) (binary : ∀ x,f x=0 ∨ f x=c) :
    ∑ x,f x*t x = c*∑ x∈univ.filter (fun x => f x=c),t x := by
  classical
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : f x=c
  · simp [h]
  · rw [ite_eq_right_iff.mpr (fun e => (h e).elim),(binary x).resolve_right h,zero_mul,mul_zero]

theorem selected_test (deck : SameDeck r s k) (room : k ≤ n) (G : Probe (M ⊕ V)) {c : ℤ} (nc : c≠0)
    (four : Fintype.card M+4*Fintype.card V ≤ k) (source : ∀ a,rooted r G a=0 ∨ rooted r G a=c)
    {X : Type} [Fintype X] (P : Probe (M ⊕ X)) (budget : Fintype.card M+Fintype.card V+Fintype.card X ≤ k) :
    ∑ a∈selected r G c,rooted r P a=∑ b∈selected s G c,rooted s P b := by
  have target := magnitude deck room G c four source
  have obs := observes_of_sameDeck deck room _ (glue G P) (by simp only [Fintype.card_sum]; omega)
  rw [total_rooted,total_rooted] at obs
  simp only [rooted_glue] at obs
  exact mul_left_cancel₀ nc ((take_mass _ _ c source).symm.trans (obs.trans (take_mass _ _ c target)))

theorem selected_multiset (deck : SameDeck r s k) (room : k ≤ n) (G : Probe (M ⊕ V)) {c : ℤ} (nc : c≠0)
    (four : Fintype.card M+4*Fintype.card V ≤ k) (source : ∀ a,rooted r G a=0 ∨ rooted r G a=c)
    (w : Tag M → ℕ) (budget : Fintype.card M+Fintype.card V+(selected r G c).card ≤ k) :
    (univ : Finset ↥(selected r G c)).val.map (fun a => score w r a.val)=
    (univ : Finset ↥(selected s G c)).val.map (fun a => score w s a.val) := by
  classical
  have moments (j : ℕ) (allow : j ≤ (selected r G c).card) :
      ∑ a∈selected r G c,score w r a^j=∑ b∈selected s G c,score w s b^j := by
    have h := selected_test deck room G nc four source (powerTag w j) (by simp only [Fintype.card_fin]; omega)
    simp only [powerTag_value] at h
    exact_mod_cast h
  apply DeckLocal.CoreBound.multiset_eq_of_powers
  · simpa using moments 0 (Nat.zero_le _)
  · intro j hj
    simp only [Fintype.card_coe] at hj
    rw [univ_eq_attach,univ_eq_attach,Finset.sum_attach (selected r G c) (fun a => score w r a^j),
      Finset.sum_attach (selected s G c) (fun a => score w s a^j)]
    exact moments j hj

theorem selected_match (deck : SameDeck r s k) (room : k ≤ n) (G : Probe (M ⊕ V)) {c : ℤ} (nc : c≠0)
    (four : Fintype.card M+4*Fintype.card V ≤ k) (source : ∀ a,rooted r G a=0 ∨ rooted r G a=c)
    (budget : Fintype.card M+Fintype.card V+(selected r G c).card ≤ k)
    (a : M → Fin n) (ha : rooted r G a=c) :
    ∃ b, rooted s G b=c ∧ ∀ t,population r a t=population s b t := by
  classical
  let L := (univ : Finset (Tag M)).toList
  let w := digitsWeight (n+2) L
  have both := selected_multiset deck room G nc four source w budget
  have ma : a∈selected r G c := mem_filter.mpr ⟨mem_univ _,ha⟩
  have mem : score w r a∈(univ : Finset ↥(selected r G c)).val.map (fun z => score w r z.val) :=
    Multiset.mem_map.mpr ⟨⟨a,ma⟩,mem_univ _,rfl⟩
  obtain ⟨b,_,eq⟩ := Multiset.mem_map.mp (both ▸ mem)
  refine ⟨b.val,(mem_filter.mp b.property).2,?_⟩
  have codes := eq.symm
  change score (digitsWeight (n+2) L) r a = score (digitsWeight (n+2) L) s b.val at codes
  rw [digitsWeight_score,digitsWeight_score] at codes
  have bounded (q : Fin n → Fin n → Prop) [DecidableRel q] (z : M → Fin n) :
      ∀ x∈L.map (population q z),x < n+2 := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    have lim := population_le q z t
    omega
  have eqn := Nat.ofDigits_inj_of_len_eq (by omega : 1 < n+2) (by simp) (bounded r a) (bounded s b.val) codes
  exact fun t => List.map_inj_left.mp eqn t (by simp [L] : t∈L)

#print axioms selected_test
#print axioms selected_match

end
end ThreeProblems.Core.WeightedAnchors
