import DeckLocal.RigidCoreAtomicMoments
import DeckLocal.RigidCoreRectangle

/-! An arbitrarily weighted bipartite matching with t component types
is reconstructed by its ordinary (2t+1)-point deck. -/

namespace DeckLocal.RigidCore

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {J : Type*} [Fintype J]

theorem align_rectangles (w v : J → Bool → ℕ) (pw : ∀ j t, 0 < w j t) (pv : ∀ j t, 0 < v j t)
    (rect : ∀ p q : ℕ, p+q+1 ≤ 2*Fintype.card J →
      (∑ j, w j false^(p+1)*w j true^(q+1)) = ∑ j, v j false^(p+1)*v j true^(q+1)) :
    ∃ e : J ≃ J, ∀ j, w j = v (e j) := by
  let mass := fun u : Bool → ℕ => (u false : ℤ) * (u true : ℤ)
  apply weighted_profiles_identified w v mass
  · exact fun j => mul_ne_zero (by exact_mod_cast (pw j false).ne') (by exact_mod_cast (pw j true).ne')
  · exact fun j => mul_ne_zero (by exact_mod_cast (pv j false).ne') (by exact_mod_cast (pv j true).ne')
  · intro d bound
    have h := rect (d false) (d true) (by simpa only [Fintype.sum_bool,add_comm (d true)] using bound)
    have value (u : J → Bool → ℕ) :
        (∑ j, mass (u j) * ∏ i, (u j i : ℤ)^d i) =
        ((∑ j, u j false^(d false+1)*u j true^(d true+1) : ℕ) : ℤ) := by
      push_cast
      apply sum_congr rfl
      intro j _
      simp only [mass,Fintype.prod_bool,pow_succ]
      ring
    rw [value,value,h]

theorem matching_reconstruct {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    [Nontrivial J] (deck : SameDeck r s k) (hkn : k ≤ n)
    (cr : Fin n → J ⊕ J) (onto : Function.Surjective cr) (pr : ∀ x y, r x y ↔ pairedRelation false (cr x) (cr y))
    (budget : 2 * Fintype.card J < k) : Nonempty (r ≃r s) := by
  classical
  let H := @pairedRelation J false
  let m := quotient_model (paired_free false) cr onto pr
  obtain ⟨f⟩ := quotient_of_small deck hkn (by rw [Fintype.card_congr m.toEquiv,Fintype.card_sum]; omega)
  let cs := m.toEquiv ∘ f.toEquiv.symm ∘ classOf s
  have ps (x y : Fin n) : s x y ↔ H (cs x) (cs y) :=
    ((quotient_pull s x y).symm.trans f.symm.map_rel_iff.symm).trans m.map_rel_iff.symm
  have sur : Function.Surjective cs := m.toEquiv.surjective.comp (f.toEquiv.symm.surjective.comp (class_onto s))
  let weights := fun (c : Fin n → J ⊕ J) j t => fiberSize c (crownRole t j)
  have pos (c : Fin n → J ⊕ J) (on : Function.Surjective c) (j : J) (t : Bool) : 0 < weights c j t := by
    obtain ⟨x,hx⟩ := on (crownRole t j)
    exact Nat.card_pos_iff.mpr ⟨⟨x,hx⟩,inferInstance⟩
  have rect (p q : ℕ) (bound : p+q+1 ≤ 2*Fintype.card J) :
      (∑ j, weights cr j false^(p+1)*weights cr j true^(q+1)) =
        ∑ j, weights cs j false^(p+1)*weights cs j true^(q+1) := by
    let P := Fin (p+1)
    let Q := Fin (q+1)
    have h := strongCount_eq deck hkn (@rectRel P Q) (by simp only [Fintype.card_sum,Fintype.card_fin,P,Q]; omega)
    rw [matching_rectangle (0 : P) (0 : Q) r cr pr,matching_rectangle (0 : P) (0 : Q) s cs ps] at h
    simpa only [P,Q,Fintype.card_fin,weights,crownRole] using h
  obtain ⟨e,he⟩ := align_rectangles _ _ (pos _ onto) (pos _ sur) rect
  obtain ⟨g,hg⟩ := paired_full false e
  let adjusted := g.toEquiv.symm ∘ cs
  have ps' (x y : Fin n) : s x y ↔ H (adjusted x) (adjusted y) := (ps x y).trans g.symm.map_rel_iff.symm
  apply isomorphic_of_fibers cr adjusted pr ps'
  intro i
  have eq : Nat.card {x // adjusted x = i} = fiberSize cs (g i) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => g.toEquiv.symm_apply_eq)
  have sizes (t : Bool) (j : J) : fiberSize cr (crownRole t j) = fiberSize cs (g (crownRole t j)) := by
    rw [hg]
    exact congrFun (he j) t
  rcases i with j|j
  · exact (sizes false j).trans eq.symm
  · exact (sizes true j).trans eq.symm

#print axioms align_rectangles
#print axioms matching_reconstruct

end DeckLocal.RigidCore

