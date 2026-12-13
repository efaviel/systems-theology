import DeckLocal.RigidCorePairs

/-! If the automorphisms permute blocks simultaneously in all roles, every
block-weight vector is recovered by a polynomial of degree the number of blocks. -/

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {I G J T : Type*} [Fintype I] [Fintype G] [Fintype J] [Fintype T]

private theorem values_match (w v : J → ℕ) (products : ∀ c : ℤ,
    (∏ j, (c - (w j : ℤ))) = ∏ j, (c - (v j : ℤ))) :
    ∃ e : J ≃ J, ∀ j, w j = v (e j) := by
  classical
  let list := fun f : J → ℕ => univ.val.map fun j => (f j : ℤ)
  let poly := fun s : Multiset ℤ => (s.map fun z => (Polynomial.X - Polynomial.C z : Polynomial ℤ)).prod
  have value (c : ℤ) (f : J → ℕ) : (poly (list f)).eval c = ∏ j, (c - (f j : ℤ)) := by
    dsimp only [poly,list]
    rw [Multiset.map_map]
    change (∏ j : J, (Polynomial.X - Polynomial.C (f j : ℤ) : Polynomial ℤ)).eval c = _
    simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have eq : poly (list w) = poly (list v) :=
    Polynomial.funext fun c => (value c w).trans ((products c).trans (value c v).symm)
  have roots : list w = list v := by
    simpa only [poly,Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots eq
  have count (f : J → ℕ) (z : ℤ) : (list f).count z = Fintype.card {j // (f j : ℤ) = z} := by
    rw [Fintype.card_subtype,Multiset.count_map]
    simp only [eq_comm (a := z)]
    rfl
  let W := fun j => (w j : ℤ)
  let V := fun j => (v j : ℤ)
  have card (z : ℤ) : Fintype.card {j // W j = z} = Fintype.card {j // V j = z} := by
    rw [← count w z,← count v z,roots]
  let fibers := fun z => Fintype.equivOfCardEq (card z)
  let e := Equiv.ofFiberEquiv fibers
  refine ⟨e,fun j => ?_⟩
  have equal : (w j : ℤ) = v (e j) := (Equiv.ofFiberEquiv_map fibers j).symm
  exact_mod_cast equal

/-- The ordinary orbit moments recover all block vectors under a simultaneous
full symmetric group. Each block can have arbitrarily many roles. -/
theorem block_action_alignment (perm : G → I ≃ I) (idg : G)
    (role : T → J → I) (covered : ∀ i, ∃ t j, role t j = i)
    (preserves : ∀ g, ∃ e : J ≃ J, ∀ t j, perm g (role t j) = role t (e j))
    (full : ∀ e : J ≃ J, ∃ g : G, ∀ t j, perm g (role t j) = role t (e j))
    (w v : I → ℕ) (mom : HasMoments (fun g i => perm g i) w v (Fintype.card J)) :
    ∃ g : G, ∀ i, w i = v (perm g i) := by
  classical
  let B := 2 + (∑ i, w i) + ∑ i, v i
  let encode := fun (u : I → ℕ) (j : J) => ∑ t, digitWeight B t * u (role t j)
  have boundW (i : I) : w i < B := by
    have le := single_le_sum (f := w) (fun j _ => Nat.zero_le (w j)) (mem_univ i)
    dsimp [B]
    omega
  have boundV (i : I) : v i < B := by
    have le := single_le_sum (f := v) (fun j _ => Nat.zero_le (v j)) (mem_univ i)
    dsimp [B]
    omega
  let L := fun j : J => ∑ t, C (digitWeight B t : ℤ) * X (role t j)
  have degree (j : J) : (L j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro t _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
  let P := fun c : ℤ => ∏ j, (C c - L j)
  have pd (c : ℤ) : (P c).totalDegree ≤ Fintype.card J := by
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j : J, 1 := sum_le_sum fun j _ =>
        (totalDegree_sub _ _).trans (max_le (by simp only [totalDegree_C,Nat.zero_le]) (degree j))
      _ = _ := by simp
  have pe (c : ℤ) (u : I → ℕ) : eval (fun i => (u i : ℤ)) (P c) = ∏ j, (c - (encode u j : ℤ)) := by
    simp [P,L,encode]
  have products (c : ℤ) : (∏ j, (c - (encode w j : ℤ))) = ∏ j, (c - (encode v j : ℤ)) := by
    have invariant (u : I → ℕ) (g : G) : eval (fun i => (u (perm g i) : ℤ)) (P c) = eval (fun i => (u i : ℤ)) (P c) := by
      obtain ⟨e,he⟩ := preserves g
      rw [pe c (fun i => u (perm g i)),pe]
      apply Fintype.prod_equiv e
      intro j
      simp only [encode,he]
    simpa only [pe] using invariant_value perm idg w v _ mom (P c) (pd c) invariant
  obtain ⟨e,he⟩ := values_match (encode w) (encode v) products
  obtain ⟨g,hg⟩ := full e
  refine ⟨g,fun i => ?_⟩
  obtain ⟨t,j,rfl⟩ := covered i
  have same := digit_injective B (by dsimp [B]; omega)
    (fun z => w (role z j)) (fun z => v (role z (e j)))
    (fun z => boundW _) (fun z => boundV _) (he j)
  rw [hg]
  exact congrFun same t

#print axioms block_action_alignment

end DeckLocal.RigidCore

