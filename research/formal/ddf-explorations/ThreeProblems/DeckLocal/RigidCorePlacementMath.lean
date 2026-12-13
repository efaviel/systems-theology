import DeckLocal.RigidCorePolynomials

namespace DeckLocal.RigidCore

open Finset MvPolynomial

variable {I G : Type*} [Fintype I] [Fintype G]

noncomputable def weightOrbit (perm : G → I ≃ I) (w : I → ℕ) : Finset (I → ℕ) := by
  classical exact univ.image fun g => fun i => w (perm g i)

private def normSq (u : I → ℕ) : ℤ := ∑ i, (u i : ℤ)^2

private def dot (u v : I → ℕ) : ℤ := ∑ i, (u i : ℤ) * v i

private theorem norm_comp (u : I → ℕ) (e : I ≃ I) :
    normSq (fun i => u (e i)) = normSq u :=
  Equiv.sum_comp e (fun i => (u i : ℤ)^2)

private theorem dot_self (u : I → ℕ) : dot u u = normSq u := by simp [dot,normSq,pow_two]

private theorem sphere_gap (u v : I → ℕ) :
    (∑ i, ((u i : ℤ) - v i)^2) = normSq u + normSq v - 2 * dot u v := by
  have point (i : I) : ((u i : ℤ) - v i)^2 = (u i : ℤ)^2 + (v i : ℤ)^2 - 2 * ((u i : ℤ) * v i) := by ring
  simp only [point,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,normSq,dot]

private theorem norm_eq_of_two_moments (perm : G → I ≃ I) (idg : G)
    (w v : I → ℕ) (b : ℕ) (two : 2 ≤ b)
    (mom : HasMoments (fun g i => perm g i) w v b) : normSq w = normSq v := by
  classical
  have diagonal (i : I) :
      (∑ g, w (perm g i)^2) = ∑ g, v (perm g i)^2 := by
    let d := fun j : I => if j = i then 2 else 0
    have deg : ∑ j, d j ≤ b := by simpa [d] using two
    have atPoint (u : I → ℕ) (g : G) : (∏ j, u (perm g j)^d j) = u (perm g i)^2 := by
      rw [Finset.prod_eq_single i (fun j _ h => by simp [d,h]) (by simp)]
      simp [d]
    simpa only [atPoint] using mom d deg
  have tot : (∑ g, ∑ i, w (perm g i)^2) = ∑ g, ∑ i, v (perm g i)^2 := by
    calc
      _ = ∑ i, ∑ g, w (perm g i)^2 := Finset.sum_comm
      _ = ∑ i, ∑ g, v (perm g i)^2 := sum_congr rfl (fun i _ => diagonal i)
      _ = _ := Finset.sum_comm
  have reindex (u : I → ℕ) (g : G) :
      (∑ i, u (perm g i)^2) = ∑ i, u i^2 := Equiv.sum_comp (perm g) fun i => u i^2
  simp_rw [reindex] at tot
  simp only [sum_const,card_univ,nsmul_eq_mul] at tot
  have h := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos_iff.mpr ⟨idg⟩) tot
  unfold normSq
  exact_mod_cast h

private noncomputable def spherePolynomial (U : Finset (I → ℕ)) (N : ℤ) : MvPolynomial I ℤ :=
  ∏ u ∈ U, (C N - ∑ i, C (u i : ℤ) * X i)

private theorem sphere_degree (U : Finset (I → ℕ)) (N : ℤ) :
    (spherePolynomial U N).totalDegree ≤ U.card := by
  classical
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _u ∈ U, 1 := by
      apply sum_le_sum
      intro u _
      apply (totalDegree_sub _ _).trans
      apply max_le (by simp only [totalDegree_C,Nat.zero_le])
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X])
    _ = _ := by simp

private theorem sphere_eval (U : Finset (I → ℕ)) (N : ℤ) (z : I → ℕ) :
    eval (fun i => (z i : ℤ)) (spherePolynomial U N) = ∏ u ∈ U, (N - dot u z) := by
  simp [spherePolynomial,dot]

/-- On a sphere, the linear form tangent at u exposes u alone.
An orbit of r distinct vectors is therefore recovered by moments through r
as soon as those moments include the squared norm. -/
theorem orbit_placements_identified (perm : G → I ≃ I) (idg : G)
    (unit : ∀ i, perm idg i = i) (w v : I → ℕ)
    (two : 2 ≤ (weightOrbit perm w).card)
    (mom : HasMoments (fun g i => perm g i) w v (weightOrbit perm w).card) :
    ∃ g : G, ∀ i, w (perm g i) = v i := by
  classical
  let U := weightOrbit perm w
  let N := normSq w
  let p := spherePolynomial U N
  have norms := norm_eq_of_two_moments perm idg w v _ two mom
  have inU (g : G) : (fun i => w (perm g i)) ∈ U := Finset.mem_image_of_mem _ (mem_univ g)
  have normU (u : I → ℕ) (hu : u ∈ U) : normSq u = N := by
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hu
    exact norm_comp _ _
  have targetNorm (g : G) : normSq (fun i => v (perm g i)) = N :=
    (norm_comp _ _).trans norms.symm
  have zero (g : G) : eval (fun i => (w (perm g i) : ℤ)) p = 0 := by
    rw [show p = spherePolynomial U N by rfl,sphere_eval]
    apply Finset.prod_eq_zero (inU g)
    rw [dot_self,normU _ (inU g),sub_self]
  have positive (g : G) : 0 ≤ eval (fun i => (v (perm g i) : ℤ)) p := by
    rw [show p = spherePolynomial U N by rfl,sphere_eval]
    apply Finset.prod_nonneg
    intro u hu
    have gap := sphere_gap u (fun i => v (perm g i))
    rw [normU _ hu,targetNorm g] at gap
    have nn : 0 ≤ ∑ i, ((u i : ℤ) - v (perm g i))^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    omega
  have sums := eval_moments _ _ _ _ mom p (sphere_degree U N)
  have targetZero : (∑ g, eval (fun i => (v (perm g i) : ℤ)) p) = 0 :=
    sums.symm.trans (sum_eq_zero fun g _ => zero g)
  have atIdentity := (sum_eq_zero_iff_of_nonneg fun g _ => positive g).mp targetZero idg (mem_univ idg)
  have vanishes : eval (fun i => (v i : ℤ)) (spherePolynomial U N) = 0 := by
    simpa only [unit] using atIdentity
  rw [sphere_eval] at vanishes
  obtain ⟨u,hu,hzero⟩ := Finset.prod_eq_zero_iff.mp vanishes
  have gap := sphere_gap u v
  rw [normU _ hu,← norms] at gap
  have eqSq : (∑ i, ((u i : ℤ) - v i)^2) = 0 := by dsimp [N] at hzero gap; omega
  have same (i : I) : u i = v i := by
    have h := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((u j : ℤ) - v j)).mp eqSq i (mem_univ i)
    have e : (u i : ℤ) = v i := by nlinarith
    exact_mod_cast e
  obtain ⟨g,_,hg⟩ := Finset.mem_image.mp hu
  exact ⟨g,fun i => (congrFun hg i).trans (same i)⟩

#print axioms orbit_placements_identified

end DeckLocal.RigidCore
