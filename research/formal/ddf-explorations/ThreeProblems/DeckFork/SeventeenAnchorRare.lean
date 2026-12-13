import DeckFork.SeventeenAnchorCells

/-! A single signature which occurs at only one of arbitrarily many root
embeddings singles out that embedding using first and second moments. The
signature itself may have arbitrary positive multiplicity at that root. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

private theorem only_dot {A : Type*} [DecidableEq A] (S : Finset A) {f : A → ℕ}
    {v : A} (inside : v∈S) (m : ℕ) (h : ∀ x∈S,f x=if x=v then m else 0) (g : A → ℕ) :
    ∑ x∈S,f x*g x=m*g v := by
  calc
    _ = ∑ x∈S,if x=v then m*g v else 0 := by
      apply sum_congr rfl
      intro x hx
      rw [h x hx]
      by_cases eq : x=v <;> simp [eq]
    _ = _ := by simp [inside]

/-- A nonnegative vector with positive sum m and squared norm m squared
has a single nonzero entry, equal to m. -/
theorem one_positive {A : Type*} [DecidableEq A] (S : Finset A) (f : A → ℕ) (m : ℕ) (pos : 0 < m)
    (first : ∑ x∈S,f x=m) (second : ∑ x∈S,f x*f x=m*m) :
    ∃ v∈S,∀ x∈S,f x=if x=v then m else 0 := by
  have le (x) (hx : x∈S) : f x ≤ m := first ▸ single_le_sum (fun z _ => Nat.zero_le (f z)) hx
  have lin : ∑ x∈S,(f x:ℤ)=m := by exact_mod_cast first
  have quad : ∑ x∈S,(f x:ℤ)*f x=(m:ℤ)*m := by exact_mod_cast second
  have gap : ∑ x∈S,(f x:ℤ)*((m:ℤ)-f x)=0 := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,lin,quad,sub_self]
  have ends (x) (hx : x∈S) : f x=0 ∨ f x=m := by
    have nonneg (y) (hy : y∈S) : 0 ≤ (f y:ℤ) * ((m:ℤ)-f y) :=
      mul_nonneg (Int.natCast_nonneg (f y)) (sub_nonneg.2 (by exact_mod_cast le y hy))
    have t := (sum_eq_zero_iff_of_nonneg nonneg).1 gap x hx
    rcases mul_eq_zero.1 t with z|z
    · left; exact_mod_cast z
    · right; exact_mod_cast (sub_eq_zero.mp z).symm
  obtain ⟨v,hv,hit⟩ : ∃ v∈S,0<f v := by
    by_contra! no
    have z : ∑ x∈S,f x=0 := sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (no x hx))
    omega
  have top := (ends v hv).resolve_left hit.ne'
  have rest : ∑ x∈S.erase v,f x=0 := by
    have h := S.sum_erase_add f hv
    omega
  refine ⟨v,hv,fun x hx => ?_⟩
  by_cases same : x=v
  · simpa [same] using top
  · simp only [same,ite_false]
    exact Nat.eq_zero_of_le_zero (rest ▸ single_le_sum (fun z _ => Nat.zero_le (f z)) (mem_erase.2 ⟨same,hx⟩))

variable {M : Type} [Fintype M] {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

theorem rare_match (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (a : M→Fin n)
    (ha : IsCopy H r a) (t : Tag M) (active : 0<population r a t)
    (rare : ∀ z,IsCopy H r z → z≠a → population r z t=0) (budget : Fintype.card M+2≤k) :
    ∃ b,IsCopy H s b ∧ ∀ u,population r a u=population s b u := by
  classical
  let m := population r a t
  have ha' := mem_copies.2 ha
  have left (z) (hz : z∈copies H r) : population r z t=if z=a then m else 0 := by
    by_cases eq : z=a
    · simp [eq,m]
    · simp [eq,rare z (mem_copies.1 hz) eq]
  have one : ∑ b∈copies H s,population s b t=m := by
    rw [←first_moment deck hk H (by omega) t]
    simpa using only_dot (copies H r) ha' m left (fun _ => 1)
  have two : ∑ b∈copies H s,population s b t*population s b t=m*m :=
    (mixed_moment deck hk H budget t t).symm.trans (only_dot (copies H r) ha' m left (fun z => population r z t))
  obtain ⟨b,hb,right⟩ := one_positive (copies H s) (fun z => population s z t) m active one two
  refine ⟨b,mem_copies.1 hb,fun u => ?_⟩
  apply Nat.eq_of_mul_eq_mul_left active
  exact (only_dot (copies H r) ha' m left (fun z => population r z u)).symm.trans
    ((mixed_moment deck hk H budget t u).trans (only_dot (copies H s) hb m right (fun z => population s z u)))

/-- No bound is needed on the number of occurrences of the source template.
At seven named positions in a nine-card, a single exclusive signature is enough. -/
theorem rare_coherent_iso (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (a : M→Fin n)
    (ha : IsCopy H r a) (t : Tag M) (active : 0<population r a t)
    (rare : ∀ z,IsCopy H r z → z≠a → population r z t=0) (budget : Fintype.card M+2≤k)
    (T : Tag M → Tag M → Bool) (rule : Coherent H r T) : Nonempty (r ≃r s) := by
  obtain ⟨b,hb,hist⟩ := rare_match deck hk H a ha t active rare budget
  obtain ⟨e,_⟩ := iso_of_signatures a b T hist (rule a ha) (coherent_transfer deck hk H budget T rule b hb)
  exact ⟨e⟩

#print axioms rare_match
#print axioms rare_coherent_iso
end
end DeckFork.SeventeenAnchor

