import DeckLocal.CardCount
import DeckFour.Exact

/-!
# Affine degree moments from a single directed deck

Use a distinguished root and d independently chosen neighbors, allowing
repeated vertices. Equality of a neighbor with the root supplies the
constant term. The d-th power therefore needs only d + 1 positions.
-/

namespace ThreeProblems.FiveOrder

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private def rootedWeight (d a b c : ℕ)
    (E R : Option (Fin d) → Option (Fin d) → Bool) : ℕ :=
  ∏ i : Fin d, ((if E none (some i) then a else 0) +
    (if R none (some i) then b else 0) + (if R (some i) none then c else 0))

private theorem rooted_sum (d a b c : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] :
    (∑ f : Option (Fin d) → Fin n,
      rootedWeight d a b c (fun i j => decide (f i = f j))
        (fun i j => decide (r (f i) (f j)))) =
    ((degreeProfile r).map (fun p => (a + b*p.1 + c*p.2)^d)).sum := by
  let w (x y : Fin n) :=
    (if x = y then a else 0) + (if r x y then b else 0) + (if r y x then c else 0)
  let score (p : Fin n × (Fin d → Fin n)) := ∏ i : Fin d, w p.1 (p.2 i)
  calc
    _ = ∑ p, score p := by
      apply Fintype.sum_equiv (Equiv.piOptionEquivProd (β := fun _ : Option (Fin d) => Fin n))
      intro f
      simp only [rootedWeight,score,w,Equiv.piOptionEquivProd_apply,decide_eq_true_eq]
    _ = _ := by
      rw [Fintype.sum_prod_type,degreeProfile,Multiset.map_map]
      change (∑ x : Fin n, ∑ f : Fin d → Fin n, ∏ i : Fin d, w x (f i)) =
        ∑ x : Fin n, (a + b*outDeg r x + c*inDeg r x)^d
      apply Finset.sum_congr rfl
      intro x _
      have atom : ∑ y, w x y = a + b*outDeg r x + c*inDeg r x := by
        simp only [w,Finset.sum_add_distrib]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
        simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, outDeg, inDeg]
        ring
      rw [← Fintype.prod_sum (fun (_ : Fin d) (y : Fin n) => w x y),atom]
      simp

/-- The directed k-deck determines every affine degree moment of order below k. -/
theorem degree_power (h : SameDeck r s k) (hkn : k ≤ n)
    (d a b c : ℕ) (hd : d < k) :
    ((degreeProfile r).map (fun p => (a+b*p.1+c*p.2)^d)).sum =
    ((degreeProfile s).map (fun p => (a+b*p.1+c*p.2)^d)).sum := by
  rw [← rooted_sum,← rooted_sum]
  have weights := DeckLocal.allMapWeight_eq h hkn (rootedWeight d a b c) (by simpa using hd)
  have eq : (fun (x y : Option (Fin d)) => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Option (Fin d))) := Subsingleton.elim _ _
  rw [eq] at weights
  exact weights

theorem five_small {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 9)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (h : SameDeck A.before B.before 5) : IsoOrDual A.before B.before := by
  apply DeckFour.two_moments_reconstruct hi A B
  · simpa only [DeckFour.degreeMoment, zero_add, one_mul] using
      degree_power h lo 4 0 1 9 (by decide)
  · exact DeckFour.deckMoment_of_sameDeck (DeckLocal.sameDeck_down h lo (by decide))

#print axioms degree_power
#print axioms five_small

end ThreeProblems.FiveOrder
