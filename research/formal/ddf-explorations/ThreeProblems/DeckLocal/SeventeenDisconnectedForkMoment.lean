import DeckLocal.SeventeenDisconnectedFork

/-! Exact recovery of the joint indegree sum of the tips of each marked fork. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def pastLine : Line := ⟨0,0,1⟩

theorem fork_powers {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (fit : k≤n) (L : List Line) (live : value L (2,0)≠0)
    (ar : ∀ a∈copies forkShape r,color r (a 0)≠(2,0) → value L (color r (a 0))=0)
    (as' : ∀ a∈copies forkShape s,color s (a 0)≠(2,0) → value L (color s (a 0))=0)
    (j : ℕ) (cost : 3+L.length+j≤k) :
    (∑ a∈forkReps r,(forkScore r a:ℤ)^j)=∑ b∈forkReps s,(forkScore s b:ℤ)^j := by
  classical
  let term (q : Fin n → Fin n → Prop) [DecidableRel q] (T : List (Fin 3 × Line)) (j : ℕ) (a : Fin 3 → Fin n) :=
    factors T (fun i => color q (a i))*(forkScore q a:ℤ)^j
  have succT (q : Fin n → Fin n → Prop) [DecidableRel q] (T : List (Fin 3 × Line)) (v : ℕ) (a : Fin 3 → Fin n) :
      term q T (v+1) a=term q ((1,pastLine)::T) v a+term q ((2,pastLine)::T) v a := by
    simp [term,factors,forkScore,pow_succ,Line.eval,pastLine,color]
    ring
  have all (v : ℕ) (T : List (Fin 3 × Line)) (bv : 3+L.length+T.length+v≤k) :
      (∑ a∈forkMarks r,term r T v a)=∑ b∈forkMarks s,term s T v b := by
    induction v generalizing T with
    | zero =>
      simpa [term] using marked_factors hd fit forkShape 0 (2,0) L live ar as' T (by simpa using bv)
    | succ v ih =>
      simp_rw [succT]
      rw [sum_add_distrib,sum_add_distrib,
        ih ((1,pastLine)::T) (by simp; omega),ih ((2,pastLine)::T) (by simp; omega)]
  have eq : (∑ a∈forkMarks r,(forkScore r a:ℤ)^j)=∑ b∈forkMarks s,(forkScore s b:ℤ)^j := by
    simpa [term,factors] using all j [] (by simpa using cost)
  rw [sum_fork_twice (fun z => (z:ℤ)^j),sum_fork_twice (fun z => (z:ℤ)^j)] at eq
  linarith

theorem fork_deck_score {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n)
    (profile : degreeProfile P.before=degreeProfile Q.before) (L : List Line) (live : value L (2,0)≠0)
    (clear : ∀ z∈colors P.before,2≤z.1 → z≠(2,0) → value L z=0)
    (budget : 3+L.length+frequency (color P.before) (2,0)≤k) :
    (forkReps P.before).val.map (forkScore P.before)=(forkReps Q.before).val.map (forkScore Q.before) := by
  classical
  have low : 2≤(color ForkRel 0).1 := by decide
  have sep (R : CausalSet (Fin n)) [DecidableRel R.before] (rp : colors R.before=colors P.before)
      (a) (ha : a∈copies forkShape R.before) (ne : color R.before (a 0)≠(2,0)) :
      value L (color R.before (a 0))=0 := by
    apply clear _ _ (low.trans (eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) 0).1) ne
    rw [←rp]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  let D := (forkReps P.before).image (forkScore P.before)∪(forkReps Q.before).image (forkScore Q.before)
  have b := forkReps_bound P.before
  have p (j : ℕ) (hj : j≤(forkReps P.before).card) :=
    fork_powers hd fit L live (sep P rfl) (sep Q (colors_congr profile).symm) j (by omega)
  have sizes := p 0 (Nat.zero_le _)
  simp only [pow_zero,sum_const,nsmul_eq_mul,mul_one] at sizes
  apply different_functions_bounded _ _ _ _ D (by exact_mod_cast sizes)
  · exact fun a ha => mem_union_left _ (mem_image_of_mem _ ha)
  · exact fun a ha => mem_union_right _ (mem_image_of_mem _ ha)
  · exact fun j hj => p j (hj.trans (min_le_left ..))

#print axioms fork_deck_score

end DeckLocal.Seventeen
