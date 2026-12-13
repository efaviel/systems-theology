import Core.RootedSpectral
import Core.TraceCompletion

/-! At deck size nine, a single five-point rooted test may replace one
four-point test in a basis. The unavailable tenth-position moment is
recovered from operator trace. -/

namespace ThreeProblems.Core.RootedHeavy

open DeckFork RootedSpectral
open Matrix
open scoped BigOperators
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {J : Type*} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private theorem has_inverse (A : TraceCompletion.Mat n)
    (spans : Submodule.span ℚ (Set.range A) = ⊤) :
    ∃ C : TraceCompletion.Mat n, C * A = 1 := by
  classical
  have row (x : Fin n) : ∃ c : Fin n → ℚ, ∑ i, c i • A i = (Pi.single x 1 : Fin n → ℚ) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [spans]
    trivial
  choose c hc using row
  refine ⟨c, ?_⟩
  ext x y
  change (∑ i, c x i * A i y) = (1 : TraceCompletion.Mat n) x y
  have h := congrFun (hc x) y
  by_cases hx : x=y
  · subst y; simpa [Matrix.mul_apply, Finset.sum_apply] using h
  · have hy : y ≠ x := Ne.symm hx
    simpa [Matrix.mul_apply, Finset.sum_apply, Matrix.one_apply, Pi.single_apply, hx, hy] using h

private theorem weighted_entry (A : TraceCompletion.Mat n) (h : Fin n → ℚ) (i j : Fin n) :
    (A * Matrix.diagonal h * A.transpose) i j = ∑ x, h x * A i x * A j x := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm (h _) _]

private theorem edge_entry (A : TraceCompletion.Mat n) (r : Fin n → Fin n → Prop)
    [DecidableRel r] (i j : Fin n) :
    (A * RootedEdges.matrix r * A.transpose) i j =
      ∑ x, ∑ y, if r x y then A i x * A j y else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases rel : r x y <;> simp [RootedEdges.matrix, rel]

private theorem cast_guard (p : Prop) [Decidable p] (z : ℤ) :
    ((if p then z else 0 : ℤ) : ℚ) = if p then (z : ℚ) else 0 := by
  by_cases hp : p <;> simp [hp]

/-- A full basis may contain one five-point test and otherwise four-point
tests. Degree-sized markers with fibers of cardinality at most two suffice.
Irreflexivity supplies the known trace of the directed adjacency matrix. -/
theorem reconstruct_nine (hn : 9 ≤ n) (deck : SameDeck r s 9) (p : Fin n)
    {d : Fin n → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (size : ∀ i, d i ≤ 4) (cheap : ∀ i, i≠p → d i ≤ 3) (marks : ∀ a, m a ≤ 1)
    (spans : Submodule.span ℚ (Set.range (valQ r W)) = ⊤)
    (pairs : ∀ x, (RootedDiagonal.markerFiber (valQ r H) x).card ≤ 2)
    (ir : ∀ x, ¬ r x x) (is_ : ∀ y, ¬ s y y) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  let A : TraceCompletion.Mat n := valQ r W
  let B : TraceCompletion.Mat n := valQ s W
  have small (i j) (different : i ≠ p ∨ j ≠ p) : d i + d j ≤ 7 := by
    rcases different with hi|hj
    · have := cheap i hi; have := size j; omega
    · have := cheap j hj; have := size i; omega
  have totals i : ∑ x, A i x = ∑ x, B i x := by
    have h := rootTotal_eq deck hn (W i) (by have := size i; omega)
    simpa only [A,B,valQ,Int.cast_sum] using congrArg (fun z : ℤ => (z : ℚ)) h
  have gram (i j : Fin n) : ∑ x, A i x * A j x = ∑ y, B i y * B j y := by
    have h := sameRootPair_eq deck hn (W i) (W j) (by have := size i; have := size j; omega)
    simpa only [A,B,valQ,Int.cast_sum,Int.cast_mul] using congrArg (fun z : ℤ => (z : ℚ)) h
  have G : A * A.transpose = B * B.transpose := by ext i j; exact gram i j
  obtain ⟨C,inv⟩ := has_inverse A spans
  have fullMark (a : J) : A * Matrix.diagonal (valQ r H a) * A.transpose =
      B * Matrix.diagonal (valQ s H a) * B.transpose := by
    apply TraceCompletion.one_missing p A B C _ _ inv G
    · rw [Matrix.trace_diagonal, Matrix.trace_diagonal]
      have h := rootTotal_eq deck hn (H a) (by have := marks a; omega)
      simpa only [valQ,Int.cast_sum] using congrArg (fun z : ℤ => (z : ℚ)) h
    · intro i j ne
      rw [weighted_entry, weighted_entry]
      have h := sameRootTriple_eq deck hn (H a) (W i) (W j)
        (by have := small i j ne; have := marks a; omega)
      simpa only [A,B,valQ,Int.cast_sum,Int.cast_mul] using congrArg (fun z : ℤ => (z : ℚ)) h
  have fullEdge : A * RootedEdges.matrix r * A.transpose =
      B * RootedEdges.matrix s * B.transpose := by
    apply TraceCompletion.one_missing p A B C _ _ inv G
    · simp [Matrix.trace, Matrix.diag_apply, RootedEdges.matrix, ir, is_]
    · intro i j ne
      rw [edge_entry, edge_entry]
      have h := edgePair_eq deck hn (W i) (W j) (by have := small i j ne; omega)
      simpa only [A,B,valQ,Int.cast_sum,cast_guard,Int.cast_mul] using congrArg (fun z : ℤ => (z : ℚ)) h
  have marked (a : J) (i j : Fin n) :
      ∑ x, valQ r H a x * A i x * A j x = ∑ y, valQ s H a y * B i y * B j y := by
    rw [← weighted_entry, ← weighted_entry, fullMark]
  obtain ⟨e,points,_⟩ := RootedDiagonal.recover_features_two A B _ _ spans totals gram marked pairs
  refine ⟨e, RootedEdges.recover r s A B e spans points (fun i j => ?_)⟩
  rw [← edge_entry, ← edge_entry, fullEdge]

#print axioms reconstruct_nine

end ThreeProblems.Core.RootedHeavy
