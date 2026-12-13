import Core.RootedDiagonal
import Core.RootedEdges
import DeckFork.Observations

/-! A directed deck supplies a point-feature Gram matrix, its versions weighted
by inexpensive markers, and a directed edge form. Joint diagonalization of
these forms recognizes the order against an arbitrary competitor. -/

namespace ThreeProblems.Core.RootedSpectral

open DeckFork
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I J : Type*} [Fintype I]
variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

noncomputable def valQ {T : Type*} {d : T → ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (W : ∀ i, RootProbe (d i)) (i : T) (v : Fin n) : ℚ := (atRoot r (W i) v : ℚ)

structure Observations (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a)) : Prop where
  totals : ∀ i, ∑ x, valQ r W i x = ∑ y, valQ s W i y
  gram : ∀ i j, ∑ x, valQ r W i x * valQ r W j x =
    ∑ y, valQ s W i y * valQ s W j y
  marked : ∀ a i j, ∑ x, valQ r H a x * valQ r W i x * valQ r W j x =
    ∑ y, valQ s H a y * valQ s W i y * valQ s W j y
  edges : ∀ i j, (∑ x, ∑ y, if r x y then valQ r W i x * valQ r W j y else 0) =
    ∑ x, ∑ y, if s x y then valQ s W i x * valQ s W j y else 0

private theorem cast_guard (p : Prop) [Decidable p] (z : ℤ) :
    ((if p then z else 0 : ℤ) : ℚ) = if p then (z : ℚ) else 0 := by
  by_cases hp : p <;> simp [hp]

omit [Fintype I] in
theorem observations (deck : SameDeck r s k) (hkn : k ≤ n)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (two : ∀ i j, 2+d i+d j≤k) (three : ∀ a i j, 1+m a+d i+d j≤k) :
    Observations r s W H := by
  classical
  constructor
  · intro i
    have h := rootTotal_eq deck hkn (W i) (by have := two i i; omega)
    simpa only [Int.cast_sum, valQ] using congrArg (fun z : ℤ => (z : ℚ)) h
  · intro i j
    have h := sameRootPair_eq deck hkn (W i) (W j) (by have := two i j; omega)
    simpa only [Int.cast_sum, Int.cast_mul, valQ] using congrArg (fun z : ℤ => (z : ℚ)) h
  · intro a i j
    have h := sameRootTriple_eq deck hkn (H a) (W i) (W j) (three a i j)
    simpa only [Int.cast_sum, Int.cast_mul, valQ] using congrArg (fun z : ℤ => (z : ℚ)) h
  · intro i j
    have h := edgePair_eq deck hkn (W i) (W j) (two i j)
    simpa only [Int.cast_sum, cast_guard, Int.cast_mul, valQ] using
      congrArg (fun z : ℤ => (z : ℚ)) h

/-- Full rational rank of the larger tests and separation by the smaller
tests suffice. Both conditions concern the source alone. -/
theorem reconstruct (deck : SameDeck r s k) (hkn : k ≤ n)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (two : ∀ i j, 2+d i+d j≤k) (three : ∀ a i j, 1+m a+d i+d j≤k)
    (spans : Submodule.span ℚ (Set.range (valQ r W)) = ⊤)
    (separates : ∀ x y, (∀ a, atRoot r (H a) x = atRoot r (H a) y) → x=y) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  have obs := observations deck hkn W H two three
  have sep (x y : Fin n) (h : ∀ a, valQ r H a x = valQ r H a y) : x=y :=
    separates x y fun a => by
      have ha : (atRoot r (H a) x : ℚ) = (atRoot r (H a) y : ℚ) := h a
      exact_mod_cast ha
  obtain ⟨e, points, _⟩ := RootedDiagonal.recover_features (valQ r W) (valQ s W)
    (valQ r H) (valQ s H) spans obs.totals obs.gram obs.marked sep
  exact ⟨e, RootedEdges.recover r s _ _ e spans points obs.edges⟩

theorem nine (hn : 9 ≤ n) (deck : SameDeck r s 9)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (wsmall : ∀ i, d i ≤ 3) (hsmall : ∀ a, m a ≤ 2)
    (spans : Submodule.span ℚ (Set.range (valQ r W)) = ⊤)
    (separates : ∀ x y, (∀ a, atRoot r (H a) x = atRoot r (H a) y) → x=y) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  apply reconstruct deck hn W H _ _ spans separates
  · intro i j; have := wsmall i; have := wsmall j; omega
  · intro a i j; have := wsmall i; have := wsmall j; have := hsmall a; omega


/-- Marker profiles may occur twice. Orthogonality on a two-point class and
the first moment force the remaining ambiguity to be a permutation. -/
theorem nine_two (hn : 9 ≤ n) (deck : SameDeck r s 9)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (wsmall : ∀ i, d i ≤ 3) (hsmall : ∀ a, m a ≤ 2)
    (spans : Submodule.span ℚ (Set.range (valQ r W)) = ⊤)
    (pairs : ∀ x, (RootedDiagonal.markerFiber (valQ r H) x).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  have obs := observations deck hn W H
    (fun i j => by have := wsmall i; have := wsmall j; omega)
    (fun a i j => by have := wsmall i; have := wsmall j; have := hsmall a; omega)
  obtain ⟨e, points, _⟩ := RootedDiagonal.recover_features_two (valQ r W) (valQ s W)
    (valQ r H) (valQ s H) spans obs.totals obs.gram obs.marked pairs
  exact ⟨e, RootedEdges.recover r s _ _ e spans points obs.edges⟩

/-- Without restricting marker multiplicities, the directed deck still fixes
the entire joint multiset of marker values whenever the features span. -/
theorem marker_transport (deck : SameDeck r s k) (hn : k ≤ n)
    {d : I → ℕ} {m : J → ℕ} (W : ∀ i, RootProbe (d i)) (H : ∀ a, RootProbe (m a))
    (two : ∀ i j, 2+d i+d j≤k) (three : ∀ a i j, 1+m a+d i+d j≤k)
    (spans : Submodule.span ℚ (Set.range (valQ r W)) = ⊤) :
    ∃ e : Fin n ≃ Fin n, ∀ a x, valQ s H a (e x) = valQ r H a x := by
  have obs := observations deck hn W H two three
  exact RootedDiagonal.recover_feature_markers _ _ _ _ spans obs.gram obs.marked

#print axioms nine
#print axioms nine_two
#print axioms marker_transport

end ThreeProblems.Core.RootedSpectral
