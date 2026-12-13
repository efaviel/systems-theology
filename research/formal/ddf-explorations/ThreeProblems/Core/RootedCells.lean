import Core.RootedBasis

/-! Integer observations of a finite partition determine its cells. Ordered edge
observations then determine every relation which is uniform on source cells. -/

namespace ThreeProblems.Core.RootedCells

open scoped BigOperators
open RootedBasis

variable {I V : Type*}

/-- The indicator of a labelled source cell. -/
noncomputable def indicator (p : V → I) (i : I) (x : V) : ℤ := by
  classical
  exact if p x = i then 1 else 0

@[simp] theorem indicator_self (p : V → I) (x : V) : indicator p (p x) x = 1 := by
  classical
  simp [indicator]

theorem indicator_nonneg (p : V → I) (i : I) (x : V) : 0 ≤ indicator p i x := by
  classical
  by_cases h : p x = i <;> simp [indicator, h]

variable [Fintype V]

theorem total_indicator (p : V → I) (i : I) [Fintype {x // p x = i}] :
    total (indicator p i) = (Fintype.card {x // p x = i} : ℤ) := by
  classical
  simp [total, indicator, Fintype.card_subtype]

theorem dot_indicator_self (p : V → I) (i : I) :
    dot (indicator p i) (indicator p i) = total (indicator p i) := by
  classical
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : p v = i <;> simp [indicator, h]

theorem dot_indicator_ne (p : V → I) {i j : I} (ne : i ≠ j) :
    dot (indicator p i) (indicator p j) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro v _
  by_cases h : p v = i
  · simp [indicator, h, ne]
  · simp [indicator, h]

/-- Integer solutions of equality of the first and second moments take only
the values zero and one. No sign assumption on the observations is needed. -/
theorem zero_or_one_of_moments (f : V → ℤ) (h : dot f f = total f) (v : V) :
    f v = 0 ∨ f v = 1 := by
  classical
  have nonneg (x : V) : 0 ≤ f x * (f x - 1) := by
    by_cases hx : 0 < f x
    · exact mul_nonneg hx.le (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have sum_zero : ∑ x, f x * (f x - 1) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have product := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nonneg x)).mp
    sum_zero v (Finset.mem_univ _)
  rcases mul_eq_zero.mp product with hv | hv
  · exact Or.inl hv
  · exact Or.inr (by omega)

private theorem total_bits (f : V → ℤ) (bits : ∀ x, f x = 0 ∨ f x = 1) :
    total f = (Fintype.card {x // f x = 1} : ℤ) := by
  classical
  have replace (x : V) : f x = if f x = 1 then 1 else 0 := by
    rcases bits x with hx | hx <;> simp [hx]
  calc
    total f = ∑ x, if f x = 1 then 1 else 0 :=
      Finset.sum_congr rfl fun x _ => replace x
    _ = _ := by simp [Fintype.card_subtype]

/-- The target rows are exactly the source cell indicators transported by one
permutation, including when some named source cells are empty. -/
theorem transport (p : V → I) (f : I → V → ℤ)
    (ht : ∀ i, total (indicator p i) = total (f i))
    (hd : ∀ i j, dot (indicator p i) (indicator p j) = dot (f i) (f j)) :
    ∃ e : V ≃ V, ∀ i x, f i (e x) = indicator p i x := by
  classical
  have bits (i : I) (x : V) : f i x = 0 ∨ f i x = 1 :=
    zero_or_one_of_moments (f i) ((hd i i).symm.trans ((dot_indicator_self p i).trans (ht i))) x
  have pos (i : I) (x : V) : 0 ≤ f i x := by
    rcases bits i x with h | h <;> omega
  have unique (i j : I) (x : V) (hi : f i x = 1) (hj : f j x = 1) : i = j := by
    by_contra ne
    have z : dot (f i) (f j) = 0 := (hd i j).symm.trans (dot_indicator_ne p ne)
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (pos i y) (pos j y))).mp
      z x (Finset.mem_univ _)
    simp [hi, hj] at h
  have size (i : I) : Fintype.card {x // p x = i} = Fintype.card {x // f i x = 1} := by
    exact_mod_cast ((total_indicator p i).symm.trans ((ht i).trans (total_bits (f i) (bits i))))
  let cells (i : I) : {x // p x = i} ≃ {x // f i x = 1} :=
    Fintype.equivOfCardEq (size i)
  let split := (Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight cells)
  let forget : (Σ i, {x // f i x = 1}) → V := fun a => a.2.val
  have inj : Function.Injective forget := by
    rintro ⟨i, ⟨x, hx⟩⟩ ⟨j, ⟨y, hy⟩⟩ eq
    change x = y at eq
    subst y
    obtain rfl := unique i j x hx hy
    rfl
  let e : V ≃ V := Equiv.ofBijective (forget ∘ split)
    (Finite.injective_iff_bijective.mp (inj.comp split.injective))
  have member (x : V) : f (p x) (e x) = 1 :=
    (cells (p x) ⟨x, rfl⟩).property
  refine ⟨e, fun i x => ?_⟩
  by_cases h : p x = i
  · subst i
    exact (member x).trans (indicator_self p x).symm
  · have z : f i (e x) = 0 :=
      (bits i (e x)).resolve_right (fun hi => h (unique (p x) i (e x) (member x) hi))
    simpa [indicator, h] using z

private theorem edge_complement (r : V → V → Prop) [DecidableRel r] (f g : V → ℤ) :
    edge (fun a b => ¬r a b) f g = total f * total g - edge r f g := by
  classical
  have full : total f * total g = ∑ a, ∑ b, f a * g b := by
    unfold total
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [full]
  simp only [edge, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : r a b <;> simp [h]

private theorem edge_empty (r : V → V → Prop) [DecidableRel r] (p : V → I) (i j : I)
    (empty : ∀ a b, p a = i → p b = j → ¬ r a b) :
    edge r (indicator p i) (indicator p j) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases ha : p a = i <;> by_cases hb : p b = j
  · simp [empty a b ha hb]
  all_goals simp [indicator, ha, hb]

private theorem nonedge_of_zero (s : V → V → Prop) [DecidableRel s] (f g : V → ℤ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : edge s f g = 0)
    {u v : V} (hu : f u = 1) (hv : g v = 1) : ¬ s u v := by
  classical
  let term (x y) : ℤ := if s x y then f x * g y else 0
  have h (x y : V) : 0 ≤ term x y := by
    dsimp [term]
    split
    · exact mul_nonneg (hf _) (hg _)
    · exact le_rfl
  have row := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x _ => Finset.sum_nonneg (fun y _ => h x y))).mp z u (Finset.mem_univ _)
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h u y)).mp row v (Finset.mem_univ _)
  intro yes
  simp [term, yes, hu, hv] at zero

private theorem absent_transfers (r s : V → V → Prop) [DecidableRel r] [DecidableRel s]
    (p : V → I) (f : I → V → ℤ) (e : V ≃ V) (fe : ∀ i x, f i (e x) = indicator p i x)
    (edges : ∀ i j, edge r (indicator p i) (indicator p j) = edge s (f i) (f j))
    (uniform : ∀ x y x' y', p x = p x' → p y = p y' → (r x y ↔ r x' y'))
    (x y : V) (missing : ¬r x y) : ¬s (e x) (e y) := by
  classical
  have nonneg (i : I) (v : V) : 0 ≤ f i v := by
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [fe]
    exact indicator_nonneg p i a
  have empty := edge_empty r p (p x) (p y)
    (fun a b ha hb h => missing ((uniform a b x y ha hb).mp h))
  apply nonedge_of_zero s (f (p x)) (f (p y)) (nonneg _) (nonneg _)
    ((edges _ _).symm.trans empty)
  · simpa only [fe] using indicator_self p x
  · simpa only [fe] using indicator_self p y

/-- Matched first moments, Gram entries and ordered edge moments transport
both the labelled partition and a relation uniform on every source rectangle. -/
theorem recover_cells (r s : V → V → Prop) [DecidableRel r] [DecidableRel s]
    (p : V → I) (f : I → V → ℤ)
    (ht : ∀ i, total (indicator p i) = total (f i))
    (hd : ∀ i j, dot (indicator p i) (indicator p j) = dot (f i) (f j))
    (he : ∀ i j, edge r (indicator p i) (indicator p j) = edge s (f i) (f j))
    (uniform : ∀ x y x' y', p x = p x' → p y = p y' → (r x y ↔ r x' y')) :
    ∃ e : V ≃ V, (∀ i x, f i (e x) = indicator p i x) ∧
      ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  obtain ⟨e, fe⟩ := transport p f ht hd
  have complements (i j : I) :
      edge (fun a b => ¬ r a b) (indicator p i) (indicator p j) =
        edge (fun a b => ¬ s a b) (f i) (f j) := by
    rw [edge_complement, edge_complement, ht, ht, he]
  have sameMissing (x y x' y' : V) (hx : p x = p x') (hy : p y = p y') :
      (¬r x y ↔ ¬r x' y') := not_congr (uniform x y x' y' hx hy)
  refine ⟨e, fe, fun x y => ⟨fun hr => ?_, fun hs => ?_⟩⟩
  · by_contra missing
    exact absent_transfers (fun a b => ¬r a b) (fun a b => ¬s a b) p f e fe
      complements sameMissing x y (fun h => h hr) missing
  · by_contra missing
    exact absent_transfers r s p f e fe he uniform x y missing hs

theorem recover (r s : V → V → Prop) [DecidableRel r] [DecidableRel s]
    (p : V → I) (f : I → V → ℤ)
    (ht : ∀ i, total (indicator p i) = total (f i))
    (hd : ∀ i j, dot (indicator p i) (indicator p j) = dot (f i) (f j))
    (he : ∀ i j, edge r (indicator p i) (indicator p j) = edge s (f i) (f j))
    (uniform : ∀ x y x' y', p x = p x' → p y = p y' → (r x y ↔ r x' y')) :
    ∃ e : V ≃ V, ∀ x y, r x y ↔ s (e x) (e y) := by
  obtain ⟨e, _, rel⟩ := recover_cells r s p f ht hd he uniform
  exact ⟨e, rel⟩

#print axioms recover_cells
#print axioms recover

end ThreeProblems.Core.RootedCells
