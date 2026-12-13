import DeckLocal.DeletionReversal
import DeckLocal.ComponentsMargins

/-! One new least point distinguishes every pair of nonisomorphic dual orders. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {A B : Type}

/-- A point has a linearly ordered strict past. -/
private def ThinPast (r : A → A → Prop) (x : A) := ∀ i j,r i x → r j x → i≠j → r i j ∨ r j i

private theorem thin_map {r : A → A → Prop} {s : B → B → Prop} (e : r ≃r s) (x : A)
    (h : ThinPast r x) : ThinPast s (e x) := by
  intro i j hi hj ne
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  exact (h i j (e.map_rel_iff.mp hi) (e.map_rel_iff.mp hj) (fun eq => ne (congrArg e eq))).imp
    e.map_rel_iff.mpr e.map_rel_iff.mpr

private noncomputable def thinCount [Fintype A] (r : A → A → Prop) := (univ.filter (ThinPast r)).card

private theorem thin_count_congr [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    (e : r ≃r s) : thinCount r=thinCount s := by
  classical
  apply card_bij (fun x _ => e x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,thin_map e x (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ eq => e.injective eq
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    have past := thin_map e.symm (e x) (mem_filter.mp hy).2
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by simpa using past⟩,rfl⟩

private abbrev upperRaw (r : A → A → Prop) := Components.join False True (fun _ _ : Unit => False) r

private theorem lower_old (r : A → A → Prop) (x : A) : ThinPast (lowerRaw r) (.inr x) ↔ ThinPast r x := by
  constructor
  · intro h i j hi hj ne
    exact h (.inr i) (.inr j) hi hj (fun eq => ne (Sum.inr.inj eq))
  · rintro h (u|i) (v|j) hi hj ne
    · exact (ne (by cases u; cases v; rfl)).elim
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact h i j hi hj (fun eq => ne (congrArg Sum.inr eq))

private theorem upper_old (r : A → A → Prop) (x : A) : ThinPast (upperRaw r) (.inr x) ↔ ThinPast r x := by
  constructor
  · intro h i j hi hj ne
    exact h (.inr i) (.inr j) hi hj (fun eq => ne (Sum.inr.inj eq))
  · rintro h (u|i) (v|j) hi hj ne
    · exact False.elim hi
    · exact False.elim hi
    · exact False.elim hj
    · exact h i j hi hj (fun eq => ne (congrArg Sum.inr eq))

private theorem lower_tip (r : A → A → Prop) (u : Unit) : ThinPast (lowerRaw r) (.inl u) := by
  rintro (v|i) _ hi
  · exact False.elim hi
  · exact False.elim hi

private theorem upper_tip (r : A → A → Prop) (u : Unit) (h : ThinPast (upperRaw r) (.inl u)) : Dense r :=
  fun i j ne => h (.inr i) (.inr j) trivial trivial (fun eq => ne (Sum.inr.inj eq))

private theorem count_lower [Fintype A] (r : A → A → Prop) : thinCount (lowerRaw r)=1+thinCount r := by
  classical
  unfold thinCount
  rw [Components.filter_sum_card]
  have left : (univ.filter fun u : Unit => ThinPast (lowerRaw r) (.inl u))=univ := by
    ext u
    simp [lower_tip]
  have right : (univ.filter fun i : A => ThinPast (lowerRaw r) (.inr i))=univ.filter (ThinPast r) := by
    ext i
    simp [lower_old]
  rw [left,right,card_univ,Fintype.card_unit]

private theorem count_upper [Fintype A] (r : A → A → Prop) (incomplete : ¬Dense r) :
    thinCount (upperRaw r)=thinCount r := by
  classical
  unfold thinCount
  rw [Components.filter_sum_card]
  have left : (univ.filter fun u : Unit => ThinPast (upperRaw r) (.inl u))=∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun u _ h => incomplete (upper_tip r u h)
  have right : (univ.filter fun i : A => ThinPast (upperRaw r) (.inr i))=univ.filter (ThinPast r) := by
    ext i
    simp [upper_old]
  rw [left,right,card_empty,zero_add]

/-- A least and a greatest one-point extension are isomorphic only when
the original order is total. Their counts of linearly ordered pasts differ
by exactly one whenever the original order has an incomparable pair. -/
theorem total_of_interchange [Fintype A] (r : A → A → Prop) (iso : lowerRaw r ≃r upperRaw r) : Dense r := by
  by_contra h
  have eq := thin_count_congr iso
  rw [count_lower,count_upper r h] at eq
  omega

private def upper_of_reverse (r : A → A → Prop) : flipRel (lowerRaw r) ≃r upperRaw (flipRel r) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rintro (u|i) (v|j) <;> rfl

theorem breaks_dual {k m : ℕ} (hk : 2 ≤ k) (P Q : CausalSet (Fin m))
    [DecidableRel P.before] [DecidableRel Q.before] (counts : Components.CountsThrough k P.before Q.before)
    (different : ¬Nonempty (P.before ≃r Q.before)) (dual : P.before ≃r flipRel Q.before) :
    ¬IsoOrDual (lower P).before (lower Q).before := by
  classical
  by_cases hm : k ≤ m
  · have raw := Components.raw_deck_of_counts counts (le_refl _)
    intro same
    rcases same with hi|hi
    · obtain ⟨e⟩ := hi
      let f := (lowerIso P).symm.trans (e.trans (lowerIso Q))
      have full : Components.CountsThrough m (lowerRaw P.before) (lowerRaw Q.before) :=
        fun _ _ p _ => Nat.card_congr ((RelIso.refl p).relEmbeddingCongr f)
      exact different (Components.reconstruct_full (Components.cancel_left full) (by simp) rfl)
    · obtain ⟨e⟩ := hi
      let a := (lowerIso P).symm.trans (e.trans (relIsoFlip (lowerIso Q)))
      let b := (upper_of_reverse Q.before).trans (Components.joinCongr False True (RelIso.refl _) dual.symm)
      have dense := total_of_interchange P.before (a.trans b)
      exact different (iso_of_homogeneous_source P Q raw hk hm (.inl dense))
  · exact False.elim (different (Components.reconstruct_full counts (by simp; omega) rfl))

/-- A finite total strict order is isomorphic to its own order reversal. -/
private theorem selfdual_dense {m : ℕ} (P : CausalSet (Fin m)) (dense : Dense P.before) :
    Nonempty (P.before ≃r flipRel P.before) := by
  let line := fun i j : Fin m => i<j
  obtain ⟨_,upper,_,⟨f⟩⟩ := exists_upperTriangular_iso (Fintype.card_fin m) P
  let e : P.before ≃r line := by
    refine ⟨f.toEquiv,?_⟩
    intro x y
    constructor
    · intro h
      rcases dense x y (fun eq => h.ne (congrArg f eq)) with hxy|hyx
      · exact hxy
      · exact (h.asymm (upper _ _ (f.map_rel_iff.mpr hyx))).elim
    · exact fun hxy => upper _ _ (f.map_rel_iff.mpr hxy)
  let rev : line ≃r flipRel line := ⟨Fin.revPerm,fun {_ _} => Fin.rev_lt_rev⟩
  exact ⟨e.trans (rev.trans (relIsoFlip e.symm))⟩

/-- One new least point separates any two finite nonisomorphic dual orders,
with no hypothesis on their original decks or invariant data. -/
theorem lower_separates_noniso_duals {m : ℕ} (P Q : CausalSet (Fin m))
    (different : ¬Nonempty (P.before ≃r Q.before)) (dual : P.before ≃r flipRel Q.before) :
    ¬IsoOrDual (lower P).before (lower Q).before := by
  intro same
  rcases same with hi|hi
  · obtain ⟨e⟩ := hi
    let f := (lowerIso P).symm.trans (e.trans (lowerIso Q))
    have full : Components.CountsThrough m (lowerRaw P.before) (lowerRaw Q.before) :=
      fun _ _ p _ => Nat.card_congr ((RelIso.refl p).relEmbeddingCongr f)
    exact different (Components.reconstruct_full (Components.cancel_left full) (by simp) rfl)
  · obtain ⟨e⟩ := hi
    let a := (lowerIso P).symm.trans (e.trans (relIsoFlip (lowerIso Q)))
    let b := (upper_of_reverse Q.before).trans (Components.joinCongr False True (RelIso.refl _) dual.symm)
    obtain ⟨f⟩ := selfdual_dense P (total_of_interchange P.before (a.trans b))
    exact different ⟨f.trans (relIsoFlip dual)⟩

/-- For two non-total finite orders, at least one of the two common
extremal extensions precludes an isomorphism reversing time. The second
alternative writes a common new greatest point in reversed coordinates. -/
theorem choose_cone_orientation [Fintype A] [Fintype B] (r : A → A → Prop) (s : B → B → Prop)
    (nr : ¬Dense r) (ns : ¬Dense s) :
    ¬Nonempty (lowerRaw r ≃r flipRel (lowerRaw s)) ∨
    ¬Nonempty (lowerRaw (flipRel s) ≃r flipRel (lowerRaw (flipRel r))) := by
  classical
  by_cases first : Nonempty (lowerRaw r ≃r flipRel (lowerRaw s))
  · right
    rintro ⟨second⟩
    have ns' : ¬Dense (flipRel s) := fun h => ns fun x y ne => (h x y ne).symm
    have firstCount := thin_count_congr (first.some.trans (upper_of_reverse s))
    have secondCount := thin_count_congr (second.trans (upper_of_reverse (flipRel r)))
    rw [count_lower,count_upper _ ns'] at firstCount
    rw [count_lower] at secondCount
    change 1+thinCount (flipRel s)=thinCount (upperRaw r) at secondCount
    rw [count_upper r nr] at secondCount
    omega
  · exact Or.inl first

#print axioms choose_cone_orientation
#print axioms total_of_interchange
#print axioms lower_separates_noniso_duals
#print axioms breaks_dual

end DeckLocal.Deletion
