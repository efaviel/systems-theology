import DeckLocal.IdealSquare

/-! Classification of the two possible orientations of a unique crossing
after aligning the vertex degrees. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type*} {r s : α → α → Prop} {a b c d : α}

def FixedComparable (r s : α → α → Prop) : Prop :=
  ∀ y, ComparableIdeal r y → ∀ x, (s x y ↔ r x y)

def AgreeOff (r s : α → α → Prop) (a b c d : α) : Prop :=
  ∀ x y, (x ≠ a ∧ x ≠ b) ∨ (y ≠ c ∧ y ≠ d) → (r x y ↔ s x y)

theorem AgreeOff.flip (away : AgreeOff r s a b c d) :
    AgreeOff (fun x y => r y x) (fun x y => s y x) c d a b :=
  fun _ _ h => away _ _ h.symm

theorem agree_off_crossing (h : OnlyCrossing r a b c d)
    (col : FixedComparable r s)
    (row : FixedComparable (fun x y => r y x) (fun x y => s y x)) : AgreeOff r s a b c d := by
  intro x y outside
  rcases outside with ⟨xa,xb⟩ | ⟨yc,yd⟩
  · exact (row x (h.flip.comparable xa xb) y).symm
  · exact (col y (h.comparable yc yd) x).symm

theorem crossing_alternatives [Fintype α] [DecidableRel r] [DecidableRel s]
    (square : Crossing r a b c d) (away : AgreeOff r s a b c d)
    (outgoing : ∀ v, outDeg r v = outDeg s v) (incoming : ∀ v, inDeg r v = inDeg s v) :
    (∀ x y, r x y ↔ s x y) ∨ Crossing s a b d c := by
  classical
  have ra : s a c ↔ ¬s a d := two_cells (outgoing a) square.ac square.ad
    (fun z nc nd => away a z (Or.inr ⟨nc,nd⟩))
  have rb : s b d ↔ ¬s b c := two_cells (outgoing b) square.bd square.bc
    (fun z nd nc => away b z (Or.inr ⟨nc,nd⟩))
  have cc : s a c ↔ ¬s b c := two_cells (incoming c) square.ac square.bc
    (fun z na nb => away z c (Or.inl ⟨na,nb⟩))
  by_cases q : s a c
  · have ad := ra.mp q
    have bc := cc.mp q
    have bd := rb.mpr bc
    left
    intro x y
    by_cases hxy : (x=a ∨ x=b) ∧ (y=c ∨ y=d)
    · rcases hxy with ⟨rfl|rfl,rfl|rfl⟩
      · exact ⟨fun _ => q,fun _ => square.ac⟩
      · exact ⟨fun h => (square.ad h).elim,fun h => (ad h).elim⟩
      · exact ⟨fun h => (square.bc h).elim,fun h => (bc h).elim⟩
      · exact ⟨fun _ => bd,fun _ => square.bd⟩
    · exact away x y (by tauto)
  · right
    have ad : s a d := by by_contra no; exact q (ra.mpr no)
    have bc : s b c := by by_contra no; exact q (cc.mpr no)
    exact ⟨ad,bc,q,fun bd => (rb.mp bd) bc⟩

theorem Crossing.exchangeChains (square : Crossing r a b c d) : Crossing r b a d c :=
  ⟨square.bd,square.ac,square.bc,square.ad⟩

private theorem swapped_rows [DecidableEq α] (square : Crossing r a b c d)
    (outside : ∀ {z}, z ≠ c → z ≠ d → (r a z ↔ r b z)) (sw : Crossing s a b d c)
    (away : AgreeOff r s a b c d) (x y : α) : s (Equiv.swap a b x) y ↔ r x y := by
  by_cases xa : x=a
  · subst x
    rw [Equiv.swap_apply_left]
    by_cases yc : y=c
    · subst y
      exact ⟨fun _ => square.ac,fun _ => sw.bd⟩
    by_cases yd : y=d
    · subst y
      exact ⟨fun h => (sw.bc h).elim,fun h => (square.ad h).elim⟩
    exact (away b y (Or.inr ⟨yc,yd⟩)).symm.trans (outside yc yd).symm
  by_cases xb : x=b
  · subst x
    rw [Equiv.swap_apply_right]
    by_cases yc : y=c
    · subst y
      exact ⟨fun h => (sw.ad h).elim,fun h => (square.bc h).elim⟩
    by_cases yd : y=d
    · subst y
      exact ⟨fun _ => square.bd,fun _ => sw.ac⟩
    exact (away a y (Or.inr ⟨yc,yd⟩)).symm.trans (outside yc yd)
  rw [Equiv.swap_apply_of_ne_of_ne xa xb]
  exact (away x y (Or.inl ⟨xa,xb⟩)).symm

private theorem swapped_column [DecidableEq α] (agree : ∀ x, r x a ↔ r x b) (x y : α) :
    r x (Equiv.swap a b y) ↔ r x y := by
  by_cases ya : y=a
  · subst y
    rw [Equiv.swap_apply_left]
    exact (agree x).symm
  by_cases yb : y=b
  · subst y
    rw [Equiv.swap_apply_right]
    exact agree x
  rw [Equiv.swap_apply_of_ne_of_ne ya yb]

theorem iso_by_swapping_rows (square : Crossing r a b c d)
    (outside : ∀ {z}, z ≠ c → z ≠ d → (r a z ↔ r b z)) (sw : Crossing s a b d c)
    (away : AgreeOff r s a b c d) (agree : ∀ x, r x a ↔ r x b) : Nonempty (r ≃r s) := by
  classical
  exact ⟨{toEquiv := Equiv.swap a b
          map_rel_iff' := fun {x y} =>
            (swapped_rows square outside sw away x (Equiv.swap a b y)).trans
              (swapped_column agree x y)}⟩

theorem iso_from_equal_rows [Fintype α] [DecidableRel r]
    (square : Crossing r a b c d) (onlyOne : OnlyCrossing r a b c d)
    (sw : Crossing s a b d c) (away : AgreeOff r s a b c d)
    (na : a ≠ c) (nb : a ≠ d) (same : inDeg r a = inDeg r b) : Nonempty (r ≃r s) := by
  classical
  have agree := equal_ideals (onlyOne.comparable na nb) same
  exact iso_by_swapping_rows square (rows_agree_off square onlyOne) sw away agree

theorem iso_from_zero_product [Fintype α] [DecidableRel r]
    (irrefl : ∀ x, ¬r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (square : Crossing r a b c d) (onlyOne : OnlyCrossing r a b c d)
    (sw : Crossing s a b d c) (away : AgreeOff r s a b c d)
    (zero : inDeg r a = inDeg r b ∨ outDeg r c = outDeg r d) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨ac,ad,bc,_⟩ := square.disjoint irrefl trans
  rcases zero with row | col
  · exact iso_from_equal_rows square onlyOne sw away ac ad row
  · obtain ⟨e⟩ := iso_from_equal_rows square.flip onlyOne.flip sw.flip.exchangeChains away.flip
      ac.symm bc.symm col
    exact ⟨{toEquiv := e.toEquiv, map_rel_iff' := fun {x y} => @e.map_rel_iff' y x}⟩

#print axioms crossing_alternatives
#print axioms iso_from_zero_product

end DeckLocal.Ideal

