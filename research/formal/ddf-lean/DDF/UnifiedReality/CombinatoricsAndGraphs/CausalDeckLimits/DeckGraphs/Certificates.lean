import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# Finite certificates for three height-two improvements

The bottom and top have labels 0 and 1. The six lower interior events have
labels 2 through 7. The upper events start at 8. Each 15- and 18-event right-hand example
uses a degree-aligning relabeling described in verify.py.

This file checks the stated components in the Lean kernel. The full induced
deck comparison and exhaustive search are separate finite computations.
-/

namespace DeckGraphs

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

private def row7 (b : Bool) : ℕ → ℕ
  | 0 => 32766
  | 1 => 0
  | 2 => if b then 27650 else 30722
  | 3 => if b then 22018 else 26114
  | 4 => if b then 28930 else 21762
  | 5 => 12802
  | 6 => 6402
  | 7 => 3586
  | _ => 2

private def row8 (b : Bool) : ℕ → ℕ
  | 0 => 65534
  | 1 => 0
  | 2 => 61442
  | 3 => 52226
  | 4 => 41730
  | 5 => 7682
  | 6 => if b then 20738 else 18690
  | 7 => if b then 2818 else 4866
  | _ => 2

def r7 (b : Bool) (x y : Fin 15) : Prop := (row7 b x.val).testBit y.val = true
def r8 (b : Bool) (x y : Fin 16) : Prop := (row8 b x.val).testBit y.val = true

instance (b : Bool) : DecidableRel (r7 b) := fun x y => by unfold r7; infer_instance
instance (b : Bool) : DecidableRel (r8 b) := fun x y => by unfold r8; infer_instance

section Bounded

variable {n : ℕ} [NeZero n] (r : Fin n → Fin n → Prop)

private def Valid : Prop :=
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x, x ≠ 0 → r 0 x) ∧ (∀ x, x ≠ 1 → r x 1)

private def bounded (h : Valid r) : BoundedCausalSet (Fin n) where
  before := r
  irrefl := h.1
  trans := h.2.1 _ _ _
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 1
  bot_before := h.2.2.1
  before_top := h.2.2.2

private def adjacent (x y : Fin n) : Prop :=
  (x ≠ 0 ∧ x ≠ 1) ∧ (y ≠ 0 ∧ y ≠ 1) ∧ (r x y ∨ r y x)

private instance [DecidableRel r] : DecidableRel (adjacent r) := fun x y => by
  unfold adjacent
  infer_instance

private def RadiusThree (a : Fin n) : Prop :=
  (a ≠ 0 ∧ a ≠ 1) ∧ ∀ x, x ≠ 0 → x ≠ 1 →
  x = a ∨ adjacent r a x ∨ (∃ y, adjacent r a y ∧ adjacent r y x) ∨
  (∃ y z, adjacent r a y ∧ adjacent r y z ∧ adjacent r z x)

private theorem connected (h : Valid r) (a : Fin n) (ha : RadiusThree r a) :
    InteriorConnected (bounded r h) := by
  let R := interiorAdj (bounded r h)
  have reach (x : Fin n) (hx : IsInterior (bounded r h) x) :
      Relation.ReflTransGen R a x := by
    rcases ha.2 x hx.1 hx.2 with rfl | u | ⟨y,u,v⟩ | ⟨y,z,u,v,w⟩
    · exact .refl
    · exact .single u
    · exact .tail (.single u) v
    · exact .tail (.tail (.single u) v) w
  have back {x y : Fin n} (p : Relation.ReflTransGen R x y) :
      Relation.ReflTransGen R y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih =>
      exact (Relation.ReflTransGen.single (r := R) ⟨e.2.1, e.1, e.2.2.symm⟩).trans ih
  exact ⟨⟨a, ha.1⟩, fun x y hx hy => (back (reach x hx)).trans (reach y hy)⟩

end Bounded

private theorem valid7 : ∀ b, Valid (r7 b) := by unfold Valid; decide +kernel
private theorem valid8 : ∀ b, Valid (r8 b) := by unfold Valid; decide +kernel

def pair7 (b : Bool) := bounded (r7 b) (valid7 b)
def pair8 (b : Bool) := bounded (r8 b) (valid8 b)

instance (b : Bool) : DecidableRel (pair7 b).before := inferInstanceAs (DecidableRel (r7 b))
instance (b : Bool) : DecidableRel (pair8 b).before := inferInstanceAs (DecidableRel (r8 b))

theorem connected7 (b : Bool) : InteriorConnected (pair7 b) := by
  have h : ∀ s, RadiusThree (r7 s) 5 := by unfold RadiusThree adjacent; decide +kernel
  exact connected (r7 b) (valid7 b) 5 (h b)

theorem connected8 (b : Bool) : InteriorConnected (pair8 b) := by
  have h : ∀ s, RadiusThree (r8 s) 5 := by unfold RadiusThree adjacent; decide +kernel
  exact connected (r8 b) (valid8 b) 5 (h b)

section Obstruction

variable {n : ℕ} (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

/-- Search only a chosen list of vertices. An isomorphism must preserve full
degrees, equality, and directed incidence with every previously matched pair. -/
private def compatible (ps : List (Fin n × Fin n)) (x y : Fin n) : Bool :=
  decide (outDeg r x = outDeg s y ∧ inDeg r x = inDeg s y ∧
    ∀ p ∈ ps, (x = p.1 ↔ y = p.2) ∧ (r x p.1 ↔ s y p.2) ∧ (r p.1 x ↔ s p.2 y))

private def blocked (ps : List (Fin n × Fin n)) : List (Fin n) → Bool
  | [] => false
  | x :: xs => (List.finRange n).all fun y =>
      !compatible r s ps x y || blocked ((x,y) :: ps) xs

private theorem blocked_sound (xs : List (Fin n)) (h : blocked r s [] xs = true) :
    ¬ Nonempty (r ≃r s) := by
  rintro ⟨e⟩
  suffices ∀ ps : List (Fin n × Fin n), (∀ p ∈ ps, e p.1 = p.2) →
      blocked r s ps xs = true → False from this [] (by simp) h
  clear h
  induction xs with
  | nil => simp [blocked]
  | cons x xs ih =>
    intro ps hp bad
    have ok : compatible r s ps x (e x) = true := by
      apply decide_eq_true
      refine ⟨outDeg_congr e x, inDeg_congr e x, fun p hmem => ?_⟩
      rw [← hp p hmem]
      exact ⟨e.injective.eq_iff.symm, e.map_rel_iff.symm, e.map_rel_iff.symm⟩
    simp only [blocked, List.all_eq_true] at bad
    have branch := bad (e x) (List.mem_finRange _)
    simp only [ok, Bool.not_true, Bool.false_or] at branch
    apply ih _ _ branch
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · exact hp p hmem

private theorem degrees (h : ∀ x, (outDeg r x, inDeg r x) = (outDeg s x, inDeg s x)) :
    degreeProfile r = degreeProfile s := by
  unfold degreeProfile
  exact Multiset.map_congr rfl (fun x _ => h x)

end Obstruction

theorem separated7 : ¬ IsoOrDual (r7 false) (r7 true) := by
  exact not_or.mpr ⟨blocked_sound _ _ [8,4,6,11,2,10] (by decide +kernel),
    blocked_sound _ _ [2,3] (by decide +kernel)⟩

theorem separated8 : ¬ IsoOrDual (r8 false) (r8 true) := by
  exact not_or.mpr ⟨blocked_sound _ _ [6,7,8,4,9,5,10,2,11] (by decide +kernel),
    blocked_sound _ _ [2] (by decide +kernel)⟩

theorem degrees7 : degreeProfile (r7 false) = degreeProfile (r7 true) :=
  degrees _ _ (by decide +kernel)

theorem degrees8 : degreeProfile (r8 false) = degreeProfile (r8 true) :=
  degrees _ _ (by decide +kernel)

section Intervals

variable {n : ℕ} (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]

private theorem intervals (f : Fin n → Equiv.Perm (Fin n))
    (h : ∀ x y, (r x y ↔ s x (f x y)) ∧
      (r x y → (intervalPoints r x y).card = (intervalPoints s x (f x y)).card)) (k : ℕ) :
    intervalAbundance r k = intervalAbundance s k := by
  have hit (x y : Fin n) :
      (r x y ∧ (intervalPoints r x y).card = k) ↔
      (s x (f x y) ∧ (intervalPoints s x (f x y)).card = k) := by
    rw [← (h x y).1]
    exact and_congr_right fun e => by rw [(h x y).2 e]
  unfold intervalAbundance
  apply Finset.card_bij (fun p _ => (p.1, f p.1 p.2))
  · rintro ⟨x,y⟩ hxy
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hit] using hxy
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h'
    obtain ⟨rfl, h''⟩ := Prod.mk.inj h'
    exact Prod.ext rfl ((f x).injective h'')
  · rintro ⟨x,y⟩ hxy
    obtain ⟨w,rfl⟩ := (f x).surjective y
    refine ⟨(x,w), ?_, rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hit] using hxy

end Intervals

private def move7 (x : Fin 15) : Equiv.Perm (Fin 15) :=
  if x = 2 then Equiv.swap 12 10 else if x = 3 then Equiv.swap 13 12 else
  if x = 4 then Equiv.swap 10 13 else Equiv.refl _

private def move8 (x : Fin 16) : Equiv.Perm (Fin 16) :=
  if x = 6 ∨ x = 7 then Equiv.swap 11 12 else Equiv.refl _

theorem intervals7 (j : ℕ) : intervalAbundance (r7 false) j = intervalAbundance (r7 true) j :=
  intervals _ _ move7 (by decide +kernel) j

theorem intervals8 (j : ℕ) : intervalAbundance (r8 false) j = intervalAbundance (r8 true) j :=
  intervals _ _ move8 (by decide +kernel) j

private def row9 (b : Bool) : ℕ → ℕ
  | 0 => 262142
  | 1 => 0
  | 2 => 245762
  | 3 => if b then 205826 else 208898
  | 4 => if b then 169986 else 166914
  | 5 => 84482
  | 6 => 42498
  | 7 => 11010
  | _ => 2

def r9 (b : Bool) (x y : Fin 18) : Prop := (row9 b x.val).testBit y.val = true
instance (b : Bool) : DecidableRel (r9 b) := fun x y => by unfold r9; infer_instance

private theorem valid9 : ∀ b, Valid (r9 b) := by unfold Valid; decide +kernel

def pair9 (b : Bool) := bounded (r9 b) (valid9 b)
instance (b : Bool) : DecidableRel (pair9 b).before := inferInstanceAs (DecidableRel (r9 b))

theorem connected9 (b : Bool) : InteriorConnected (pair9 b) := by
  have h : ∀ s, RadiusThree (r9 s) 5 := by unfold RadiusThree adjacent; decide +kernel
  exact connected (r9 b) (valid9 b) 5 (h b)

theorem separated9 : ¬ IsoOrDual (r9 false) (r9 true) := by
  exact not_or.mpr ⟨blocked_sound _ _ [8,7,12,3,13,6,9,5,10,2,11] (by decide +kernel),
    blocked_sound _ _ [2] (by decide +kernel)⟩

theorem degrees9 : degreeProfile (r9 false) = degreeProfile (r9 true) :=
  degrees _ _ (by decide +kernel)

private def move9 (x : Fin 18) : Equiv.Perm (Fin 18) :=
  if x = 3 ∨ x = 4 then Equiv.swap 10 12 else Equiv.refl _

theorem intervals9 (j : ℕ) : intervalAbundance (r9 false) j = intervalAbundance (r9 true) j :=
  intervals _ _ move9 (by decide +kernel) j

end DeckGraphs
