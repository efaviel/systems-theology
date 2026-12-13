import DeckFork.Placement

/-! A fork may have an incomplete extremal base. An arbitrary common table on
the attachment classes can specify which lower-to-upper rectangles occur. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

abbrev EdgeTable := ForkTag → ForkTag → Bool

/-- In either numbering of the branches, the permitted extremal comparisons
are selected by the same table of source and target attachment classes. -/
def TableBase {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (T : EdgeTable) : Prop :=
  ∀ (b : Bool) (x y : Fin n), ¬ IsMiddle P.before x → ¬ IsMiddle P.before y →
    (P.before x y ↔ permitted (layer P x) (layer P y) ∧
      T (attachTag P.before (F.order b) x) (attachTag P.before (F.order b) y) = true)

/-- A table on attachment types for one fixed branch numbering of the source. -/
def OrientedBase {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (T : EdgeTable) : Prop :=
  ∀ x y, ¬IsMiddle P.before x → ¬IsMiddle P.before y →
    (P.before x y ↔ permitted (layer P x) (layer P y) ∧
      T (attachTag P.before (F.order false) x) (attachTag P.before (F.order false) y) = true)

def OutsideTag (t : ForkTag) : Prop := ∀ i, (t i).1 = false

theorem MiddleFork.outsideTag_iff {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before]
    (F : MiddleFork P) (b : Bool) (x : Fin n) :
    OutsideTag (attachTag P.before (F.order b) x) ↔ ¬IsMiddle P.before x :=
  (forall_congr' fun _ => decide_eq_false_iff_not).trans (F.away_iff b x)

def testPair (W : ForkTag → ForkTag → Bool → Bool) : Probe (ForkRoot ⊕ Fin 2) :=
  fun E A =>
    let t (j : Fin 2) : ForkTag := fun i =>
      (E (Sum.inr j) (Sum.inl i), A (Sum.inr j) (Sum.inl i),A (Sum.inl i) (Sum.inr j))
    if W (t 0) (t 1) (A (Sum.inr 0) (Sum.inr 1)) then 1 else 0

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

theorem testPair_nonneg (r : Fin n → Fin n → Prop) [DecidableRel r]
    (W : ForkTag → ForkTag → Bool → Bool) (z : ForkRoot → Fin n) :
    0 ≤ rooted r (testPair W) z := by
  apply Finset.sum_nonneg
  intro f _
  change 0 ≤ if W (attachTag r z (f 0)) (attachTag r z (f 1)) (decide (r (f 0) (f 1))) then (1 : ℤ) else 0
  split <;> decide

theorem testPair_zero_iff (r : Fin n → Fin n → Prop) [DecidableRel r]
    (W : ForkTag → ForkTag → Bool → Bool) (z : ForkRoot → Fin n) :
    rooted r (testPair W) z = 0 ↔
      ∀ x y, W (attachTag r z x) (attachTag r z y) (decide (r x y)) = false := by
  let _ : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)
  have ev (f : Fin 2 → Fin n) : evalProbe r (testPair W) (Sum.elim z f) =
      if W (attachTag r z (f 0)) (attachTag r z (f 1)) (decide (r (f 0) (f 1))) then (1 : ℤ) else 0 := rfl
  unfold rooted
  constructor
  · intro zero x y
    have bound := Finset.single_le_sum (f := fun f => evalProbe r (testPair W) (Sum.elim z f))
      (fun a (_ : a ∈ Finset.univ) => by rw [ev]; split <;> decide) (Finset.mem_univ ![x,y])
    rw [zero,ev] at bound
    have d : ¬ W (attachTag r z x) (attachTag r z y) (decide (r x y)) = true := by
      intro bad
      change (if W (attachTag r z x) (attachTag r z y) (decide (r x y)) then (1 : ℤ) else 0) ≤ 0 at bound
      rw [bad] at bound
      exact (by decide : ¬ (1 : ℤ) ≤ 0) bound
    exact Bool.eq_false_iff.mpr d
  · intro all
    apply Finset.sum_eq_zero
    intro f _
    rw [ev,all]
    rfl

/-- Every universal rule for two further observed vertices, simultaneously
valid at the two source orientations, holds at both orientations in a mate. -/
theorem transfer_pair_rule (F : MiddleFork P) (G : MiddleFork Q) (W : ForkTag → ForkTag → Bool → Bool)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (source : ∀ b x y, W (attachTag P.before (F.order b) x) (attachTag P.before (F.order b) y)
      (decide (P.before x y)) = false) :
    ∀ b x y, W (attachTag Q.before (G.order b) x) (attachTag Q.before (G.order b) y)
      (decide (Q.before x y)) = false := by
  have eq := marked_sum_eq deck hkn forkMarker F.marker G.marker F.weight_pos.ne'
    (testPair W) (by simpa [ForkRoot,ForkWitness] using hk)
  have zero (b : Bool) := (testPair_zero_iff P.before W (F.order b)).2 (source b)
  rw [zero,zero] at eq
  have zf := testPair_nonneg Q.before W (G.order false)
  have zt := testPair_nonneg Q.before W (G.order true)
  intro b
  apply (testPair_zero_iff Q.before W (G.order b)).1
  cases b <;> omega

def violates (T : EdgeTable) (u v : ForkTag) (edge : Bool) : Bool :=
  decide (OutsideTag u ∧ OutsideTag v ∧ edge = true ∧ T u v = false)

theorem iso_of_table_constraints (F : MiddleFork P) (G : MiddleFork Q) (b : Bool)
    (g : Equiv.Perm (Fin n)) {T : EdgeTable}
    (tags : ∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (layers : ∀ x, layer Q (g x) = layer P x) (table : OrientedBase F T)
    (allowed : ∀ x y, ¬IsMiddle Q.before x → ¬IsMiddle Q.before y → Q.before x y →
      T (attachTag Q.before (G.order b) x) (attachTag Q.before (G.order b) y) = true)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) :
    Nonempty (P.before ≃r Q.before) := by
  apply iso_of_outside_inclusion F G g tags _ deck hkn hk
  intro x y xx yy edge
  have nx := (middle_tag_iff F G b (tags x)).not.mpr xx
  have ny := (middle_tag_iff F G b (tags y)).not.mpr yy
  have permit : permitted (layer P x) (layer P y) := by
    simpa only [layers] using permitted_of_outside_edge G nx ny edge
  have t := allowed (g x) (g y) nx ny edge
  rw [tags,tags] at t
  exact (table x y xx yy).2 ⟨permit,t⟩

/-- The table is a hypothesis only on the source. The mate can be any bounded
causal set, with no chosen correspondence of the branch neighborhoods. -/
theorem reconstruct_fork_table (F : MiddleFork P) {T : EdgeTable} (table : TableBase F T)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k)
    (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  have good (b : Bool) (x y : Fin n) :
      violates T (attachTag P.before (F.order b) x) (attachTag P.before (F.order b) y)
        (decide (P.before x y)) = false := by
    apply decide_eq_false (p := _)
    rintro ⟨hx,hy,hxy,wrong⟩
    have allowed := ((table b x y ((F.outsideTag_iff b x).1 hx) ((F.outsideTag_iff b y).1 hy)).1
      (of_decide_eq_true hxy)).2
    simp_all
  have both := transfer_pair_rule F G (violates T) deck hkn hk good
  obtain ⟨b,g,tags,layers⟩ := align_layers F G deck hkn hk five
  apply iso_of_table_constraints F G b g tags layers (table false) _ deck hkn hk
  intro x y nx ny edge
  by_contra bad
  have forbidden := both b x y
  have v' : OutsideTag (attachTag Q.before (G.order b) x) ∧ OutsideTag (attachTag Q.before (G.order b) y) ∧
      decide (Q.before x y) = true ∧ T (attachTag Q.before (G.order b) x) (attachTag Q.before (G.order b) y) = false :=
    ⟨(G.outsideTag_iff _ _).2 nx,(G.outsideTag_iff _ _).2 ny,decide_eq_true edge,Bool.eq_false_iff.mpr bad⟩
  exact (of_decide_eq_false forbidden) v'

#print axioms transfer_pair_rule
#print axioms reconstruct_fork_table
end
end DeckFork
