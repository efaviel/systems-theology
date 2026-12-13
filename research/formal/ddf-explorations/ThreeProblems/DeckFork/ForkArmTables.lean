import DeckFork.ForkLeafBalance
import DeckFork.ForkTrimPlacement
import DeckFork.ForkBranches

/-! Tables that depend only on the two leaves reconstruct even when the leaves
have equal degree pairs and no proper common successor. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

private theorem reversed_tags (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} {x y : Fin n}
    (h : attachTag Q.before (G.order b) y = attachTag P.before (F.order false) x) :
    attachTag Q.before (G.order (!b)) y = attachTag P.before (F.order true) x := by
  funext i
  cases b <;> fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1

/-- In the equal-degree case the one-point matching can use either requested
orientation. There need not be a branch-swapping automorphism of the source. -/
theorem align_at_either_orientation (F : MiddleFork P) (G : MiddleFork Q)
    (same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) (five : SameFiveInvariants P Q)
    (b : Bool) :
    ∃ g : Equiv.Perm (Fin n), (∀ x, attachTag Q.before (G.order b) (g x) =
      attachTag P.before (F.order false) x) ∧ (∀ x,layer Q (g x) = layer P x) := by
  obtain ⟨c,e,tags⟩ := align_tags P Q F G deck hkn hk
  by_cases order : b = c
  · subst b
    exact refine_tag_alignment F G c e tags five.2.2.2.1
  have flip : b = !c := by cases b <;> cases c <;> simp_all
  have cards (t : ForkTag) : Fintype.card {x // attachTag P.before (F.order false) x = t} =
      Fintype.card {x // attachTag P.before (F.order true) x = t} := by
    have eq := equal_degrees_balance F same t
    rw [rooted_tagProbe,rooted_tagProbe] at eq
    exact_mod_cast eq
  let piece t := Fintype.equivOfCardEq (cards t)
  let f := Equiv.ofFiberEquiv piece
  apply refine_tag_alignment F G b (f.trans e) _ five.2.2.2.1
  intro x
  rw [flip]
  exact (reversed_tags F G (tags (f x))).trans (Equiv.ofFiberEquiv_map piece x)

abbrev ArmTag := Bool → Bool × Bool × Bool

def keepArms (t : ForkTag) : ArmTag
  | false => t 1
  | true => t 2

def armTag (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Bool → Fin n) (x : Fin n) : ArmTag :=
  fun i => (decide (x=z i),decide (r x (z i)),decide (r (z i) x))

def MiddleFork.arms (F : MiddleFork P) : Bool → (Bool → Fin n)
  | false => branchPair F.left F.right
  | true => branchPair F.right F.left

theorem MiddleFork.keepArms_tag (F : MiddleFork P) (b : Bool) (x : Fin n) :
    keepArms (attachTag P.before (F.order b) x) = armTag P.before (F.arms b) x := by
  funext i
  cases b <;> cases i <;> rfl

abbrev ArmTable := ArmTag → ArmTag → Bool

def forbiddenArm (T : ArmTable) : Probe (Bool ⊕ Fin 2) := fun E A =>
  let t (i : Fin 2) : ArmTag := fun j =>
    (E (Sum.inr i) (Sum.inl j),A (Sum.inr i) (Sum.inl j),A (Sum.inl j) (Sum.inr i))
  if A (Sum.inr 0) (Sum.inr 1) = true ∧ T (t 0) (t 1) = false then 1 else 0

def forbiddenPairs (F : MiddleFork P) (b : Bool) (T : ArmTable) : Finset (Fin n × Fin n) :=
  univ.filter fun p => P.before p.1 p.2 ∧
    T (keepArms (attachTag P.before (F.order b) p.1)) (keepArms (attachTag P.before (F.order b) p.2)) = false

theorem forbiddenArm_count (F : MiddleFork P) (b : Bool) (T : ArmTable) :
    rooted P.before (forbiddenArm T) (F.arms b) = ((forbiddenPairs F b T).card : ℤ) := by
  let _ : DecidableEq (Fin 2) := fun i j => Classical.propDecidable (i = j)
  unfold rooted
  calc
    _ = ∑ p : Fin n × Fin n, if P.before p.1 p.2 ∧ T (armTag P.before (F.arms b) p.1)
        (armTag P.before (F.arms b) p.2) = false then (1 : ℤ) else 0 := by
      apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) _ _
      intro f
      change (if decide (P.before (f 0) (f 1)) = true ∧ _ then (1 : ℤ) else 0) = _
      simp only [decide_eq_true_eq]
      rfl
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_one,forbiddenPairs,F.keepArms_tag]

private theorem touching_middle (F : MiddleFork P) (G : MiddleFork Q) {b : Bool} (g : Equiv.Perm (Fin n))
    (tags : ∀ x, attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    {x y : Fin n} (touch : IsMiddle P.before x ∨ IsMiddle P.before y) :
    Q.before (g x) (g y) ↔ P.before x y := by
  rcases touch with hx | hy
  · obtain ⟨i,eq⟩ := (F.member false).1 hx
    have img := (tag_condition (tags x) i).1.mpr eq
    rw [img,eq]
    exact (tag_condition (tags y) i).2.2
  · obtain ⟨i,eq⟩ := (F.member false).1 hy
    have img := (tag_condition (tags y) i).1.mpr eq
    rw [img,eq]
    exact (tag_condition (tags x) i).2.1

private theorem equal_arm_base (F : MiddleFork P) (G : MiddleFork Q) {T : ArmTable}
    (same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right)
    (table : OrientedBase F (fun t u => T (keepArms t) (keepArms u)))
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  let A := fun _ : Unit => forbiddenArm T
  have marked := align_branch_features F G deck hkn (arity := fun _ : Unit => 2) A (fun _ _ => by omega)
  obtain ⟨b,cards⟩ : ∃ b : Bool, (forbiddenPairs F false T).card = (forbiddenPairs G b T).card := by
    have get {b : Bool} (h : profile P.before A (F.arms false) = profile Q.before A (G.arms b)) :
        (forbiddenPairs F false T).card = (forbiddenPairs G b T).card := by
      have eq := congrFun h ()
      change rooted P.before (forbiddenArm T) (F.arms false) = rooted Q.before (forbiddenArm T) (G.arms b) at eq
      rw [forbiddenArm_count,forbiddenArm_count] at eq
      exact_mod_cast eq
    exact marked.elim (fun h => ⟨false,get h.1⟩) (fun h => ⟨true,get h.1⟩)
  obtain ⟨g,tags,layers⟩ := align_at_either_orientation F G same deck hkn hk five b
  let d := g.prodCongr g
  have sub : (forbiddenPairs F false T).map d.toEmbedding ⊆ forbiddenPairs G b T := by
    intro p hp
    obtain ⟨⟨x,y⟩,mem,rfl⟩ := mem_map.mp hp
    obtain ⟨edge,bad⟩ := (mem_filter.mp mem).2
    have touch : IsMiddle P.before x ∨ IsMiddle P.before y := by
      by_contra! none
      have allowed := ((table x y none.1 none.2).1 edge).2
      exact Bool.noConfusion (allowed.symm.trans bad)
    apply mem_filter.mpr
    refine ⟨mem_univ _,(touching_middle F G g tags touch).2 edge,?_⟩
    change T (keepArms (attachTag Q.before (G.order b) (g x))) (keepArms (attachTag Q.before (G.order b) (g y))) = false
    rw [tags,tags]
    exact bad
  have all := Finset.eq_of_subset_of_card_le sub (by simpa only [card_map] using cards.ge)
  apply iso_of_outside_inclusion F G g tags _ deck hkn hk
  intro x y nx ny edge
  have nq := (middle_tag_iff F G b (tags x)).not.mpr nx
  have nr := (middle_tag_iff F G b (tags y)).not.mpr ny
  have permit : permitted (layer P x) (layer P y) := by
    simpa only [layers] using permitted_of_outside_edge G nq nr edge
  apply (table x y nx ny).2
  refine ⟨permit,?_⟩
  by_contra bad
  have mem : d.toEmbedding (x,y) ∈ forbiddenPairs G b T := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,edge,?_⟩
    change T (keepArms (attachTag Q.before (G.order b) (g x))) (keepArms (attachTag Q.before (G.order b) (g y))) = false
    rw [tags,tags]
    exact Bool.eq_false_iff.mpr bad
  rw [← all,Finset.mem_map'] at mem
  have source := (mem_filter.mp mem).2.1
  exact bad ((table x y nx ny).1 source).2

/-- A single, arbitrarily oriented table on the two leaf-attachment types,
together with the extremal ranks, reconstructs the entire order against an
arbitrary mate. No branch-degree or common-neighbor hypothesis is needed. -/
theorem reconstruct_arm_table {m : ℕ} {S R : BoundedCausalSet (Fin (m+1))}
    [DecidableRel S.before] [DecidableRel R.before] (F : MiddleFork S) {T : ArmTable}
    (table : OrientedBase F (fun t u => T (keepArms t) (keepArms u)))
    (deck : SameDeck S.before R.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants S R) :
    Nonempty (S.before ≃r R.before) := by
  by_cases same : DeckLocal.Height.label S.before F.left = DeckLocal.Height.label S.before F.right
  · obtain ⟨G⟩ := recognizeMiddleFork S R deck hkn (by omega) five F
    exact equal_arm_base F G same table deck hkn hk five
  · exact reconstruct_oriented_fork F table (.inl same) deck hkn hk five

#print axioms align_at_either_orientation
#print axioms reconstruct_arm_table
end
end DeckFork
