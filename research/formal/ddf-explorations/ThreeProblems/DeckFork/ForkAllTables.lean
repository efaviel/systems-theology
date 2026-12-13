import DeckFork.ForkRowCounts
import DeckFork.ForkRowTwins
import DeckFork.ForkEqualPasts
import DeckFork.ForkDual

/-! Complete reconstruction of every three-middle fork whose peripheral
comparisons are specified by an arbitrary oriented table on its attachment
types and extremal ranks. No geometric separation of the branches is needed. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

private abbrev Ix := ForkTag × Bool

private def rowViolation (T : EdgeTable) (i : Ix) : Probe (RowRoot ⊕ Fin 1) := fun E A =>
  let y : ForkTag := fun j =>
    (E (Sum.inr 0) (Sum.inl (Sum.inl j)),A (Sum.inr 0) (Sum.inl (Sum.inl j)),A (Sum.inl (Sum.inl j)) (Sum.inr 0))
  if BadCell T i.1 (switchTag i.2 y) (A (Sum.inl (Sum.inr ())) (Sum.inr 0)) then 1 else 0

private theorem verdict_value (F : MiddleFork P) (b : Bool) (T : EdgeTable) (i : Ix) (x : Fin m) :
    rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) x) =
      ∑ y : Fin m, if BadCell T i.1 (switchTag i.2 (attachTag P.before (F.order b) (skip P y)))
        (decide (P.before (skip P x) (skip P y))) then (1:ℤ) else 0 := by
  let _ : DecidableEq (Fin 1) := fun a c => Classical.propDecidable (a=c)
  unfold rooted
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _
  intro f
  change (if BadCell T i.1 (switchTag i.2 (attachTag (trimRel P) (F.trimOrder b) (f 0)))
    (decide (trimRel P x (f 0))) then (1:ℤ) else 0) = _
  rw [F.trim_tag]
  rfl

private theorem verdict_zero (F : MiddleFork P) (b : Bool) (T : EdgeTable) (i : Ix) (x : Fin m) :
    rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) x) = 0 ↔
      ∀ y,BadCell T i.1 (switchTag i.2 (attachTag P.before (F.order b) (skip P y)))
        (decide (P.before (skip P x) (skip P y))) = false := by
  rw [verdict_value]
  let J (y : Fin m) := BadCell T i.1 (switchTag i.2 (attachTag P.before (F.order b) (skip P y)))
        (decide (P.before (skip P x) (skip P y)))
  change (∑ y,if J y then (1:ℤ) else 0) = 0 ↔ ∀ y,J y=false
  constructor
  · intro zero y
    have h := single_le_sum (f:=fun a => if J a then (1:ℤ) else 0)
      (fun a (_ : a ∈ univ) => by split <;> decide) (mem_univ y)
    rw [zero] at h
    cases hy : J y
    · rfl
    · rw [hy] at h
      exact False.elim ((by decide : ¬(1:ℤ) ≤ 0) h)
  · intro h
    simp [h]

private theorem verdict_same (F : MiddleFork P) (b : Bool) (tw : RowTwins F b) (T : EdgeTable) (i : Ix) (u v : Fin m)
    (hu : BelowFirst (trimRel P) (F.trimOrder b) u) (hv : BelowFirst (trimRel P) (F.trimOrder b) v) :
    rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) u) =
      rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) v) := by
  rw [verdict_value,verdict_value]
  apply sum_congr rfl
  intro y _
  have eq : decide (P.before (skip P u) (skip P y)) = decide (P.before (skip P v) (skip P y)) :=
    decide_eq_decide.mpr (tw u v y hu hv)
  rw [eq]

/-- Only the source is assumed to have a three-middle fork and an extremal
base governed by its oriented attachment table. The table may use the stem
and distinguish the branches arbitrarily. -/
theorem reconstruct_any_oriented_table (F : MiddleFork P) {T : EdgeTable} (base : OrientedBase F T)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  by_cases full : k=m+1
  · subst k
    exact whole_iso P Q deck
  have km : k ≤ m := by omega
  by_cases pivot : FuturePivot F
  · exact reconstruct_future_pivot F base pivot deck hkn hk five
  by_cases same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right
  swap
  · exact reconstruct_oriented_fork F base (.inl same) deck hkn hk five
  have counts := equal_private_counts F (congrArg Prod.snd same)
  by_cases pos : 0 < privateCount F false
  swap
  · have zero (b : Bool) : privateCount F b = 0 := by cases b <;> omega
    exact reconstruct_same_branch_pasts F base (branch_pasts_of_empty F zero) deck hkn hk five
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  have pTw := table_has_row_twins F base
  have qTw := transfer_row_twins F G pTw deck km hk
  have sizes := privateCount_matching F G counts deck km hk
  have selector {B : BoundedCausalSet (Fin (m+1))} [DecidableRel B.before] (H : MiddleFork B)
      (b : Bool) (nonempty : 0 < privateCount H b) : ∃ v,BelowFirst (trimRel B) (H.trimOrder b) v := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp nonempty
    exact ⟨v,(mem_filter.mp hv).2⟩
  choose p hp using (fun b => selector F b (by cases b <;> omega))
  choose q hq using (fun b => selector G b (by rw [sizes]; exact pos))
  let a (b : Bool) (i : Ix) := rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) (p b))
  let c (b : Bool) (i : Ix) := rooted (trimRel Q) (rowViolation T i) (extraRow (G.trimOrder b) (q b))
  have fixedP (b : Bool) (i : Ix) (v : Fin m) (h : BelowFirst (trimRel P) (F.trimOrder b) v) :
      rooted (trimRel P) (rowViolation T i) (extraRow (F.trimOrder b) v) = a b i :=
    verdict_same F b (pTw b) T i v (p b) h (hp b)
  have fixedQ (b : Bool) (i : Ix) (v : Fin m) (h : BelowFirst (trimRel Q) (G.trimOrder b) v) :
      rooted (trimRel Q) (rowViolation T i) (extraRow (G.trimOrder b) v) = c b i :=
    verdict_same G b (qTw b) T i v (q b) h (hq b)
  obtain ⟨b,stats⟩ := align_twin_row_values F G (rowViolation T) a c fixedP fixedQ counts pos deck km hk
  obtain ⟨g,tags,levels⟩ := align_at_either_orientation F G same deck hkn hk five b
  apply reconstruct_from_exclusive_rows F G base pivot deck km hk b g tags levels
  intro x y diff nx ny edge
  have qx := (middle_tag_iff F G b (tags x)).not.mpr nx
  have qy := (middle_tag_iff F G b (tags y)).not.mpr ny
  have permit := permitted_of_outside_edge G qx qy edge
  rw [levels,levels] at permit
  by_cases bot : x = P.bot
  · exact bot ▸ P.bot_before _ (fun e => Q.irrefl _ ((bot.trans e.symm) ▸ edge))
  have qxb : g x ≠ Q.bot := fun h => bot ((layer_bottom_iff _).1 ((levels x).symm.trans ((layer_bottom_iff _).2 h)))
  have qyb : g y ≠ Q.bot := fun h => Q.asymm (Q.bot_before _ qxb) (h ▸ edge)
  obtain ⟨i,ix⟩ := skip_onto P bot
  obtain ⟨j,jx⟩ := skip_onto Q qxb
  obtain ⟨v,vy⟩ := skip_onto Q qyb
  obtain ⟨d,l,r⟩ : ∃d : Bool, P.before x (F.order d 1) ∧ ¬P.before x (F.order d 2) := by
    by_cases yes : P.before x F.left
    · exact ⟨false,yes,fun right => diff (iff_of_true yes right)⟩
    · exact ⟨true,of_not_not (fun right => diff (iff_of_false yes right)),yes⟩
  let orient := if d then !b else b
  have branch : (Q.before (g x) (G.order orient 1) ↔ P.before x (F.order d 1)) ∧
      (Q.before (g x) (G.order orient 2) ↔ P.before x (F.order d 2)) := by
    have h1 := (tag_condition (tags x) 1).2.1
    have h2 := (tag_condition (tags x) 2).2.1
    cases d <;> cases b <;> first | exact ⟨h1,h2⟩ | exact ⟨h2,h1⟩
  have hi : BelowFirst (trimRel P) (F.trimOrder d) i := by
    simp only [BelowFirst,trimRel,F.skip_trimOrder,ix]
    exact ⟨l,r⟩
  have hj : BelowFirst (trimRel Q) (G.trimOrder orient) j := by
    simp only [BelowFirst,trimRel,G.skip_trimOrder,jx]
    exact ⟨branch.1.mpr l,branch.2.not.mpr r⟩
  let test : Ix := (attachTag P.before (F.order false) x,d)
  have clean : rooted (trimRel P) (rowViolation T test) (extraRow (F.trimOrder d) i) = 0 := by
    apply (verdict_zero _ _ _ _ _).2
    intro t
    change BadCell T (attachTag P.before (F.order false) x)
      (switchTag d (attachTag P.before (F.order d) (skip P t))) (decide (P.before (skip P i) (skip P t))) = false
    rw [F.initialTag,ix]
    apply decide_eq_false (p := _)
    rintro ⟨_,nt,old,bad⟩
    have hit := ((base _ _ nx ((F.outsideTag_iff _ _).1 nt)).1 (of_decide_eq_true old)).2
    exact Bool.noConfusion (hit.symm.trans bad)
  have no := (verdict_zero G orient T test j).1
    ((fixedQ orient test j hj).trans ((stats d test).symm.trans ((fixedP d test i hi).symm.trans clean))) v
  have adjust : switchTag d (attachTag Q.before (G.order orient) (g y)) =
      attachTag Q.before (G.order b) (g y) := by
    cases d
    · rfl
    · exact (G.stepTag (!b) (g y)).trans (by rw [Bool.not_not])
  change BadCell T (attachTag P.before (F.order false) x) (switchTag d (attachTag Q.before (G.order orient) (skip Q v)))
    (decide (Q.before (skip Q j) (skip Q v))) = false at no
  rw [jx,vy,adjust,tags] at no
  apply (base x y nx ny).2
  refine ⟨permit,?_⟩
  by_contra wrong
  exact (of_decide_eq_false no) ⟨(F.outsideTag_iff _ _).2 nx,(F.outsideTag_iff _ _).2 ny,
    decide_eq_true edge,Bool.eq_false_iff.mpr wrong⟩

/-- The order-dual assertion covers the inverted fork with a common upper stem. -/
theorem reconstruct_any_inverted_table (F : MiddleFork (DeckLocal.Separation.reverseOrder P)) {T : EdgeTable}
    (base : OrientedBase F T) (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1)
    (hk : 9 ≤ k) (five : SameFiveInvariants P Q) : Nonempty (P.before ≃r Q.before) := by
  have rev : SameDeck (DeckLocal.Separation.reverseOrder P).before (DeckLocal.Separation.reverseOrder Q).before k :=
    DeckLocal.Separation.sameDeck_flip (r:=P.before) (s:=Q.before) deck
  obtain ⟨e⟩ := reconstruct_any_oriented_table (Q:=DeckLocal.Separation.reverseOrder Q)
    F base rev hkn hk (reverse_five five)
  exact ⟨relIsoFlip e⟩

#print axioms reconstruct_any_oriented_table
#print axioms reconstruct_any_inverted_table
end
end DeckFork
