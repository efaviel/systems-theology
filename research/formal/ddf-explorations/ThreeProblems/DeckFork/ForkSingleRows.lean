import DeckFork.ForkResidual
import DeckFork.ForkRowAnchor

/-! If each branch has one predecessor outside the other's past, every
oriented attachment table, including stem-dependent ones, reconstructs. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def rowBad (T : EdgeTable) (d : Bool) : Probe (RowRoot ⊕ Fin 1) := fun E A =>
  let t (x : RowRoot ⊕ Fin 1) : ForkTag := fun i =>
    (E x (Sum.inl (Sum.inl i)),A x (Sum.inl (Sum.inl i)),A (Sum.inl (Sum.inl i)) x)
  if BadCell T (switchTag d (t (Sum.inl (Sum.inr ())))) (switchTag d (t (Sum.inr 0)))
    (A (Sum.inl (Sum.inr ())) (Sum.inr 0)) then 1 else 0

private theorem rowBad_zero (F : MiddleFork P) (S : HasSingleRows F) (b d : Bool) (T : EdgeTable) :
    rooted (trimRel P) (rowBad T d) (rowOrder F S b) = 0 ↔ ∀ v : Fin m,
    BadCell T (switchTag d (attachTag P.before (F.order b) (skip P (rowPoint F S b))))
      (switchTag d (attachTag P.before (F.order b) (skip P v)))
      (decide (P.before (skip P (rowPoint F S b)) (skip P v))) = false := by
  let _ : DecidableEq (Fin 1) := fun a c => Classical.propDecidable (a=c)
  let J (v : Fin m) := BadCell T (switchTag d (attachTag P.before (F.order b) (skip P (rowPoint F S b))))
      (switchTag d (attachTag P.before (F.order b) (skip P v)))
      (decide (P.before (skip P (rowPoint F S b)) (skip P v)))
  have ev (f : Fin 1 → Fin m) : evalProbe (trimRel P) (rowBad T d) (Sum.elim (rowOrder F S b) f) =
      if J (f 0) then (1:ℤ) else 0 := by
    change (if BadCell T (switchTag d (attachTag (trimRel P) (F.trimOrder b) (rowPoint F S b)))
      (switchTag d (attachTag (trimRel P) (F.trimOrder b) (f 0))) (decide (trimRel P (rowPoint F S b) (f 0)))
      then (1:ℤ) else 0) = _
    rw [F.trim_tag,F.trim_tag]
    rfl
  have sum : rooted (trimRel P) (rowBad T d) (rowOrder F S b) = ∑ x, if J x then (1:ℤ) else 0 := by
    unfold rooted
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _
    exact ev
  rw [sum]
  change _ = 0 ↔ ∀ v,J v = false
  constructor
  · intro zero v
    have bound := Finset.single_le_sum (f := fun x => if J x then (1:ℤ) else 0)
       (fun x (_ : x ∈ univ) => by split <;> decide) (mem_univ v)
    rw [zero] at bound
    cases h : J v
    · rfl
    · rw [h] at bound
      exact False.elim ((by decide : ¬(1:ℤ) ≤ 0) bound)
  · intro h
    simp [h]

/-- Both private lower attachments are recognized internally. No branch
degree difference, shared upper, or preliminary match of the mate is needed. -/
theorem reconstruct_single_branch_pasts (F : MiddleFork P) {T : EdgeTable} (base : OrientedBase F T)
    (one : HasSingleRows F)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) (five : SameFiveInvariants P Q) :
    Nonempty (P.before ≃r Q.before) := by
  by_cases full : k=m+1
  · subst k
    exact whole_iso P Q deck
  by_cases pivot : FuturePivot F
  · exact reconstruct_future_pivot F base pivot deck hkn hk five
  by_cases same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right
  swap
  · exact reconstruct_oriented_fork F base (.inl same) deck hkn hk five
  have km : k ≤ m := by omega
  obtain ⟨G⟩ := recognizeMiddleFork P Q deck hkn (by omega) five F
  have two := singleRows_transfer F G one deck km hk
  obtain ⟨b,probes⟩ := align_row_features F G one two deck km hk
  obtain ⟨g,tags,levels⟩ := align_at_either_orientation F G same deck hkn hk five b
  have no (d : Bool) : rooted (trimRel P) (rowBad T d) (rowOrder F one d) = 0 := by
    apply (rowBad_zero _ _ _ _ _).2
    intro v
    rw [F.initialTag,F.initialTag]
    apply decide_eq_false (p := _)
    rintro ⟨nx,ny,edge,bad⟩
    have ok := ((base _ _ ((F.outsideTag_iff _ _).1 nx) ((F.outsideTag_iff _ _).1 ny)).1
      (of_decide_eq_true edge)).2
    exact Bool.noConfusion (ok.symm.trans bad)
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
  obtain ⟨i,ix⟩ := skip_onto Q qxb
  obtain ⟨j,jy⟩ := skip_onto Q qyb
  obtain ⟨d,l,r⟩ : ∃d : Bool, P.before x (F.order d 1) ∧ ¬P.before x (F.order d 2) := by
    by_cases yes : P.before x F.left
    · exact ⟨false,yes,fun right => diff (iff_of_true yes right)⟩
    · exact ⟨true,of_not_not (fun right => diff (iff_of_false yes right)),yes⟩
  let c := if d then !b else b
  have swap1 : (Q.before (g x) (G.order c 1) ↔ P.before x (F.order d 1)) ∧
      (Q.before (g x) (G.order c 2) ↔ P.before x (F.order d 2)) := by
    have h1 := (tag_condition (tags x) 1).2.1
    have h2 := (tag_condition (tags x) 2).2.1
    cases d <;> cases b <;> first | exact ⟨h1,h2⟩ | exact ⟨h2,h1⟩
  have idrow : i = rowPoint G two c := by
    apply (rowPoint_spec G two c i).1
    simp only [BelowFirst,trimRel,G.skip_trimOrder,ix]
    exact ⟨swap1.1.mpr l,swap1.2.not.mpr r⟩
  have adjust (w : Fin (m+1)) :
      switchTag d (attachTag Q.before (G.order c) w) = attachTag Q.before (G.order b) w := by
    cases d
    · rfl
    · exact (G.stepTag (!b) w).trans (by rw [Bool.not_not])
  have rule := (rowBad_zero G two c d T).1 ((probes d (rowBad T d)).symm.trans (no d)) j
  rw [← idrow,ix,jy,adjust,adjust] at rule
  apply (base x y nx ny).2
  refine ⟨permit,?_⟩
  by_contra wrong
  apply (of_decide_eq_false rule)
  exact ⟨(G.outsideTag_iff _ _).2 qx,(G.outsideTag_iff _ _).2 qy,decide_eq_true edge,
    by rw [tags,tags]; exact Bool.eq_false_iff.mpr wrong⟩

#print axioms reconstruct_single_branch_pasts
end
end DeckFork
