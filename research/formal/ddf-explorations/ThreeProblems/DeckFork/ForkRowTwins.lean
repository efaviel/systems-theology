import DeckFork.ForkResidual
import DeckFork.ForkRowAnchor

/-! Three unmarked points over the trimmed fork recognize identical successor
sets inside each of the branch-exclusive lower classes. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped BigOperators Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def RowTwins (F : MiddleFork P) (b : Bool) : Prop := ∀ x u y,
  BelowFirst (trimRel P) (F.trimOrder b) x → BelowFirst (trimRel P) (F.trimOrder b) u →
    (trimRel P x y ↔ trimRel P u y)

private def defect : Probe (ForkRoot ⊕ Fin 3) := fun _ A =>
  let l (i : Fin 3) := A (Sum.inr i) (Sum.inl 1) && !A (Sum.inr i) (Sum.inl 2)
  if l 0 && l 1 && A (Sum.inr 0) (Sum.inr 2) && !A (Sum.inr 1) (Sum.inr 2) then 1 else 0

private theorem defect_nonneg (F : MiddleFork P) (b : Bool) : 0 ≤ rooted (trimRel P) defect (F.trimOrder b) := by
  apply sum_nonneg
  intro f _
  change 0 ≤ if _ then (1:ℤ) else 0
  split <;> decide

private theorem defect_zero (F : MiddleFork P) (b : Bool) :
    rooted (trimRel P) defect (F.trimOrder b) = 0 ↔ RowTwins F b := by
  let _ : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x=y)
  let R := trimRel P
  let L := BelowFirst R (F.trimOrder b)
  let D (x u y : Fin m) := L x ∧ L u ∧ R x y ∧ ¬R u y
  let val (f : Fin 3 → Fin m) := evalProbe R defect (Sum.elim (F.trimOrder b) f)
  have ev (f : Fin 3 → Fin m) : val f = if D (f 0) (f 1) (f 2) then (1:ℤ) else 0 := by
    by_cases a : R (f 0) (F.trimOrder b 1) <;> by_cases u : R (f 0) (F.trimOrder b 2) <;>
      by_cases c : R (f 1) (F.trimOrder b 1) <;> by_cases e : R (f 1) (F.trimOrder b 2) <;>
      by_cases g : R (f 0) (f 2) <;> by_cases h : R (f 1) (f 2) <;>
      simp_all [val,evalProbe,defect,D,L,BelowFirst]
  change (∑ f,val f) = 0 ↔ _
  constructor
  · intro zero
    have all (x u y : Fin m) : ¬D x u y := by
      intro yes
      have bound := Finset.single_le_sum (f:=val) (fun f (_ : f ∈ univ) => by rw [ev]; split <;> decide)
        (mem_univ ![x,u,y])
      rw [zero,ev] at bound
      change (if D x u y then (1:ℤ) else 0) ≤ 0 at bound
      rw [ite_eq_left yes] at bound
      omega
    intro x u y xl ul
    exact ⟨fun edge => of_not_not (fun no => all x u y ⟨xl,ul,edge,no⟩),
      fun edge => of_not_not (fun no => all u x y ⟨ul,xl,edge,no⟩)⟩
  · intro twins
    apply sum_eq_zero
    intro f _
    rw [ev]
    apply ite_eq_right
    exact fun ⟨xl,ul,yes,no⟩ => no ((twins _ _ _ xl ul).1 yes)

theorem transfer_row_twins (F : MiddleFork P) (G : MiddleFork Q) (same : ∀ b,RowTwins F b)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k) : ∀ b,RowTwins G b := by
  have trimmed := trim_deck P Q deck (by omega)
  have eq := marked_sum_eq trimmed hkm trimMarker F.trim_marker G.trim_marker F.trim_weight_pos.ne'
    defect (by simpa [ForkRoot,TrimWitness] using hk)
  rw [(defect_zero F false).2 (same false),(defect_zero F true).2 (same true)] at eq
  have l := defect_nonneg G false
  have r := defect_nonneg G true
  intro b
  apply (defect_zero G b).1
  cases b <;> omega

private theorem equal_low_tags (F : MiddleFork P) (b : Bool) {x u : Fin (m+1)}
    (hx : BelowFirst P.before (F.order b) x) (hu : BelowFirst P.before (F.order b) u) :
    attachTag P.before (F.order false) x = attachTag P.before (F.order false) u := by
  have steps (H : MiddleFork P) {a c : Fin (m+1)}
      (aL : P.before a H.left) (aR : ¬P.before a H.right)
      (cL : P.before c H.left) (cR : ¬P.before c H.right) :
      attachTag P.before (H.order false) a = attachTag P.before (H.order false) c :=
    H.same_exclusive_pred_tag aL aR cL cR
  cases b
  · exact steps F hx.1 hx.2 hu.1 hu.2
  · have rev := steps F.swapBranches hx.1 hx.2 hu.1 hu.2
    change attachTag P.before (F.order true) x = attachTag P.before (F.order true) u at rev
    exact (F.stepTag true x).symm.trans ((congrArg swapTag rev).trans (F.stepTag true u))

private theorem private_lower (F : MiddleFork P) (b : Bool) {x : Fin (m+1)}
    (hx : BelowFirst P.before (F.order b) x) : layer P x = .lower ∧ ¬IsMiddle P.before x := by
  have notMiddle : ¬IsMiddle P.before x := by
    intro mid
    obtain ⟨i,eq⟩ := (F.member b).1 mid
    have a := hx.1
    have c := hx.2
    rw [eq] at a c
    cases b <;> fin_cases i <;> simp_all [MiddleFork.order,F.leftBranch,F.rightBranch,
      P.irrefl,F.noLeft,F.noRight]
  have mx := F.middleAt b 1
  have my := F.middleAt b 2
  have notBot : x ≠ P.bot := by
    intro e
    have near : F.order b 2 ≠ P.bot := by
      intro v
      have := (in_zero_iff (P:=P) _).2 v
      have := my.2
      omega
    exact hx.2 (e ▸ P.bot_before _ near)
  exact ⟨lower_of_out x notMiddle notBot (mx.1.trans (DeckLocal.Height.below_of_edge P.irrefl P.trans hx.1).1.le),notMiddle⟩

theorem table_has_row_twins (F : MiddleFork P) {T : EdgeTable} (base : OrientedBase F T) : ∀ b,RowTwins F b := by
  intro b x u y hx hu
  have old {v : Fin m} (h : BelowFirst (trimRel P) (F.trimOrder b) v) :
      BelowFirst P.before (F.order b) (skip P v) := by
    simpa only [BelowFirst,trimRel,F.skip_trimOrder] using h
  have tag := equal_low_tags F b (old hx) (old hu)
  have px := private_lower F b (old hx)
  have pu := private_lower F b (old hu)
  change P.before (skip P x) (skip P y) ↔ P.before (skip P u) (skip P y)
  by_cases mid : IsMiddle P.before (skip P y)
  · obtain ⟨i,eq⟩ := (F.member false).1 mid
    rw [eq]
    exact (tag_condition tag i).2.1
  · rw [base _ _ px.2 mid,base _ _ pu.2 mid,px.1,pu.1,tag]

#print axioms table_has_row_twins
#print axioms transfer_row_twins
end
end DeckFork
