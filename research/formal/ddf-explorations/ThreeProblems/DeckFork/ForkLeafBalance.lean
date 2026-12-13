import DeckFork.Placement

/-! For a three-middle fork, every asymmetry in the one-point attachment
histogram is already measured by the two branch degree differences. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open Finset
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {P : BoundedCausalSet (Fin n)} [DecidableRel P.before] (F : MiddleFork P)

def MiddleFork.swapBranches : MiddleFork P where
  stem := F.stem
  left := F.right
  right := F.left
  leftBranch := F.rightBranch
  rightBranch := F.leftBranch
  apart := F.apart.symm
  noLeft := F.noRight
  noRight := F.noLeft
  exhaustive x := (F.exhaustive x).trans (or_congr Iff.rfl or_comm)

private abbrev Entry := Bool × Bool × Bool
private def blank : Entry := (false,false,false)
private def prior : Entry := (false,true,false)
private def later : Entry := (false,false,true)
private def self : Entry := (true,false,false)

private def pairTag (c a b : Entry) : ForkTag := ![c,a,b]

private def flag (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private def delta (c a : Entry) (t : ForkTag) : ℤ :=
  flag (pairTag c a blank = t) - flag (pairTag c blank a = t)

private theorem opposite (x : Fin n) (c a b : Entry)
    (h : attachTag P.before (F.order false) x = pairTag c a b) :
    attachTag P.before (F.order true) x = pairTag c b a := by
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 1

private theorem branch_type : attachTag P.before (F.order false) F.left = pairTag later self blank := by
  have ne : F.left ≠ F.stem := fun e => P.irrefl _ (e ▸ F.leftBranch)
  funext i
  fin_cases i <;>
    simp [attachTag,MiddleFork.order,pairTag,later,self,blank,ne,F.apart,P.irrefl,F.leftBranch,
      P.asymm F.leftBranch,F.noLeft,F.noRight]

private theorem pred_type {x : Fin n} (yes : P.before x F.left) (no : ¬P.before x F.right) :
    attachTag P.before (F.order false) x = pairTag blank prior blank := by
  have nl : x ≠ F.left := fun e => P.irrefl _ (e ▸ yes)
  have nr : x ≠ F.right := fun e => F.noRight (e ▸ yes)
  have ns : x ≠ F.stem := fun e => no (e ▸ F.rightBranch)
  have nxs : ¬P.before x F.stem := fun h => no (P.trans h F.rightBranch)
  have nrs : ¬P.before F.right x := fun h => F.noRight (P.trans h yes)
  have nsx : ¬P.before F.stem x := by
    intro h
    have sm := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
    have lm := ((F.exhaustive F.left).2 (Or.inr (Or.inl rfl))).1
    have up := DeckLocal.Height.below_of_edge P.irrefl P.trans yes
    have dn := DeckLocal.Height.below_of_edge P.irrefl P.trans h
    have mid : IsMiddle P.before x := ⟨lm.trans up.1.le,sm.trans dn.2.le⟩
    exact ((F.exhaustive _).1 mid).elim ns (fun a => a.elim nl nr)
  funext i
  fin_cases i <;> simp [attachTag,MiddleFork.order,pairTag,blank,prior,nl,nr,ns,nxs,nsx,yes,no,nrs,P.asymm yes]

theorem MiddleFork.same_exclusive_pred_tag {x u : Fin n} (xL : P.before x F.left) (xR : ¬P.before x F.right)
    (uL : P.before u F.left) (uR : ¬P.before u F.right) :
    attachTag P.before (F.order false) x = attachTag P.before (F.order false) u :=
  (pred_type F xL xR).trans (pred_type F uL uR).symm

private theorem succ_type {x : Fin n} (yes : P.before F.left x) (no : ¬P.before F.right x) :
    attachTag P.before (F.order false) x = pairTag later later blank := by
  have sx := P.trans F.leftBranch yes
  have nl : x ≠ F.left := fun e => P.irrefl _ (e ▸ yes)
  have nr : x ≠ F.right := fun e => F.noLeft (e ▸ yes)
  have ns : x ≠ F.stem := fun e => P.irrefl _ (e ▸ sx)
  have nxr : ¬P.before x F.right := fun h => F.noLeft (P.trans yes h)
  funext i
  fin_cases i <;> simp [attachTag,MiddleFork.order,pairTag,blank,later,nl,nr,ns,sx,P.asymm sx,
    yes,no,nxr,P.asymm yes]

theorem symmetric_type {x : Fin n} (nl : x ≠ F.left) (nr : x ≠ F.right)
    (pred : P.before x F.left ↔ P.before x F.right) (succ : P.before F.left x ↔ P.before F.right x) :
    attachTag P.before (F.order false) x = attachTag P.before (F.order true) x := by
  funext i
  fin_cases i
  · rfl
  · exact Prod.ext (decide_eq_decide.mpr (iff_of_false nl nr)) (Prod.ext (decide_eq_decide.mpr pred) (decide_eq_decide.mpr succ))
  · exact Prod.ext (decide_eq_decide.mpr (iff_of_false nr nl)) (Prod.ext (decide_eq_decide.mpr pred.symm) (decide_eq_decide.mpr succ.symm))

private theorem positive_type_term {x : Fin n} (t : ForkTag) :
    flag (attachTag P.before (F.order false) x = t) - flag (attachTag P.before (F.order true) x = t) =
      (flag (x=F.left) - flag (x=F.right)) * delta later self t +
      (flag (P.before x F.left) - flag (P.before x F.right)) * delta blank prior t +
      (flag (P.before F.left x) - flag (P.before F.right x)) * delta later later t := by
  have core (H : MiddleFork P) {v : Fin n} (e : v = H.left) :
      flag (attachTag P.before (H.order false) v = t) - flag (attachTag P.before (H.order true) v = t) =
        delta later self t := by
    subst v
    rw [opposite H _ _ _ _ (branch_type H),branch_type H]
    rfl
  have pred (H : MiddleFork P) {v : Fin n} (y : P.before v H.left) (n : ¬P.before v H.right) :
      flag (attachTag P.before (H.order false) v = t) - flag (attachTag P.before (H.order true) v = t) =
        delta blank prior t := by
    rw [opposite H _ _ _ _ (pred_type H y n),pred_type H y n]
    rfl
  have succ (H : MiddleFork P) {v : Fin n} (y : P.before H.left v) (n : ¬P.before H.right v) :
      flag (attachTag P.before (H.order false) v = t) - flag (attachTag P.before (H.order true) v = t) =
        delta later later t := by
    rw [opposite H _ _ _ _ (succ_type H y n),succ_type H y n]
    rfl
  by_cases xl : x = F.left
  · subst x
    simpa [flag,F.apart,P.irrefl,F.noLeft,F.noRight] using core F (v := F.left) rfl
  by_cases xr : x = F.right
  · subst x
    have rev := core F.swapBranches (v := F.right) rfl
    change flag (attachTag P.before (F.order true) _ = t) - flag (attachTag P.before (F.order false) _ = t) = _ at rev
    simp only [flag,ite_eq_right F.apart.symm,ite_true,ite_eq_right (P.irrefl _),ite_eq_right F.noLeft,
      ite_eq_right F.noRight,sub_self,zero_mul,add_zero,zero_sub,neg_one_mul]
    unfold flag at rev
    omega
  by_cases l : P.before x F.left
  · by_cases r : P.before x F.right
    · have s := symmetric_type F xl xr (iff_of_true l r) (iff_of_false (P.asymm l) (P.asymm r))
      rw [s]
      simp [flag,xl,xr,l,r,P.asymm l,P.asymm r]
    · have rev : ¬P.before F.right x := fun h => F.noRight (P.trans h l)
      simpa [flag,xl,xr,l,r,P.asymm l,rev] using pred F l r
  by_cases r : P.before x F.right
  · have rev : ¬ P.before F.left x := fun h => F.noLeft (P.trans h r)
    have s := pred F.swapBranches r l
    change flag (attachTag P.before (F.order true) _ = t) - flag (attachTag P.before (F.order false) _ = t) = _ at s
    simp [flag,xl,xr,l,r,P.asymm r,rev]
    simpa [flag,neg_sub] using congrArg Neg.neg s
  by_cases a : P.before F.left x
  · by_cases b : P.before F.right x
    · have s := symmetric_type F xl xr (iff_of_false l r) (iff_of_true a b)
      rw [s]
      simp [flag,xl,xr,l,r,a,b]
    · simpa [flag,xl,xr,l,r,a,b] using succ F a b
  by_cases b : P.before F.right x
  · have s := succ F.swapBranches b a
    change flag (attachTag P.before (F.order true) _ = t) - flag (attachTag P.before (F.order false) _ = t) = _ at s
    simp [flag,xl,xr,l,r,a,b]
    simpa [flag,neg_sub] using congrArg Neg.neg s
  have s := symmetric_type F xl xr (iff_of_false l r) (iff_of_false a b)
  rw [s]
  simp [flag,xl,xr,l,r,a,b]

/-- Equal branch degrees force every one-point attachment count to be
invariant under swapping the branches, even without any actual automorphism. -/
theorem equal_degrees_balance (same : DeckLocal.Height.label P.before F.left = DeckLocal.Height.label P.before F.right)
    (t : ForkTag) : rooted P.before (tagProbe t) (F.order false) = rooted P.before (tagProbe t) (F.order true) := by
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => positive_type_term F (x := x) t)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at sum
  have metric (q : Fin n → Prop) [DecidablePred q] :
      (∑ x,flag (q x)) = ((Finset.univ.filter q).card : ℤ) := by simp [flag,Finset.sum_boole]
  have ins : inDeg P.before F.left = inDeg P.before F.right := congrArg Prod.snd same
  have outs : outDeg P.before F.left = outDeg P.before F.right := congrArg Prod.fst same
  simp only [metric] at sum
  change _ - _ = (_-_) * _ + ((inDeg P.before F.left : ℤ) - (inDeg P.before F.right : ℤ)) * _ +
      ((outDeg P.before F.left : ℤ) - (outDeg P.before F.right : ℤ)) * _ at sum
  have one (a : Fin n) : (Finset.univ.filter fun x => x = a).card = 1 := by
    have pick : (Finset.univ.filter fun x => x = a) = {a} := by ext x; simp
    rw [pick,Finset.card_singleton]
  simp only [one,ins,outs,sub_self,zero_mul,add_zero] at sum
  rw [rooted_tagProbe,rooted_tagProbe,Fintype.card_subtype,Fintype.card_subtype]
  exact sub_eq_zero.mp sum

#print axioms equal_degrees_balance
end
end DeckFork
