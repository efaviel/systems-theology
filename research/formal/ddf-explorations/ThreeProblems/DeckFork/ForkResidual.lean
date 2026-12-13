import DeckFork.ForkGuardPlacement

/-! In the absence of a future pivot the only undecided peripheral incidences
of an oriented source table come from its two branch-exclusive lower classes. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open scoped Classical
noncomputable section

variable {m k : ℕ} {P Q : BoundedCausalSet (Fin (m+1))} [DecidableRel P.before] [DecidableRel Q.before]

def swapTag (t : ForkTag) : ForkTag := ![t 0,t 2,t 1]

def switchTag (b : Bool) (t : ForkTag) : ForkTag := if b then swapTag t else t

theorem MiddleFork.stepTag (F : MiddleFork P) (b : Bool) (x : Fin (m+1)) :
    swapTag (attachTag P.before (F.order b) x) = attachTag P.before (F.order (!b)) x := by
  funext i
  cases b <;> fin_cases i <;> rfl

theorem MiddleFork.initialTag (F : MiddleFork P) (b : Bool) (x : Fin (m+1)) :
    switchTag b (attachTag P.before (F.order b) x) = attachTag P.before (F.order false) x := by
  cases b
  · rfl
  · exact F.stepTag true x

def BadCell (T : EdgeTable) (x y : ForkTag) (edge : Bool) : Bool :=
  decide (OutsideTag x ∧ OutsideTag y ∧ edge = true ∧ T x y = false)

def guardTest (T : EdgeTable) (s : Bool) : Probe (ForkRoot ⊕ Fin 2) := fun E A =>
  let t (j : Fin 2) : ForkTag := fun i =>
    (E (Sum.inr j) (Sum.inl i),A (Sum.inr j) (Sum.inl i),A (Sum.inl i) (Sum.inr j))
  if BadCell T (switchTag s (t 1)) (switchTag s (t 0)) (A (Sum.inr 1) (Sum.inr 0)) then 1 else 0

private theorem guardZero {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n)
    (T : EdgeTable) (s : Bool) : rooted r (requireExclusive (guardTest T s)) z = 0 ↔
    ∀ x y, r (z 1) y → ¬ r (z 2) y →
      BadCell T (switchTag s (attachTag r z x)) (switchTag s (attachTag r z y)) (decide (r x y)) = false := by
  let _ : DecidableEq (Fin 2) := fun i j => Classical.propDecidable (i=j)
  let val (f : Fin 2 → Fin n) := evalProbe r (requireExclusive (guardTest T s)) (Sum.elim z f)
  have calcVal (f : Fin 2 → Fin n) : val f = if r (z 1) (f 0) ∧ ¬r (z 2) (f 0) ∧
      BadCell T (switchTag s (attachTag r z (f 1))) (switchTag s (attachTag r z (f 0))) (decide (r (f 1) (f 0))) = true
      then 1 else 0 := by
    let B := BadCell T (switchTag s (attachTag r z (f 1))) (switchTag s (attachTag r z (f 0))) (decide (r (f 1) (f 0)))
    change (if decide (r (z 1) (f 0)) && !decide (r (z 2) (f 0)) then (if B then (1:ℤ) else 0) else 0) =
      if r (z 1) (f 0) ∧ ¬r (z 2) (f 0) ∧ B = true then 1 else 0
    by_cases h : r (z 1) (f 0) <;> by_cases j : r (z 2) (f 0) <;> simp [h,j]
  change (∑ f, val f)=0 ↔ _
  constructor
  · intro zero x y yes no
    have bound := Finset.single_le_sum (f := val) (fun f (_ : f ∈ univ) => by rw [calcVal]; split <;> decide)
      (Finset.mem_univ ![y,x])
    rw [zero,calcVal] at bound
    by_contra bad
    have hit : r (z 1) y ∧ ¬r (z 2) y ∧
      BadCell T (switchTag s (attachTag r z x)) (switchTag s (attachTag r z y)) (decide (r x y)) = true :=
      ⟨yes,no,Bool.eq_true_of_not_eq_false bad⟩
    change (if r (z 1) y ∧ ¬r (z 2) y ∧ BadCell T (switchTag s (attachTag r z x))
      (switchTag s (attachTag r z y)) (decide (r x y)) = true then (1:ℤ) else 0) ≤ 0 at bound
    exact (by decide : ¬(1:ℤ) ≤ 0) (by rwa [ite_eq_left hit] at bound)
  · intro all
    apply Finset.sum_eq_zero
    intro f _
    rw [calcVal]
    apply ite_eq_right
    rintro ⟨yes,no,hit⟩
    exact Bool.noConfusion ((all _ _ yes no).symm.trans hit)

private theorem guardNonneg {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (z : ForkRoot → Fin n)
    (T : EdgeTable) (s : Bool) : 0 ≤ rooted r (requireExclusive (guardTest T s)) z := by
  apply Finset.sum_nonneg
  intro f _
  change 0 ≤ if _ then (if _ then (1:ℤ) else 0) else 0
  split <;> (try split) <;> decide

/-- Every prohibited table edge with a branch-exclusive successor is absent
in the matching mate orientation if the guarded source observations all tie. -/
theorem no_bad_future (F : MiddleFork P) (G : MiddleFork Q) {T : EdgeTable}
    (table : OrientedBase F T) (balanced : ¬ FuturePivot F) (deck : SameDeck P.before Q.before k)
    (hkm : k ≤ m) (hk : 9 ≤ k) (b : Bool) (x y : Fin (m+1)) (xn : x ≠ Q.bot) (yn : y ≠ Q.bot)
    (different : ¬(Q.before G.left y ↔ Q.before G.right y)) :
    BadCell T (attachTag Q.before (G.order b) x) (attachTag Q.before (G.order b) y) (decide (Q.before x y)) = false := by
  obtain ⟨i,rfl⟩ := skip_onto Q xn
  obtain ⟨j,rfl⟩ := skip_onto Q yn
  have h := trim_deck P Q deck (by omega)
  have zeroAt (s d : Bool) : rooted (trimRel Q) (requireExclusive (guardTest T s)) (G.trimOrder d) = 0 := by
    have atSource : rooted (trimRel P) (requireExclusive (guardTest T s)) (F.trimOrder s) = 0 := by
      apply (guardZero _ _ _ _).2
      intro u v _ _
      rw [F.trim_tag,F.trim_tag,F.initialTag,F.initialTag]
      apply decide_eq_false (p := _)
      rintro ⟨nu,nv,edge,bad⟩
      have ok := ((table _ _ ((F.outsideTag_iff _ _).1 nu) ((F.outsideTag_iff _ _).1 nv)).1
        (of_decide_eq_true edge)).2
      simp_all
    have sym := not_not.mp (fun ne => balanced ⟨guardTest T s,ne⟩)
    have both (t : Bool) : rooted (trimRel P) (requireExclusive (guardTest T s)) (F.trimOrder t) = 0 := by
      cases s <;> cases t <;> first | exact atSource | exact sym.trans atSource | exact sym.symm.trans atSource
    have eq := marked_sum_eq h hkm trimMarker F.trim_marker G.trim_marker F.trim_weight_pos.ne'
      (requireExclusive (guardTest T s)) (by simp [ForkRoot,TrimWitness]; omega)
    rw [both,both] at eq
    have f := guardNonneg (trimRel Q) (G.trimOrder false) T s
    have t := guardNonneg (trimRel Q) (G.trimOrder true) T s
    cases d <;> omega
  obtain ⟨d,l,r⟩ : ∃ d : Bool, Q.before (G.order d 1) (skip Q j) ∧ ¬Q.before (G.order d 2) (skip Q j) := by
    by_cases left : Q.before G.left (skip Q j)
    · exact ⟨false,left,fun right => different (iff_of_true left right)⟩
    · exact ⟨true,of_not_not (fun right => different (iff_of_false left right)),left⟩
  have rule (s : Bool) := (guardZero _ _ _ _).1 (zeroAt s d) i j
    (by simpa only [trimRel,G.skip_trimOrder] using l) (by simpa only [trimRel,G.skip_trimOrder] using r)
  by_cases same : d=b
  · subst d
    have fact := rule false
    simp only [switchTag,Bool.false_eq_true,ite_false,G.trim_tag] at fact
    exact (show decide (trimRel Q i j) = decide (Q.before (skip Q i) (skip Q j)) from decide_eq_decide.mpr Iff.rfl) ▸ fact
  · have opp : (!d)=b := by cases d <;> cases b <;> simp_all
    have fact := rule true
    simp only [switchTag,ite_true,G.trim_tag,G.stepTag] at fact
    rw [opp] at fact
    exact (show decide (trimRel Q i j) = decide (Q.before (skip Q i) (skip Q j)) from decide_eq_decide.mpr Iff.rfl) ▸ fact

def fixedTest (T : EdgeTable) (u v : ForkTag) (edge : Bool) : Bool :=
  decide (swapTag u = u ∧ swapTag v = v ∧ BadCell T u v edge = true)

private theorem fixed_rule (F : MiddleFork P) (G : MiddleFork Q) {T : EdgeTable}
    (table : OrientedBase F T) (deck : SameDeck P.before Q.before k) (hkn : k ≤ m+1) (hk : 9 ≤ k) :
    ∀ b x y, fixedTest T (attachTag Q.before (G.order b) x) (attachTag Q.before (G.order b) y)
      (decide (Q.before x y)) = false := by
  apply transfer_pair_rule F G _ deck hkn hk
  intro b x y
  apply decide_eq_false (p := _)
  rintro ⟨fx,fy,bad⟩
  obtain ⟨nx,ny,edge,wrong⟩ := of_decide_eq_true bad
  have ti (w : Fin (m+1)) (fixed : swapTag (attachTag P.before (F.order b) w) =
      attachTag P.before (F.order b) w) :
      attachTag P.before (F.order b) w = attachTag P.before (F.order false) w := by
    cases b
    · rfl
    · exact fixed.symm.trans (F.stepTag true w)
  have ok := ((table x y ((F.outsideTag_iff _ _).1 nx) ((F.outsideTag_iff _ _).1 ny)).1 (of_decide_eq_true edge)).2
  rw [ti x fx,ti y fy] at wrong
  exact Bool.noConfusion (ok.symm.trans wrong)

theorem reconstruct_from_exclusive_rows (F : MiddleFork P) (G : MiddleFork Q) {T : EdgeTable}
    (table : OrientedBase F T) (balanced : ¬ FuturePivot F)
    (deck : SameDeck P.before Q.before k) (hkm : k ≤ m) (hk : 9 ≤ k)
    (b : Bool) (g : Equiv.Perm (Fin (m+1)))
    (tags : ∀ x,attachTag Q.before (G.order b) (g x) = attachTag P.before (F.order false) x)
    (levels : ∀ x,layer Q (g x) = layer P x)
    (exclusiveRows : ∀ x y, ¬(P.before x F.left ↔ P.before x F.right) → ¬IsMiddle P.before x →
      ¬IsMiddle P.before y → Q.before (g x) (g y) → P.before x y) :
    Nonempty (P.before ≃r Q.before) := by
  apply iso_of_outside_inclusion F G g tags _ deck (by omega) hk
  intro x y nx ny edge
  by_cases row : P.before x F.left ↔ P.before x F.right
  swap
  · exact exclusiveRows x y row nx ny edge
  have qx := (middle_tag_iff F G b (tags x)).not.mpr nx
  have qy := (middle_tag_iff F G b (tags y)).not.mpr ny
  have permit := permitted_of_outside_edge G qx qy edge
  rw [levels,levels] at permit
  by_cases bx : layer P x = .bottom
  · have xn := (layer_bottom_iff _).1 bx
    have yn : y ≠ P.bot := fun h => Q.irrefl _ ((xn.trans h.symm) ▸ edge)
    exact xn ▸ P.bot_before _ yn
  by_cases ty : layer P y = .top
  · have yn := (layer_top_iff F _).1 ty
    have xn : x ≠ P.top := fun h => Q.irrefl _ ((h.trans yn.symm) ▸ edge)
    exact yn ▸ P.before_top _ xn
  have ranks : layer P x = .lower ∧ layer P y = .upper := by simpa [permitted,bx,ty] using permit
  apply (table x y nx ny).2
  refine ⟨permit,?_⟩
  by_contra wrong
  have bad : BadCell T (attachTag Q.before (G.order b) (g x)) (attachTag Q.before (G.order b) (g y))
      (decide (Q.before (g x) (g y))) = true := by
    apply decide_eq_true
    exact ⟨(G.outsideTag_iff _ _).2 qx,(G.outsideTag_iff _ _).2 qy,decide_eq_true edge,
      by rw [tags,tags]; exact Bool.eq_false_iff.mpr wrong⟩
  by_cases future : Q.before G.left (g y) ↔ Q.before G.right (g y)
  swap
  · have xnb : g x ≠ Q.bot := fun h => bx ((levels x).symm.trans ((layer_bottom_iff _).2 h))
    have ynb : g y ≠ Q.bot := fun h => by
      have hb := (levels y).symm.trans ((layer_bottom_iff _).2 h)
      rw [ranks.2] at hb
      contradiction
    exact Bool.noConfusion (bad.symm.trans (no_bad_future F G table balanced deck hkm hk b _ _ xnb ynb future))
  have sourceFuture : P.before F.left y ↔ P.before F.right y := by
    have l := (tag_condition (tags y) 1).2.2
    have r := (tag_condition (tags y) 2).2.2
    cases b
    · exact l.symm.trans (future.trans r)
    · exact l.symm.trans (future.symm.trans r)
  have lowOut : 2 ≤ outDeg P.before x := by
    by_contra h
    unfold layer at ranks
    split_ifs at ranks <;> simp_all
  have hiIn : 2 ≤ inDeg P.before y := by
    by_contra h
    unfold layer at ranks
    split_ifs at ranks <;> simp_all
  have noX (a : Fin (m+1)) (hm : IsMiddle P.before a) : ¬P.before a x := fun e =>
    nx ⟨lowOut,hm.2.trans (DeckLocal.Height.below_of_edge P.irrefl P.trans e).2.le⟩
  have noY (a : Fin (m+1)) (hm : IsMiddle P.before a) : ¬P.before y a := fun e =>
    ny ⟨hm.1.trans (DeckLocal.Height.below_of_edge P.irrefl P.trans e).1.le,hiIn⟩
  have ml := (F.exhaustive F.left).2 (Or.inr (Or.inl rfl))
  have mr := (F.exhaustive F.right).2 (Or.inr (Or.inr rfl))
  have fx := symmetric_type F (x:=x) (fun e => nx (e ▸ ml)) (fun e => nx (e ▸ mr))
    row (iff_of_false (noX _ ml) (noX _ mr))
  have fy := symmetric_type F (x:=y) (fun e => ny (e ▸ ml)) (fun e => ny (e ▸ mr))
    (iff_of_false (noY _ ml) (noY _ mr)) sourceFuture
  have rule := fixed_rule F G table deck (by omega) hk b (g x) (g y)
  apply (of_decide_eq_false rule)
  refine ⟨?_,?_,bad⟩
  · rw [tags,F.stepTag]; exact fx.symm
  · rw [tags,F.stepTag]; exact fy.symm

#print axioms no_bad_future
#print axioms reconstruct_from_exclusive_rows
end
end DeckFork
