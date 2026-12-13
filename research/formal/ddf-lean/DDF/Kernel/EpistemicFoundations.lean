import Mathlib.Logic.Relation
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import DDF.Kernel.ConclusionSchema

/-!
# Foundational Kernel Epistemology: Non-Circularity, Defeasibility, and Aggregation

Standalone mathematical foundations governing the DDF Kernel itself:
1. `strict_topological_order_acyclic`: bridges the executable registry check
   `checkStrictTopologicalOrder` to strict mathematical acyclicity
   (`¬ Relation.TransGen`) across any dependency graph, ruling out circular
   justification.
2. `deductive_entailment_monotone` vs. `bayesian_updating_nonmonotone_double_reversal`:
   separates monotone deductive proof from defeasible rational Bayesian updating
   and proves permutation invariance of independent likelihood composition.
3. `copied_joint_lr_strictly_below_independent` and `copied_pure_duplicate_collapses_to_single`:
   closed-form rational bounds proving that any positive latent copying rate
   strictly reduces two-witness evidential force below independence and collapses
   pure copies to a single source.
4. `simpson_reversal_exact_witness`: exact rational countermodel proving that a
   strictly better policy in every stratum can look strictly worse in pooled
   aggregates, grounding non-fungible stratum discipline.
-/

namespace DDF.Kernel.EpistemicFoundations

open DDF.Kernel

/-! ## 1. Strict Topological Order Implies Zero Circular Justification -/

/-- Executable topological check matching `DDF.Kernel.checkStrictTopologicalOrder`. -/
def checkStrictTopo : List String → List ConclusionEntry → Bool
  | _, [] => true
  | seen, c :: rest =>
    c.dependsOn.all (fun dep => seen.contains dep) &&
      checkStrictTopo (c.id :: seen) rest

/-- Direct dependency edge: conclusion `b` cites `a` in `b.dependsOn`. -/
def DirectDep (entries : List ConclusionEntry) (a b : String) : Prop :=
  ∃ c ∈ entries, c.id = b ∧ a ∈ c.dependsOn

/-- Position index of `id` in `ids` (length if absent). -/
def posIndex (ids : List String) (x : String) : Nat :=
  match ids with
  | [] => 0
  | y :: ys => if x == y then 0 else posIndex ys x + 1

private theorem posIndex_lt_length_of_mem {ids : List String} {x : String} (hx : x ∈ ids) :
    posIndex ids x < ids.length := by
  induction ids with
  | nil => cases hx
  | cons y ys ih =>
    simp only [posIndex, List.length_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (x == y) = false := beq_false_of_ne hxy
      simp [hne]
      have hxys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact (hxy rfl).elim
        · exact h
      exact ih hxys

private theorem posIndex_eq_zero_of_head {y : String} {ys : List String} :
    posIndex (y :: ys) y = 0 := by
  simp [posIndex]

private theorem posIndex_append_left {xs ys : List String} {x : String} (hx : x ∈ xs) :
    posIndex (xs ++ ys) x = posIndex xs x := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.cons_append, posIndex]
    by_cases hxz : x = z
    · subst hxz; simp
    · have hne : (x == z) = false := beq_false_of_ne hxz
      simp [hne]
      have hxzs : x ∈ zs := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact (hxz rfl).elim
        · exact h
      exact ih hxzs

private theorem posIndex_append_right {xs ys : List String} {x : String} (hx : x ∉ xs) :
    posIndex (xs ++ ys) x = xs.length + posIndex ys x := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have hxz : x ≠ z := fun h => hx (h ▸ List.mem_cons_self)
    have hxzs : x ∉ zs := fun h => hx (List.mem_cons_of_mem z h)
    have hne : (x == z) = false := beq_false_of_ne hxz
    simp [List.cons_append, posIndex, hne, List.length_cons]
    rw [ih hxzs]
    omega

private theorem checkStrictTopo_rank_aux (seen : List String) (rest : List ConclusionEntry)
    (hCheck : checkStrictTopo seen rest = true)
    (hNodup : (seen.reverse ++ rest.map ConclusionEntry.id).Nodup) :
    ∀ c ∈ rest, ∀ a ∈ c.dependsOn,
      posIndex (seen.reverse ++ rest.map ConclusionEntry.id) a <
        posIndex (seen.reverse ++ rest.map ConclusionEntry.id) c.id := by
  induction rest generalizing seen with
  | nil => intro c hc; cases hc
  | cons e es ih =>
    simp only [checkStrictTopo, Bool.and_eq_true, List.all_eq_true] at hCheck
    obtain ⟨heDeps, hesCheck⟩ := hCheck
    have hEqList :
        (e.id :: seen).reverse ++ es.map ConclusionEntry.id =
        seen.reverse ++ (e :: es).map ConclusionEntry.id := by
      simp [List.reverse_cons, List.append_assoc]
    intro c hc a ha
    rcases List.mem_cons.mp hc with rfl | hces
    · have haSeen : a ∈ seen := List.contains_iff_mem.mp (heDeps a ha)
      have haRev : a ∈ seen.reverse := List.mem_reverse.mpr haSeen
      have hcNotRev : c.id ∉ seen.reverse := by
        have hnd := List.nodup_append.mp hNodup
        intro hmem
        exact hnd.2.2 c.id hmem c.id List.mem_cons_self rfl
      rw [posIndex_append_left haRev, posIndex_append_right hcNotRev]
      have hlt : posIndex seen.reverse a < seen.reverse.length := posIndex_lt_length_of_mem haRev
      simp only [List.map_cons, posIndex_eq_zero_of_head, Nat.add_zero]
      exact hlt
    · rw [← hEqList]
      exact ih (e.id :: seen) hesCheck (by simpa [hEqList] using hNodup) c hces a ha

private theorem transGen_rank_lt {α : Type*} {R : α → α → Prop} (rank : α → Nat)
    (hStep : ∀ x y, R x y → rank x < rank y) {x y : α} (h : Relation.TransGen R x y) :
    rank x < rank y := by
  induction h with
  | single hxy => exact hStep _ _ hxy
  | tail _ hbc ih => exact Nat.lt_trans ih (hStep _ _ hbc)

/-- Any conclusion registry with unique IDs that passes `checkStrictTopo []`
admits a strict rank function and therefore contains ZERO directed cycles in
the transitive closure of `dependsOn`. -/
theorem strict_topological_order_acyclic (entries : List ConclusionEntry)
    (hNodup : (entries.map ConclusionEntry.id).Nodup)
    (hCheck : checkStrictTopo [] entries = true) :
    ∀ x, ¬ Relation.TransGen (DirectDep entries) x x := by
  have hStep : ∀ a b, DirectDep entries a b →
      posIndex (entries.map ConclusionEntry.id) a <
        posIndex (entries.map ConclusionEntry.id) b := by
    intro a b ⟨c, hcMem, hcid, haDep⟩
    subst hcid
    have h := checkStrictTopo_rank_aux [] entries hCheck (by simpa using hNodup) c hcMem a haDep
    simpa using h
  intro x hCycle
  exact Nat.lt_irrefl _ (transGen_rank_lt (posIndex (entries.map ConclusionEntry.id)) hStep hCycle)

/-- Iterative Kahn topological peeling producing a rank-ordered list independent
of presentation/domain display order. -/
def kahnPeel (fuel : Nat) (resolved : List String) (acc waiting : List ConclusionEntry) :
    Option (List ConclusionEntry) :=
  match fuel with
  | 0 => if waiting.isEmpty then some acc else none
  | n + 1 =>
    if waiting.isEmpty then some acc
    else
      let (ready, stillWaiting) := waiting.partition fun c =>
        c.dependsOn.all fun d => resolved.contains d
      if ready.isEmpty then none
      else
        kahnPeel n (resolved ++ ready.map ConclusionEntry.id) (acc ++ ready) stillWaiting

private theorem checkStrictTopo_append (seen : List String) (xs ys : List ConclusionEntry)
    (hx : checkStrictTopo seen xs = true)
    (hy : checkStrictTopo (xs.reverse.map ConclusionEntry.id ++ seen) ys = true) :
    checkStrictTopo seen (xs ++ ys) = true := by
  induction xs generalizing seen with
  | nil => simpa using hy
  | cons c cs ih =>
    simp only [List.cons_append, checkStrictTopo, Bool.and_eq_true] at hx ⊢
    refine ⟨hx.1, ih (c.id :: seen) hx.2 ?_⟩
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hy

private theorem checkStrictTopo_mono {s₁ s₂ : List String} {xs : List ConclusionEntry}
    (hsub : ∀ a ∈ s₁, a ∈ s₂) (h : checkStrictTopo s₁ xs = true) :
    checkStrictTopo s₂ xs = true := by
  induction xs generalizing s₁ s₂ with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkStrictTopo, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine ⟨?_, ih (s₁ := c.id :: s₁) (s₂ := c.id :: s₂) ?_ h.2⟩
    · intro d hd
      exact List.contains_iff_mem.mpr (hsub d (List.contains_iff_mem.mp (h.1 d hd)))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub a ha')

private theorem checkStrictTopo_of_all_deps_in_seen (seen : List String)
    (ready : List ConclusionEntry)
    (hReady : ∀ c ∈ ready, ∀ d ∈ c.dependsOn, d ∈ seen) :
    checkStrictTopo seen ready = true := by
  induction ready generalizing seen with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkStrictTopo, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun d hd => List.contains_iff_mem.mpr (hReady c List.mem_cons_self d hd), ?_⟩
    exact ih (c.id :: seen) fun x hx d hd =>
      List.mem_cons_of_mem _ (hReady x (List.mem_cons_of_mem _ hx) d hd)

private theorem perm_filter_append_not {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (not ∘ p)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
        Bool.not_false]
      exact (ih.cons x).trans List.perm_middle.symm
    · simp only [List.filter_cons, hx, ↓reduceIte, Function.comp_apply, Bool.not_true,
        Bool.false_eq_true, List.cons_append]
      exact ih.cons x

private theorem kahnPeel_sound (fuel : Nat) (resolved : List String)
    (acc waiting ordered : List ConclusionEntry)
    (hRes : ∀ s, s ∈ resolved ↔ s ∈ acc.map ConclusionEntry.id)
    (hAcc : checkStrictTopo [] acc = true)
    (hPeel : kahnPeel fuel resolved acc waiting = some ordered) :
    (acc ++ waiting).Perm ordered ∧ checkStrictTopo [] ordered = true := by
  induction fuel generalizing resolved acc waiting with
  | zero =>
    unfold kahnPeel at hPeel
    cases waiting with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hPeel
      subst hPeel
      exact ⟨by simp, hAcc⟩
    | cons _ _ =>
      simp at hPeel
  | succ n ih =>
    unfold kahnPeel at hPeel
    cases hWait : waiting with
    | nil =>
      simp only [hWait, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hPeel
      subst hPeel
      exact ⟨by simp, hAcc⟩
    | cons w ws =>
      rw [hWait] at hPeel
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hPeel
      set part := (w :: ws).partition (fun c => c.dependsOn.all fun d => resolved.contains d) with hPart
      cases hE : part.1.isEmpty
      · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hPeel
        have hPartPerm : (w :: ws).Perm (part.1 ++ part.2) := by
          have hEq := List.partition_eq_filter_filter (p := fun c : ConclusionEntry => c.dependsOn.all fun d => resolved.contains d) (l := w :: ws)
          rw [← hPart] at hEq
          have hp1 : part.1 = (w :: ws).filter (fun c => c.dependsOn.all fun d => resolved.contains d) := congrArg Prod.fst hEq
          have hp2 : part.2 = (w :: ws).filter (not ∘ fun c => c.dependsOn.all fun d => resolved.contains d) := congrArg Prod.snd hEq
          rw [hp1, hp2]
          exact perm_filter_append_not _ _
        have hReadyDeps : ∀ c ∈ part.1, ∀ d ∈ c.dependsOn, d ∈ acc.reverse.map ConclusionEntry.id := by
          have hEq := List.partition_eq_filter_filter (p := fun c : ConclusionEntry => c.dependsOn.all fun d => resolved.contains d) (l := w :: ws)
          rw [← hPart] at hEq
          have hp1 : part.1 = (w :: ws).filter (fun c => c.dependsOn.all fun d => resolved.contains d) := congrArg Prod.fst hEq
          intro c hc d hd
          rw [hp1, List.mem_filter] at hc
          have hAll := List.all_eq_true.mp hc.2 d hd
          have hdRes : d ∈ resolved := List.contains_iff_mem.mp hAll
          have hdAcc : d ∈ acc.map ConclusionEntry.id := (hRes d).mp hdRes
          rw [List.map_reverse, List.mem_reverse]
          exact hdAcc
        have hAccNext : checkStrictTopo [] (acc ++ part.1) = true := by
          apply checkStrictTopo_append [] acc part.1 hAcc
          rw [List.append_nil]
          exact checkStrictTopo_of_all_deps_in_seen _ part.1 hReadyDeps
        have hResNext : ∀ s, s ∈ resolved ++ part.1.map ConclusionEntry.id ↔ s ∈ (acc ++ part.1).map ConclusionEntry.id := by
          intro s
          simp [List.mem_append, List.map_append, hRes s]
        obtain ⟨hPermNext, hTopo⟩ := ih (resolved ++ part.1.map ConclusionEntry.id) (acc ++ part.1) part.2 hResNext hAccNext hPeel
        refine ⟨?_, hTopo⟩
        have h1 : (acc ++ (w :: ws)).Perm (acc ++ (part.1 ++ part.2)) := List.Perm.append_left acc hPartPerm
        rw [← List.append_assoc] at h1
        exact h1.trans hPermNext
      · simp only [hE, ↓reduceIte] at hPeel
        cases hPeel

/-- General display-order-independent DAG acyclicity theorem: if Kahn peeling
succeeds on a duplicate-free conclusion registry, then there are ZERO directed
cycles in the transitive closure of `dependsOn`. -/
theorem kahnPeel_acyclic (entries : List ConclusionEntry)
    (hNodup : (entries.map ConclusionEntry.id).Nodup)
    (hKahn : (kahnPeel entries.length [] [] entries).isSome = true) :
    ∀ x, ¬ Relation.TransGen (DirectDep entries) x x := by
  cases hOpt : kahnPeel entries.length [] [] entries with
  | none => simp [hOpt] at hKahn
  | some ordered =>
    obtain ⟨hPerm, hTopo⟩ := kahnPeel_sound entries.length [] [] entries ordered (by simp) rfl hOpt
    simp only [List.nil_append] at hPerm
    have hNodupOrd : (ordered.map ConclusionEntry.id).Nodup :=
      (hPerm.map ConclusionEntry.id).nodup_iff.mp hNodup
    have hOrdAcyc := strict_topological_order_acyclic ordered hNodupOrd hTopo
    intro x hCycle
    apply hOrdAcyc x
    refine Relation.TransGen.mono ?_ x x hCycle
    intro a b ⟨c, hcMem, hcid, haDep⟩
    exact ⟨c, hPerm.subset hcMem, hcid, haDep⟩

/-! ## 2. Deductive Monotonicity vs. Defeasible Bayesian Updating -/

/-- Abstract Tarskian consequence relation: closed under weakening/monotonicity. -/
structure DeductiveSystem (Φ : Type*) where
  Entails : Set Φ → Φ → Prop
  monotone : ∀ {Γ Δ : Set Φ} {φ : Φ}, Γ ⊆ Δ → Entails Γ φ → Entails Δ φ

/-- In a deductive system, adding any further premises preserves every proved
conclusion. -/
theorem deductive_entailment_monotone {Φ : Type*} (D : DeductiveSystem Φ)
    (Γ Δ : Set Φ) (φ : Φ) (h : D.Entails Γ φ) :
    D.Entails (Γ ∪ Δ) φ :=
  D.monotone Set.subset_union_left h

/-- Sequential exact rational Bayesian odds update over a list of likelihood ratios. -/
def updateOdds (prior : Rat) (factors : List Rat) : Rat :=
  prior * factors.prod

theorem updateOdds_append (prior : Rat) (fs gs : List Rat) :
    updateOdds prior (fs ++ gs) = updateOdds (updateOdds prior fs) gs := by
  simp [updateOdds, List.prod_append, mul_assoc]

private theorem list_perm_prod_eq {fs gs : List Rat} (h : fs.Perm gs) : fs.prod = gs.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [← mul_assoc, mul_comm x y]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Independent likelihood-ratio updating is invariant under observation order. -/
theorem updateOdds_perm_invariant (prior : Rat) {fs gs : List Rat} (h : fs.Perm gs) :
    updateOdds prior fs = updateOdds prior gs := by
  simp [updateOdds, list_perm_prod_eq h]

/-- Constructive witness of Bayesian non-monotonicity: starting from even prior
odds `1`, three successive strictly positive rational observations drive odds
above `1`, then below `1`, then strictly back above `1`. -/
theorem bayesian_updating_nonmonotone_double_reversal :
    ∃ (prior f₁ f₂ f₃ : Rat),
      0 < prior ∧ 0 < f₁ ∧ 0 < f₂ ∧ 0 < f₃ ∧
      updateOdds prior [] = 1 ∧
      1 < updateOdds prior [f₁] ∧
      updateOdds prior [f₁, f₂] < 1 ∧
      1 < updateOdds prior [f₁, f₂, f₃] := by
  refine ⟨1, 3, 1 / 6, 4, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [updateOdds]

/-! ## 3. Independent vs. Latent-Copied Two-Witness Likelihood Ceiling -/

/-- Joint affirmation probability of two sources where the second copies the
first with probability `c` and reports independently with probability `1 - c`. -/
def copiedJointProb (c p : Rat) : Rat :=
  c * p + (1 - c) * p ^ 2

/-- Likelihood ratio of two affirmative reports under latent copying rate `c`. -/
def copiedJointLR (c p q : Rat) : Rat :=
  copiedJointProb c p / copiedJointProb c q

/-- Any strictly positive latent copying probability `c ∈ (0, 1]` makes the
two-witness joint likelihood ratio strictly smaller than the independent
product `(p / q)^2` whenever `0 < q < p`. -/
theorem copied_joint_lr_strictly_below_independent (c p q : Rat)
    (hcPos : 0 < c) (hcLe : c ≤ 1) (hqPos : 0 < q) (hqp : q < p) :
    copiedJointLR c p q < (p / q) ^ 2 := by
  have hpPos : 0 < p := lt_trans hqPos hqp
  have h1mc : 0 ≤ 1 - c := sub_nonneg.mpr hcLe
  have hDenPos : 0 < copiedJointProb c q := by
    unfold copiedJointProb
    have h1 : 0 < c * q := mul_pos hcPos hqPos
    have h2 : 0 ≤ (1 - c) * q ^ 2 := mul_nonneg h1mc (sq_nonneg q)
    linarith
  have hq2Pos : 0 < q ^ 2 := sq_pos_of_pos hqPos
  rw [copiedJointLR, div_pow, div_lt_div_iff₀ hDenPos hq2Pos]
  unfold copiedJointProb
  have hDiff : 0 < c * p * q * (p - q) :=
    mul_pos (mul_pos (mul_pos hcPos hpPos) hqPos) (sub_pos.mpr hqp)
  linarith [show p ^ 2 * (c * q + (1 - c) * q ^ 2) - (c * p + (1 - c) * p ^ 2) * q ^ 2 =
    c * p * q * (p - q) by ring]

/-- Pure copying (`c = 1`) collapses two affirmative reports to the single-source
likelihood ratio `p / q`. -/
theorem copied_pure_duplicate_collapses_to_single (p q : Rat) :
    copiedJointLR 1 p q = p / q := by
  simp [copiedJointLR, copiedJointProb]

/-! ## 4. Exact Rational Simpson's Reversal Witness -/

/-- Exact rational countermodel showing that Policy A can strictly outperform
Policy B inside every stratum while scoring strictly worse than Policy B in the
pooled aggregate. -/
theorem simpson_reversal_exact_witness :
    ∃ (a₁ n₁ b₁ m₁ a₂ n₂ b₂ m₂ : Rat),
      0 < n₁ ∧ 0 < m₁ ∧ 0 < n₂ ∧ 0 < m₂ ∧
      b₁ / m₁ < a₁ / n₁ ∧
      b₂ / m₂ < a₂ / n₂ ∧
      (a₁ + a₂) / (n₁ + n₂) < (b₁ + b₂) / (m₁ + m₂) := by
  refine ⟨9, 10, 72, 90, 27, 90, 2, 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end DDF.Kernel.EpistemicFoundations
