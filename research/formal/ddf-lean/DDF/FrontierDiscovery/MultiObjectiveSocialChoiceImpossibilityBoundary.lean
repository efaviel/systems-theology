import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases

/-!
# Rights, majority cycles, and truthful median choice

A smaller ballot rank means a more preferred policy. The policy axis used by
the median is independent of each voter's ranking. All majority counts count
voters, including voters whose peaks coincide.
-/

namespace DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary

variable {V A : Type*}

/-- Every profile of strict rankings is in the domain. The output is a strict
social comparison, which need only be acyclic to support decisions. -/
abbrev SocialComparison (V A : Type*) := (V → LinearOrder A) → A → A → Prop

def Acyclic (F : SocialComparison V A) : Prop :=
  ∀ P x, ¬ Relation.TransGen (F P) x x

def WeakPareto (F : SocialComparison V A) : Prop :=
  ∀ P x y, (∀ i, (P i).lt x y) → F P x y

def Decisive (F : SocialComparison V A) (i : V) (a b : A) : Prop :=
  (∀ P, (P i).lt a b → F P a b) ∧ (∀ P, (P i).lt b a → F P b a)

def MinimalLiberty (F : SocialComparison V A) : Prop :=
  ∃ i j : V, i ≠ j ∧ ∃ a b c d : A,
    a ≠ b ∧ c ≠ d ∧ Decisive F i a b ∧ Decisive F j c d

/-- Priority tiers with a strict tie breaker for every unlisted policy. -/
private abbrev byTier [LinearOrder A] (t : A → ℕ) : LinearOrder A :=
  LinearOrder.lift' (fun x => toLex (t x, x))
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)

private theorem tier_preferred [LinearOrder A] {t : A → ℕ} {a b : A}
    (h : t a < t b) : (byTier t).lt a b :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

private def priority [DecidableEq A] (u v w x : A) : ℕ :=
  if x = u then 0 else if x = v then 1 else if x = w then 2 else 3

/-- Orient the second right oppositely at any shared endpoint. The two
Pareto edges then collapse to identities precisely at coinciding endpoints. -/
private theorem oriented_cycle [DecidableEq V] [LinearOrder A] {F : SocialComparison V A}
    (acyclic : Acyclic F) (pareto : WeakPareto F) {i j : V} (hij : i ≠ j)
    {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (first : ∀ P, (P i).lt a b → F P a b)
    (second : ∀ P, (P j).lt c d → F P c d) : False := by
  let t := priority d a b
  let u := priority b c d
  let P (v : V) := if v = i then byTier t else byTier u
  have ab : F P a b := by
    apply first P
    rw [show P i = byTier t by simp [P]]
    apply tier_preferred
    dsimp [t, priority]
    split_ifs <;> grind
  have cd : F P c d := by
    apply second P
    rw [show P j = byTier u by simp [P, hij.symm]]
    apply tier_preferred
    dsimp [u, priority]
    split_ifs <;> grind
  have connect {x y z : A} (path : Relation.TransGen (F P) x y)
      (unanimous : y ≠ z → ∀ v, (P v).lt y z) : Relation.TransGen (F P) x z := by
    by_cases h : y = z
    · exact h ▸ path
    · exact path.tail (pareto P y z (unanimous h))
  have ac : Relation.TransGen (F P) a c := by
    apply connect (.single ab)
    intro h v
    by_cases e : v = i
    · rw [show P v = byTier t by simp [P, e]]
      apply tier_preferred
      dsimp [t, priority]
      split_ifs <;> grind
    · rw [show P v = byTier u by simp [P, e]]
      apply tier_preferred
      dsimp [u, priority]
      split_ifs <;> grind
  apply acyclic P a
  apply connect (ac.tail cd)
  intro h v
  by_cases e : v = i
  · rw [show P v = byTier t by simp [P, e]]
    apply tier_preferred
    dsimp [t, priority]
    split_ifs <;> grind
  · rw [show P v = byTier u by simp [P, e]]
    apply tier_preferred
    dsimp [u, priority]
    split_ifs <;> grind

/-- Given a tie breaker and decidable voter identity, the two priority ballots
construct the obstruction for any assignment of the two rights. -/
theorem sen_liberal_paradox_of_order [DecidableEq V] [LinearOrder A] :
    ¬ ∃ F : SocialComparison V A, Acyclic F ∧ WeakPareto F ∧ MinimalLiberty F := by
  rintro ⟨F, hF, hP, i, j, hij, a, b, c, d, hab, hcd, hi, hj⟩
  by_cases orient : a ≠ c ∧ b ≠ d
  · exact oriented_cycle hF hP hij hab hcd orient.1 orient.2 hi.1 hj.1
  · exact oriented_cycle hF hP hij hab hcd.symm (by grind) (by grind) hi.1 hj.2

/-- Sen's paradox without a preassigned order on the alternatives. The
chosen tie breaker only completes rankings outside the contested pairs. -/
theorem sen_liberal_paradox : ¬ ∃ F : SocialComparison V A,
    Acyclic F ∧ WeakPareto F ∧ MinimalLiberty F := by
  classical
  let _ := IsWellOrder.linearOrder (WellOrderingRel : A → A → Prop)
  exact sen_liberal_paradox_of_order

/-- One rights holder is attainable: copying that voter's entire strict order
satisfies unanimity, acyclicity, and decisiveness over every pair. -/
theorem one_rights_holder_attainable (i : V) : ∃ F : SocialComparison V A,
    Acyclic F ∧ WeakPareto F ∧ ∀ a b, Decisive F i a b := by
  refine ⟨fun P => (P i).lt, ?_, fun P x y h => h i, fun _ _ => ⟨fun _ h => h, fun _ h => h⟩⟩
  intro P x cycle
  let _ := P i
  have collapse {a b : A} (h : Relation.TransGen (· < ·) a b) : a < b := by
    induction h with
    | single e => exact e
    | tail _ e ih => exact lt_trans ih e
  exact (lt_irrefl x) (collapse cycle)

section Majority

variable [Fintype V]

/-- Number of voters satisfying a predicate. -/
noncomputable def votes (P : V → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter P).card

private theorem votes_mono {P Q : V → Prop} (h : ∀ i, P i → Q i) :
    votes P ≤ votes Q := by
  classical
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ => h i))

private theorem votes_eq_filter (P : V → Prop) [DecidablePred P] :
    votes P = (Finset.univ.filter P).card :=
  Finset.card_equiv (Equiv.refl V) (by simp)

private theorem votes_complement (P : V → Prop) :
    votes P + votes (fun i => ¬ P i) = Fintype.card V := by
  classical
  rw [votes_eq_filter, votes_eq_filter]
  simpa only [Finset.card_univ] using (Finset.univ (α := V)).card_filter_add_card_filter_not P

private theorem votes_reindex {W : Type*} [Fintype W] (e : W ≃ V) (P : V → Prop) :
    votes (P ∘ e) = votes P := by
  classical
  exact Finset.card_equiv e (by simp [Function.comp_apply])

def Condorcet (R : V → A → A → Prop) (x : A) : Prop :=
  ∀ y, y ≠ x → Fintype.card V < 2 * votes (fun i => R i x y)

/-- Two strict majorities intersect. Asymmetry alone therefore ensures uniqueness. -/
theorem condorcet_unique {R : V → A → A → Prop}
    (asym : ∀ i a b, R i a b → ¬ R i b a) {x y : A}
    (hx : Condorcet R x) (hy : Condorcet R y) : x = y := by
  by_contra h
  have h₁ := hx y (Ne.symm h)
  have h₂ := hy x h
  have h₃ := votes_mono (fun i => asym i y x)
  have h₄ := votes_complement (fun i => R i x y)
  omega

end Majority

section OddMedian

variable [Fintype V] [axis : LinearOrder A] {k : ℕ}

/-- Sort the voters by reported peak. Repeated peaks occupy separate ranks. -/
private noncomputable def sortedVoters (n : Fintype.card V = 2 * k + 1) (p : V → A) :
    Fin (2 * k + 1) ≃ V :=
  let names := (Fintype.equivFinOfCardEq n).symm
  (Tuple.sort (p ∘ names)).trans names

noncomputable def median (n : Fintype.card V = 2 * k + 1) (p : V → A) : A :=
  p (sortedVoters n p ⟨k, by omega⟩)

theorem median_is_report (n : Fintype.card V = 2 * k + 1) (p : V → A) :
    ∃ i, median n p = p i := ⟨_, rfl⟩

private theorem sortedVoters_mono (n : Fintype.card V = 2 * k + 1) (p : V → A) :
    Monotone (p ∘ sortedVoters n p) :=
  Tuple.monotone_sort (p ∘ (Fintype.equivFinOfCardEq n).symm)

/-- Exact order-statistic cut, valid even when the threshold is unreported. -/
theorem median_le_iff (n : Fintype.card V = 2 * k + 1) (p : V → A) (x : A) :
    median n p ≤ x ↔ k < votes (fun i => p i ≤ x) := by
  classical
  rw [← votes_reindex (sortedVoters n p), votes_eq_filter]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone
    (a := x) (j := ⟨k, by omega⟩) (sortedVoters_mono n p)).symm

theorem le_median_iff (n : Fintype.card V = 2 * k + 1) (p : V → A) (x : A) :
    x ≤ median n p ↔ k < votes (fun i => x ≤ p i) := by
  classical
  have cut : median n p < x ↔ k < votes (fun i => p i < x) := by
    rw [← votes_reindex (sortedVoters n p), votes_eq_filter]
    exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone
      (a := x) (j := ⟨k, by omega⟩) (sortedVoters_mono n p)).symm
  have partition := votes_complement (fun i => p i < x)
  simp only [not_lt] at partition
  rw [← not_lt, cut]
  omega

/-- Strict improvement toward the peak on each side. Across the peak the
voter may compare policies in either direction or be indifferent. -/
def SinglePeaked (r : A → A → Prop) (p : A) : Prop :=
  (∀ ⦃x y⦄, x < y → y ≤ p → r y x) ∧ (∀ ⦃x y⦄, p ≤ x → x < y → r x y)

/-- A truthful peak defeats every deviation for arbitrary reports by the
other voters. A changed outcome is strictly worse. -/
def TruthfulAt (rule : (V → A) → A) (i : V) (r : A → A → Prop) (peak : A) : Prop :=
  ∀ p q, p i = peak → (∀ j, j ≠ i → p j = q j) →
    rule p = rule q ∨ r (rule p) (rule q)

theorem median_truthful (n : Fintype.card V = 2 * k + 1) {r : A → A → Prop}
    {peak : A} (sp : SinglePeaked r peak) (i : V) : TruthfulAt (median n) i r peak := by
  intro p q hi others
  rcases lt_trichotomy (median n p) (median n q) with up | eq | down
  · right
    apply sp.2 _ up
    by_contra! wrong
    have keep (j : V) (hj : p j ≤ median n p) : q j ≤ median n p := by
      by_cases e : j = i
      · subst j
        exact False.elim (wrong.not_ge (hi ▸ hj))
      · rwa [← others j e]
    have before := (median_le_iff n p _).mp le_rfl
    exact up.not_ge ((median_le_iff n q _).mpr (lt_of_lt_of_le before (votes_mono keep)))
  · exact Or.inl eq
  · right
    apply sp.1 down _
    by_contra! wrong
    have keep (j : V) (hj : median n p ≤ p j) : median n p ≤ q j := by
      by_cases e : j = i
      · subst j
        exact False.elim (wrong.not_ge (hi ▸ hj))
      · rwa [← others j e]
    have before := (le_median_iff n p _).mp le_rfl
    exact down.not_ge ((le_median_iff n q _).mpr (lt_of_lt_of_le before (votes_mono keep)))

/-- Black's strict majority conclusion and dominant-strategy truthfulness.
The individual rankings need only be asymmetric and strictly single-peaked. -/
theorem single_peaked_median_condorcet_and_dsic (n : Fintype.card V = 2 * k + 1)
    (R : V → A → A → Prop) (p : V → A)
    (asym : ∀ i a b, R i a b → ¬ R i b a) (sp : ∀ i, SinglePeaked (R i) (p i)) :
    (∀ x, Condorcet R x ↔ x = median n p) ∧
      ∀ i, TruthfulAt (median n) i (R i) (p i) := by
  have wins : Condorcet R (median n p) := by
    intro y hy
    rcases lt_or_gt_of_ne hy with left | right
    · have h := (le_median_iff n p _).mp le_rfl
      have t := votes_mono (fun i (hi : median n p ≤ p i) => (sp i).1 left hi)
      omega
    · have h := (median_le_iff n p _).mp le_rfl
      have t := votes_mono (fun i (hi : p i ≤ median n p) => (sp i).2 hi right)
      omega
  exact ⟨fun x => ⟨fun hx => condorcet_unique asym hx wins, fun h => h ▸ wins⟩,
    fun i => median_truthful n (sp i) i⟩

end OddMedian

private theorem votes_three (P : Fin 3 → Prop) [DecidablePred P] :
    votes P = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
  rw [votes_eq_filter, Finset.card_filter, Fin.sum_univ_three]

section ThreeVoters

variable [axis : LinearOrder A]

private theorem card_three : Fintype.card (Fin 3) = 2 * 1 + 1 := by decide

/-- Fixing two other reports makes the median precisely the projection of
the remaining report onto their closed interval, including at both ends. -/
theorem median_three_clamp (p x y : A) (h : x ≤ y) :
    median (k := 1) (V := Fin 3) card_three ![p, x, y] = max x (min y p) := by
  apply le_antisymm
  · rw [median_le_iff, votes_three]
    simp only [show (![p, x, y] : Fin 3 → A) 0 = p from rfl,
      show (![p, x, y] : Fin 3 → A) 1 = x from rfl, show (![p, x, y] : Fin 3 → A) 2 = y from rfl]
    split_ifs <;> grind
  · rw [le_median_iff, votes_three]
    simp only [show (![p, x, y] : Fin 3 → A) 0 = p from rfl,
      show (![p, x, y] : Fin 3 → A) 1 = x from rfl, show (![p, x, y] : Fin 3 → A) 2 = y from rfl]
    split_ifs <;> grind

/-- Conventional ordinal DSIC: a false report can never be strictly better. -/
def NoProfitableReport (rule : (V → A) → A) (i : V) (r : A → A → Prop) (peak : A) : Prop :=
  ∀ p q, p i = peak → (∀ j, j ≠ i → p j = q j) → ¬ r (rule q) (rule p)

omit axis in
private theorem ranked_truthful_iff {rule : (V → A) → A} {i : V} {peak : A}
    (r : LinearOrder A) : TruthfulAt rule i r.lt peak ↔ NoProfitableReport rule i r.lt peak := by
  let _ := r
  constructor
  · intro h p q hi agree
    rcases h p q hi agree with e | better
    · rw [e]
      exact lt_irrefl _
    · exact lt_asymm better
  · intro h p q hi agree
    exact (lt_or_eq_of_le (le_of_not_gt (h p q hi agree))).symm

private theorem shape_of_clamps (r : A → A → Prop) (peak : A)
    (clamp : ∀ x y b, x ≤ y → max x (min y peak) = max x (min y b) ∨
      r (max x (min y peak)) (max x (min y b))) : SinglePeaked r peak := by
  constructor
  · intro x y hxy hyp
    simpa [min_eq_left hyp, min_eq_right hxy.le, max_eq_right hxy.le, hxy.ne.symm]
      using clamp x y x hxy.le
  · intro x y hpx hxy
    simpa [min_eq_right (hpx.trans hxy.le), max_eq_left hpx, max_eq_right hxy.le, hxy.ne]
      using clamp x y y hxy.le

end ThreeVoters

section PivotalVoter

variable [Fintype V] [axis : LinearOrder A] {k : ℕ}

private abbrev Blocks (k : ℕ) := Unit ⊕ (Fin k ⊕ Fin k)

/-- One named pivot and two blocks of equally many opponents. -/
private def blockReports (e : V ≃ Blocks k) (b x y : A) (j : V) : A :=
  Sum.elim (fun _ => b) (Sum.elim (fun _ => x) (fun _ => y)) (e j)

omit axis in
private theorem block_tally (e : V ≃ Blocks k) (b x y : A) (T : A → Prop) [DecidablePred T] :
    votes (fun j => T (blockReports e b x y j)) =
      (if T b then 1 else 0) + (if T x then k else 0) + (if T y then k else 0) := by
  classical
  rw [← votes_reindex e.symm, votes_eq_filter, Finset.card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (α₁ := Fin k) (α₂ := Fin k)]
  by_cases hb : T b <;> by_cases hx : T x <;> by_cases hy : T y <;>
    simp [blockReports, hb, hx, hy, Nat.add_assoc]

private theorem block_median (n : Fintype.card V = 2 * k + 1) (hk : 0 < k)
    (e : V ≃ Blocks k) (b x y : A) (hxy : x ≤ y) :
    median n (blockReports e b x y) = max x (min y b) := by
  let m := max x (min y b)
  apply le_antisymm
  · rw [median_le_iff, block_tally e b x y (fun a => a ≤ m)]
    dsimp only [m]
    split_ifs <;> grind
  · rw [le_median_iff, block_tally e b x y (fun a => m ≤ a)]
    dsimp only [m]
    split_ifs <;> grind

/-- Exact individual domain for every odd electorate of at least three.
The singled-out voter can face two equal blocks at any pair of endpoints. -/
theorem single_peaked_iff_median_dsic (n : Fintype.card V = 2 * k + 1) (hk : 0 < k)
    (i : V) (r : LinearOrder A) (peak : A) :
    SinglePeaked (axis := axis) r.lt peak ↔
      NoProfitableReport (median (axis := axis) n) i r.lt peak := by
  classical
  let _ := axis
  rw [← ranked_truthful_iff r]
  refine ⟨fun h => median_truthful n h i, ?_⟩
  intro honest
  let names : V ≃ Blocks k := Fintype.equivOfCardEq (by simp [Blocks, n]; omega)
  let pivot : Blocks k := .inl ()
  let e := names.trans (Equiv.swap (names i) pivot)
  have ei : e i = pivot := by simp [e]
  apply shape_of_clamps r.lt peak
  intro x y b hxy
  have agree (j : V) (hj : j ≠ i) : blockReports e peak x y j = blockReports e b x y j := by
    rcases he : e j with u | g
    · cases u
      exact False.elim (hj (e.injective (he.trans ei.symm)))
    · simp [blockReports, he]
  have H := honest (blockReports e peak x y) (blockReports e b x y)
    (by simp [blockReports, ei, pivot]) agree
  simpa only [block_median n hk e _ x y hxy] using H

/-- In a one-person electorate, dominance only requires that the designated
peak be unbeaten. Comparisons among other policies impose no restriction. -/
theorem one_voter_dsic_iff (n : Fintype.card V = 2 * 0 + 1) (i : V)
    (r : A → A → Prop) (peak : A) :
    NoProfitableReport (median (k := 0) n) i r peak ↔ ∀ x, ¬ r x peak := by
  have subs : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have onlyReport (p : V → A) : median (k := 0) n p = p i := by
    obtain ⟨j, hj⟩ := median_is_report n p
    exact hj.trans (congrArg p (subs.elim j i))
  constructor
  · intro h x
    have gain := h (fun _ => peak) (fun _ => x) rfl
      (fun j hj => False.elim (hj (subs.elim j i)))
    simpa only [onlyReport] using gain
  · intro top p q hi _
    simpa only [onlyReport, hi] using top (q i)

end PivotalVoter

section MajorityCycle

/-- The three ballots are ABC, BCA, and CAB in decreasing preference. -/
private abbrev cyclicBallots (i : Fin 3) : LinearOrder (Fin 3) :=
  byTier (![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]] i)

private abbrev ranked (P : Fin 3 → LinearOrder (Fin 3)) (i x y : Fin 3) : Prop :=
  (P i).lt x y

private instance (P : Fin 3 → LinearOrder (Fin 3)) (i x y : Fin 3) :
    Decidable (ranked P i x y) := (P i).toDecidableLT x y

/-- Each edge of the unrestricted majority cycle has exactly two supporters. -/
theorem three_alternative_majority_cycle : ∃ P : Fin 3 → LinearOrder (Fin 3),
    (∀ x, votes (fun i => (P i).lt x (x + 1)) = 2) ∧
    ¬ ∃ x, Condorcet (fun i => (P i).lt) x := by
  refine ⟨cyclicBallots, ?_, ?_⟩
  · intro x
    change votes (fun i => ranked cyclicBallots i x (x + 1)) = 2
    rw [votes_three]
    fin_cases x <;> decide
  · rintro ⟨x, wins⟩
    have loss := wins (x + 2) (by fin_cases x <;> decide)
    change 3 < 2 * votes (fun i => ranked cyclicBallots i x (x + 2)) at loss
    rw [votes_three] at loss
    fin_cases x <;> revert loss <;> decide

private abbrev changedBallots (x : Fin 3) : Fin 3 → LinearOrder (Fin 3) :=
  Function.update cyclicBallots (x + 1) (byTier (priority (x + 2) (x + 1) x))

/-- Whatever a deterministic completion selects at the cycle, one voter can
elect a strictly preferable Condorcet winner by moving it to first place. -/
theorem condorcet_consistency_manipulable
    (F : (Fin 3 → LinearOrder (Fin 3)) → Fin 3)
    (respects : ∀ P x, Condorcet (fun i => (P i).lt) x → F P = x) :
    ∃ (P Q : Fin 3 → LinearOrder (Fin 3)) (i : Fin 3),
      (∀ j, j ≠ i → P j = Q j) ∧ (P i).lt (F Q) (F P) := by
  let x := F cyclicBallots
  refine ⟨cyclicBallots, changedBallots x, x + 1, ?_, ?_⟩
  · intro j hj
    simp [changedBallots, Function.update_of_ne hj]
  · have wins (z : Fin 3) : Condorcet (ranked (changedBallots z)) (z + 2) := by
      intro y hy
      change 3 < 2 * votes (fun i => ranked (changedBallots z) i (z + 2) y)
      rw [votes_three]
      fin_cases z <;> fin_cases y <;> first | contradiction | decide
    rw [respects _ _ (wins x)]
    change ranked cyclicBallots (x + 1) (x + 2) x
    have h : ∀ z : Fin 3, ranked cyclicBallots (z + 1) (z + 2) z := by decide
    exact h x

end MajorityCycle

section Safeguards

variable [LinearOrder A]

/-- The safeguard is public and independent of the submitted ballots. -/
noncomputable def safeMenu {B K : Type*} [LE K] (agenda : Finset A)
    (protectedGroup : Finset B) (floor : K) (delivery : A → B → K) : Finset A := by
  classical
  exact agenda.filter (fun x =>
    DDF.Foundations.ResourceAllocationAndFairness.FloorOn protectedGroup floor (delivery x))

omit [LinearOrder A] in
@[simp] theorem mem_safeMenu {B K : Type*} [LE K] (agenda : Finset A)
    (group : Finset B) (floor : K) (delivery : A → B → K) (x : A) :
    x ∈ safeMenu agenda group floor delivery ↔ x ∈ agenda ∧
      ∀ b ∈ group, floor ≤ delivery x b := by
  classical
  exact Finset.mem_filter

structure PeakedBallot (A : Type*) [axis : LinearOrder A] where
  ranking : LinearOrder A
  peak : A
  shape : SinglePeaked (axis := axis) ranking.lt peak

/-- Every point of the axis can occur as a peak. The second key breaks ties
among policies on or above the peak in increasing axis order. -/
private def ballotAt (p : A) : PeakedBallot A where
  ranking := LinearOrder.lift' (fun x => toLex (OrderDual.toDual (min x p), x))
    (fun _ _ h => congrArg (fun z => (ofLex z).2) h)
  peak := p
  shape := by
    constructor
    · intro x y hxy hyp
      apply Prod.Lex.toLex_lt_toLex.mpr
      left
      change min x p < min y p
      simpa [min_eq_left hyp, min_eq_left (hxy.le.trans hyp)]
    · intro x y hpx hxy
      apply Prod.Lex.toLex_lt_toLex.mpr
      right
      exact ⟨by simp [min_eq_right hpx, min_eq_right (hpx.trans hxy.le)], hxy⟩

private theorem peak_best (b : PeakedBallot A) {x : A} (h : x ≠ b.peak) :
    b.ranking.lt b.peak x := by
  rcases lt_or_gt_of_ne h with left | right
  · exact b.shape.1 left le_rfl
  · exact b.shape.2 le_rfl right

/-- The highest ranked feasible alternative. The voter's original peak may
lie outside the menu, including inside a gap between two feasible policies. -/
private def favorite (s : Finset A) (hs : s.Nonempty) (b : PeakedBallot A) : ↥s := by
  letI := b.ranking
  exact ⟨s.min' hs, s.min'_mem hs⟩

private theorem favorite_best (s : Finset A) (hs : s.Nonempty) (b : PeakedBallot A)
    {y : ↥s} (ne : y ≠ favorite s hs b) : b.ranking.lt (favorite s hs b).val y.val := by
  let _ := b.ranking
  exact lt_of_le_of_ne (s.min'_le _ y.property) (fun h => ne (Subtype.ext h.symm))

omit [LinearOrder A] in
private theorem ballot_asymm (r : LinearOrder A) {x y : A} (h : r.lt x y) : ¬ r.lt y x := by
  let _ := r
  exact lt_asymm h

/-- Restriction preserves strict single-peakedness even for disconnected menus. -/
private theorem favorite_single_peaked (s : Finset A) (hs : s.Nonempty) (b : PeakedBallot A) :
    SinglePeaked (fun x y : ↥s => b.ranking.lt x.val y.val) (favorite s hs b) := by
  let f := favorite s hs b
  constructor
  · intro x y hxy hyf
    rcases lt_or_eq_of_le hyf with hy | rfl
    · by_cases h : y.val ≤ b.peak
      · exact b.shape.1 hxy h
      · exact False.elim (ballot_asymm _ (favorite_best s hs b hy.ne)
          (b.shape.2 (le_of_not_ge h) hy))
    · exact favorite_best s hs b hxy.ne
  · intro x y hfx hxy
    rcases lt_or_eq_of_le hfx with hx | rfl
    · by_cases h : b.peak ≤ x.val
      · exact b.shape.2 h hxy
      · exact False.elim (ballot_asymm _ (favorite_best s hs b hx.ne.symm)
          (b.shape.1 hx (le_of_not_ge h)))
    · exact favorite_best s hs b hxy.ne.symm

variable [Fintype V] {k : ℕ}

/-- An ordinal rule uses full ballots, so a deviation may change the peak
and every other reported comparison. -/
def BallotDSIC (rule : (V → PeakedBallot A) → A) : Prop :=
  ∀ (P Q : V → PeakedBallot A) (i : V),
    (∀ j, j ≠ i → P j = Q j) → ¬ (P i).ranking.lt (rule Q) (rule P)

/-- Each distinct challenger has a voter strictly preferring the outcome.
For strict total ballots this is Pareto efficiency on the specified menu. -/
def EfficientOn (s : Set A) (P : V → PeakedBallot A) (x : A) : Prop :=
  ∀ y ∈ s, y ≠ x → ∃ i, (P i).ranking.lt x y

noncomputable def filteredMedian (n : Fintype.card V = 2 * k + 1)
    (s : Finset A) (hs : s.Nonempty) (P : V → PeakedBallot A) : A :=
  (median n (fun i => favorite s hs (P i))).val

/-- Taking the median of the voters' actual feasible favorites works with
arbitrary holes in the menu. The outcome is one voter's feasible favorite. -/
theorem filtered_median_spec (n : Fintype.card V = 2 * k + 1)
    (s : Finset A) (hs : s.Nonempty) :
    BallotDSIC (filteredMedian n s hs) ∧ ∀ P,
      filteredMedian n s hs P ∈ s ∧ EfficientOn (↑s) P (filteredMedian n s hs P) ∧
      Condorcet (fun i (x y : ↥s) => (P i).ranking.lt x.val y.val)
        (median n (fun i => favorite s hs (P i))) := by
  constructor
  · intro P Q i agree
    let fav (T : V → PeakedBallot A) (v : V) := favorite s hs (T v)
    have h := median_truthful n (favorite_single_peaked s hs (P i)) i
      (fav P) (fav Q) rfl (fun j hj => congrArg (favorite s hs) (agree j hj))
    rcases h with eq | better
    · have same : filteredMedian n s hs P = filteredMedian n s hs Q := congrArg Subtype.val eq
      rw [same]
      exact @lt_irrefl _ (P i).ranking.toPreorder _
    · exact ballot_asymm (P i).ranking better
  · intro P
    let f (i : V) := favorite s hs (P i)
    refine ⟨(median n f).property, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := median_is_report n f
      intro y hy ne
      have e : filteredMedian n s hs P = (f i).val := congrArg Subtype.val hi
      refine ⟨i, ?_⟩
      rw [e]
      exact favorite_best s hs (P i) (y := ⟨y, hy⟩) (fun h => ne ((congrArg Subtype.val h).trans e.symm))
    · exact ((single_peaked_median_condorcet_and_dsic n _ f
        (fun i _ _ => ballot_asymm (P i).ranking) (fun i => favorite_single_peaked s hs (P i))).1 _).2 rfl

/-- Exact feasibility criterion for public delivery floors on a finite agenda.
Preferences and deviations are reported on the whole ambient policy line. -/
theorem safe_strategyproof_pareto_exists_iff [Nonempty A] {B K : Type*} [LE K]
    (n : Fintype.card V = 2 * k + 1) (agenda : Finset A) (group : Finset B)
    (floor : K) (delivery : A → B → K) :
    (∃ rule : (V → PeakedBallot A) → A, BallotDSIC rule ∧ ∀ P,
      rule P ∈ safeMenu agenda group floor delivery ∧
      EfficientOn (↑(safeMenu agenda group floor delivery)) P (rule P)) ↔
      ∃ x ∈ agenda, ∀ b ∈ group, floor ≤ delivery x b := by
  classical
  let s := safeMenu agenda group floor delivery
  constructor
  · rintro ⟨rule, _, valid⟩
    let P (_ : V) := ballotAt (Classical.arbitrary A)
    exact ⟨rule P, (mem_safeMenu ..).mp (valid P).1⟩
  · rintro ⟨x, hx, hf⟩
    have hs : s.Nonempty := ⟨x, (mem_safeMenu ..).mpr ⟨hx, hf⟩⟩
    obtain ⟨dsic, valid⟩ := filtered_median_spec n s hs
    exact ⟨filteredMedian n s hs, dsic, fun P => ⟨(valid P).1, (valid P).2.1⟩⟩

/-- Efficiency against all ambient policies forces the safety set to contain
every possible unanimous peak. Conversely the ordinary median attains both. -/
theorem global_pareto_safe_iff (n : Fintype.card V = 2 * k + 1) (safe : Set A) :
    (∃ rule : (V → PeakedBallot A) → A, BallotDSIC rule ∧ ∀ P,
      rule P ∈ safe ∧ EfficientOn Set.univ P (rule P)) ↔ ∀ x, x ∈ safe := by
  constructor
  · rintro ⟨rule, _, valid⟩ x
    let P (_ : V) := ballotAt x
    obtain ⟨hs, eff⟩ := valid P
    by_contra hx
    have ne : x ≠ rule P := fun e => hx (e ▸ hs)
    obtain ⟨i, better⟩ := eff x (Set.mem_univ _) ne
    exact ballot_asymm (P i).ranking (peak_best (P i) ne.symm) better
  · intro allSafe
    let rule (P : V → PeakedBallot A) := median n (fun i => (P i).peak)
    refine ⟨rule, ?_, fun P => ⟨allSafe _, ?_⟩⟩
    · intro P Q i agree
      exact (ranked_truthful_iff (P i).ranking).mp (median_truthful n (P i).shape i)
        _ (fun j => (Q j).peak) rfl (fun j hj => congrArg PeakedBallot.peak (agree j hj))
    · intro y _ ne
      obtain ⟨i, hi⟩ := median_is_report n (fun j => (P j).peak)
      change rule P = (P i).peak at hi
      exact ⟨i, hi ▸ peak_best (P i) (hi ▸ ne)⟩

end Safeguards

section SharpMargins

/-- On two policies a voter strictly prefers precisely their own peak. -/
def binaryPreference (p x y : Fin 2) : Prop := x = p ∧ x ≠ y

private theorem binary_single_peaked (p : Fin 2) : SinglePeaked (binaryPreference p) p := by
  constructor <;> intro x y h g <;> unfold binaryPreference <;> constructor <;> omega

private theorem binary_tally {V : Type*} [Fintype V] (p : V → Fin 2) {x y : Fin 2}
    (h : x ≠ y) : votes (fun i => binaryPreference (p i) x y) = votes (fun i => p i = x) := by
  congr 1
  funext i
  exact propext (by simp [binaryPreference, h, eq_comm])

/-- In every odd size the guaranteed majority can be as small as one vote. -/
theorem median_margin_one_attained (k : ℕ) :
    ∃ p : Fin (2 * k + 1) → Fin 2,
      (∀ i, SinglePeaked (binaryPreference (p i)) (p i)) ∧
      median (V := Fin (2 * k + 1)) (k := k) (Fintype.card_fin _) p = 0 ∧
      votes (fun i => binaryPreference (p i) 0 1) = k + 1 ∧
      votes (fun i => binaryPreference (p i) 1 0) = k := by
  let p (i : Fin (2 * k + 1)) : Fin 2 := if i.val < k + 1 then 0 else 1
  have count : votes (fun i : Fin (2 * k + 1) => i.val < k + 1) = k + 1 := by
    rw [votes_eq_filter, Fin.card_filter_val_lt, min_eq_right (by omega)]
  have zero (i : Fin (2 * k + 1)) : p i = 0 ↔ i.val < k + 1 := by simp [p]
  have one (i : Fin (2 * k + 1)) : p i = 1 ↔ ¬ i.val < k + 1 := by simp [p]
  have leftCount : votes (fun i => p i = 0) = k + 1 := by simpa only [zero] using count
  have rightCount : votes (fun i => p i = 1) = k := by
    simp only [one]
    have t := votes_complement (fun i : Fin (2 * k + 1) => i.val < k + 1)
    rw [count, Fintype.card_fin] at t
    omega
  refine ⟨p, fun i => binary_single_peaked _, ?_,
    (binary_tally p (by decide : (0 : Fin 2) ≠ 1)).trans leftCount,
    (binary_tally p (by decide : (1 : Fin 2) ≠ 0)).trans rightCount⟩
  apply le_antisymm _ (Fin.zero_le _)
  apply (median_le_iff _ _ _).mpr
  have t := votes_mono (fun i (e : p i = 0) => e.le)
  omega

/-- With one voter at each of two peaks both pairwise tallies are one. -/
theorem even_single_peaked_without_condorcet :
    ∃ (R : Fin 2 → Fin 2 → Fin 2 → Prop) (p : Fin 2 → Fin 2),
      (∀ i, SinglePeaked (R i) (p i)) ∧ (∀ i x y, R i x y → ¬ R i y x) ∧
      ¬ ∃ x, Condorcet R x := by
  refine ⟨binaryPreference, id, binary_single_peaked, ?_, ?_⟩
  · intro i x y hxy hyx
    exact hxy.2 (hxy.1.trans hyx.1.symm)
  · rintro ⟨x, win⟩
    have h := win (x + 1) (by fin_cases x <;> decide)
    change 2 < 2 * votes (fun i : Fin 2 => x = i ∧ x ≠ x + 1) at h
    rw [votes_eq_filter] at h
    fin_cases x <;> revert h <;> decide

end SharpMargins

/- Audit the transitive foundations of every theorem introduced in this module. -/
run_cmd do
  let env ← Lean.getEnv
  let theorems := env.constants.foldStage2
    (fun (names : Array Lean.Name) name info => if info.isTheorem then names.push name else names) #[]
  unless theorems.contains ``sen_liberal_paradox do
    throwError "Expected local theorems in the dependency audit"
  for decl in theorems do
    for dep in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains dep do
        throwError "{decl} depends on {dep}"
  Lean.logInfo m!"Checked the foundations of {theorems.size} local theorem declarations."

end DDF.FrontierDiscovery.MultiObjectiveSocialChoiceImpossibilityBoundary
