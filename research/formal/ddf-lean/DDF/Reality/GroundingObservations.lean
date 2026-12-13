import DDF.Rivals.ClassicalThomisticSimplicity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Which observations identify a single ground?

Every point is present. An edge i → j means that i grounds j.
The three outward stars on three points all have a unique root. Each
inward star has two. For every ordered pair the total edge count over
the outward stars equals the count over the inward stars. These are
transitive connected orders, so taking the strict transitive closure
leaves this obstruction unchanged.

A second construction varies the orientation of the immediate edges of
one labelled star. Here taking the closure can reveal extra information.
-/

set_option autoImplicit false
open DDF.Rivals.ClassicalThomisticSimplicity

namespace DDF.Reality.GroundingObservations

def orderOf {V : Type} (r : V → V → Prop) : GroundOrder V Unit where
  present _ := True
  subsists _ := True
  prior := r
  properPrinciple _ _ := False
  passive _ _ := False

def star (c : Fin 3) (outward : Bool) : GroundOrder (Fin 3) Unit :=
  orderOf fun i j => i ≠ j ∧ (if outward then i = c else j = c)

def OneRoot {V : Type} (g : GroundOrder V Unit) : Prop := ∃! r, Aseity g r

/-- Explicit paths of length at most two connect any two points via c. -/
theorem star_order (c : Fin 3) (o : Bool) :
    let g := star c o
    (∀ i, g.present i) ∧ WellFounded g.prior ∧
    (∀ i j k, g.prior i j → g.prior j k → g.prior i k) ∧
    (∀ i, i ≠ c → g.prior i c ∨ g.prior c i) := by
  have noPath : ∀ i j k, (star c o).prior i j → (star c o).prior j k → False := by
    cases o <;> simp [star, orderOf] <;> grind
  refine ⟨fun _ => trivial, ⟨fun k => .intro k fun j e => .intro j fun i f =>
    (noPath i j k f e).elim⟩, fun i j k a b => (noPath i j k a b).elim, ?_⟩
  cases o <;> simp [star, orderOf] <;> grind

theorem star_root (c i : Fin 3) (o : Bool) :
    Aseity (star c o) i ↔ (if o then i = c else i ≠ c) := by
  simp only [Aseity, star, orderOf, true_and]
  fin_cases c <;> fin_cases i <;> cases o <;> decide

theorem unique_iff_outward (c : Fin 3) (o : Bool) :
    OneRoot (star c o) ↔ o = true := by
  simp only [OneRoot, ExistsUnique, star_root]
  fin_cases c <;> cases o <;> decide

/-- A joint probe asks if two different dependents share an observed prior. -/
def Fork {V : Type} (g : GroundOrder V Unit) : Prop :=
  ∃ i j k, j ≠ k ∧ g.prior i j ∧ g.prior i k

theorem joint_probe (c : Fin 3) (o : Bool) :
    Fork (star c o) ↔ OneRoot (star c o) := by
  rw [unique_iff_outward]
  simp only [Fork, star, orderOf]
  fin_cases c <;> cases o <;> decide

/-- At either orientation any non-loop edge appears exactly once as c varies. -/
theorem matching_edges (i j : Fin 3) (o : Bool) :
    (∃! c, (star c o).prior i j) ↔ i ≠ j := by
  simp only [ExistsUnique, star, orderOf]
  fin_cases i <;> fin_cases j <;> cases o <;> decide

open Classical in
noncomputable def edgeScore (w : Fin 3 → Fin 3 → ℝ) (g : GroundOrder (Fin 3) Unit) : ℝ :=
  ∑ i, ∑ j, if g.prior i j then w i j else 0

/-- Even with real weights and an arbitrary threshold, the sum cannot separate. -/
theorem no_edge_separator (w : Fin 3 → Fin 3 → ℝ) (t : ℝ) :
    ¬ ∀ c o, OneRoot (star c o) ↔ t < edgeScore w (star c o) := by
  intro h
  have yes (c : Fin 3) := (h c true).mp ((unique_iff_outward c true).mpr rfl)
  have no (c : Fin 3) := le_of_not_gt (mt (h c false).mpr
    (fun u => Bool.false_ne_true ((unique_iff_outward c false).mp u)))
  have y0 := yes 0
  have y1 := yes 1
  have y2 := yes 2
  have n0 := no 0
  have n1 := no 1
  have n2 := no 2
  norm_num [edgeScore, star, orderOf, Fin.sum_univ_three] at y0 y1 y2 n0 n1 n2
  linarith only [y0,y1,y2,n0,n1,n2]

noncomputable section Marginals

variable {ι : Type}

/-- A leaf points to the centre exactly when its label lies in S.
No leaf points to another leaf in the immediate relation. -/
def fan (S : Finset ι) : GroundOrder (Option ι) Unit :=
  orderOf fun i j => match i, j with
    | some a, none => a ∈ S
    | none, some b => b ∉ S
    | _, _ => False

theorem fan_order (S : Finset ι) :
    WellFounded (fan S).prior ∧
    ∀ i, (fan S).prior (some i) none ∨ (fan S).prior none (some i) := by
  have leaf (i : ι) (h : i ∈ S) : Acc (fan S).prior (some i) := by
    refine .intro _ fun j e => ?_
    cases j <;> simp [fan, orderOf, h] at e
  have centre : Acc (fan S).prior none := by
    refine .intro _ fun j e => ?_
    cases j with
    | none => exact False.elim e
    | some i => exact leaf i e
  refine ⟨⟨?_⟩, fun i => em (i ∈ S)⟩
  rintro (_ | i)
  · exact centre
  · refine .intro _ fun j e => ?_
    cases j with
    | none => exact centre
    | some _ => exact False.elim e

theorem fan_aseity (S : Finset ι) (i : Option ι) :
    Aseity (fan S) i ↔ match i with
      | none => S = ∅
      | some j => j ∈ S := by
  have each (P : Option ι → Prop) : (∀ x, P x) ↔ P none ∧ ∀ i, P (some i) :=
    ⟨fun h => ⟨h none, fun i => h (some i)⟩, fun h x => by cases x <;> simp [h.1, h.2]⟩
  cases i <;> simp [Aseity, fan, orderOf, Finset.ext_iff, each]

theorem fan_unique (S : Finset ι) : OneRoot (fan S) ↔ S.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · rintro ⟨r, _, only⟩ i hi j hj
    have eq (x : ι) (hx : x ∈ S) : some x = r := only _ ((fan_aseity S (some x)).mpr hx)
    exact Option.some.inj ((eq i hi).trans (eq j hj).symm)
  · intro h
    by_cases he : S = ∅
    · subst S
      refine ⟨none, (fan_aseity _ none).mpr rfl, ?_⟩
      rintro (_ | i) hx
      · rfl
      · exact (Finset.notMem_empty i ((fan_aseity _ _).mp hx)).elim
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    refine ⟨some i, (fan_aseity _ (some i)).mpr hi, ?_⟩
    rintro (_ | j) hx
    · exact (he ((fan_aseity _ _).mp hx)).elim
    · exact congrArg some (h j ((fan_aseity _ _).mp hx) i hi)

variable [DecidableEq ι]

/-- Agreement after deleting each one of the binary questions. The two
orientations of the missing edge constitute one observed cell. -/
def Matches (p q : Finset ι → ℝ) : Prop :=
  ∀ i S, i ∉ S → p S + p (insert i S) = q S + q (insert i S)

theorem matches_iff (p q : Finset ι → ℝ) :
    Matches p q ↔ ∀ S, p S - q S = (-1 : ℝ) ^ S.card * (p ∅ - q ∅) := by
  constructor
  · intro h S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ]
      linarith only [ih, h a S ha]
  · intro h i S hi
    have e := h (insert i S)
    rw [Finset.card_insert_of_notMem hi, pow_succ] at e
    linarith only [h S, e]

variable [Fintype ι]

def Law (p : Finset ι → ℝ) : Prop := (∀ S, 0 ≤ p S) ∧ ∑ S, p S = 1

theorem cell_bound {p q : Finset ι → ℝ} (hp : Law p) (hq : Law q) (h : Matches p q) :
    |p ∅ - q ∅| ≤ 2 / (2 : ℝ) ^ Fintype.card ι := by
  have tv : ∑ _ : Finset ι, |p ∅ - q ∅| ≤ ∑ S, (p S + q S) := by
    refine Finset.sum_le_sum fun S _ => ?_
    have e : |p S - q S| = |p ∅ - q ∅| := by
      rw [(matches_iff p q).mp h S, abs_mul, abs_pow]
      simp
    rw [← e]
    exact abs_sub_le_iff.mpr ⟨by linarith [hq.1 S], by linarith [hp.1 S]⟩
  rw [Finset.sum_add_distrib, hp.2, hq.2] at tv
  rw [le_div_iff₀ (by positivity), mul_comm]
  simpa [nsmul_eq_mul, one_add_one_eq_two] using tv

/-- Expected value of an arbitrary target measured on the full configurations. -/
def mean (f p : Finset ι → ℝ) := ∑ S, f S * p S
def alternating (f : Finset ι → ℝ) := ∑ S, f S * (-1 : ℝ) ^ S.card

theorem mean_difference (f : Finset ι → ℝ) {p q : Finset ι → ℝ} (h : Matches p q) :
    mean f p - mean f q = alternating f * (p ∅ - q ∅) := by
  unfold mean alternating
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S _ => by rw [← mul_sub, (matches_iff p q).mp h S, mul_assoc]

theorem mean_bound (f : Finset ι → ℝ) {p q : Finset ι → ℝ}
    (hp : Law p) (hq : Law q) (h : Matches p q) :
    |mean f p - mean f q| ≤ |alternating f| * (2 / (2 : ℝ) ^ Fintype.card ι) := by
  rw [mean_difference f h, abs_mul]
  exact mul_le_mul_of_nonneg_left (cell_bound hp hq h) (abs_nonneg _)

/-- Uniform on even subsets at c = 1 and odd subsets at c = -1. -/
noncomputable def parity (c : ℝ) (S : Finset ι) : ℝ :=
  (1 + c * (-1 : ℝ) ^ S.card) / 2 ^ Fintype.card ι

omit [DecidableEq ι] in
theorem parity_law [Nonempty ι] {c : ℝ} (hc : |c| ≤ 1) : Law (ι := ι) (parity c) := by
  constructor
  · intro S
    have h : |c * (-1 : ℝ) ^ S.card| ≤ 1 := by simpa [abs_mul, abs_pow] using hc
    exact div_nonneg (by linarith [(abs_le.mp h).1]) (by positivity)
  · have h : ∑ S : Finset ι, (-1 : ℝ) ^ S.card = 0 := by
      have e := Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.univ_nonempty (α := ι))
      rw [Finset.powerset_univ] at e
      exact_mod_cast e
    unfold parity
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, h, mul_zero, add_zero]
    simp [nsmul_eq_mul]

omit [DecidableEq ι] in
theorem parity_extremes [Nonempty ι] :
    Law (ι := ι) (parity 1) ∧ Law (ι := ι) (parity (-1)) := by
  exact ⟨parity_law (by simp), parity_law (by simp)⟩

theorem parity_matches : Matches (ι := ι) (parity 1) (parity (-1)) := by
  intro i S hi
  simp only [parity, Finset.card_insert_of_notMem hi, pow_succ]
  ring

theorem mean_sharp (f : Finset ι → ℝ) :
    |mean f (parity 1) - mean f (parity (-1))| =
      |alternating f| * (2 / (2 : ℝ) ^ Fintype.card ι) := by
  rw [mean_difference f parity_matches, abs_mul]
  congr 1
  norm_num [parity, abs_of_nonneg (show 0 ≤ 2 / (2 : ℝ) ^ Fintype.card ι by positivity)]

/-- Criterion for exact recovery under all distributions, with no prior on the full record. -/
theorem determined_iff [Nonempty ι] (f : Finset ι → ℝ) :
    (∀ p q, Law p → Law q → Matches p q → mean f p = mean f q) ↔ alternating f = 0 := by
  constructor
  · intro all
    obtain ⟨hp,hq⟩ := parity_extremes (ι := ι)
    have d := mean_sharp f
    rw [all _ _ hp hq parity_matches, sub_self, abs_zero] at d
    exact abs_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right (by positivity))
  · intro eq p q _ _ h
    apply sub_eq_zero.mp
    rw [mean_difference f h, eq, zero_mul]

/-- Only the empty choice and singletons have a unique ground by fan_unique. -/
def prevalence (p : Finset ι → ℝ) := p ∅ + ∑ i : ι, p {i}

theorem prevalence_diff {p q : Finset ι → ℝ} (h : Matches p q) :
    prevalence p - prevalence q = (1 - (Fintype.card ι : ℝ)) * (p ∅ - q ∅) := by
  have s : ∑ i : ι, (p {i} - q {i}) = (Fintype.card ι : ℝ) * (q ∅ - p ∅) := by
    calc
      _ = ∑ _ : ι, (q ∅ - p ∅) := Finset.sum_congr rfl fun i _ => by
        simpa [neg_sub] using (matches_iff p q).mp h {i}
      _ = _ := by simp [nsmul_eq_mul, mul_sub]
  rw [Finset.sum_sub_distrib] at s
  unfold prevalence
  linarith

theorem prevalence_bound {p q : Finset ι → ℝ} (hp : Law p) (hq : Law q) (h : Matches p q) :
    |prevalence p - prevalence q| ≤ |1 - (Fintype.card ι : ℝ)| * (2 / 2 ^ Fintype.card ι) := by
  rw [prevalence_diff h, abs_mul]
  exact mul_le_mul_of_nonneg_left (cell_bound hp hq h) (abs_nonneg _)

theorem prevalence_sharp :
    |prevalence (ι := ι) (parity 1) - prevalence (ι := ι) (parity (-1))| =
      |1 - (Fintype.card ι : ℝ)| * (2 / 2 ^ Fintype.card ι) := by
  rw [prevalence_diff parity_matches, abs_mul]
  congr 1
  norm_num [parity, abs_of_nonneg (show 0 ≤ 2 / (2 : ℝ) ^ Fintype.card ι by positivity)]

end Marginals

namespace Reach

/-!
The underlying labelled star is fixed. Ask whether one point is strictly
prior to another by any path. A directed leaf-to-leaf path tests two
orientations at once. The threshold for recovering an entire distribution
of orders from joint queries is exactly half the number of leaves, rounded up.
-/

open Relation
open scoped Classical
noncomputable section

variable {ι : Type}

abbrev Query (ι : Type) := Option ι × Option ι

def sees (S : Finset ι) (z : Query ι) := TransGen (fan S).prior z.1 z.2

private def path (S : Finset ι) (x y : Option ι) : Prop :=
  match x, y with
  | some i, some j => i ∈ S ∧ j ∉ S
  | some i, none => i ∈ S
  | none, some j => j ∉ S
  | none, none => False

theorem sees_iff (S : Finset ι) (x y : Option ι) :
    sees S (x,y) ↔
      match x, y with
      | some i, some j => i ∈ S ∧ j ∉ S
      | some i, none => i ∈ S
      | none, some j => j ∉ S
      | none, none => False := by
  have h : ∀ a b, TransGen (fan S).prior a b → path S a b := by
    intro a b p
    induction p with
    | @single b e => cases a <;> cases b <;> simp_all [fan, orderOf, path]
    | @tail b c _ e ih =>
      cases a <;> cases b <;> cases c <;> simp_all [fan, orderOf, path]
  constructor
  · intro e
    have := h x y e
    cases x <;> cases y <;> exact this
  · rintro e
    cases x <;> cases y
    · exact False.elim e
    · exact .single e
    · exact .single e
    · exact .tail (.single (b := none) e.1) e.2

/-- Each forbidden pair has a positive direct test and a negative path test.
Summing their differences therefore gives an additive classifier on closure. -/
theorem forbidden_pair (S : Finset ι) :
    OneRoot (fan S) ↔ ∀ i j : ι, i ≠ j →
      sees S (some i, none) → sees S (some i, some j) := by
  simp only [fan_unique, Finset.card_le_one, sees_iff]
  grind

def report (Q : List (Query ι)) (S : Finset ι) := ∀ z ∈ Q, sees S z

variable [Fintype ι]

def mass (p : Finset ι → ℝ) (P : Finset ι → Prop) : ℝ :=
  ∑ S, if P S then p S else 0

def Same (r : ℕ) (p q : Finset ι → ℝ) :=
  ∀ Q : List (Query ι), Q.length ≤ r → mass p (report Q) = mass q (report Q)

private theorem split_mass (p : Finset ι → ℝ) (P A B : Finset ι → Prop) :
    mass p (fun S => (A S ∧ B S) ∧ P S) =
    mass p (fun S => A S ∧ P S) - mass p (fun S => (A S ∧ ¬ B S) ∧ P S) := by
  unfold mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases ha : A S <;> by_cases hb : B S <;> simp [ha, hb]

def agrees (L : List (ι × Bool)) (S : Finset ι) :=
  ∀ a ∈ L, (a.1 ∈ S ↔ a.2 = true)

private theorem pair_step {p q : Finset ι → ℝ} (P : Finset ι → Prop)
    (h : ∀ z, mass p (fun S => sees S z ∧ P S) = mass q (fun S => sees S z ∧ P S))
    (x y : ι × Bool) :
    mass p (fun S => ((x.1 ∈ S ↔ x.2 = true) ∧ (y.1 ∈ S ↔ y.2 = true)) ∧ P S) =
    mass q (fun S => ((x.1 ∈ S ↔ x.2 = true) ∧ (y.1 ∈ S ↔ y.2 = true)) ∧ P S) := by
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> simp
  · rw [split_mass, split_mass q]
    have first := h (none, some i)
    have both := h (some j, some i)
    simp only [sees_iff] at first both
    simpa only [not_not, and_comm] using congrArg₂ (· - ·) first both
  · simpa only [sees_iff, and_comm] using h (some j, some i)
  · simpa only [sees_iff] using h (some i, some j)
  · rw [split_mass, split_mass q]
    simpa only [sees_iff] using congrArg₂ (· - ·) (h (some i, none)) (h (some i, some j))

theorem recover_bits {p q : Finset ι → ℝ} {r : ℕ} (eq : Same r p q)
    (L : List (ι × Bool)) (Q : List (Query ι)) (size : L.length + 2 * Q.length ≤ 2*r) :
    mass p (fun S => agrees L S ∧ report Q S) =
    mass q (fun S => agrees L S ∧ report Q S) := by
  induction L using List.twoStepInduction generalizing Q with
  | nil => simpa [agrees] using eq Q (by simp at size; omega)
  | singleton x =>
    have h (z : Query ι) := eq (z :: Q) (by simp at size ⊢; omega)
    unfold report at h
    rcases x with ⟨i,_|_⟩
    · simpa [agrees, report, sees_iff] using h (none,some i)
    · simpa [agrees, report, sees_iff] using h (some i,none)
  | cons_cons x y L ih _ =>
    have h (z : Query ι) := ih (z :: Q) (by simp at size ⊢; omega)
    have step : ∀ z, mass p (fun S => sees S z ∧ (agrees L S ∧ report Q S)) =
        mass q (fun S => sees S z ∧ (agrees L S ∧ report Q S)) := by
      intro z
      simpa only [report, List.forall_mem_cons, and_left_comm] using h z
    simpa only [agrees, List.forall_mem_cons, and_assoc] using
      pair_step (fun S => agrees L S ∧ report Q S) step x y

variable [DecidableEq ι]

theorem recover_law {p q : Finset ι → ℝ} {r : ℕ} (eq : Same r p q)
    (size : Fintype.card ι ≤ 2*r) : p = q := by
  funext T
  let L := (Finset.univ : Finset ι).toList.map (fun i => (i, decide (i ∈ T)))
  have same (S : Finset ι) : agrees L S ↔ S = T := by
    simp [L, agrees, Finset.ext_iff]
  have a := recover_bits eq L [] (by simpa [L] using size)
  simpa [same, mass, report] using a

/-- Every path observation mentions at most two leaves. -/
private def support : List (Query ι) → Finset ι
  | [] => ∅
  | (none, none) :: Q => support Q
  | (some i, none) :: Q | (none, some i) :: Q => insert i (support Q)
  | (some i, some j) :: Q => insert i (insert j (support Q))

omit [Fintype ι] in
private theorem small_support (Q : List (Query ι)) :
    (support Q).card ≤ 2 * Q.length := by
  induction Q with
  | nil => simp [support]
  | cons z Q ih =>
    rcases z with ⟨_|i,_|j⟩ <;> simp only [support, List.length_cons]
    · omega
    · have := Finset.card_insert_le j (support Q)
      omega
    · have := Finset.card_insert_le i (support Q)
      omega
    · have := Finset.card_insert_le i (insert j (support Q))
      have := Finset.card_insert_le j (support Q)
      omega

omit [Fintype ι] in
private theorem stable (Q : List (Query ι)) (i : ι) (hi : i ∉ support Q) (S : Finset ι) :
    report Q (insert i S) ↔ report Q S := by
  induction Q with
  | nil => simp [report]
  | cons z Q ih =>
    have cons (T : Finset ι) : report (z :: Q) T ↔ sees T z ∧ report Q T := by
      simp only [report, List.forall_mem_cons]
    rw [cons, cons]
    rcases z with ⟨_|a,_|b⟩ <;> simp [support] at hi <;>
      simp only [sees_iff, Finset.mem_insert] <;> grind

private def toggle (i : ι) (S : Finset ι) : Finset ι :=
  if i ∈ S then S.erase i else insert i S

theorem below {p q : Finset ι → ℝ} {r : ℕ} (h : Matches p q)
    (size : 2*r < Fintype.card ι) : Same r p q := by
  intro Q hQ
  obtain ⟨i, hi⟩ : ∃ i, i ∉ support Q := by
    by_contra! hn
    have e : support Q = Finset.univ := by ext; simp [hn]
    have b := small_support Q
    rw [e, Finset.card_univ] at b
    omega
  let d := fun S => if report Q S then p S - q S else 0
  have swap (S : Finset ι) (hs : i ∉ S) : d (insert i S) = - d S := by
    have hs' := h i S hs
    simp only [d, stable Q i hi]
    split <;> linarith
  have neg (S : Finset ι) : d (toggle i S) = - d S := by
    unfold toggle
    split
    next hm =>
      have e := swap (S.erase i) (Finset.notMem_erase _ _)
      rw [Finset.insert_erase hm] at e
      linarith
    next hm => exact swap S hm
  have inv : Function.Involutive (toggle i) := by
    intro S
    by_cases e : i ∈ S <;> simp [toggle, e]
  have zero := Fintype.sum_bijective (toggle i) inv.bijective d (fun S => -d S)
    (fun S => by rw [neg, neg_neg])
  simp only [Finset.sum_neg_distrib] at zero
  have hd : mass p (report Q) - mass q (report Q) = ∑ S, d S := by
    unfold mass
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun S _ => by by_cases hs : report Q S <;> simp [d, hs]
  linarith

theorem identifies_iff [Nonempty ι] (r : ℕ) :
    (∀ p q : Finset ι → ℝ, Law p → Law q → Same r p q → p = q) ↔
      Fintype.card ι ≤ 2*r := by
  constructor
  · intro h
    by_contra! hn
    have e := congrFun (h _ _ parity_extremes.1 parity_extremes.2 (below parity_matches hn)) ∅
    norm_num [parity] at e
  · exact fun h _ _ _ _ he => recover_law he h

/-- Even learning only the fraction with one root needs the same order of
joint data as recovering the full distribution, for two or more leaves. -/
theorem identifies_unity_iff (m : 2 ≤ Fintype.card ι) (r : ℕ) :
    (∀ p q : Finset ι → ℝ, Law p → Law q → Same r p q → prevalence p = prevalence q) ↔
      Fintype.card ι ≤ 2*r := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro h
    by_contra! hn
    have e := h _ _ parity_extremes.1 parity_extremes.2 (below parity_matches hn)
    have gap := prevalence_sharp (ι := ι)
    rw [e, sub_self, abs_zero] at gap
    have neq : (1 : ℝ) - Fintype.card ι ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ Fintype.card ι by omega))
    exact (ne_of_gt (mul_pos (abs_pos.mpr neq) (by positivity))) gap.symm
  · exact fun h _ _ _ _ he => congrArg prevalence (recover_law he h)

end
end Reach

end DDF.Reality.GroundingObservations
