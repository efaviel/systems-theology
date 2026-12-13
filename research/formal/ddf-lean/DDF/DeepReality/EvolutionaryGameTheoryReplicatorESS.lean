import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Foundations.CoalitionRigidity
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp

/-!
# Evolutionarily stable strategies and discrete replicator dynamics

One matrix gives the row player's payoff. Exchanging the roles gives the other
player's payoff, so the entries of the matrix need not be symmetric. Strategies
in a two-action population are frequencies in the closed real unit interval.
-/

namespace DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS

open scoped BigOperators

noncomputable section

section Stability

variable {S : Type*} {u : S → S → ℝ} {x : S}

/-- A mutant cannot improve on the resident against a resident opponent. -/
def IsNash (u : S → S → ℝ) (x : S) : Prop :=
  ∀ y, u y x ≤ u x x

def StrictNash (u : S → S → ℝ) (x : S) : Prop :=
  ∀ y, y ≠ x → u y x < u x x

/-- Maynard Smith's two comparisons, with ties tested against the mutant. -/
def ESS (u : S → S → ℝ) (x : S) : Prop :=
  ∀ y, y ≠ x → u y x < u x x ∨ (u y x = u x x ∧ u y y < u x y)

theorem ess_implies_nash (h : ESS u x) : IsNash u x := by
  intro y
  by_cases hy : y = x
  · simp [hy]
  · exact (h y hy).elim LT.lt.le (fun ht ↦ ht.1.le)

theorem strictNash_implies_ess (h : StrictNash u x) : ESS u x :=
  fun y hy ↦ Or.inl (h y hy)

/-- Equal payoffs in both encounters supply a witness against stability. -/
theorem not_ess_of_neutral {y : S} (hy : y ≠ x)
    (hr : u y x = u x x) (hm : u y y = u x y) : ¬ ESS u x := by
  intro h
  rcases h y hy with hlt | ⟨_, hlt⟩ <;> linarith

end Stability

section Matrices

variable {ι : Type*} [Fintype ι]

def InSimplex (x : ι → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

/-- Expected payoff to a pure type against the opponent distribution. -/
def fitness (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, x j * A i j

/-- Bilinear payoff, also the population mean fitness when both arguments agree. -/
def matrixPayoff (A : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, x i * fitness A y i

end Matrices

abbrev Mix := Set.Icc (0 : ℝ) 1
abbrev BinaryMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- The first action has frequency p, the second has frequency 1 - p. -/
def weights (p : Mix) : Fin 2 → ℝ := ![(p : ℝ), 1 - (p : ℝ)]

theorem weights_inSimplex (p : Mix) : InSimplex (weights p) := by
  constructor
  · exact Fin.forall_fin_two.mpr ⟨p.2.1, sub_nonneg.mpr p.2.2⟩
  · simp [weights, Fin.sum_univ_two]

theorem exists_weights_of_inSimplex {x : Fin 2 → ℝ} (hx : InSimplex x) :
    ∃ p : Mix, weights p = x := by
  have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
  refine ⟨⟨x 0, hx.1 0, by linarith [hx.1 1]⟩, ?_⟩
  apply funext
  exact Fin.forall_fin_two.mpr ⟨rfl, by change 1 - x 0 = x 1; linarith⟩

def binaryPayoff (A : BinaryMatrix) (p q : Mix) : ℝ :=
  matrixPayoff A (weights p) (weights q)

def advantage (A : BinaryMatrix) (q : ℝ) : ℝ :=
  q * (A 0 0 - A 1 0) + (1 - q) * (A 0 1 - A 1 1)

/-- The payoff gain from changing frequency is the change times the pure-action advantage. -/
theorem payoff_sub (A : BinaryMatrix) (p q r : Mix) :
    binaryPayoff A p r - binaryPayoff A q r =
      ((p : ℝ) - q) * advantage A r := by
  simp [binaryPayoff, matrixPayoff, fitness, weights, Fin.sum_univ_two, advantage]
  ring

private theorem below_one {q : Mix} (h : q ≠ 1) : (q : ℝ) < 1 :=
  lt_of_le_of_ne q.2.2 (fun e ↦ h (Subtype.ext e))

private theorem above_zero {q : Mix} (h : q ≠ 0) : 0 < (q : ℝ) :=
  lt_of_le_of_ne q.2.1 (fun e ↦ h (Subtype.ext e.symm))

theorem first_strict {A : BinaryMatrix} (h : 0 < advantage A 1) :
    StrictNash (binaryPayoff A) 1 := by
  intro q hq
  apply sub_neg.mp
  rw [payoff_sub]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (below_one hq)) h

theorem second_strict {A : BinaryMatrix} (h : advantage A 0 < 0) :
    StrictNash (binaryPayoff A) 0 := by
  intro q hq
  apply sub_neg.mp
  rw [payoff_sub]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr (above_zero hq)) h

theorem nash_of_indifferent {A : BinaryMatrix} {p : Mix} (h : advantage A p = 0) :
    IsNash (binaryPayoff A) p := by
  intro q
  apply sub_nonpos.mp
  rw [payoff_sub, h, mul_zero]

theorem interior_nash_indifferent {A : BinaryMatrix} {p : Mix}
    (hp₀ : p ≠ 0) (hp₁ : p ≠ 1) (h : IsNash (binaryPayoff A) p) :
    advantage A p = 0 := by
  have h₀ := sub_nonpos.mpr (h 0)
  have h₁ := sub_nonpos.mpr (h 1)
  rw [payoff_sub] at h₀ h₁
  rcases lt_trichotomy (advantage A p) 0 with hn | hz | hp
  · exact False.elim (h₀.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr (above_zero hp₀)) hn))
  · exact hz
  · exact False.elim (h₁.not_gt (mul_pos (sub_pos.mpr (below_one hp₁)) hp))

/-- A strict second vertex rules out every interior ESS. At an interior Nash
point the second action ties against the resident and wins against itself. -/
theorem ess_endpoint_of_second_strict {A : BinaryMatrix} {p : Mix}
    (hsecond : StrictNash (binaryPayoff A) 0) (he : ESS (binaryPayoff A) p) :
    p = 1 ∨ p = 0 := by
  by_contra! hp
  have hi := interior_nash_indifferent hp.2 hp.1 (ess_implies_nash he)
  have tie := payoff_sub A 0 p p
  rw [hi, mul_zero] at tie
  rcases he 0 (Ne.symm hp.2) with h | ⟨_, h⟩
  · linarith
  · exact (hsecond p hp.2).not_gt h

/-! ## Hawk and Dove -/

/-- Hawk against Hawk splits the net value. Dove against Dove splits the resource. -/
def hawkDove (v c : ℝ) : BinaryMatrix := !![(v - c) / 2, v; 0, v / 2]

def hawkMix (v c : ℝ) (hv : 0 < v) (hvc : v < c) : Mix :=
  ⟨v / c, (div_pos hv (hv.trans hvc)).le, ((div_lt_one (hv.trans hvc)).mpr hvc).le⟩

theorem hawkMix_interior {v c : ℝ} (hv : 0 < v) (hvc : v < c) :
    0 < (hawkMix v c hv hvc : ℝ) ∧ (hawkMix v c hv hvc : ℝ) < 1 :=
  ⟨div_pos hv (hv.trans hvc), (div_lt_one (hv.trans hvc)).mpr hvc⟩

theorem hawk_advantage (v c q : ℝ) : advantage (hawkDove v c) q = (v - c * q) / 2 := by
  simp [advantage, hawkDove]
  ring

/-- Against a mutant population, the resident's advantage is an exact square. -/
theorem hawk_mutant_gap {v c : ℝ} (hv : 0 < v) (hvc : v < c) (q : Mix) :
    binaryPayoff (hawkDove v c) (hawkMix v c hv hvc) q - binaryPayoff (hawkDove v c) q q =
      c / 2 * ((hawkMix v c hv hvc : ℝ) - q) ^ 2 := by
  rw [payoff_sub, hawk_advantage]
  change (v / c - _) * _ = c / 2 * (v / c - _) ^ 2
  field_simp [(hv.trans hvc).ne']

theorem hawkDove_ess_iff {v c : ℝ} (hv : 0 < v) (hvc : v < c) (p : Mix) :
    ESS (binaryPayoff (hawkDove v c)) p ↔ p = hawkMix v c hv hvc := by
  let s := hawkMix v c hv hvc
  have beats (q : Mix) (hq : q ≠ s) :
      binaryPayoff (hawkDove v c) q q < binaryPayoff (hawkDove v c) s q := by
    apply sub_pos.mp
    rw [hawk_mutant_gap hv hvc]
    have hn : (s : ℝ) - q ≠ 0 := sub_ne_zero.mpr (fun e ↦ hq (Subtype.ext e.symm))
    exact mul_pos (half_pos (hv.trans hvc)) (sq_pos_of_ne_zero hn)
  constructor
  · intro he
    by_contra hp
    exact (ess_implies_nash he s).not_gt (beats p hp)
  · rintro rfl q hq
    refine Or.inr ⟨sub_eq_zero.mp ?_, beats q hq⟩
    rw [payoff_sub, hawk_advantage]
    change (_ - _) * ((v - c * (v / c)) / 2) = 0
    field_simp [(hv.trans hvc).ne']
    ring

/-! ## Stag Hunt -/

/-- Entries are the focal hunter's payoffs, in the order Stag, Hare for both roles. -/
def stagHunt (ss sh hs hh : ℝ) : BinaryMatrix := !![ss, sh; hs, hh]

/-- In a coordination game a rare mutant loses against its opposite pure convention. -/
theorem stagHunt_strict {ss sh hs hh : ℝ} (hs₁ : hs < ss) (hh₀ : sh < hh) :
    StrictNash (binaryPayoff (stagHunt ss sh hs hh)) 1 ∧
    StrictNash (binaryPayoff (stagHunt ss sh hs hh)) 0 := by
  constructor
  · apply first_strict
    simpa [advantage, stagHunt] using sub_pos.mpr hs₁
  · apply second_strict
    simpa [advantage, stagHunt] using sub_neg.mpr hh₀

theorem stagHunt_ess_iff {ss sh hs hh : ℝ} (hs₁ : hs < ss) (hh₀ : sh < hh) (p : Mix) :
    ESS (binaryPayoff (stagHunt ss sh hs hh)) p ↔ p = 1 ∨ p = 0 := by
  obtain ⟨hstag, hhare⟩ := stagHunt_strict hs₁ hh₀
  constructor
  · exact ess_endpoint_of_second_strict hhare
  · rintro (rfl | rfl)
    · exact strictNash_implies_ess hstag
    · exact strictNash_implies_ess hhare

/-- The interior indifference point witnesses a symmetric Nash equilibrium that fails ESS. -/
theorem stagHunt_mixed_nash_not_ess {ss sh hs hh : ℝ} (hs₁ : hs < ss) (hh₀ : sh < hh) :
    ∃ p : Mix, (p : ℝ) = (hh - sh) / ((hh - sh) + (ss - hs)) ∧
      IsNash (binaryPayoff (stagHunt ss sh hs hh)) p ∧
      ¬ ESS (binaryPayoff (stagHunt ss sh hs hh)) p := by
  have hd : 0 < (hh - sh) + (ss - hs) := by linarith
  have hl := div_pos (sub_pos.mpr hh₀) hd
  have hu : (hh - sh) / ((hh - sh) + (ss - hs)) < 1 := (div_lt_one hd).mpr (by linarith)
  let p : Mix := ⟨_, hl.le, hu.le⟩
  refine ⟨p, rfl, nash_of_indifferent ?_, ?_⟩
  · simp [advantage, stagHunt, p]
    field_simp [hd.ne']
    ring
  · rw [stagHunt_ess_iff hs₁ hh₀]
    rintro (h | h)
    · exact hu.ne (congrArg Subtype.val h)
    · exact hl.ne' (congrArg Subtype.val h)

/-! ## The Prisoner's Dilemma -/

structure Dilemma where
  T : ℝ
  R : ℝ
  P : ℝ
  S : ℝ
  temptation : R < T
  reward : P < R
  punishment : S < P

namespace Dilemma

variable (g : Dilemma)

/-- Canonical view of this stage game as a shared `CoalitionRigidity.Dilemma ℝ`. -/
def toShared : DDF.Foundations.CoalitionRigidity.Dilemma ℝ :=
  ⟨g.T, g.R, g.P, g.S, g.temptation, g.reward, g.punishment⟩

/-- First action Cooperate, second action Defect. -/
def oneShot : BinaryMatrix :=
  !![g.toShared.payoff .cooperate .cooperate, g.toShared.payoff .cooperate .defect;
     g.toShared.payoff .defect .cooperate, g.toShared.payoff .defect .defect]

theorem defection_dominates :
    DDF.Foundations.AgencyChoiceAndIncentives.StrictDominance (binaryPayoff g.oneShot) 0 := by
  intro r q hq
  apply sub_pos.mp
  rw [payoff_sub]
  have hC : g.toShared.payoff .cooperate .cooperate - g.toShared.payoff .defect .cooperate < 0 :=
    sub_neg.mpr (g.toShared.defect_strictly_dominates .cooperate)
  have hD : g.toShared.payoff .cooperate .defect - g.toShared.payoff .defect .defect < 0 :=
    sub_neg.mpr (g.toShared.defect_strictly_dominates .defect)
  have hgap : advantage g.oneShot r < 0 := by
    change (r : ℝ) *
        (g.toShared.payoff .cooperate .cooperate - g.toShared.payoff .defect .cooperate) +
      (1 - (r : ℝ)) *
        (g.toShared.payoff .cooperate .defect - g.toShared.payoff .defect .defect) < 0
    by_cases hr : r = 1
    · subst r
      simpa using hC
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos r.2.1 hC.le)
        (mul_neg_of_pos_of_neg (sub_pos.mpr (below_one hr)) hD)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (above_zero hq)) hgap

theorem oneShot_ess_iff (p : Mix) : ESS (binaryPayoff g.oneShot) p ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    exact (ess_implies_nash h 0).not_gt (g.defection_dominates p p hp)
  · rintro rfl
    exact strictNash_implies_ess (g.defection_dominates 0)

end Dilemma

/-! ## Repeated play with a continuation probability -/

/-- Boolean moves encode cooperation by true. A rule acts first on no history,
then sees the opponent's preceding move. -/
inductive Rule
  | titForTat | alwaysDefect | alwaysCooperate
  deriving DecidableEq

namespace Rule

instance : Fintype Rule where
  elems := {titForTat, alwaysDefect, alwaysCooperate}
  complete r := by cases r <;> simp

def play : Rule → Option Bool → Bool
  | titForTat, last => last.getD true
  | alwaysDefect, _ => false
  | alwaysCooperate, _ => true

def encounter (s t : Rule) : ℕ → Bool × Bool
  | 0 => (s.play none, t.play none)
  | n + 1 =>
    let last := encounter s t n
    (s.play (some last.2), t.play (some last.1))

/-- In these nine pairings, the second round already gives the persistent outcome. -/
theorem encounter_succ (s t : Rule) (n : ℕ) : encounter s t (n + 1) = encounter s t 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (s.play (some (encounter s t (n + 1)).2),
      t.play (some (encounter s t (n + 1)).1)) = _
    rw [ih]
    cases s <;> cases t <;> rfl

end Rule

namespace Dilemma

open Rule

variable (g : Dilemma)

private def actionOfBool : Bool → DDF.Foundations.CoalitionRigidity.StageAction
  | true => .cooperate
  | false => .defect

def stage (p : Bool × Bool) : ℝ :=
  g.toShared.payoff (actionOfBool p.1) (actionOfBool p.2)

/-- Normalized discounted payoff, in units of a single round. -/
def repeated (δ : ℝ) (s t : Rule) : ℝ :=
  (1 - δ) * g.stage (encounter s t 0) + δ * g.stage (encounter s t 1)

/-- The closed form sums the actual geometric sequence of round payoffs. -/
theorem repeated_hasSum {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1) (s t : Rule) :
    HasSum (fun n : ℕ ↦ (1 - δ) * δ ^ n * g.stage (encounter s t n))
      (g.repeated δ s t) := by
  rw [← hasSum_nat_add_iff' 1]
  have hg := (hasSum_geometric_of_lt_one hδ hδ₁).mul_right
    ((1 - δ) * δ * g.stage (encounter s t 1))
  have hne := (sub_pos.mpr hδ₁).ne'
  convert hg using 1
  · funext n
    rw [encounter_succ, pow_succ]
    ring
  · simp [repeated]
    field_simp [hne]

/-- The two available rules are Tit-for-Tat and Always Defect, in that order. -/
def tftDefect (δ : ℝ) : BinaryMatrix :=
  !![g.repeated δ titForTat titForTat, g.repeated δ titForTat alwaysDefect;
     g.repeated δ alwaysDefect titForTat, g.repeated δ alwaysDefect alwaysDefect]

theorem tftDefect_entries (δ : ℝ) : g.tftDefect δ =
    !![g.R, (1 - δ) * g.S + δ * g.P; (1 - δ) * g.T + δ * g.P, g.P] := by
  have h (a : ℝ) : (1 - δ) * a + δ * a = a := by ring
  simp [tftDefect, repeated, encounter, play, stage, actionOfBool, toShared, h]

private theorem mix_zero_ne_one : (0 : Mix) ≠ 1 :=
  fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)

theorem tft_strict_iff {δ : ℝ} :
    StrictNash (binaryPayoff (g.tftDefect δ)) 1 ↔ (g.T - g.R) / (g.T - g.P) < δ := by
  have hPT : g.P < g.T := g.toShared.hPT
  rw [g.tftDefect_entries, div_lt_iff₀ (sub_pos.mpr hPT)]
  constructor
  · intro h
    have hb := h 0 mix_zero_ne_one
    simp [binaryPayoff, matrixPayoff, fitness, weights, Fin.sum_univ_two] at hb
    linarith
  · intro h
    apply first_strict
    simp [advantage]
    linarith

/-- Among all mixtures of these two rules the threshold is exact. At equality,
Always Defect ties against the resident and wins the mutant comparison. -/
theorem tft_ess_iff {δ : ℝ} (hδ₁ : δ < 1) :
    ESS (binaryPayoff (g.tftDefect δ)) 1 ↔ (g.T - g.R) / (g.T - g.P) < δ := by
  constructor
  · intro h
    have hPT : g.P < g.T := g.toShared.hPT
    rw [div_lt_iff₀ (sub_pos.mpr hPT)]
    obtain h | ⟨_, h⟩ := h 0 mix_zero_ne_one
    all_goals
      rw [g.tftDefect_entries] at h
      simp [binaryPayoff, matrixPayoff, fitness, weights, Fin.sum_univ_two] at h
    · linarith
    · linarith [mul_pos (sub_pos.mpr hδ₁) (sub_pos.mpr g.punishment)]
  · exact fun h ↦ strictNash_implies_ess ((g.tft_strict_iff).mpr h)

/-- All ESSs among mixtures of the two repeated-game rules, including the threshold case. -/
theorem tftDefect_ess_iff {δ : ℝ} (hδ₁ : δ < 1) (p : Mix) :
    ESS (binaryPayoff (g.tftDefect δ)) p ↔
      p = 0 ∨ (p = 1 ∧ (g.T - g.R) / (g.T - g.P) < δ) := by
  have hd : StrictNash (binaryPayoff (g.tftDefect δ)) 0 := by
    apply second_strict
    rw [g.tftDefect_entries]
    simp [advantage]
    linarith [mul_pos (sub_pos.mpr hδ₁) (sub_pos.mpr g.punishment)]
  constructor
  · intro he
    rcases ess_endpoint_of_second_strict hd he with rfl | hp
    · exact Or.inr ⟨rfl, (g.tft_ess_iff hδ₁).mp he⟩
    · exact Or.inl hp
  · rintro (rfl | ⟨rfl, h⟩)
    · exact strictNash_implies_ess hd
    · exact (g.tft_ess_iff hδ₁).mpr h

/-- A third distinct strategy, Always Cooperate, ties in all four encounters. -/
theorem tft_not_ess_with_cooperator (δ : ℝ) : ¬ ESS (g.repeated δ) titForTat :=
  not_ess_of_neutral (y := alwaysCooperate) (by decide) rfl rfl

end Dilemma

section PureStrategies

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pureStrategy (i : ι) : {x : ι → ℝ // InSimplex x} :=
  ⟨fun j ↦ if j = i then 1 else 0, fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

def mixedPayoff (A : Matrix ι ι ℝ) (x y : {x : ι → ℝ // InSimplex x}) : ℝ :=
  matrixPayoff A x.val y.val

@[simp] theorem pure_payoff (A : Matrix ι ι ℝ) (i j : ι) :
    mixedPayoff A (pureStrategy i) (pureStrategy j) = A i j := by
  classical
  simp [mixedPayoff, matrixPayoff, fitness, pureStrategy, ite_mul]

/-- The neutral cooperator also defeats the ESS claim in the full three-rule simplex. -/
theorem tft_not_mixed_ess_with_cooperator (g : Dilemma) (δ : ℝ) :
    ¬ ESS (mixedPayoff (g.repeated δ)) (pureStrategy Rule.titForTat) := by
  let A : Matrix Rule Rule ℝ := g.repeated δ
  apply not_ess_of_neutral (u := mixedPayoff A) (y := pureStrategy Rule.alwaysCooperate)
  · intro h
    have hv := congrArg (fun x : {x : Rule → ℝ // InSimplex x} ↦ x.val Rule.titForTat) h
    norm_num [pureStrategy] at hv
  · exact (pure_payoff A .alwaysCooperate .titForTat).trans
      (pure_payoff A .titForTat .titForTat).symm
  · exact (pure_payoff A .alwaysCooperate .alwaysCooperate).trans
      (pure_payoff A .titForTat .alwaysCooperate).symm

end PureStrategies

/-! ## Discrete replicator dynamics -/

section Replicator

variable {ι : Type*} [Fintype ι]

/-- Each type is reweighted by its fitness relative to population mean fitness. -/
def replicator (A : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i * fitness A x i / matrixPayoff A x x

/-- Nonnegative fitness on occupied types and a positive mean suffice for one step. -/
theorem replicator_inSimplex {A : Matrix ι ι ℝ} {x : ι → ℝ} (hx : InSimplex x)
    (hfit : ∀ i, 0 < x i → 0 ≤ fitness A x i) (hmean : 0 < matrixPayoff A x x) :
    InSimplex (replicator A x) := by
  constructor
  · intro i
    by_cases hi : x i = 0
    · simp [replicator, hi]
    · exact div_nonneg (mul_nonneg (hx.1 i) (hfit i (lt_of_le_of_ne (hx.1 i) (Ne.symm hi))))
        hmean.le
  · simp only [replicator, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hmean.ne'

private theorem weighted_pos {x f : ι → ℝ} (hx : InSimplex x) (hf : ∀ i, 0 < f i) :
    0 < ∑ i, x i * f i := by
  have occupied : ∃ i, 0 < x i := by
    by_contra! hn
    have hz (i : ι) := le_antisymm (hn i) (hx.1 i)
    simpa [hz] using hx.2
  obtain ⟨i, hi⟩ := occupied
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hx.1 j) (hf j).le)
    ⟨i, Finset.mem_univ i, mul_pos hi (hf i)⟩

theorem replicator_iterate_inSimplex {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 < A i j)
    {x : ι → ℝ} (hx : InSimplex x) (n : ℕ) : InSimplex ((replicator A)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hf (i : ι) : 0 < fitness A ((replicator A)^[n] x) i := weighted_pos ih (hA i)
    exact replicator_inSimplex ih (fun i _ ↦ (hf i).le) (weighted_pos ih hf)

/-- At positive mean fitness, stationarity is exactly equal fitness on the support. -/
theorem replicator_fixed_iff {A : Matrix ι ι ℝ} {x : ι → ℝ} (hm : 0 < matrixPayoff A x x) :
    replicator A x = x ↔ ∀ i, x i ≠ 0 → fitness A x i = matrixPayoff A x x := by
  constructor
  · intro h i hi
    have he := (div_eq_iff hm.ne').mp (congrFun h i : replicator A x i = x i)
    exact mul_left_cancel₀ hi he
  · intro h
    funext i
    by_cases hi : x i = 0
    · simp [replicator, hi]
    · exact (div_eq_iff hm.ne').mpr (by rw [h i hi])

/-- Every symmetric Nash population of positive mean fitness is stationary.
Pure deviations bound each fitness by the mean. Their weighted shortfalls sum to zero. -/
theorem nash_replicator_fixed {A : Matrix ι ι ℝ} {x : {x : ι → ℝ // InSimplex x}}
    (hn : IsNash (mixedPayoff A) x) (hm : 0 < matrixPayoff A x.val x.val) :
    replicator A x.val = x.val := by
  classical
  let m := matrixPayoff A x.val x.val
  have bound (i : ι) : fitness A x.val i ≤ m := by
    simpa [mixedPayoff, matrixPayoff, pureStrategy, ite_mul, m] using hn (pureStrategy i)
  have nonneg (i : ι) : 0 ≤ x.val i * (m - fitness A x.val i) :=
    mul_nonneg (x.property.1 i) (sub_nonneg.mpr (bound i))
  have hsum : ∑ i, x.val i * (m - fitness A x.val i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, x.property.2, one_mul]
    exact sub_self m
  apply (replicator_fixed_iff hm).mpr
  intro i hi
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ nonneg j)).mp hsum i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi)).symm

/-- With zero mean fitness, division in the field sends every coordinate to zero. -/
theorem zero_payoff_loses_mass (p : Mix) :
    InSimplex (weights p) ∧ ¬ InSimplex (replicator (0 : BinaryMatrix) (weights p)) := by
  refine ⟨weights_inSimplex p, fun h ↦ ?_⟩
  simpa [replicator, fitness, matrixPayoff] using h.2

end Replicator

end

end DDF.DeepReality.EvolutionaryGameTheoryReplicatorESS


