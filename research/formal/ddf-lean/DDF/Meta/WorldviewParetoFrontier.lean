import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.WorldviewComparisonEngine
import DDF.Foundations.ResourceAllocationAndFairness
import Mathlib.Tactic.Linarith

/-!
# Rational scores and the Pareto frontier

Every criterion is oriented so that a larger score is preferable. A finite criterion
type can carry descriptive names or be `Fin k`. Accounts need only form a finite type
for the existence theorem. Maximization includes ties.

The six-criterion example gives an illustrative score table and solves for all its
winning weights. Its numbers are inputs to the comparison. Registered accounts can
also be scored on their forecasts. The threshold count describes a realized record.
The Brier criterion compares normalized reports under a common outcome law, and its
parsimony column counts the primitive requirements of an ontology.
-/

namespace DDF.Meta.WorldviewParetoFrontier

open DDF.Foundations.ResourceAllocationAndFairness (weightedTotal weightedTotal_add_mass Pipeline)
open DDF.Reality.WorldviewComparisonEngine (EvidenceRegister WorldviewAccount)
open scoped BigOperators

/-- Rows are accounts, columns are criteria, and all entries are rational. -/
structure WorldviewEval (Account Criterion : Type*) where
  score : Account → Criterion → ℚ

variable {A I : Type*}

def PositiveWeights (w : I → ℚ) : Prop := ∀ i, 0 < w i

namespace WorldviewEval

variable (E : WorldviewEval A I)

/-- The first account weakly improves every coordinate and strictly improves one. -/
def StrictlyDominates (a b : A) : Prop :=
  (∀ i, E.score b i ≤ E.score a i) ∧ ∃ j, E.score b j < E.score a j

def IsParetoOptimal (a : A) : Prop := ∀ b, ¬ E.StrictlyDominates b a

variable [Fintype I]

def total (w : I → ℚ) (a : A) : ℚ := weightedTotal Finset.univ w (E.score a)

def Maximizes (w : I → ℚ) (a : A) : Prop := ∀ b, E.total w b ≤ E.total w a

def UniquelyMaximizes (w : I → ℚ) (a : A) : Prop :=
  ∀ b, b ≠ a → E.total w b < E.total w a

/-- Strict positivity keeps a strict gain in even one coordinate visible in the sum. -/
theorem total_lt_of_strictlyDominates {a b : A} {w : I → ℚ}
    (hw : PositiveWeights w) (h : E.StrictlyDominates a b) : E.total w b < E.total w a := by
  obtain ⟨hle, j, hj⟩ := h
  exact Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj (hw j)⟩

theorem dominated_never_maximizes {a b : A} (h : E.StrictlyDominates a b) :
    ∀ w, PositiveWeights w → ¬ E.Maximizes w b :=
  fun _ hw hmax ↦ (E.total_lt_of_strictlyDominates hw h).not_ge (hmax a)

theorem isParetoOptimal_of_maximizes {w : I → ℚ} {a : A}
    (hw : PositiveWeights w) (hmax : E.Maximizes w a) : E.IsParetoOptimal a :=
  fun _ h ↦ E.dominated_never_maximizes h w hw hmax

/-- Unanimity over positive rational weights characterizes pairwise strict dominance.
If a coordinate goes against the unanimous verdict, increasing just its weight by
the aggregate lead divided by the coordinate deficit produces an exact tie. -/
theorem strictlyDominates_iff_forall_total_lt (a b : A) :
    E.StrictlyDominates a b ↔ ∀ w, PositiveWeights w → E.total w b < E.total w a := by
  refine ⟨fun h _ hw ↦ E.total_lt_of_strictlyDominates hw h, fun hall ↦ ?_⟩
  classical
  let ones : I → ℚ := fun _ ↦ 1
  have lead := hall ones (fun _ ↦ one_pos)
  have hle (j : I) : E.score b j ≤ E.score a j := by
    by_contra! hj
    let gap := E.total ones a - E.total ones b
    let deficit := E.score b j - E.score a j
    have hg : 0 < gap := sub_pos.mpr lead
    have hd : 0 < deficit := sub_pos.mpr hj
    let t := gap / deficit
    have ht : 0 < t := div_pos hg hd
    let extra (i : I) : ℚ := if i = j then t else 0
    have positive : PositiveWeights (ones + extra) := by
      intro i
      by_cases hi : i = j <;> simp [ones, extra, hi, ht.le, add_pos_of_pos_of_nonneg]
    have shifted (c : A) : E.total (ones + extra) c = E.total ones c + t * E.score c j := by
      simp only [total, weightedTotal_add_mass]
      congr 1
      simp [weightedTotal, extra, ite_mul]
    have verdict := hall (ones + extra) positive
    rw [shifted, shifted] at verdict
    have cancel : t * deficit = gap := div_mul_cancel₀ _ hd.ne'
    dsimp only [deficit, gap] at cancel
    rw [mul_sub] at cancel
    linarith
  refine ⟨hle, ?_⟩
  by_contra! hrev
  have equal : E.score a = E.score b := funext fun i ↦ le_antisymm (hrev i) (hle i)
  exact lead.ne (by simp [total, equal])

theorem maximizes_of_uniquelyMaximizes {w : I → ℚ} {a : A}
    (h : E.UniquelyMaximizes w a) : E.Maximizes w a := by
  intro b
  rcases eq_or_ne b a with rfl | hb
  · exact le_rfl
  · exact (h b hb).le

/-- Each account in a finite pool has a frontier account at least as good in every
coordinate. Maximize on its upper set, which contains the starting account. -/
theorem exists_pareto_above [Fintype A] (a : A) :
    ∃ b, (∀ i, E.score a i ≤ E.score b i) ∧ E.IsParetoOptimal b := by
  classical
  let upper := Finset.univ.filter fun b ↦ ∀ i, E.score a i ≤ E.score b i
  have mem_upper (b : A) : b ∈ upper ↔ ∀ i, E.score a i ≤ E.score b i := by simp [upper]
  have ha : a ∈ upper := (mem_upper a).2 fun _ ↦ le_rfl
  obtain ⟨b, hb, hmax⟩ := upper.exists_max_image (E.total (fun _ ↦ 1)) ⟨a, ha⟩
  refine ⟨b, (mem_upper b).1 hb, fun c hc ↦ ?_⟩
  have hcu := (mem_upper c).2 fun i ↦ ((mem_upper b).1 hb i).trans (hc.1 i)
  exact (E.total_lt_of_strictlyDominates (w := fun _ ↦ 1) (fun _ ↦ one_pos) hc).not_ge
    (hmax c hcu)

/-- Winning regions are closed under addition of weight vectors. -/
theorem maximizes_add {u v : I → ℚ} {a : A}
    (hu : E.Maximizes u a) (hv : E.Maximizes v a) : E.Maximizes (u + v) a := by
  intro b
  simpa only [total, weightedTotal_add_mass] using add_le_add (hu b) (hv b)

/-- Positive rescaling preserves the entire set of maximizers, including ties. -/
theorem maximizes_scale_iff (w : I → ℚ) (a : A) {t : ℚ} (ht : 0 < t) :
    E.Maximizes (fun i ↦ t * w i) a ↔ E.Maximizes w a := by
  have scale (b : A) : E.total (fun i ↦ t * w i) b = t * E.total w b := by
    simp only [total, weightedTotal, Finset.mul_sum, mul_assoc]
  simp only [Maximizes, scale, mul_le_mul_iff_right₀ ht]

end WorldviewEval

/-- The column order used for all six-entry profiles below. -/
inductive Criterion
  | parsimony | explanatoryScope | internalConsistency
  | moralFloorFidelity | redressCompleteness | historicalEvidenceFit
  deriving DecidableEq

open Criterion

instance : Fintype Criterion where
  elems := {parsimony, explanatoryScope, internalConsistency,
    moralFloorFidelity, redressCompleteness, historicalEvidenceFit}
  complete i := by cases i <;> simp

def profile (p s c m r h : ℚ) : Criterion → ℚ
  | .parsimony => p
  | .explanatoryScope => s
  | .internalConsistency => c
  | .moralFloorFidelity => m
  | .redressCompleteness => r
  | .historicalEvidenceFit => h

section RegisteredAccounts

variable {Domain Source Outcome Commitment Test : Type*} [DecidableEq Source]
variable {R : EvidenceRegister Domain Source Outcome}
local notation "Account" => WorldviewAccount Commitment Test R

/-- Observations whose recorded outcome meets a common likelihood threshold. The
register determines the evidence set, including the required adverse observations. -/
noncomputable def fittedSources (q : Set.Icc (0 : ℝ) 1) (a : Account) : Finset Source := by
  classical
  exact R.sources.filter fun e ↦ q.val ≤ (a.likelihood e).val

/-- Parsimony counts commitments negatively and scope counts covered domains.
Consistency and moral fidelity use supplied rational rubrics. Redress counts the
unmet entitlement negatively, and historical fit counts threshold-clearing observations. -/
noncomputable def registeredEval (q : Set.Icc (0 : ℝ) 1)
    (consistency moral : Account → ℚ) (repair : Account → Pipeline ℚ) :
    WorldviewEval Account Criterion where
  score a := profile (-(a.ontology.card : ℚ)) a.coverage.card (consistency a) (moral a)
    (-(repair a).totalGap) (fittedSources q a).card

/-- A strict reduction in commitments excludes the larger ontology from winning when
the other rubrics are weakly improved and each registered likelihood is preserved or raised. -/
theorem smaller_ontology_excludes (q : Set.Icc (0 : ℝ) 1) (consistency moral : Account → ℚ)
    (repair : Account → Pipeline ℚ) {a b : Account}
    (ho : a.ontology ⊂ b.ontology) (hs : b.coverage ⊆ a.coverage)
    (hc : consistency b ≤ consistency a) (hm : moral b ≤ moral a)
    (hr : (repair a).totalGap ≤ (repair b).totalGap)
    (hf : ∀ e ∈ R.sources, (b.likelihood e).val ≤ (a.likelihood e).val) :
    ∀ w, PositiveWeights w → ¬ (registeredEval q consistency moral repair).Maximizes w b := by
  classical
  have fit : fittedSources q b ⊆ fittedSources q a := by
    intro e he
    obtain ⟨he', hb⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he', hb.trans (hf e he')⟩
  have pars : -(b.ontology.card : ℚ) < -(a.ontology.card : ℚ) := by
    exact neg_lt_neg (by exact_mod_cast Finset.card_lt_card ho)
  apply WorldviewEval.dominated_never_maximizes (a := a)
  refine ⟨fun i ↦ ?_, parsimony, pars⟩
  cases i with
  | parsimony => exact pars.le
  | explanatoryScope =>
    change (b.coverage.card : ℚ) ≤ a.coverage.card
    exact_mod_cast Finset.card_le_card hs
  | internalConsistency => exact hc
  | moralFloorFidelity => exact hm
  | redressCompleteness => exact neg_le_neg hr
  | historicalEvidenceFit =>
    change ((fittedSources q b).card : ℚ) ≤ (fittedSources q a).card
    exact_mod_cast Finset.card_le_card fit

end RegisteredAccounts

/-- A probability law on all possible outcomes, on the rational scale of the score table. -/
@[ext] structure ForecastLaw (Outcome : Type*) [Fintype Outcome] where
  mass : Outcome → ℚ
  nonneg : ∀ o, 0 ≤ mass o
  total : ∑ o, mass o = 1

namespace ForecastLaw

variable {O : Type*} [Fintype O]

/-- Negative squared distance from the reported vector to the observed outcome vector,
expanded using the fact that the latter has a single unit entry. -/
def brierScore (q : ForecastLaw O) (o : O) : ℚ :=
  2 * q.mass o - (∑ k, q.mass k ^ 2) - 1

def expectedBrier (p q : ForecastLaw O) : ℚ := ∑ o, p.mass o * q.brierScore o

/-- Taking the reference law to be the recorded outcome gives the realized score. -/
def pointMass [DecidableEq O] (o : O) : ForecastLaw O where
  mass k := if k = o then 1 else 0
  nonneg k := by split <;> norm_num
  total := by simp

theorem expectedBrier_pointMass [DecidableEq O] (o : O) (q : ForecastLaw O) :
    (pointMass o).expectedBrier q = q.brierScore o := by
  simp [expectedBrier, pointMass, ite_mul]

private theorem expectedBrier_eq (p q : ForecastLaw O) :
    p.expectedBrier q = (∑ o, (2 * p.mass o * q.mass o - q.mass o ^ 2)) - 1 := by
  simp only [expectedBrier, brierScore, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    mul_one, p.total, one_mul, mul_assoc, mul_left_comm]

/-- The expected score forfeited by reporting another law is its squared distance
from the truth, including coordinates of zero true probability. -/
theorem brier_regret (p q : ForecastLaw O) :
    p.expectedBrier p - p.expectedBrier q = ∑ o, (q.mass o - p.mass o) ^ 2 := by
  rw [expectedBrier_eq, expectedBrier_eq, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem expectedBrier_le (p q : ForecastLaw O) : p.expectedBrier q ≤ p.expectedBrier p :=
  sub_nonneg.mp ((brier_regret p q) ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem brier_strictlyProper {p q : ForecastLaw O} (hne : q ≠ p) :
    p.expectedBrier q < p.expectedBrier p := by
  have diff : ∃ o, q.mass o ≠ p.mass o := by
    by_contra! h
    exact hne (ForecastLaw.ext (funext h))
  obtain ⟨o, ho⟩ := diff
  rw [← sub_pos, brier_regret]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨o, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr ho)⟩

end ForecastLaw

section Ontology

variable {Commitment Atom : Type*} [DecidableEq Atom]
variable (expand : Commitment → Finset Atom)

/-- In a fixed primitive vocabulary each commitment requires a conjunction of atoms.
A model specifies the atoms that hold. -/
def ModelsOntology (s : Finset Commitment) (world : Set Atom) : Prop :=
  ∀ c ∈ s, ∀ k ∈ expand c, k ∈ world

def EquivalentOntologies (s t : Finset Commitment) : Prop :=
  ∀ world, ModelsOntology expand s world ↔ ModelsOntology expand t world

/-- Each primitive requirement counts once, including when several commitments share it. -/
def ontologyComplexity (s : Finset Commitment) : ℕ := (s.biUnion expand).card

private theorem modelsOntology_iff (s : Finset Commitment) (world : Set Atom) :
    ModelsOntology expand s world ↔ (↑(s.biUnion expand) : Set Atom) ⊆ world := by
  constructor
  · intro h k hk
    obtain ⟨c, hc, hck⟩ := Finset.mem_biUnion.mp hk
    exact h c hc k hck
  · intro h c hc k hck
    exact h (Finset.mem_biUnion.mpr ⟨c, hc, hck⟩)

/-- The model containing exactly the required atoms distinguishes any two different
primitive requirements. Thus equality of model classes characterizes repackaging. -/
theorem equivalentOntologies_iff (s t : Finset Commitment) :
    EquivalentOntologies expand s t ↔ s.biUnion expand = t.biUnion expand := by
  simp only [EquivalentOntologies, modelsOntology_iff]
  constructor
  · intro h
    exact Finset.coe_injective (Set.Subset.antisymm ((h _).mpr (by rfl)) ((h _).mp (by rfl)))
  · rintro h world
    rw [h]

theorem complexity_le_iff_of_equivalent {a a' b b' : Finset Commitment}
    (ha : EquivalentOntologies expand a a') (hb : EquivalentOntologies expand b b') :
    ontologyComplexity expand a ≤ ontologyComplexity expand b ↔
      ontologyComplexity expand a' ≤ ontologyComplexity expand b' := by
  simp only [ontologyComplexity, (equivalentOntologies_iff expand ..).mp ha,
    (equivalentOntologies_iff expand ..).mp hb]

end Ontology

section RegisteredBrier

variable {Domain Source Outcome Commitment Test Atom : Type*}

/-- A rational normalized report must agree with the underlying real forecast on
every outcome of every scored source, including sources required by the register. -/
structure BrierAccount (Commitment Test : Type*) (R : EvidenceRegister Domain Source Outcome)
    [Fintype Outcome] [DecidableEq Source] extends WorldviewAccount Commitment Test R where
  report : Source → ForecastLaw Outcome
  agrees : ∀ e ∈ R.sources, ∀ o, ((report e).mass o : ℝ) = (forecast e o).val

variable [DecidableEq Source] [Fintype Outcome] {R : EvidenceRegister Domain Source Outcome}
local notation "Account" => WorldviewAccount Commitment Test R
local notation "Row" => BrierAccount Commitment Test R

variable [DecidableEq Atom]

/-- The same source laws and primitive vocabulary apply to every rival. Using
`ForecastLaw.pointMass (R.observed e)` at each source scores the observed record.
Using its generating laws gives the expected score without requiring independent sources. -/
def registeredBrierEval (expand : Commitment → Finset Atom) (truth : Source → ForecastLaw Outcome)
    (consistency moral : Account → ℚ) (repair : Account → Pipeline ℚ) : WorldviewEval Row Criterion where
  score a := profile (-(ontologyComplexity expand a.ontology : ℚ)) a.coverage.card
    (consistency a.toWorldviewAccount) (moral a.toWorldviewAccount)
    (-(repair a.toWorldviewAccount).totalGap) (∑ e ∈ R.sources, (truth e).expectedBrier (a.report e))

/-- With the other five criteria weakly improved, truthful forecasting gives strict
Pareto dominance in expectation if the rival misreports even one registered probability. -/
theorem truthful_forecast_strictlyDominates (expand : Commitment → Finset Atom)
    (truth : Source → ForecastLaw Outcome) (consistency moral : Account → ℚ)
    (repair : Account → Pipeline ℚ) (a b : Row)
    (honest : ∀ e ∈ R.sources, ∀ o, (a.forecast e o).val = ((truth e).mass o : ℝ))
    (hedge : ∃ e ∈ R.sources, ∃ o, (b.forecast e o).val ≠ ((truth e).mass o : ℝ))
    (other : ∀ i, i ≠ historicalEvidenceFit →
      (registeredBrierEval expand truth consistency moral repair).score b i ≤
      (registeredBrierEval expand truth consistency moral repair).score a i) :
    (registeredBrierEval expand truth consistency moral repair).StrictlyDominates a b := by
  have ha e (he : e ∈ R.sources) : a.report e = truth e := by
    apply ForecastLaw.ext
    funext o
    exact_mod_cast (a.agrees e he o).trans (honest e he o)
  obtain ⟨e, he, o, ho⟩ := hedge
  have hb : b.report e ≠ truth e := by
    intro h
    exact ho (by rw [← b.agrees e he o, h])
  have strict : (∑ i ∈ R.sources, (truth i).expectedBrier (b.report i)) <
      ∑ i ∈ R.sources, (truth i).expectedBrier (a.report i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      rw [ha i hi]
      exact ForecastLaw.expectedBrier_le _ _
    · exact ⟨e, he, by rw [ha e he]; exact ForecastLaw.brier_strictlyProper hb⟩
  refine ⟨fun i ↦ ?_, historicalEvidenceFit, strict⟩
  rcases eq_or_ne i historicalEvidenceFit with rfl | hi
  · exact strict.le
  · exact other i hi

end RegisteredBrier

namespace RegisteredExample

inductive Commitment
  | first | second | both
  deriving DecidableEq

open Commitment

def atoms : Commitment → Finset Bool
  | .first => {false}
  | .second => {true}
  | .both => {false, true}

/-- One cited source and one mandatory adverse source, each in its own domain. -/
def register (seen : Bool) : EvidenceRegister Bool Bool Bool :=
  ⟨id, fun e ↦ if e then seen else true, [false], {true}⟩

abbrev Rate := Set.Ioo (0 : ℚ) 1

def fair : Rate := ⟨1 / 2, by constructor <;> norm_num⟩
def skew : Rate := ⟨9 / 10, by constructor <;> norm_num⟩

def chance (yes : Rate) : Bool → Rate
  | true => yes
  | false => ⟨1 - yes.val, sub_pos.mpr yes.2.2, sub_lt_self _ yes.2.1⟩

def binaryLaw (yes : Rate) : ForecastLaw Bool where
  mass o := (chance yes o).val
  nonneg o := (chance yes o).2.1.le
  total := by simp [chance]

/-- All rivals forecast the cited source identically. Only the adverse forecast varies. -/
def row (seen : Bool) (s : Finset Commitment) (domains : Finset Bool) (yes : Rate) :
    BrierAccount Commitment Unit (register seen) where
  ontology := s
  coverage := domains
  priorWeight := 1
  prior_pos := zero_lt_one
  falsifiers := ∅
  forecast e o :=
    let p := chance (if e then yes else fair) o
    ⟨(p.val : ℝ), by exact_mod_cast p.2.1, by exact_mod_cast p.2.2.le⟩
  report e := binaryLaw (if e then yes else fair)
  agrees _ _ _ := rfl

def evaluation (seen : Bool) : WorldviewEval (BrierAccount Commitment Unit (register seen)) Criterion :=
  registeredBrierEval atoms (fun e ↦ binaryLaw (if e then skew else fair))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ ⟨1, 1, 1, zero_le_one, le_rfl, le_rfl⟩)

/-- At the inclusive half threshold the hedge clears both sources on either outcome.
The truthful report clears the adverse source only on success. Under the stated law
the truthful account gains exactly 8/25 in the expected Brier column. -/
theorem threshold_hedge_and_brier_regret (seen : Bool) :
    let cut : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
    let honest := row seen {first} {false} skew
    let hedge := row seen {first} {false} fair
    (fittedSources cut hedge.toWorldviewAccount).card = 2 ∧
      (fittedSources cut honest.toWorldviewAccount).card = (if seen then 2 else 1) ∧
      (evaluation seen).score honest historicalEvidenceFit -
        (evaluation seen).score hedge historicalEvidenceFit = 8 / 25 := by
  have sources : (register seen).sources = {false, true} := by decide +revert
  dsimp only
  simp only [fittedSources, evaluation, registeredBrierEval, profile, sources]
  cases seen <;>
    norm_num [WorldviewAccount.likelihood, register, row, ForecastLaw.expectedBrier,
      ForecastLaw.brierScore, binaryLaw, Fintype.sum_bool, chance, skew, fair,
      Finset.filter_insert, Finset.filter_singleton]

theorem honest_dominates_hedge (seen : Bool) :
    (evaluation seen).StrictlyDominates (row seen {first} {false} skew) (row seen {first} {false} fair) := by
  apply truthful_forecast_strictlyDominates
  · intro e he o
    rfl
  · exact ⟨true, by decide +revert, true, by norm_num [row, binaryLaw, chance, fair, skew]⟩
  · intro i hi
    cases i <;> first | exact le_rfl | exact (hi rfl).elim

/-- Adding an independent commitment and a covered domain costs one parsimony point
and gains one scope point. Packaging both commitments into one entry preserves the
model class and the entire row, despite changing the number of entries. -/
theorem multi_commitment_scope_tradeoff :
    let thin := row true {first} {false} skew
    let split := row true {first, second} {false, true} skew
    let packed := row true {both} {false, true} skew
    let E := evaluation true
    split.ontology.card = 2 ∧ packed.ontology.card = 1 ∧
      EquivalentOntologies atoms split.ontology packed.ontology ∧
      E.score thin parsimony = -1 ∧ E.score split parsimony = -2 ∧
      E.score thin explanatoryScope = 1 ∧ E.score split explanatoryScope = 2 ∧
      E.score split = E.score packed := by
  dsimp only
  refine ⟨by decide, by decide, (equivalentOntologies_iff atoms ..).2 (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  funext i
  cases i <;> rfl

end RegisteredExample

namespace Illustration

inductive Candidate
  | parsimoniousNaturalism | personalMonotheism | restorativePersonalTheism
  deriving DecidableEq

open Candidate

instance : Fintype Candidate where
  elems := {parsimoniousNaturalism, personalMonotheism, restorativePersonalTheism}
  complete a := by cases a <;> simp

/-- An illustrative assignment on a common scale. Only differences within a column
enter the comparison between accounts. -/
def evaluation : WorldviewEval Candidate Criterion where
  score
    | .parsimoniousNaturalism => profile 5 2 4 1 1 2
    | .personalMonotheism => profile 3 4 3 3 2 3
    | .restorativePersonalTheism => profile 1 4 2 4 5 4

/-- Common parsimony and consistency advantage for each adjacent pair of rows. -/
def economyCredit (w : Criterion → ℚ) : ℚ := 2 * w parsimony + w internalConsistency

/-- Gains in moving from the first row to the second, apart from parsimony and consistency. -/
def scopeGain (w : Criterion → ℚ) : ℚ :=
  2 * w explanatoryScope + 2 * w moralFloorFidelity + w redressCompleteness + w historicalEvidenceFit

/-- Corresponding gains in moving from the second row to the third. -/
def repairGain (w : Criterion → ℚ) : ℚ :=
  w moralFloorFidelity + 3 * w redressCompleteness + w historicalEvidenceFit

private theorem sum_criteria (f : Criterion → ℚ) :
    ∑ i, f i = f parsimony + f explanatoryScope + f internalConsistency +
      f moralFloorFidelity + f redressCompleteness + f historicalEvidenceFit := by
  rw [show (Finset.univ : Finset Criterion) = {parsimony, explanatoryScope, internalConsistency,
    moralFloorFidelity, redressCompleteness, historicalEvidenceFit} by rfl]
  simp [add_assoc]

/-- The first two pairwise margins determine the third by addition. -/
theorem adjacent_margins (w : Criterion → ℚ) :
    evaluation.total w parsimoniousNaturalism - evaluation.total w personalMonotheism =
        economyCredit w - scopeGain w ∧
    evaluation.total w personalMonotheism - evaluation.total w restorativePersonalTheism =
        economyCredit w - repairGain w := by
  simp only [WorldviewEval.total, weightedTotal, sum_criteria, evaluation, profile,
    economyCredit, scopeGain, repairGain]
  constructor <;> ring

/-- Use weak inequalities for all maximizers and strict inequalities for unique ones.
These homogeneous linear tests apply to arbitrary rational weights. Intersecting with
positive weights gives the three regions of interest. -/
def WinCone (rel : ℚ → ℚ → Prop) (w : Criterion → ℚ) : Candidate → Prop
  | .parsimoniousNaturalism =>
    rel (scopeGain w) (economyCredit w) ∧ rel (scopeGain w + repairGain w) (2 * economyCredit w)
  | .personalMonotheism =>
    rel (economyCredit w) (scopeGain w) ∧ rel (repairGain w) (economyCredit w)
  | .restorativePersonalTheism =>
    rel (2 * economyCredit w) (scopeGain w + repairGain w) ∧ rel (economyCredit w) (repairGain w)

private theorem forall_candidates (P : Candidate → Prop) :
    (∀ a, P a) ↔ P parsimoniousNaturalism ∧ P personalMonotheism ∧ P restorativePersonalTheism :=
  ⟨fun h ↦ ⟨h _, h _, h _⟩, fun ⟨hn, hm, hr⟩ a ↦ by cases a <;> assumption⟩

theorem maximizes_iff_winCone (w : Criterion → ℚ) (a : Candidate) :
    evaluation.Maximizes w a ↔ WinCone (· ≤ ·) w a := by
  obtain ⟨hnm, hmr⟩ := adjacent_margins w
  cases a <;> simp [WorldviewEval.Maximizes, forall_candidates, WinCone] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem uniquelyMaximizes_iff_winCone (w : Criterion → ℚ) (a : Candidate) :
    evaluation.UniquelyMaximizes w a ↔ WinCone (· < ·) w a := by
  obtain ⟨hnm, hmr⟩ := adjacent_margins w
  cases a <;> simp [WorldviewEval.UniquelyMaximizes, forall_candidates, WinCone] <;>
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Varying the parsimony weight alone reaches the strict winning region of each row. -/
def exposingWeights : Candidate → Criterion → ℚ
  | .parsimoniousNaturalism => profile 3 1 1 1 1 1
  | .personalMonotheism => profile (9 / 4) 1 1 1 1 1
  | .restorativePersonalTheism => profile 1 1 1 1 1 1

theorem exposingWeights_spec (a : Candidate) :
    PositiveWeights (exposingWeights a) ∧ evaluation.UniquelyMaximizes (exposingWeights a) a := by
  constructor
  · intro i
    cases a <;> cases i <;> norm_num [exposingWeights, profile]
  · rw [uniquelyMaximizes_iff_winCone]
    cases a <;> norm_num [WinCone, exposingWeights, profile, economyCredit, scopeGain, repairGain]

theorem all_three_pareto (a : Candidate) : evaluation.IsParetoOptimal a := by
  obtain ⟨hw, hmax⟩ := exposingWeights_spec a
  exact evaluation.isParetoOptimal_of_maximizes hw (evaluation.maximizes_of_uniquelyMaximizes hmax)

/-- The three closed regions share a boundary ray with strictly positive coordinates. -/
theorem positive_triple_tie :
    let w := profile 4 1 1 2 2 1
    PositiveWeights w ∧ ∀ a, evaluation.Maximizes w a := by
  dsimp only
  constructor
  · intro i
    cases i <;> norm_num [profile]
  · intro a
    rw [maximizes_iff_winCone]
    cases a <;> norm_num [WinCone, profile, economyCredit, scopeGain, repairGain]

/-- If the two outer accounts tie, the middle account loses precisely when the gain
from repair exceeds the gain from scope. A tie in all three occurs at equality. -/
theorem middle_loses_on_outer_tie (w : Criterion → ℚ)
    (tie : evaluation.total w parsimoniousNaturalism = evaluation.total w restorativePersonalTheism) :
    ¬ evaluation.Maximizes w personalMonotheism ↔ scopeGain w < repairGain w := by
  obtain ⟨hnm, hmr⟩ := adjacent_margins w
  rw [maximizes_iff_winCone]
  change ¬ (economyCredit w ≤ scopeGain w ∧ repairGain w ≤ economyCredit w) ↔ _
  constructor
  · intro h
    by_contra! hle
    exact h ⟨by linarith, by linarith⟩
  · rintro h ⟨hs, hr⟩
    exact h.not_ge (hr.trans hs)

/-- A larger redress weight brings the outer regions together above the middle row. -/
theorem positive_outer_tie :
    let w := profile (17 / 4) 1 1 1 3 1
    PositiveWeights w ∧ evaluation.Maximizes w parsimoniousNaturalism ∧
      evaluation.Maximizes w restorativePersonalTheism ∧ ¬ evaluation.Maximizes w personalMonotheism := by
  dsimp only
  constructor
  · intro i
    cases i <;> norm_num [profile]
  · simp only [maximizes_iff_winCone]
    norm_num [WinCone, profile, economyCredit, scopeGain, repairGain]

end Illustration

namespace Countermodels

/-- Ignoring the second criterion hides the entire strict improvement. -/
def ignoredGain : WorldviewEval Bool (Fin 2) where
  score a := ![1, if a then 1 else 0]

theorem zero_weight_allows_dominated_winner :
    let w : Fin 2 → ℚ := ![1, 0]
    (∀ i, 0 ≤ w i) ∧ ignoredGain.StrictlyDominates true false ∧ ignoredGain.Maximizes w false := by
  dsimp only
  refine ⟨?_, ⟨?_, 1, by decide⟩, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro b
    cases b <;> norm_num [WorldviewEval.total, weightedTotal, ignoredGain, Fin.sum_univ_two]

/-- The middle row lies strictly below the segment joining the two extreme rows. -/
def unsupported : WorldviewEval (Fin 3) (Fin 2) where
  score := ![![3, 0], ![1, 1], ![0, 3]]

/-- Even with a finite rational table, Pareto optimality need not give a supporting
positive weight. Beating or tying both extremes would require incompatible weight ratios. -/
theorem pareto_without_positive_support :
    unsupported.IsParetoOptimal 1 ∧ ∀ w, PositiveWeights w → ¬ unsupported.Maximizes w 1 := by
  constructor
  · unfold WorldviewEval.IsParetoOptimal WorldviewEval.StrictlyDominates
    decide
  · intro w hw hmax
    have h₀ := hmax 0
    have h₂ := hmax 2
    norm_num [WorldviewEval.total, weightedTotal, unsupported, Fin.sum_univ_two] at h₀ h₂
    linarith [hw 0, hw 1]

end Countermodels

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "WorldviewParetoFrontier"
  auditNonVacuous := true
  checkAllLocalStructures := true
  reachabilityMode := .directPruned
  requireImportedSources := false
  requireLocalTargets := true
  extraCouplings := [
    (``truthful_forecast_strictlyDominates, ``RegisteredExample.honest_dominates_hedge)
  ]
}

end DDF.Meta.WorldviewParetoFrontier
