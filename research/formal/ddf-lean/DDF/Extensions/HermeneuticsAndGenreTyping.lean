import DDF.Foundations.InformationAndCoding
import DDF.Reality.LayeredCategories

/-!
# Typed semantics of textual genres

A surface supplies a time, a condition and a subject. The genre selects the
semantic operation on those fields. A reading can be historically accurate,
correct under a symbol key, supported by a sample, binding on lawful outcomes,
or expressive of a sought but absent good. Acceptance always refers to the
criterion of the specified genre.

The finite models classify the possible joint verdicts on one surface. The
categorical and statistical results concern an observer who retains that
whole surface while losing some or all of the genre information.
-/

namespace DDF.Extensions.HermeneuticsAndGenreTyping

open DDF.Foundations.InformationAndCoding DDF.Reality.LayeredCategories CategoryTheory

inductive Genre where
  | chronicle | apocalypticSymbol | wisdomProverb | legalCovenant | lament
  deriving DecidableEq, Repr

instance : Fintype Genre where
  elems := {.chronicle, .apocalypticSymbol, .wisdomProverb, .legalCovenant, .lament}
  complete g := by cases g <;> decide

/-- All fields survive a change or erasure of the genre tag. -/
structure Surface (Atom : Type*) where
  time : ℕ
  condition : Atom
  subject : Atom
  deriving DecidableEq

/-- Well-typed contents. Each constructor exposes the arguments its reading uses. -/
inductive Text (Atom : Type*) : Genre → Type _ where
  | report (time : ℕ) (event : Atom) : Text Atom .chronicle
  | image (time : ℕ) (sign : Atom) : Text Atom .apocalypticSymbol
  | tendency (condition outcome : Atom) : Text Atom .wisdomProverb
  | duty (condition performance : Atom) : Text Atom .legalCovenant
  | grief (time : ℕ) (good : Atom) : Text Atom .lament

def Surface.parse {Atom : Type*} (s : Surface Atom) : (g : Genre) → Text Atom g
  | .chronicle => .report s.time s.subject
  | .apocalypticSymbol => .image s.time s.subject
  | .wisdomProverb => .tendency s.condition s.subject
  | .legalCovenant => .duty s.condition s.subject
  | .lament => .grief s.time s.subject

/-- A sample contains distinct cases. Several cases may realize the same facts.
Lawful states supply the alternatives against which a conditional duty is tested. -/
structure Context (State Atom : Type*) where
  holds : State → Atom → Bool
  history : ℕ → State
  key : Atom → Atom
  sample : Finset State
  lawful : Set State
  sought : Atom → Bool

variable {State Atom : Type*}

def Context.casesWith (C : Context State Atom) (a b : Atom) (outcome : Bool) : Finset State :=
  C.sample.filter fun x => C.holds x a = true ∧ C.holds x b = outcome

/-- A tendency requires a strict conditional majority. A duty requires both
a lawful triggering case and compliance in every lawful triggering case. -/
def Context.Accepts (C : Context State Atom) : {g : Genre} → Text Atom g → Prop
  | _, .report t a => C.holds (C.history t) a = true
  | _, .image t a => C.holds (C.history t) (C.key a) = true
  | _, .tendency a b => (C.casesWith a b false).card < (C.casesWith a b true).card
  | _, .duty a b => (∃ x ∈ C.lawful, C.holds x a = true) ∧
      ∀ x ∈ C.lawful, C.holds x a = true → C.holds x b = true
  | _, .grief t a => C.sought a = true ∧ C.holds (C.history t) a = false

def Context.Reads (C : Context State Atom) (g : Genre) (s : Surface Atom) : Prop :=
  C.Accepts (s.parse g)

theorem proverb_has_support {C : Context State Atom} {a b : Atom}
    (h : C.Accepts (.tendency a b)) :
    ∃ x ∈ C.sample, C.holds x a = true ∧ C.holds x b = true := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
  exact ⟨x, Finset.mem_filter.mp hx⟩

/-- Unanimity on eligible cases licenses a proverb exactly when such a case exists. -/
theorem unanimous_proverb_iff (C : Context State Atom) (a b : Atom)
    (unanimous : ∀ x ∈ C.sample, C.holds x a = true → C.holds x b = true) :
    C.Accepts (.tendency a b) ↔ ∃ x ∈ C.sample, C.holds x a = true := by
  constructor
  · intro h
    obtain ⟨x, hx, ha, _⟩ := proverb_has_support h
    exact ⟨x, hx, ha⟩
  · rintro ⟨x, hx, ha⟩
    have empty : C.casesWith a b false = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hs, hya, hyb⟩ := Finset.mem_filter.mp hy
      exact Bool.noConfusion ((unanimous y hs hya).symm.trans hyb)
    change (C.casesWith a b false).card < _
    rw [empty, Finset.card_empty]
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ha, unanimous x hx ha⟩⟩

/-- Three eligible cases, with one historical exception. -/
def survey (sample : Finset (Fin 3)) : Context (Fin 3) Bool where
  holds i a := a || decide (i ≠ 0)
  history _ := 0
  key := id
  sample := sample
  lawful := Set.univ
  sought _ := false

theorem proverb_majority_and_tie :
    (survey Finset.univ).Accepts (.tendency true false) ∧
    ¬ (survey Finset.univ).Accepts (.report 0 false) ∧
    ¬ (survey {0, 1}).Accepts (.tendency true false) ∧
    ¬ (survey ∅).Accepts (.tendency true false) := by
  unfold Context.Accepts
  decide

theorem covenant_history {C : Context State Atom} {t : ℕ} {a b : Atom}
    (duty : C.Accepts (.duty a b)) (lawful : C.history t ∈ C.lawful)
    (trigger : C.Accepts (.report t a)) : C.Accepts (.report t b) :=
  duty.2 _ lawful trigger

/-- Rejection has two causes, an empty domain of application or a lawful breach. -/
theorem covenant_rejected_iff (C : Context State Atom) (a b : Atom) :
    ¬ C.Accepts (.duty a b) ↔
      (∀ x ∈ C.lawful, C.holds x a = false) ∨
      (∃ x ∈ C.lawful, C.holds x a = true ∧ C.holds x b = false) := by
  classical
  rw [Context.Accepts, not_and_or]
  simp [not_forall]

/-- An applicable duty is equivalent to a tendency robust to every lawful
sample containing a trigger. Singleton samples detect each individual breach. -/
theorem covenant_iff_robust_proverb (C : Context State Atom) (a b : Atom) :
    C.Accepts (.duty a b) ↔ (∃ x ∈ C.lawful, C.holds x a = true) ∧
      ∀ pool : Finset State, (∀ x ∈ pool, x ∈ C.lawful) →
        (∃ x ∈ pool, C.holds x a = true) →
        ({C with sample := pool}).Accepts (.tendency a b) := by
  constructor
  · intro duty
    refine ⟨duty.1, fun pool lawful trigger => ?_⟩
    exact (unanimous_proverb_iff {C with sample := pool} a b
      (fun x hx => duty.2 x (lawful x hx))).2 trigger
  · rintro ⟨active, robust⟩
    refine ⟨active, fun x hx ha => ?_⟩
    have supported := robust {x} (by simpa using hx) ⟨x, Finset.mem_singleton_self _, ha⟩
    obtain ⟨y, hy, _, hb⟩ := proverb_has_support supported
    have same : y = x := Finset.mem_singleton.mp hy
    exact same ▸ hb

/-- A favorable survey with every case lawful can still hide one breach. -/
theorem favorable_survey_rejects_duty :
    (survey Finset.univ).Accepts (.tendency true false) ∧
      ¬ (survey Finset.univ).Accepts (.duty true false) :=
  ⟨proverb_majority_and_tie.1, fun duty =>
    Bool.false_ne_true (duty.2 0 (Set.mem_univ _) rfl)⟩

/-- The first coordinate records performance and the second records the trigger. -/
def audit : Context (Bool × Bool) Bool where
  holds x a := if a then x.2 else x.1
  history
    | 0 => (false, true)
    | 1 => (false, false)
    | _ => (true, true)
  key := id
  sample := Finset.univ
  lawful := {x | x.2 = true → x.1 = true}
  sought _ := false

/-- The same active duty covers lawful performance, an actual breach outside
the lawful set, and lawful nonperformance when the trigger is absent. -/
theorem covenant_history_boundary :
    audit.Accepts (.duty true false) ∧
    (audit.history 0 ∉ audit.lawful ∧ audit.Accepts (.report 0 true) ∧
      ¬ audit.Accepts (.report 0 false)) ∧
    (audit.history 1 ∈ audit.lawful ∧ ¬ audit.Accepts (.report 1 true) ∧
      ¬ audit.Accepts (.report 1 false)) ∧
    (audit.history 2 ∈ audit.lawful ∧ audit.Accepts (.report 2 true) ∧
      audit.Accepts (.report 2 false)) := by
  refine ⟨⟨⟨(true, true), fun h => h, rfl⟩, fun _ hx ha => hx ha⟩, ?_⟩
  simp [Context.Accepts, audit]

/-- Dropping either sample restriction can invalidate the duty-to-proverb inference. -/
theorem duty_sampling_boundaries :
    audit.Accepts (.duty true false) ∧
    ((∃ x ∈ audit.sample, audit.holds x true = true) ∧
      ¬ audit.Accepts (.tendency true false)) ∧
    (let pool : Finset (Bool × Bool) := {(false, false)}
     (∀ x ∈ pool, x ∈ audit.lawful) ∧
       ¬ ({audit with sample := pool}).Accepts (.tendency true false)) := by
  refine ⟨covenant_history_boundary.1, ⟨⟨(true, true), Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
  · unfold Context.Accepts
    decide
  · dsimp only
    constructor
    · simp [audit]
    · unfold Context.Accepts
      decide

/-- Two observed atoms are distinguishable if their complete histories differ. -/
def Context.SeparatesAtoms (C : Context State Atom) : Prop :=
  Function.Injective (fun a t => C.holds (C.history t) a)

theorem symbol_agrees_iff_key_fixed {C : Context State Atom} (separates : C.SeparatesAtoms)
    (a : Atom) :
    (∀ t, C.Accepts (.image t a) ↔ C.Accepts (.report t a)) ↔ C.key a = a := by
  constructor
  · intro h
    apply separates
    funext t
    have ht := h t
    change (C.holds (C.history t) (C.key a) = true ↔ C.holds (C.history t) a = true) at ht
    cases C.holds (C.history t) (C.key a) <;> cases C.holds (C.history t) a <;> simp_all
  · rintro e t
    change C.holds (C.history t) (C.key a) = true ↔ _
    rw [e]
    rfl

/-- A moving history can make different atoms observationally identical. -/
theorem symbol_alias_model :
    ∃ C : Context Bool Bool, C.key false ≠ false ∧
      (∀ t, C.Accepts (.image t false) ↔ C.Accepts (.report t false)) ∧
      C.Accepts (.report 0 false) ∧ ¬ C.Accepts (.report 1 false) := by
  exact ⟨⟨fun x _ => x, fun t => decide (t = 0), Bool.not, Finset.univ, Set.univ, id⟩,
    by decide, fun _ => Iff.rfl, rfl, by simp [Context.Accepts]⟩

theorem lament_excludes_report {C : Context State Atom} {s : Surface Atom}
    (h : C.Reads .lament s) : ¬ C.Reads .chronicle s :=
  fun actual => Bool.noConfusion (h.2.symm.trans actual)

/-! ## Realizability on a common surface -/

def testSurface : Surface Bool := ⟨0, true, false⟩

/-- The two coordinates can vary independently. Both the sample and the lawful
set always contain a triggering state, even for rejected readings. -/
def profileModel (p : Genre → Bool) : Context (Bool × Bool) Bool where
  holds x a := if a then x.2 else x.1
  history _ := (p .chronicle, p .apocalypticSymbol)
  key := Bool.not
  sample := {(p .wisdomProverb, true)}
  lawful := {(p .legalCovenant, true)}
  sought _ := p .lament

theorem profileModel_reads (p : Genre → Bool)
    (compatible : p .lament = true → p .chronicle = false) (g : Genre) :
    (profileModel p).Reads g testSurface ↔ p g = true := by
  cases g with
  | chronicle | apocalypticSymbol => rfl
  | wisdomProverb =>
    cases h : p .wisdomProverb <;>
      simp [Context.Reads, Surface.parse, Context.Accepts, Context.casesWith, profileModel,
        testSurface, h] <;> decide
  | legalCovenant =>
    simp [Context.Reads, Surface.parse, Context.Accepts, profileModel, testSurface]
  | lament => exact ⟨And.left, fun h => ⟨h, compatible h⟩⟩

/-- The historical and expressive readings impose the only joint constraint. -/
theorem realizable_profile_iff (p : Genre → Bool) :
    (∃ C : Context (Bool × Bool) Bool, ∀ g, C.Reads g testSurface ↔ p g = true) ↔
      (p .lament = true → p .chronicle = false) := by
  constructor
  · rintro ⟨C, h⟩ hl
    have hn := lament_excludes_report ((h .lament).2 hl)
    simpa using fun hc => hn ((h .chronicle).2 hc)
  · exact fun h => ⟨profileModel p, profileModel_reads p h⟩

theorem realizable_profile_count :
    Nat.card {p : Genre → Bool // ∃ C : Context (Bool × Bool) Bool,
      ∀ g, C.Reads g testSurface ↔ p g = true} = 24 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight realizable_profile_iff), Nat.card_eq_fintype_card]
  decide

/-- Each genre can be the sole accepted reading of the very same surface. -/
theorem single_genre_model (g : Genre) :
    ∃ C : Context (Bool × Bool) Bool, ∀ k, C.Reads k testSurface ↔ k = g := by
  let p (k : Genre) := decide (k = g)
  have hc : p .lament = true → p .chronicle = false := by
    cases g <;> decide
  exact ⟨profileModel p, fun k => (profileModel_reads p hc k).trans (decide_eq_true_iff)⟩

theorem uniform_entailment_iff (g h : Genre) :
    (∀ C : Context (Bool × Bool) Bool, C.Reads g testSurface → C.Reads h testSurface) ↔
      g = h := by
  constructor
  · intro imp
    obtain ⟨C, onlyG⟩ := single_genre_model g
    exact ((onlyG h).1 (imp C ((onlyG g).2 rfl))).symm
  · rintro rfl _ hg
    exact hg

/-! ## Which changes of genre label preserve interpretation? -/

section Coding

variable {A K : Type} {W : Type*}

/-- Formation retains temporal order even when the label changes. -/
abbrev taggedSyntax (Tag A : Type) : SyntacticSystem :=
  ⟨Tag × Surface A, fun x y => x.2.time ≤ y.2.time⟩

abbrev readingLanguage {Tag : Type} (R : W → Tag → Surface A → Prop) :
    InterpretedLanguage W :=
  ⟨taggedSyntax Tag A, fun w x => R w x.1 x.2⟩

def changeTag (code : Genre → K) : taggedSyntax Genre A ⟶ taggedSyntax K A :=
  ⟨fun x => (code x.1, x.2), fun h => h⟩

/-- Some interpretation of the coded language lifts this particular syntax map. -/
def AdmitsReading (code : Genre → K) (R : W → Genre → Surface A → Prop) : Prop :=
  ∃ D : W → K → Surface A → Prop,
    ∃ f : readingLanguage R ⟶ readingLanguage D, (meaningToSyntax W).map f = changeTag code

/-- A decoder exists exactly when every merged pair has identical verdicts on
each surface in each context. Unused codes impose no constraints. -/
theorem admitsReading_iff (code : Genre → K) (R : W → Genre → Surface A → Prop) :
    AdmitsReading code R ↔
      ∀ w s g h, code g = code h → (R w g s ↔ R w h s) := by
  constructor
  · rintro ⟨D, lift⟩ w s g h eqCode
    have law := ((semanticLayer W).lift_iff (X := readingLanguage R)
      (Y := readingLanguage D) (changeTag code)).mp lift
    have left : D w (code g) s ↔ R w g s := law w (g, s)
    have right : D w (code h) s ↔ R w h s := law w (h, s)
    exact left.symm.trans (eqCode ▸ right)
  · intro stable
    let D (w : W) (k : K) (s : Surface A) := ∃ g, code g = k ∧ R w g s
    refine ⟨D, ((semanticLayer W).lift_iff (X := readingLanguage R)
      (Y := readingLanguage D) (changeTag code)).2 ?_⟩
    intro w x
    obtain ⟨g, s⟩ := x
    exact ⟨fun ⟨h, eqCode, hh⟩ => (stable w s h g eqCode).1 hh,
      fun hg => ⟨g, rfl, hg⟩⟩

/-- Over the finite test models a code is uniformly adequate exactly when
it keeps every genre distinct, even though the decoder sees the context. -/
theorem universal_code_iff_injective (code : Genre → K) :
    AdmitsReading code (fun (C : Context (Bool × Bool) Bool) => C.Reads) ↔
      Function.Injective code := by
  rw [admitsReading_iff]
  constructor
  · intro stable g h eqCode
    obtain ⟨C, onlyG⟩ := single_genre_model g
    exact ((onlyG h).1 ((stable C testSurface g h eqCode).1 ((onlyG g).2 rfl))).symm
  · intro inj _ _ g h eqCode
    rw [inj eqCode]

/-- For an arbitrary family of contexts, total erasure works precisely on
families rejecting every reading of every surface. -/
theorem erasure_iff_all_rejected (models : W → Context State A) :
    AdmitsReading (fun _ => ()) (fun w => (models w).Reads) ↔
      ∀ w s g, ¬ (models w).Reads g s := by
  rw [admitsReading_iff]
  constructor
  · intro stable w s g hg
    exact lament_excludes_report ((stable w s g .lament rfl).1 hg)
      ((stable w s g .chronicle rfl).1 hg)
  · intro reject w s g h _
    exact ⟨fun hg => (reject w s g hg).elim, fun hh => (reject w s h hh).elim⟩

/-- A specific partial erasure reads a sign as a historical assertion. -/
def literalCode : Genre → Genre
  | .apocalypticSymbol => .chronicle
  | g => g

theorem literalCode_iff (models : W → Context State A) :
    AdmitsReading literalCode (fun w => (models w).Reads) ↔
      ∀ w t a, (models w).Accepts (.image t a) ↔ (models w).Accepts (.report t a) := by
  rw [admitsReading_iff]
  constructor
  · intro stable w t a
    exact stable w ⟨t, a, a⟩ .apocalypticSymbol .chronicle rfl
  · intro agree w s g h eqCode
    have factor (k : Genre) :
        (models w).Reads k s ↔ (models w).Reads (literalCode k) s := by
      cases k <;> first | exact Iff.rfl | exact agree w s.time s.subject
    exact (factor g).trans (eqCode ▸ (factor h).symm)

/-- A merging code really can lift on a restricted, varying interpretation. -/
theorem literalCode_audit_lifts :
    AdmitsReading literalCode (fun (_ : Unit) => audit.Reads) ∧
      audit.Reads .apocalypticSymbol ⟨2, true, false⟩ ∧
      ¬ audit.Reads .apocalypticSymbol ⟨0, true, false⟩ :=
  ⟨(literalCode_iff _).2 (fun _ _ _ => Iff.rfl), rfl,
    by simp [Context.Reads, Surface.parse, Context.Accepts, audit]⟩


/-- Total erasure is attainable on a nonempty family with a nonempty sample
and lawful set. Here no surface has a present subject, trigger or sought good. -/
theorem total_erasure_model :
    ∃ C : Context Unit Bool, C.sample.Nonempty ∧ C.lawful.Nonempty ∧
      AdmitsReading (fun _ => ()) (fun (_ : Unit) => C.Reads) := by
  let C : Context Unit Bool :=
    ⟨fun _ _ => false, fun _ => (), Bool.not, {()}, Set.univ, fun _ => false⟩
  refine ⟨C, ⟨(), by simp [C]⟩, ⟨(), Set.mem_univ _⟩,
    (erasure_iff_all_rejected (fun (_ : Unit) => C)).2 ?_⟩
  intro _ s g
  cases g <;> simp [Context.Reads, Surface.parse, Context.Accepts, Context.casesWith, C]

end Coding

/-! ## Forecasting acceptance on an ambiguous surface -/

section Scoring

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The truth value scored here is acceptance under the indicated genre. -/
def verdicts (C : Context State Atom) (s : Surface Atom) (tag : ι → Genre) : ι → Bool := by
  classical
  exact fun i => decide (C.Reads (tag i) s)

/-- Probability of an accepted reading in a finite mixture. -/
def acceptanceRate (μ : Source ι) (v : ι → Bool) : ℝ :=
  ∑ i, if v i then μ.mass i else 0

/-- Expected squared error of a forecast that may condition on the mixture index. -/
def forecastRisk (μ : Source ι) (v : ι → Bool) (q : ι → ℝ) : ℝ :=
  ∑ i, μ.mass i * brierOutcomeLoss (q i) (v i)

theorem acceptanceRate_complement (μ : Source ι) (v : ι → Bool) :
    acceptanceRate μ (fun i => !(v i)) = 1 - acceptanceRate μ v := by
  apply eq_sub_of_add_eq
  unfold acceptanceRate
  rw [← Finset.sum_add_distrib, ← μ.isProbabilityOn.2]
  apply Finset.sum_congr rfl
  intro i _
  cases hv : v i <;> simp [hv]

theorem acceptanceRate_pos_iff (μ : Source ι) (v : ι → Bool) :
    0 < acceptanceRate μ v ↔ ∃ i, 0 < μ.mass i ∧ v i = true := by
  unfold acceptanceRate
  have nonneg (i : ι) : 0 ≤ (if v i then μ.mass i else 0) :=
    ite_nonneg (μ.weights_nonneg i) le_rfl
  rw [Finset.sum_pos_iff_of_nonneg (fun i _ => nonneg i)]
  constructor
  · rintro ⟨i, _, hi⟩
    cases h : v i <;> simp [h] at hi
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, hv⟩
    exact ⟨i, Finset.mem_univ _, by simpa [hv] using hi⟩

/-- A constant forecast has exactly the risk of the induced binary law. -/
theorem flatRisk_eq_brierLoss (μ : Source ι) (v : ι → Bool) (q : ℝ) :
    forecastRisk μ v (fun _ => q) = brierLoss (acceptanceRate μ v) q := by
  have summand (i : ι) : μ.mass i * brierOutcomeLoss q (v i) =
      (if v i then μ.mass i else 0) * ((1 - q) ^ 2 - q ^ 2) + μ.mass i * q ^ 2 := by
    cases v i <;> simp [brierOutcomeLoss]
    ring
  simp only [forecastRisk, summand, Finset.sum_add_distrib, ← Finset.sum_mul,
    μ.isProbabilityOn.2, one_mul, brierLoss, acceptanceRate]
  ring

/-- The excess above the irreducible risk is the square of the calibration error. -/
theorem flatRisk_decomposition (μ : Source ι) (v : ι → Bool) (q : ℝ) :
    forecastRisk μ v (fun _ => q) =
      acceptanceRate μ v * (1 - acceptanceRate μ v) + (q - acceptanceRate μ v) ^ 2 := by
  rw [flatRisk_eq_brierLoss]
  have excess := brier_excess (acceptanceRate μ v) q
  have optimum (p : ℝ) : brierLoss p p = p * (1 - p) := by unfold brierLoss; ring
  rw [optimum] at excess
  linarith

theorem flatRisk_minimum_iff (μ : Source ι) (v : ι → Bool) (q : ℝ) :
    (∀ r : ℝ, forecastRisk μ v (fun _ => q) ≤ forecastRisk μ v (fun _ => r)) ↔
      q = acceptanceRate μ v := by
  constructor
  · intro optimal
    have h := optimal (acceptanceRate μ v)
    rw [flatRisk_decomposition, flatRisk_decomposition] at h
    nlinarith [sq_nonneg (q - acceptanceRate μ v)]
  · rintro rfl r
    simp only [flatRisk_decomposition, sub_self]
    linarith [sq_nonneg (r - acceptanceRate μ v)]

/-- Zero risk characterizes exact forecasts on the support, with arbitrary
forecasts allowed at indices of zero mass. -/
theorem forecastRisk_zero_iff (μ : Source ι) (v : ι → Bool) (q : ι → ℝ) :
    forecastRisk μ v q = 0 ↔ ∀ i, 0 < μ.mass i → q i = if v i then 1 else 0 := by
  have nonneg (i : ι) : 0 ≤ μ.mass i * brierOutcomeLoss (q i) (v i) := by
    apply mul_nonneg (μ.weights_nonneg i)
    cases v i <;> exact sq_nonneg _
  unfold forecastRisk
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)]
  constructor
  · intro exactSum i hi
    have exactLoss := (mul_eq_zero.mp (exactSum i (Finset.mem_univ _))).resolve_left hi.ne'
    cases hv : v i <;> simp [hv, brierOutcomeLoss] at exactLoss ⊢ <;> linarith
  · intro exactAt i _
    rcases (μ.weights_nonneg i).eq_or_lt with hz | hp
    · rw [show μ.mass i = 0 from hz.symm, zero_mul]
    · rw [exactAt i hp]
      cases v i <;> simp [brierOutcomeLoss]

/-- A coarsened observation supports a perfect forecast exactly when all
positive-mass cases sharing an observation have the same verdict. The
observation can retain both the surface and any chosen code for its genre. -/
theorem zeroRisk_code_iff {K : Type*} (μ : Source ι) (v : ι → Bool) (observe : ι → K) :
    (∃ q : K → ℝ, forecastRisk μ v (q ∘ observe) = 0) ↔
      ∀ i j, 0 < μ.mass i → 0 < μ.mass j → observe i = observe j → v i = v j := by
  classical
  constructor
  · rintro ⟨q, risk⟩ i j hi hj eqObs
    have exactAt := (forecastRisk_zero_iff μ v _).1 risk
    have same : (if v i then (1 : ℝ) else 0) = (if v j then 1 else 0) :=
      (exactAt i hi).symm.trans ((congrArg q eqObs).trans (exactAt j hj))
    cases vi : v i <;> cases vj : v j <;> simp_all
  · intro stable
    let accepts (k : K) := ∃ i, 0 < μ.mass i ∧ observe i = k ∧ v i = true
    refine ⟨fun k => if accepts k then 1 else 0, (forecastRisk_zero_iff μ v _).2 ?_⟩
    intro i hi
    have criterion : accepts (observe i) ↔ v i = true :=
      ⟨fun ⟨j, hj, eqObs, hv⟩ => (stable j i hj hi eqObs).symm.trans hv,
       fun hv => ⟨i, hi, rfl, hv⟩⟩
    simp only [Function.comp_apply, criterion]

/-- Strictly positive risk is unavoidable exactly when opposite verdicts each
have a positive-mass witness. Disagreement confined to null cases is harmless. -/
theorem all_flatRisk_pos_iff (μ : Source ι) (v : ι → Bool) :
    (∀ q : ℝ, 0 < forecastRisk μ v (fun _ => q)) ↔
      (∃ i, 0 < μ.mass i ∧ v i = true) ∧ (∃ j, 0 < μ.mass j ∧ v j = false) := by
  let p := acceptanceRate μ v
  have hn (u : ι → Bool) : 0 ≤ acceptanceRate μ u :=
    Finset.sum_nonneg (fun i _ => ite_nonneg (μ.weights_nonneg i) le_rfl)
  have yes : 0 < p ↔ ∃ i, 0 < μ.mass i ∧ v i = true := acceptanceRate_pos_iff μ v
  have no : 0 < 1 - p ↔ ∃ j, 0 < μ.mass j ∧ v j = false := by
    simpa [acceptanceRate_complement, p] using acceptanceRate_pos_iff μ (fun i => !(v i))
  constructor
  · intro h
    have pos := h p
    rw [flatRisk_decomposition] at pos
    change 0 < p * (1 - p) + (p - p) ^ 2 at pos
    have positive : 0 < p * (1 - p) := by simpa using pos
    rcases mul_pos_iff.mp positive with both | both
    · exact ⟨yes.mp both.1, no.mp both.2⟩
    · exact ((not_lt_of_ge (hn v)) both.1).elim
  · rintro ⟨hy, hn'⟩ q
    rw [flatRisk_decomposition]
    exact add_pos_of_pos_of_nonneg (mul_pos (yes.mpr hy) (no.mpr hn'))
      (sq_nonneg _)

/-- Every pair of different genres has a common surface and context where an
equal mixture costs exactly a quarter at the best untyped forecast. -/
theorem fair_genre_collision (g h : Genre) (distinct : g ≠ h) :
    ∃ C : Context (Bool × Bool) Bool,
      let v := verdicts C testSurface (fun b : Bool => if b then g else h)
      let μ := Source.ofMass fairBit fairBit_isProbabilityOn
      v = id ∧ (∀ q : ℝ, forecastRisk μ v (fun _ => q) = 1 / 4 + (q - 1 / 2) ^ 2) ∧
        forecastRisk μ v (fun b => if b then 1 else 0) = 0 := by
  classical
  obtain ⟨C, onlyG⟩ := single_genre_model g
  refine ⟨C, ?_⟩
  dsimp only
  have hv : verdicts C testSurface (fun b : Bool => if b then g else h) = id := by
    funext b
    cases b <;> simp [verdicts, onlyG, Ne.symm distinct]
  rw [hv]
  refine ⟨rfl, fun q => ?_, (forecastRisk_zero_iff _ id _).2 (fun _ _ => rfl)⟩
  rw [flatRisk_decomposition]
  norm_num [acceptanceRate, Fintype.sum_bool, fairBit]

/-- In the audit, signs and reports agree on a present performance. Reports
and laments disagree there. A fair mixture of the first pair and a point mass
on the report in the second pair both permit a perfect constant forecast. -/
theorem zeroRisk_boundary_models :
    let s : Surface Bool := ⟨2, true, false⟩
    let same := verdicts audit s (fun b : Bool => if b then .chronicle else .apocalypticSymbol)
    let split := verdicts audit s (fun b : Bool => if b then .chronicle else .lament)
    let fair := Source.ofMass fairBit fairBit_isProbabilityOn
    ∃ μ : Source Bool, μ.mass true = 1 ∧ μ.mass false = 0 ∧
      same = (fun _ => true) ∧ split = id ∧
      forecastRisk fair same (fun _ => 1) = 0 ∧ forecastRisk μ split (fun _ => 1) = 0 := by
  classical
  let weights (b : Bool) : ℝ := if b = true then 1 else 0
  let μ := Source.ofMass weights ((pointMass_isProbabilityOn_iff _ true).2 (Finset.mem_univ _))
  refine ⟨μ, ?_, ?_, ?_⟩
  · simp [μ, weights]
  · simp [μ, weights]
  · have same : verdicts audit ⟨2, true, false⟩
        (fun b : Bool => if b then .chronicle else .apocalypticSymbol) = fun _ => true := by
      funext b
      cases b <;> simp [verdicts, Context.Reads, Surface.parse, Context.Accepts, audit]
    have split : verdicts audit ⟨2, true, false⟩
        (fun b : Bool => if b then .chronicle else .lament) = id := by
      funext b
      cases b <;> simp [verdicts, Context.Reads, Surface.parse, Context.Accepts, audit]
    rw [same, split]
    simp [forecastRisk, brierOutcomeLoss, μ, weights]

end

end Scoring

end DDF.Extensions.HermeneuticsAndGenreTyping
