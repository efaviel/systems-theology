import DDF.Rivals.SimulationAndComputationalism
import DDF.Rivals.ClassicalThomisticSimplicity
import DDF.Rivals.DeismAndNonIntervention
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
import DDF.Physics.QuantumEntanglementAndBellInequality
import DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
import DDF.CorruptionAndPrivation

/-!
# Simulation Limits, Local Seeded Machines, Diachronic Conservatio, Concurrence, and Non-Spatial Omnipresence

This module formalizes five connected structural boundaries that clarify how
computation, quantum locality, causal concurrence, continuous divine
sustenance (*conservatio*), and classical non-spatial omnipresence relate:

1. **Hosting vs. Grounding (`hosted_excludes_ground_box`, `terminal_host_can_be_grounded`)**:
   Under an explicit bridge mapping hosting edges to grounding edges, any
   simulated entity fails `□⊥`, while an unsimulated terminal host can still
   depend on a deeper ground. Base hardware is not automatically self-existent.
2. **Seeded Local Machines vs. Bell/CHSH and Conway-Kochen Contextuality**:
   Two deterministic machines receiving only local settings and a common
   measurement-independent seed obey `|CHSH| ≤ 2` and cannot reproduce the
   quantum singlet (`2√2`), whereas a single nonlocal machine with access to
   both settings reaches `S = 4` (pinpointing locality rather than global
   indeterminism). Likewise, a noncontextual single-ray query machine is
   bounded by `36/37` on the 31-ray Conway-Kochen configuration.
3. **Three-Regime Causal Classification and Asymmetric Concurrence**:
   Exhaustive pairwise-disjoint partition of response maps `F : P → A → O`
   into strict occasionalist screening-off (together with proof that an
   occasion-indexed divine policy reproduces any observed table), competing
   zero-sum shares, and non-competing vertical concurrence, paired with the
   fixed-decree boundary lemma and direct linkage of the same realized
   exercise token into `DDF.CorruptionAndPrivation.asymmetric_concurrence`.
4. **Diachronic *Conservatio* (`ConservatioFrame`) vs. Existential Inertia**:
   Proves identical birth, uninterrupted empirical parity (`BF = 1`), exact
   divergence iff support fails while the ordinary history lives, immediate
   cessation at withdrawal `τ`, and a countermodel showing mere modal
   contingency of survival does not rule out existential inertia without a
   substantive participatory dependence premise.
5. **Classical Non-Spatial Omnipresence (`PresenceFrame`)**:
   Separates physical light-cone reception (`receives`) and local record
   decoding from classical omnipresence by power, knowledge, and essence,
   while verifying that denying spatial/mereological containment adds
   genuine content beyond the three positive modes alone.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence

open DDF.Rivals.SimulationAndComputationalism
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Rivals.DeismAndNonIntervention
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open DDF.Physics.QuantumEntanglementAndBellInequality
open DDF.UnifiedReality.QuantumAndRelativity.ConwayKochenMonogamyAndNonSemialgebraicDPI
open DDF.CorruptionAndPrivation
open MeasureTheory
open scoped BigOperators

/-! ## Group 1: Hosting-to-Grounding Separation -/

/-- Under an explicit bridge from hardware hosting to explanatory priority,
any simulated entity fails the ungrounded-root condition `□⊥`. -/
theorem hosted_excludes_ground_box {B K P : Type*} (G : GroundOrder B K)
    (hosts : B → B → Prop)
    (edge : ∀ h x, hosts h x → G.prior h x)
    (V : P → Set B) {x : B} (hx : Simulated hosts x) :
    ¬ ModalFormula.satisfies (groundAccess G) V x (.box .bot) := by
  obtain ⟨h, hh⟩ := hx
  intro hbox
  exact ((ungrounded_iff_box_bot G V x).2 hbox) h (edge h x hh)

/-- Explicit 3-entity countermodel (`Fin 3`) showing the converse fails:
every hosting edge is a grounding edge, entity `1` hosts `0` and is itself a
terminal unsimulated host (`¬ Simulated hosts 1`), yet entity `1` still has a
deeper ground (`2`), while only entity `2` satisfies `Aseity G 2` (`present ∧ □⊥`). -/
theorem terminal_host_can_be_grounded :
    ∃ (G : GroundOrder (Fin 3) Unit) (hosts : Fin 3 → Fin 3 → Prop)
      (V : Unit → Set (Fin 3)),
      (∀ h x, hosts h x → G.prior h x) ∧
      hosts 1 0 ∧
      Simulated hosts 0 ∧
      ¬ Simulated hosts 1 ∧
      G.prior 2 1 ∧
      ¬ ModalFormula.satisfies (groundAccess G) V 1 (.box .bot) ∧
      Aseity G 2 ∧
      ModalFormula.satisfies (groundAccess G) V 2 (.box .bot) := by
  let G : GroundOrder (Fin 3) Unit :=
    { present := fun _ => True
      subsists := fun _ => True
      prior := fun a b => b.val < a.val
      properPrinciple := fun _ _ => False
      passive := fun _ _ => False }
  let hosts : Fin 3 → Fin 3 → Prop := fun h g => h = 1 ∧ g = 0
  let V : Unit → Set (Fin 3) := fun _ => ∅
  refine ⟨G, hosts, V, ?_, ⟨rfl, rfl⟩, ⟨1, rfl, rfl⟩, ?_, by decide, ?_, ?_, ?_⟩
  · rintro h x ⟨rfl, rfl⟩
    decide
  · rintro ⟨h, _, h0⟩
    exact absurd h0 (by decide)
  · intro hbox
    exact ((ungrounded_iff_box_bot G V 1).2 hbox) 2 (by decide)
  · refine ⟨trivial, fun p hp => ?_⟩
    fin_cases p <;> exact absurd hp (by decide)
  · exact (ungrounded_iff_box_bot G V 2).1 (fun p hp => by fin_cases p <;> exact absurd hp (by decide))

/-! ## Group 2: Seeded Local Machines, Bell/CHSH, Nonlocal Control, and Conway-Kochen -/

/-- Lift two deterministic `Machine`s and a common finite seed distribution `w`
into a finite `LocalModel`. No cryptographic pseudorandomness assumption is
needed: local dependence on the shared seed and local setting suffices. -/
noncomputable def seedModel {Λ X Y SA SB : Type*} [Fintype Λ]
    (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (ht : ∑ l, w l = 1)
    (a : Machine SA X Bool) (b : Machine SB Y Bool)
    (sa : Λ → SA) (sb : Λ → SB) : LocalModel Λ X Y where
  weight := w
  nonneg := hw
  total := ht
  alice x l := sign (a.read (a.step (sa l) x))
  bob y l := sign (b.read (b.step (sb l) y))
  alice_bound x l := by cases a.read (a.step (sa l) x) <;> norm_num [sign]
  bob_bound y l := by cases b.read (b.step (sb l) y) <;> norm_num [sign]

/-- Conditional seed probability given setting pair `(x, y)` under a joint
trial law `joint : Λ → X → Y → ℝ` with setting marginal `pSetting : X → Y → ℝ`. -/
noncomputable def priorGivenSettings {Λ X Y : Type*}
    (joint : Λ → X → Y → ℝ) (pSetting : X → Y → ℝ)
    (x : X) (y : Y) (l : Λ) : ℝ :=
  joint l x y / pSetting x y

/-- Observed correlation of two locally seeded deterministic machines under a
trial law `joint` and setting marginal `pSetting`. -/
noncomputable def observedSeededCorrelation {Λ X Y SA SB : Type*} [Fintype Λ]
    (joint : Λ → X → Y → ℝ) (pSetting : X → Y → ℝ)
    (a : Machine SA X Bool) (b : Machine SB Y Bool)
    (sa : Λ → SA) (sb : Λ → SB) (x : X) (y : Y) : ℝ :=
  ∑ l, priorGivenSettings joint pSetting x y l *
    (sign (a.read (a.step (sa l) x)) * sign (b.read (b.step (sb l) y)))

/-- Under measurement independence (`joint l x y = w l * pSetting x y`) on
positive-probability setting pairs, two locally seeded deterministic machines
obey `|CHSH| ≤ 2` and strictly cannot match the quantum spin singlet (`2√2`). -/
theorem seeded_local_machine_chsh_le_two {Λ X Y SA SB : Type*} [Fintype Λ]
    (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (ht : ∑ l, w l = 1)
    (joint : Λ → X → Y → ℝ) (pSetting : X → Y → ℝ)
    (a : Machine SA X Bool) (b : Machine SB Y Bool)
    (sa : Λ → SA) (sb : Λ → SB)
    (x₀ x₁ : X) (y₀ y₁ : Y)
    (hpos : ∀ x ∈ ({x₀, x₁} : Set X), ∀ y ∈ ({y₀, y₁} : Set Y), pSetting x y ≠ 0)
    (hind : ∀ l, ∀ x ∈ ({x₀, x₁} : Set X), ∀ y ∈ ({y₀, y₁} : Set Y),
      joint l x y = w l * pSetting x y) :
    |chsh (observedSeededCorrelation joint pSetting a b sa sb) x₀ x₁ y₀ y₁| ≤ 2 := by
  let M := seedModel w hw ht a b sa sb
  have hcorr : ∀ x ∈ ({x₀, x₁} : Set X), ∀ y ∈ ({y₀, y₁} : Set Y),
      observedSeededCorrelation joint pSetting a b sa sb x y = M.correlation x y := by
    intro x hx y hy
    simp only [observedSeededCorrelation, priorGivenSettings, LocalModel.correlation, M, seedModel]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hind l x hx y hy, mul_div_cancel_right₀ _ (hpos x hx y hy)]
  have hchsh :
      chsh (observedSeededCorrelation joint pSetting a b sa sb) x₀ x₁ y₀ y₁ =
        chsh M.correlation x₀ x₁ y₀ y₁ := by
    simp only [chsh]
    rw [hcorr x₀ (Or.inl rfl) y₀ (Or.inl rfl),
        hcorr x₀ (Or.inl rfl) y₁ (Or.inr rfl),
        hcorr x₁ (Or.inr rfl) y₀ (Or.inl rfl),
        hcorr x₁ (Or.inr rfl) y₁ (Or.inr rfl)]
  rw [hchsh]
  exact M.chsh_le_two x₀ x₁ y₀ y₁

/-- Corollary: no pair of locally seeded deterministic `Machine`s with a
measurement-independent finite seed distribution can reproduce the four
quantum spin-singlet Bell correlations. -/
theorem no_seeded_local_machine_for_singlet {Λ SA SB : Type*} [Fintype Λ]
    (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (ht : ∑ l, w l = 1)
    (a : Machine SA Bool Bool) (b : Machine SB Bool Bool)
    (sa : Λ → SA) (sb : Λ → SB) :
    ¬ ∀ x y, (seedModel w hw ht a b sa sb).correlation x y =
      singletCorrelation (if x then Real.pi / 2 else 0)
        (if y then 3 * Real.pi / 4 else Real.pi / 4) :=
  no_local_model_for_singlet (seedModel w hw ht a b sa sb)

/-- Nonlocal control: a single shared deterministic PR-box machine receiving
both settings `(x, y)` and a fair shared bit `r : Bool` yields fair local
marginals (`0`) on both sides and attains `CHSH = 4` (strictly exceeding both
the local bound `2` and Tsirelson's bound `2√2`). This pinpoints locality
rather than bare determinism or computation as the violated hypothesis. -/
noncomputable def centralAlice (_x _y r : Bool) : Bool := r
noncomputable def centralBob (x y r : Bool) : Bool := xor r (x && y)

noncomputable def centralCorrelation (x y : Bool) : ℝ :=
  ((1 / 2 : ℝ) * (sign (centralAlice x y false) * sign (centralBob x y false))) +
  ((1 / 2 : ℝ) * (sign (centralAlice x y true) * sign (centralBob x y true)))

theorem central_nonlocal_machine_reaches_four :
    (∀ x y, ((1 / 2 : ℝ) * sign (centralAlice x y false) +
             (1 / 2 : ℝ) * sign (centralAlice x y true)) = 0) ∧
    (∀ x y, ((1 / 2 : ℝ) * sign (centralBob x y false) +
             (1 / 2 : ℝ) * sign (centralBob x y true)) = 0) ∧
    chsh centralCorrelation false true false true = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    simp [centralAlice, sign]
  · intro x y
    cases x <;> cases y <;> norm_num [centralBob, sign]
  · norm_num [chsh, centralCorrelation, centralAlice, centralBob, sign]

/-- Noncontextual single-ray query machine bound: any deterministic machine
`m : Machine S (Fin 31) Bool` initialized from a random seed `s : Ω → S`
whose output depends only on the single ray query (not on the surrounding
triad context) has expected uniform Conway-Kochen pass rate at most `36 / 37`. -/
noncomputable def rayMachineColoring {S : Type*} (m : Machine S (Fin 31) Bool) (s : S) :
    Fin 31 → Bool :=
  fun r => m.read (m.step s r)

theorem seeded_noncontextual_ray_machine_le_36_37 {Ω S : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : Machine S (Fin 31) Bool) (seed : Ω → S)
    (hint : Integrable (fun ω => ckWeightedScore (fun _ => 1 / 37) (rayMachineColoring m (seed ω))) μ) :
    (∫ ω, ckWeightedScore (fun _ => 1 / 37) (rayMachineColoring m (seed ω)) ∂μ) ≤ 36 / 37 := by
  have hmem :
      (∫ ω, ckWeightedScore (fun _ => 1 / 37) (rayMachineColoring m (seed ω)) ∂μ) ∈
        DDF.FrontierDiscovery.QuantumContextualityKochenSpeckerAndRealism.mixedScores μ
          (ckWeightedScore fun _ => 1 / 37) :=
    ⟨fun ω => rayMachineColoring m (seed ω), hint, rfl⟩
  exact (ck_uniform_randomized_optimum μ).2 hmem

/-! ## Group 3: Three-Regime Causal Classification and Asymmetric Concurrence -/

/-- Horizontal variation of a response map `F : P → A → O` at fixed primary
condition `p`. -/
def VariesAt {P A O : Type*} (F : P → A → O) (p : P) : Prop :=
  ∃ a b, F p a ≠ F p b

/-- Existence of horizontal variation at some primary condition. -/
def Varies {P A O : Type*} (F : P → A → O) : Prop :=
  ∃ p, VariesAt F p

/-- Three exhaustive, pairwise-disjoint causal response regimes relative to a
designated full-primary condition `full : P`:
1. `strictOccasionalist`: creaturely input makes no horizontal difference at any fixed `p`.
2. `competingShares`: creaturely variation exists at partial `p`, but disappears at `full`.
3. `nonCompetingConcurrence`: creaturely horizontal variation persists under `full`. -/
def IsStrictOccasionalist {P A O : Type*} (F : P → A → O) : Prop :=
  ¬ Varies F

def IsCompetingShares {P A O : Type*} (F : P → A → O) (full : P) : Prop :=
  Varies F ∧ ¬ VariesAt F full

def IsNonCompetingConcurrence {P A O : Type*} (F : P → A → O) (full : P) : Prop :=
  VariesAt F full

/-- The three causal response regimes are exhaustive and pairwise disjoint for
every response map `F : P → A → O` and designated full condition `full : P`. -/
theorem three_causal_regimes_exhaustive_and_disjoint {P A O : Type*}
    (F : P → A → O) (full : P) :
    (IsStrictOccasionalist F ∨ IsCompetingShares F full ∨ IsNonCompetingConcurrence F full) ∧
    ¬ (IsStrictOccasionalist F ∧ IsCompetingShares F full) ∧
    ¬ (IsStrictOccasionalist F ∧ IsNonCompetingConcurrence F full) ∧
    ¬ (IsCompetingShares F full ∧ IsNonCompetingConcurrence F full) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hFull : VariesAt F full
    · exact Or.inr (Or.inr hFull)
    · by_cases hAny : Varies F
      · exact Or.inr (Or.inl ⟨hAny, hFull⟩)
      · exact Or.inl hAny
  · rintro ⟨h1, h2, _⟩
    exact h1 h2
  · rintro ⟨h1, h3⟩
    exact h1 ⟨full, h3⟩
  · rintro ⟨⟨_, hNotFull⟩, h3⟩
    exact hNotFull h3

/-- Witness 1 (Strict occasionalism): fixing divine direct production screens
off every creaturely input, yet an occasion-indexed divine policy reproduces
*any* target input-output table `target : A → O`. -/
theorem strict_occasionalist_witness_and_table_reproduction {A O : Type*}
    (target : A → O) :
    let F : O → A → Option O := fun d _ => some d
    IsStrictOccasionalist F ∧
    (∃ policy : A → O, ∀ a, F (policy a) a = some (target a)) := by
  refine ⟨?_, ⟨target, fun _ => rfl⟩⟩
  rintro ⟨d, a, b, hne⟩
  exact hne rfl

/-- Witness 2 (Competing zero-sum shares): `F(p, a) = p * d + (1 - p) * a`
preserves horizontal variation at `p = 1/2` but eliminates it at `full = 1`. -/
theorem competing_shares_witness (d : ℚ) :
    let F : ℚ → ℚ → ℚ := fun p a => p * d + (1 - p) * a
    IsCompetingShares F 1 := by
  refine ⟨⟨1 / 2, 0, 1, by norm_num⟩, ?_⟩
  rintro ⟨a, b, hne⟩
  apply hne
  ring

/-- Primary vertical sustenance status (binary: withdrawn vs. full support,
carrying no competing percentage share). -/
inductive SustenanceState where
  | withdrawn
  | full
  deriving DecidableEq

/-- Vertical non-competing concurrence response map at a fixed past state `s`:
withdrawing vertical support leaves no realized token (`none`), while full
vertical support realizes `some (law s a)`. -/
def verticalConcurrence {S A O : Type*} (law : S → A → O) (s : S) :
    SustenanceState → A → Option O
  | .withdrawn, _ => none
  | .full, a => some (law s a)

/-- Witness 3 (Non-competing vertical concurrence): withdrawal eliminates the
realized token, while full support preserves horizontal variation whenever two
creaturely acts differ under `law s`, illustrated also by the injective
secondary-causality witness `store_secondary_causality`. -/
theorem non_competing_concurrence_witness {S A O : Type*}
    (law : S → A → O) (s : S) {a₁ a₂ : A} (hdiff : law s a₁ ≠ law s a₂) :
    IsNonCompetingConcurrence (verticalConcurrence law s) .full ∧
    (∀ a, verticalConcurrence law s .withdrawn a = none) ∧
    SecondaryCausality storeOrder := by
  refine ⟨⟨a₁, a₂, fun h => hdiff (Option.some.inj h)⟩, fun _ => rfl, store_secondary_causality⟩

/-- Honest libertarian boundary lemma: if a complete divine decree `decree w`
functionally settles the creature's act `act w = f (decree w)` across every
admissible history `w`, then two histories sharing that complete decree cannot
differ in the act. -/
theorem fixed_decree_eliminates_alternative {W D A : Type*}
    (decree : W → D) (act : W → A) (f : D → A)
    (hdet : ∀ w, act w = f (decree w)) {w₁ w₂ : W} (heq : decree w₁ = decree w₂) :
    act w₁ = act w₂ := by
  rw [hdet w₁, hdet w₂, heq]

/-- Direct bridge connecting the exact same realized speech exercise token
from non-competing vertical concurrence (`verticalConcurrence (fun _ => speechUse) () .full`)
into `DDF.CorruptionAndPrivation.asymmetric_concurrence`: vertical support
varies horizontally between truthful and deceptive speech, collapses under
withdrawal, and sustains the bearer and speech power on the exact realized
deceptive exercise without intending its privative omission of truth. -/
theorem vertical_concurrence_asymmetric_privation_bridge :
    let speak := verticalConcurrence (fun (_ : Unit) (t : Testimony) => speechUse t) ()
    IsNonCompetingConcurrence speak .full ∧
    (∀ t, speak .withdrawn t = none) ∧
    ∃ (g : Concurrence Person CapacityKind SpeechGood)
      (adopts : Person → Exercise Person CapacityKind SpeechGood → Prop)
      (e : Exercise Person CapacityKind SpeechGood),
      speak .full .deceptive = some e ∧
      adopts e.power.bearer e ∧
      PrivativeCorruption (some e) ∧
      g.sustainsBearer e.power.bearer ∧
      g.sustainsPower e.power.toCreatedGood ∧
      ∃ r, e.power.due r ∧ ¬ e.realizes r ∧
        g.seeks e.power r ∧ ¬ g.intendsOmission e.power r := by
  let speak := verticalConcurrence (fun (_ : Unit) (t : Testimony) => speechUse t) ()
  have hdiff : speechUse .truthful ≠ speechUse .deceptive := by
    intro h
    have htr : (speechUse .truthful).realizes .truth := by simp [speechUse]
    rw [h] at htr
    simp [speechUse] at htr
  let g : Concurrence Person CapacityKind SpeechGood :=
    { sustainsBearer := fun _ => True
      sustainsPower := fun _ => True
      sustainsEveryBearer := fun _ => trivial
      sustainsEveryPower := fun _ => trivial
      seeks := fun p r => p.due r
      intendsOmission := fun _ _ => False
      seeksDue := fun _ _ h => h
      consistentIntention := fun _ _ _ h => h }
  let adopts : Person → Exercise Person CapacityKind SpeechGood → Prop :=
    fun b e => b = .speaker ∧ e = speechUse .deceptive
  have hAC := asymmetric_concurrence g adopts (speechUse .deceptive) ⟨rfl, rfl⟩ deception_lacks_truth
  obtain ⟨r, _, hdue, hnot, hseeks, hnotint⟩ := hAC.2.2
  exact ⟨⟨.truthful, .deceptive, fun h => hdiff (Option.some.inj h)⟩,
    fun _ => rfl,
    ⟨g, adopts, speechUse .deceptive, rfl, ⟨rfl, rfl⟩, deception_lacks_truth,
      hAC.1, hAC.2.1, r, hdue, hnot, hseeks, hnotint⟩⟩

/-! ## Group 4: Diachronic Conservatio vs. Walk-Away Deism and Existential Inertia -/

/-- A diachronic persistence frame over an ordered time type `T` (which may be
dense, requiring no next instant), ordinary contingencies `Ω`, and states `X`.
`none` denotes cessation of this individual bearer. -/
structure ConservatioFrame (T Ω X : Type*) [PartialOrder T] where
  birth : T
  ordinary : Ω → T → Option X
  birth_alive : ∀ ω, (ordinary ω birth).isSome = true
  birth_le : ∀ t, birth ≤ t
  absorbing : ∀ ω t₁ t₂, t₁ ≤ t₂ → ordinary ω t₁ = none → ordinary ω t₂ = none

namespace ConservatioFrame

variable {T Ω X : Type*} [PartialOrder T] (F : ConservatioFrame T Ω X)

/-- Walk-away (deist / existential-inertia) policy: ignores post-birth support. -/
def walk (_s : T → Prop) : Ω → T → Option X := F.ordinary

/-- Uninterrupted post-birth support up through `t`. -/
def covered (s : T → Prop) (t : T) : Prop :=
  ∀ u, u ≠ F.birth → u ≤ t → s u

/-- Continuously sustained (*conservatio*) policy: the creature persists at `t`
iff ordinary conditions preserve it and support has not been withdrawn at any
post-birth instant `u ≤ t`. -/
noncomputable def sustained (s : T → Prop) (ω : Ω) (t : T) : Option X := by
  classical
  exact if F.covered s t then F.ordinary ω t else none

/-- Existential inertia predicate: survival depends solely on ordinary causes. -/
def ExistentialInertia (P : (T → Prop) → Ω → T → Option X) : Prop :=
  ∀ s ω t, (P s ω t).isSome = (F.ordinary ω t).isSome

/-- *Per se* participatory dependence predicate: survival requires both
ordinary survival and uninterrupted post-birth support. -/
def PerSeDependence (P : (T → Prop) → Ω → T → Option X) : Prop :=
  ∀ s ω t, (P s ω t).isSome = true ↔ (F.ordinary ω t).isSome = true ∧ F.covered s t

theorem walk_satisfies_inertia : F.ExistentialInertia F.walk :=
  fun _ _ _ => rfl

theorem sustained_satisfies_perSe : F.PerSeDependence F.sustained := by
  classical
  intro s ω t
  unfold sustained
  by_cases hcov : F.covered s t
  · simp [hcov]
  · simp [hcov]

/-- Both policies produce the exact same initially created individual at birth
under every post-birth support schedule. -/
theorem same_birth (s : T → Prop) (ω : Ω) :
    F.sustained s ω F.birth = F.walk s ω F.birth := by
  classical
  have hcov : F.covered s F.birth := by
    intro u hne hle
    exact absurd (le_antisymm hle (F.birth_le u)) hne
  simp [sustained, walk, hcov]

/-- Under uninterrupted support everywhere, the sustained and walk-away
histories coincide pointwise across every contingency and every time. -/
theorem uninterrupted :
    F.sustained (fun _ => True) = F.walk (fun _ => True) := by
  classical
  funext ω t
  have hcov : F.covered (fun _ => True) t := fun _ _ _ => trivial
  simp [sustained, walk, hcov]

/-- Finite rational observation experiment over common ordinary contingencies `Ω`. -/
structure Experiment (Ω T X : Type*) [Fintype Ω] where
  prior : Ω → ℚ
  nonneg : ∀ ω, 0 ≤ prior ω
  total : ∑ ω, prior ω = 1
  observes : (T → Option X) → Bool

def Experiment.likelihood {Ω T X : Type*} [Fintype Ω]
    (A : Experiment Ω T X) (hist : Ω → T → Option X) : ℚ :=
  ∑ ω, if A.observes (hist ω) then A.prior ω else 0

/-- Exact empirical parity (`BF = 1`): under uninterrupted support, every
common finite observation experiment with nonzero likelihood gives Bayes factor
strictly equal to `1` between continuous *conservatio* and walk-away inertia. -/
theorem bf_one [Fintype Ω] (A : Experiment Ω T X)
    (hp : A.likelihood (F.walk (fun _ => True)) ≠ 0) :
    A.likelihood (F.sustained (fun _ => True)) /
      A.likelihood (F.walk (fun _ => True)) = 1 := by
  rw [F.uninterrupted]
  exact div_self hp

/-- Exact counterfactual divergence criterion: the two policies differ at `t`
iff the ordinary history is alive at `t` and support failed at some post-birth
instant `u ≤ t`. -/
theorem gap_iff (s : T → Prop) (ω : Ω) (t : T) :
    F.sustained s ω t ≠ F.walk s ω t ↔
      (F.ordinary ω t).isSome = true ∧ ∃ u, u ≠ F.birth ∧ u ≤ t ∧ ¬ s u := by
  classical
  by_cases hcov : F.covered s t
  · constructor
    · intro hne
      exfalso
      apply hne
      simp [sustained, walk, hcov]
    · rintro ⟨_, u, hne, hle, hns⟩
      exact absurd (hcov u hne hle) hns
  · have hex : ∃ u, u ≠ F.birth ∧ u ≤ t ∧ ¬ s u := by
      unfold covered at hcov
      push Not at hcov
      exact hcov
    constructor
    · intro hne
      refine ⟨?_, hex⟩
      have hnone : F.sustained s ω t = none := by simp [sustained, hcov]
      cases ho : F.ordinary ω t with
      | none =>
        exfalso
        exact hne (by simp [hnone, walk, ho])
      | some _ => rfl
    · rintro ⟨halive, _⟩ heq
      have hnone : F.sustained s ω t = none := by simp [sustained, hcov]
      rw [hnone, walk] at heq
      rw [← heq] at halive
      exact Bool.false_ne_true halive

end ConservatioFrame

/-- Linear-order specialization of withdrawal at a post-birth instant `τ`:
before `τ` the sustained history matches the ordinary history; at `τ` and every
instant thereafter, the sustained history is `none` while the walk-away history
continues exactly as ordinary causes allow. -/
theorem cut_exact {T Ω X : Type*} [LinearOrder T]
    (F : ConservatioFrame T Ω X) (τ : T) (hτ : F.birth < τ) (ω : Ω) :
    let s : T → Prop := fun u => u < τ
    (∀ t, t < τ → F.sustained s ω t = F.ordinary ω t) ∧
    (∀ t, τ ≤ t → F.sustained s ω t = none ∧ F.walk s ω t = F.ordinary ω t) := by
  classical
  intro s
  refine ⟨?_, ?_⟩
  · intro t ht
    have hcov : F.covered s t := fun u _ hut => lt_of_le_of_lt hut ht
    simp [ConservatioFrame.sustained, hcov]
  · intro t ht
    have hnot : ¬ F.covered s t := by
      intro hcov
      exact (lt_irrefl τ) (hcov τ (ne_of_gt hτ) ht)
    simp [ConservatioFrame.sustained, ConservatioFrame.walk, hnot]

/-- Countermodel to inferring *conservatio* from bare modal contingency alone:
two histories share the same birth; in one (`true`) the creature survives at
`t = 1` and in the other (`false`) it is destroyed, yet the walk-away policy
satisfies `ExistentialInertia`. Continuous sustenance requires a substantive
metaphysical premise (`PerSeDependence`), not mere contingency of survival. -/
theorem contingent_continuance_with_inertia :
    ∃ (F : ConservatioFrame ℕ Bool Unit),
      F.ExistentialInertia F.walk ∧
      (F.walk (fun _ => False) true 1).isSome = true ∧
      F.walk (fun _ => False) false 1 = none := by
  let F : ConservatioFrame ℕ Bool Unit :=
    { birth := 0
      ordinary := fun survives t => if t = 0 ∨ survives then some () else none
      birth_alive := fun _ => by simp
      birth_le := fun t => Nat.zero_le t
      absorbing := fun survives t₁ t₂ hle hnone => by
        by_cases hs : survives
        · simp [hs] at hnone
        · have ht₁ : t₁ ≠ 0 := by
            intro h0
            simp [h0] at hnone
          have ht₂ : t₂ ≠ 0 := by omega
          simp [hs, ht₂] }
  exact ⟨F, F.walk_satisfies_inertia, rfl, rfl⟩

/-! ## Group 5: Classical Non-Spatial Omnipresence vs. Light-Cone Horizons and Spatial Inclusion -/

/-- A typed presence frame distinguishing spacetime `Event`s, physical
`Observer`s, represented `Fact`s, and `Entity` individuals (such as `god` and
`world`), with explicit predicates for light-cone signal reception (`receives`),
divine knowledge (`knows`), active sustaining presence (`sustains`), causal
authority (`powerOver`), bodily occupation (`occupiesRegion`), and mereological
inclusion (`properPart`). -/
structure PresenceFrame (Event Observer Fact Entity Region : Type*) where
  receives : Event → Observer → Prop
  eventFact : Event → Fact
  trueFact : Fact → Prop
  actual : ∀ e, trueFact (eventFact e)
  powerOver : Event → Prop
  sustains : Event → Prop
  knows : Fact → Prop
  god : Entity
  world : Entity
  occupiesRegion : Entity → Region → Prop
  properPart : Entity → Entity → Prop

namespace PresenceFrame

variable {Event Observer Fact Entity Region : Type*}
  (F : PresenceFrame Event Observer Fact Entity Region)

/-- Classical Aquinate triad (power, knowledge/presence, sustaining essence)
plus omniscience over represented facts. -/
def triadAndKnowledge : Prop :=
  (∀ e, F.powerOver e ∧ F.knows (F.eventFact e) ∧ F.sustains e) ∧
  (∀ p, F.knows p ↔ F.trueFact p)

/-- Classical non-spatial, non-composite omnipresence: adds denial of bodily
regional occupation and denial of mereological inclusion (`properPart world god`). -/
def classicalNonSpatialOmni : Prop :=
  F.triadAndKnowledge ∧
  (∀ r, ¬ F.occupiesRegion F.god r) ∧
  ¬ F.properPart F.world F.god

/-- Horizon separation theorem: if every physical observer has at least one
event outside their past light-cone reception set, then under classical
omnipresence every observer faces an event that God sustains and knows without
that observer receiving any signal from it, and no observer's reception set
captures divine knowledge. -/
theorem horizon_separation (h : F.triadAndKnowledge)
    (outside : ∀ observer, ∃ e, ¬ F.receives e observer) :
    (∀ observer, ∃ e, F.sustains e ∧ F.knows (F.eventFact e) ∧ ¬ F.receives e observer) ∧
    ¬ ∃ observer, ∀ e, F.knows (F.eventFact e) → F.receives e observer := by
  constructor
  · intro observer
    obtain ⟨e, he⟩ := outside observer
    exact ⟨e, (h.1 e).2.2, (h.2 _).2 (F.actual e), he⟩
  · rintro ⟨observer, hread⟩
    obtain ⟨e, he⟩ := outside observer
    exact he (hread e ((h.2 _).2 (F.actual e)))

end PresenceFrame

/-- Local-decoder impossibility: if two admissible histories produce the exact
same local record for an observer while disagreeing on a distant fact, then no
decoder acting on the local record alone can correctly report that fact in both
histories. -/
theorem no_local_decoder {History Record : Type*}
    (localRecord : History → Record) (distantFact : History → Bool)
    (h₁ h₂ : History) (hsame : localRecord h₁ = localRecord h₂)
    (hdiff : distantFact h₁ ≠ distantFact h₂) :
    ¬ ∃ decode : Record → Bool,
      decode (localRecord h₁) = distantFact h₁ ∧ decode (localRecord h₂) = distantFact h₂ := by
  rintro ⟨decode, hd₁, hd₂⟩
  apply hdiff
  rw [← hd₁, ← hd₂, hsame]

/-- Joint separation and mereological underdetermination witness:
1. There exists a nonempty `PresenceFrame` satisfying classical non-spatial
   omnipresence (`triadAndKnowledge`, no divine bodily occupation, no
   `properPart world god`) while the world occupies a region and every observer
   faces an inaccessible outside-horizon event.
2. There also exists a second `PresenceFrame` with identical access, sustenance,
   and knowledge where `properPart world god` holds, proving that the three
   positive modes alone underdetermine mereological containment until classical
   non-composition is stated explicitly. -/
theorem joint_separation_and_mereological_underdetermination :
    (∃ F : PresenceFrame Bool Bool Bool Bool Unit,
      F.classicalNonSpatialOmni ∧
      (∃ r, F.occupiesRegion F.world r) ∧
      (∀ obs, ∃ e, ¬ F.receives e obs) ∧
      (∀ obs, ∃ e, F.sustains e ∧ F.knows (F.eventFact e) ∧ ¬ F.receives e obs) ∧
      ¬ ∃ obs, ∀ e, F.knows (F.eventFact e) → F.receives e obs) ∧
    (∃ F : PresenceFrame Bool Bool Bool Bool Unit,
      F.triadAndKnowledge ∧
      F.properPart F.world F.god ∧
      (∀ obs, ∃ e, ¬ F.receives e obs)) := by
  let F₁ : PresenceFrame Bool Bool Bool Bool Unit :=
    { receives := fun e obs => e = obs
      eventFact := fun _ => true
      trueFact := fun p => p = true
      actual := fun _ => rfl
      powerOver := fun _ => True
      sustains := fun _ => True
      knows := fun p => p = true
      god := true
      world := false
      occupiesRegion := fun ent _ => ent = false
      properPart := fun _ _ => False }
  have htriad₁ : F₁.triadAndKnowledge := ⟨fun _ => ⟨trivial, rfl, trivial⟩, fun _ => Iff.rfl⟩
  have hout₁ : ∀ obs, ∃ e, ¬ F₁.receives e obs := fun obs => ⟨!obs, by cases obs <;> decide⟩
  have hsep₁ := F₁.horizon_separation htriad₁ hout₁
  let F₂ : PresenceFrame Bool Bool Bool Bool Unit :=
    { F₁ with properPart := fun x y => x = false ∧ y = true }
  have htriad₂ : F₂.triadAndKnowledge := ⟨fun _ => ⟨trivial, rfl, trivial⟩, fun _ => Iff.rfl⟩
  have hout₂ : ∀ obs, ∃ e, ¬ F₂.receives e obs := fun obs => ⟨!obs, by cases obs <;> decide⟩
  refine ⟨⟨F₁, ⟨htriad₁, fun _ h => Bool.noConfusion h, id⟩, ⟨(), rfl⟩, hout₁, hsep₁.1, hsep₁.2⟩,
          ⟨F₂, htriad₂, ⟨rfl, rfl⟩, hout₂⟩⟩

/-! ## Master Summary Theorems -/

/-- Master synthesis 1 (Simulation Limits, Hosting vs. Aseity, and Seeded Local
Machine Boundaries): bundles the heterogeneous census repair, Kipping gap,
recursive hierarchy bound, reversible fiber-profile characterization, exact
qubit and reversible workspace floors, hosting-vs.-`□⊥` separation, nonlocal
PR-box control, and noncontextual 31-ray machine ceiling. -/
theorem simulation_limits_and_locality_master :
    (∀ (q : ℚ) (n : ℕ), q - q * uniformShare 1 n = q / ((n : ℚ) + 1)) ∧
    (∀ (n m : ℕ), Nonempty (QReg n →ₗᵢ[ℂ] QReg m) ↔ n ≤ m) ∧
    (∃ (G : GroundOrder (Fin 3) Unit) (hosts : Fin 3 → Fin 3 → Prop)
      (V : Unit → Set (Fin 3)),
      (∀ h x, hosts h x → G.prior h x) ∧
      hosts 1 0 ∧ Simulated hosts 0 ∧ ¬ Simulated hosts 1 ∧ G.prior 2 1 ∧
      ¬ ModalFormula.satisfies (groundAccess G) V 1 (.box .bot) ∧
      Aseity G 2 ∧ ModalFormula.satisfies (groundAccess G) V 2 (.box .bot)) ∧
    (chsh centralCorrelation false true false true = 4) ∧
    (∀ {Λ SA SB : Type} [Fintype Λ]
      (w : Λ → ℝ) (hw : ∀ l, 0 ≤ w l) (ht : ∑ l, w l = 1)
      (a : Machine SA Bool Bool) (b : Machine SB Bool Bool)
      (sa : Λ → SA) (sb : Λ → SB),
      ¬ ∀ x y, (seedModel w hw ht a b sa sb).correlation x y =
        singletCorrelation (if x then Real.pi / 2 else 0)
          (if y then 3 * Real.pi / 4 else Real.pi / 4)) := by
  exact ⟨two_model_share_gap, exact_qubit_register_iff, terminal_host_can_be_grounded,
    central_nonlocal_machine_reaches_four.2.2,
    fun w hw ht a b sa sb => no_seeded_local_machine_for_singlet w hw ht a b sa sb⟩

/-- Master synthesis 2 (Diachronic *Conservatio*, Three-Regime Non-Competing
Concurrence, Asymmetric Privation Linkage, and Classical Non-Spatial
Omnipresence): bundles the exhaustive three-regime causal partition, vertical
concurrence linkage to `asymmetric_concurrence`, existential-inertia countermodel
(plus `BF = 1` empirical parity under uninterrupted sustenance), and the
horizon/mereological separation witness for classical omnipresence. -/
theorem conservatio_concurrence_and_omnipresence_master :
    (∀ (d : ℚ), IsCompetingShares (fun p a => p * d + (1 - p) * a) 1) ∧
    (let speak := verticalConcurrence (fun (_ : Unit) (t : Testimony) => speechUse t) ();
      IsNonCompetingConcurrence speak .full ∧
      (∀ t, speak .withdrawn t = none) ∧
      ∃ (g : Concurrence Person CapacityKind SpeechGood)
        (adopts : Person → Exercise Person CapacityKind SpeechGood → Prop)
        (e : Exercise Person CapacityKind SpeechGood),
        speak .full .deceptive = some e ∧
        adopts e.power.bearer e ∧
        PrivativeCorruption (some e) ∧
        g.sustainsBearer e.power.bearer ∧
        g.sustainsPower e.power.toCreatedGood ∧
        ∃ r, e.power.due r ∧ ¬ e.realizes r ∧
          g.seeks e.power r ∧ ¬ g.intendsOmission e.power r) ∧
    (∃ (F : ConservatioFrame ℕ Bool Unit),
      F.ExistentialInertia F.walk ∧
      (F.walk (fun _ => False) true 1).isSome = true ∧
      F.walk (fun _ => False) false 1 = none) ∧
    ((∃ F : PresenceFrame Bool Bool Bool Bool Unit,
        F.classicalNonSpatialOmni ∧
        (∃ r, F.occupiesRegion F.world r) ∧
        (∀ obs, ∃ e, ¬ F.receives e obs) ∧
        (∀ obs, ∃ e, F.sustains e ∧ F.knows (F.eventFact e) ∧ ¬ F.receives e obs) ∧
        ¬ ∃ obs, ∀ e, F.knows (F.eventFact e) → F.receives e obs) ∧
     (∃ F : PresenceFrame Bool Bool Bool Bool Unit,
        F.triadAndKnowledge ∧
        F.properPart F.world F.god ∧
        (∀ obs, ∃ e, ¬ F.receives e obs))) := by
  exact ⟨competing_shares_witness, vertical_concurrence_asymmetric_privation_bridge,
    contingent_continuance_with_inertia, joint_separation_and_mereological_underdetermination⟩

end DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
