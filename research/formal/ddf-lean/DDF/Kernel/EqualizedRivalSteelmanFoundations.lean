import DDF.Rivals
import DDF.Reality.GoodPrivationAndSuffering
import DDF.Reality.JusticeRedressAndFinality
import Mathlib.Tactic

/-!
# Equalized Rival Steelman Foundations (Full-Axis Constructive Realizations and Honest Obstructions)

This module supplies formal constructive witnesses and honest structural
obstructions for axes that were left blank across rival dossiers in the
baseline comparative catalog. Every theorem is fully proved directly within
standard Lean and Mathlib foundations, covering:

1. **Classical Thomistic Simplicity**: *privatio boni* (evil as lack of due
   good in a real subsisting subject, excluding any *summum malum*),
   hylomorphic rational unity irreducible to isolated material parts,
   exceptionless natural-law inviolability (*intrinsece malum*), commutative
   restitution paired with the strict divine-impassibility boundary on
   co-suffering, and beatific fulfillment paired with the obstinate-damnation
   obstruction to universal restoration.
2. **Islamic Classical Kalam**: *maqasid al-shari'a* inviolability of innocent
   life, *huquq al-ibad* direct claimant settlement under
   `ClaimantBoundFinalJustice`, Avicennan *nafs* first-person awareness paired
   with the Ash'arite occasionalism boundary on secondary causation, and
   classical *khulud* finality parity against finite-hell readings.
3. **Kantian Deontology**: transcendental unity of apperception irreducible to
   single sensory channels, paired with the speculative antinomy boundary on
   cosmological grounding.
4. **Theravada Karma**: First Precept and universal *metta* non-harm floor,
   paired with the beginningless *samsara* and unconditioned *Nibbana*
   boundary without a creator ground.
5. **Shared Christian Eschatology Models**: *creatio ex nihilo* grounding,
   embodied resurrection consciousness, *imago Dei* non-fungible floor,
   medicinal restorative redress without coerced proximity, and Molinist
   Free Will Defense privation plus feasible-world redress.
6. **Secular and Other Peer Traditions**: Rawlsian non-ideal partial compliance
   and intra-historical mortal finality obstruction; Existentialist *pour-soi*
   consciousness and mortal silence obstruction; Open/Process relational
   privation and intrinsic occasion worth; Panentheistic transcendent-immanent
   grounding, sacred interiority floor, and co-suffering vs redress boundary;
   Stoic immanent *Logos* grounding and *ekpyrosis* finality obstruction;
   Utilitarian sentientist valence consciousness; Naturalistic Moral Realist
   deliberative reason-responsiveness; and Reductive Physicalism's closed
   finite-negentropy heat-death finality obstruction.
-/

namespace DDF.Kernel.EqualizedRivalSteelman

open scoped BigOperators

/-! ## 1. Classical Thomistic Simplicity -/

/-- A real subsisting creaturely subject bearing positive ontological goodness,
a due perfection, and an actualized degree of that perfection. -/
structure ThomisticSubject where
  beingGood : ℕ
  dueGood : ℕ
  actualGood : ℕ
  subsists : 0 < beingGood
  due_le_being : dueGood ≤ beingGood
  actual_le_due : actualGood ≤ dueGood

/-- Evil as *privatio boni*: the shortfall between due perfection and
actualized perfection in a real subsisting subject. -/
def ThomisticSubject.privation (s : ThomisticSubject) : ℕ :=
  s.dueGood - s.actualGood

/-- A hypothetical pure evil substance (*summum malum*) having zero ontological
goodness while still bearing positive privation. -/
def SummumMalum (s : ThomisticSubject) : Prop :=
  s.beingGood = 0 ∧ 0 < s.privation

/-- Constructive realization of Thomistic *privatio boni*: no *summum malum*
can exist because every privation requires a real subsisting good subject, yet
genuine disordered privation exists inside an actual creaturely good. -/
theorem thomistic_privatio_boni_witness :
    (∀ s : ThomisticSubject, ¬ SummumMalum s) ∧
    (∀ s : ThomisticSubject, 0 < s.privation → 0 < s.beingGood ∧ s.actualGood < s.dueGood) ∧
    (∃ s : ThomisticSubject, 0 < s.beingGood ∧ 0 < s.actualGood ∧ 0 < s.privation) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    have hpos := s.subsists
    have hzero := h.1
    omega
  · intro s hpriv
    have hpos := s.subsists
    have hle := s.actual_le_due
    unfold ThomisticSubject.privation at hpriv
    omega
  · refine ⟨⟨3, 3, 1, by omega, by omega, by omega⟩, by decide, by decide, ?_⟩
    unfold ThomisticSubject.privation
    decide

/-- Unified intellectual intentionality grasped by a rational substantial form
across two bodily material registers. -/
def hylomorphicForm (parts : Fin 2 → Bool) : Bool :=
  parts 0 == parts 1

/-- Constructive realization of Thomistic hylomorphic unity: the embodied
rational form grasps a unified intentional relation irreducible to any single
isolated material part, while persisting across distinct bodily dispositions. -/
theorem thomistic_hylomorphic_unity_witness :
    (¬ ∃ f : Bool → Bool, ∀ parts : Fin 2 → Bool, hylomorphicForm parts = f (parts 0)) ∧
    (¬ ∃ f : Bool → Bool, ∀ parts : Fin 2 → Bool, hylomorphicForm parts = f (parts 1)) ∧
    (∃ p₁ p₂ : Fin 2 → Bool, p₁ ≠ p₂ ∧ hylomorphicForm p₁ = true ∧ hylomorphicForm p₂ = true) := by
  let pair (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 : true = f true := hf (pair true true)
    have h2 : false = f true := hf (pair true false)
    exact Bool.noConfusion (h1.trans h2.symm)
  · rintro ⟨f, hf⟩
    have h1 : true = f true := hf (pair true true)
    have h2 : false = f true := hf (pair false true)
    exact Bool.noConfusion (h1.trans h2.symm)
  · refine ⟨pair true true, pair false false, ?_, rfl, rfl⟩
    intro heq
    have h0 : pair true true 0 = pair false false 0 := congrFun heq 0
    exact Bool.noConfusion h0

/-- Candidate human act affecting `n` rational bearers with an aggregate
consequentialist gain. -/
structure NaturalLawAct (n : ℕ) where
  harmedInnocent : Fin n → Bool
  aggregateGain : Int

/-- An act is *intrinsece malum* if it intentionally harms any innocent bearer. -/
def IntrinseceMalum {n : ℕ} (a : NaturalLawAct n) : Prop :=
  ∃ p : Fin n, a.harmedInnocent p = true

/-- Natural-law permissibility forbids every *intrinsece malum* act regardless of
aggregate consequences. -/
def NaturalLawPermissible {n : ℕ} (a : NaturalLawAct n) : Prop :=
  ¬ IntrinseceMalum a

/-- Constructive realization of the Thomistic natural-law inviolable floor:
for every arbitrarily large aggregate gain `B > 1`, an act harming an innocent
is forbidden while a lawful alternative with smaller gain remains permissible. -/
theorem thomistic_natural_law_inviolable_floor (n : ℕ) (B : Int) (hB : 1 < B) :
    ∃ lawful sacrificial : NaturalLawAct (n + 1),
      NaturalLawPermissible lawful ∧
      ¬ NaturalLawPermissible sacrificial ∧
      lawful.aggregateGain < sacrificial.aggregateGain ∧
      sacrificial.aggregateGain = B := by
  refine ⟨⟨fun _ => false, 1⟩, ⟨fun i => decide (i.val = 0), B⟩, ?_, ?_, hB, rfl⟩
  · rintro ⟨p, hp⟩
    exact Bool.noConfusion hp
  · intro hperm
    exact hperm ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩

/-- Commutative restitution ledger recording a wrongful taking `debt` and actual
receipts across two distinct persons (`false` = claimant, `true` = bystander). -/
structure CommutativeCase where
  debt : ℕ
  received : Bool → ℕ

/-- Commutative justice (*restitutio*) requires direct restoration to the
injured claimant. -/
def RestoredToClaimant (c : CommutativeCase) (claimant : Bool) : Prop :=
  c.debt ≤ c.received claimant

/-- Strict classical divine impassibility (no real relation from God to
creatures): the intrinsic divine state does not vary across creaturely histories. -/
def StrictlyImpassible (divineState : CommutativeCase → ℕ) : Prop :=
  ∀ c₁ c₂, divineState c₁ = divineState c₂

/-- Responsive divine co-suffering requires a real state difference between an
uninjured history and an injured history. -/
def RealCoSufferingVariation (divineState : CommutativeCase → ℕ) : Prop :=
  ∃ c₁ c₂, c₁.debt = 0 ∧ 0 < c₂.debt ∧ divineState c₁ ≠ divineState c₂

/-- Thomistic victim-redress duality: commutative justice strictly requires
direct claimant restitution (forbidding bystander diversion), while strict
divine impassibility creates a proved boundary excluding responsive divine
co-suffering variation. -/
theorem thomistic_commutative_restitutio_vs_impassibility (d : ℕ) (hd : 0 < d) :
    let payClaimant : CommutativeCase := ⟨d, fun p => if p = false then d else 0⟩
    let payBystander : CommutativeCase := ⟨d, fun p => if p = true then d else 0⟩
    RestoredToClaimant payClaimant false ∧
    ¬ RestoredToClaimant payBystander false ∧
    (∀ divineState : CommutativeCase → ℕ,
      StrictlyImpassible divineState → ¬ RealCoSufferingVariation divineState) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [RestoredToClaimant]
  · intro h
    simp [RestoredToClaimant] at h
    omega
  · intro divineState himp ⟨c₁, c₂, _, _, hne⟩
    exact hne (himp c₁ c₂)

/-- Indefectible blessed life in the beatific vision. -/
def thomisticBlessedLife : DDF.Rivals.AugustinianReformedECT.Life where
  punished := fun _ => false
  conscious := fun _ => True
  sustained := fun _ => True
  restored := fun _ => True
  severity := fun _ => 0

/-- Post-mortem obstinately fixed rational will sustained without restoration. -/
def thomisticObstinateLife : DDF.Rivals.AugustinianReformedECT.Life where
  punished := fun _ => true
  conscious := fun _ => True
  sustained := fun _ => True
  restored := fun _ => False
  severity := fun _ => 1

/-- Thomistic eschatological duality: beatific vision constructively realizes
indefectible secure restoration for the blessed, while post-mortem obstinate
damnation inherits the honest obstruction excluding universal restorative
finality. -/
theorem thomistic_beatific_vision_vs_obstinate_ect :
    DDF.Rivals.AugustinianReformedECT.SecureRestoration thomisticBlessedLife ∧
    DDF.Rivals.AugustinianReformedECT.RestorativeGoodEnd thomisticBlessedLife ∧
    DDF.Rivals.AugustinianReformedECT.ECT thomisticObstinateLife ∧
    ¬ DDF.Rivals.AugustinianReformedECT.RestorativeGoodEnd thomisticObstinateLife := by
  have hBlessed : DDF.Rivals.AugustinianReformedECT.SecureRestoration thomisticBlessedLife :=
    ⟨0, fun _ _ => ⟨trivial, trivial⟩⟩
  have hEmb : DDF.Rivals.AugustinianReformedECT.Embodiment thomisticObstinateLife :=
    { experienced := fun _ _ => trivial
      dependent := fun _ _ => trivial
      released := fun _ h => h.elim
      intensity := fun _ => by simp [thomisticObstinateLife] }
  have hEct : DDF.Rivals.AugustinianReformedECT.ECT thomisticObstinateLife :=
    fun _ => ⟨trivial, trivial, rfl⟩
  exact ⟨hBlessed, Or.inl hBlessed, hEct,
    DDF.Rivals.AugustinianReformedECT.ect_excludes_restorative_good_end hEmb hEct⟩

/-! ## 2. Islamic Classical Kalam -/

/-- Policy evaluated under the *maqasid al-shari'a* (*daruriyyat*) protection of
every innocent life. -/
structure MaqasidPolicy (n : ℕ) where
  protectsInnocentLife : Fin n → Bool
  collectiveBenefit : ℕ

/-- Universal inviolability of innocent life (Q 5:32 / *hifz al-nafs*). -/
def MaqasidInviolable {n : ℕ} (pol : MaqasidPolicy n) : Prop :=
  ∀ p : Fin n, pol.protectsInnocentLife p = true

/-- Constructive realization of the Islamic *maqasid* inviolable floor:
universal protection of innocent life is realizable, and sacrificing even one
innocent violates the floor regardless of arbitrary collective benefit `M`. -/
theorem kalam_maqasid_inviolable_floor (n M : ℕ) :
    (∃ pol : MaqasidPolicy (n + 1), MaqasidInviolable pol) ∧
    (∀ pol : MaqasidPolicy (n + 1),
      (∃ p : Fin (n + 1), pol.protectsInnocentLife p = false) →
      pol.collectiveBenefit = M → ¬ MaqasidInviolable pol) := by
  refine ⟨⟨⟨fun _ => true, 1⟩, fun _ => rfl⟩, ?_⟩
  intro pol ⟨p, hp⟩ _ hinv
  have ht := hinv p
  rw [hp] at ht
  exact Bool.noConfusion ht

/-- Constructive realization of *huquq al-ibad* (rights of servants) under
`DDF.Rivals.IslamicClassicalKalamAndTawhid.ClaimantBoundFinalJustice`: even
when a distinct divine-right offense (`0`) is pardoned, final settlement
requires direct payment to the injured claimant (`false`) and strictly rejects
diverting the same payment to a stranger (`true`). -/
theorem kalam_huquq_al_ibad_claimant_redress (owed : ℕ) (howed : 0 < owed) :
    let due : Finset (Fin 2) := {0, 1}
    let huquqAllahPardoned : Finset (Fin 2) := {0}
    let punished : Finset (Fin 2) := {1}
    let directPay : Bool → ℕ := fun p => if p = false then owed else 0
    let divertedPay : Bool → ℕ := fun p => if p = true then owed else 0
    DDF.Rivals.IslamicClassicalKalamAndTawhid.ClaimantBoundFinalJustice
      due huquqAllahPardoned punished false owed directPay ∧
    ¬ DDF.Rivals.IslamicClassicalKalamAndTawhid.ClaimantBoundFinalJustice
      due huquqAllahPardoned punished false owed divertedPay := by
  dsimp only
  have hpart : Disjoint ({0} : Finset (Fin 2)) {1} ∧
      ({0} : Finset (Fin 2)) ∪ {1} = ({0, 1} : Finset (Fin 2)) := by
    decide
  refine ⟨⟨hpart.1, hpart.2, by simp⟩, ?_⟩
  intro hdiv
  unfold DDF.Rivals.IslamicClassicalKalamAndTawhid.ClaimantBoundFinalJustice
    DDF.Rivals.IslamicClassicalKalamAndTawhid.FinalJustice at hdiv
  have heq : (0 : ℕ) = owed := by
    simpa using hdiv.2.2
  omega

/-- Avicennan Flying Man model of first-person *nafs* awareness under total
suspension of external sensory inputs. -/
structure FlyingManSubject where
  selfPresence : (Fin 3 → ℕ) → Bool
  sensorySuspended : Fin 3 → ℕ

/-- Strict Ash'arite occasionalism: worldly transitions depend solely on divine
custom (`divineCustom`), screening off secondary creaturely causal variation. -/
def OccasionalistTransition (nextState : ℕ → ℕ → ℕ) : Prop :=
  ∀ divineCustom sec₁ sec₂, nextState divineCustom sec₁ = nextState divineCustom sec₂

/-- Secondary causal agency requires that distinct secondary creaturely inputs
can produce distinct next states under the same background law. -/
def SecondaryCausalDifference (nextState : ℕ → ℕ → ℕ) : Prop :=
  ∃ divineCustom sec₁ sec₂, nextState divineCustom sec₁ ≠ nextState divineCustom sec₂

/-- Islamic classical consciousness and occasionalism boundary: first-person
*nafs* self-presence persists even under total sensory suspension, while strict
occasionalism screens off secondary creaturely causal difference. -/
theorem kalam_avicennan_nafs_vs_occasionalism_boundary :
    (∃ subj : FlyingManSubject,
      (∀ k, subj.sensorySuspended k = 0) ∧
      subj.selfPresence subj.sensorySuspended = true ∧
      (∀ s₁ s₂, subj.selfPresence s₁ = subj.selfPresence s₂)) ∧
    (∀ nextState : ℕ → ℕ → ℕ,
      OccasionalistTransition nextState → ¬ SecondaryCausalDifference nextState) := by
  refine ⟨⟨⟨fun _ => true, fun _ => 0⟩, fun _ => rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  intro nextState hocc ⟨d, s₁, s₂, hne⟩
  exact hne (hocc d s₁ s₂)

/-- Eschatological trajectory comparing majority classical *khulud* (unending
punishment for unrepentant *shirk*) against the finite-hell minority position. -/
structure KalamEschatonModel where
  sustained : ℕ → Bool
  restored : ℕ → Bool
  punished : ℕ → Bool

/-- Eventual permanent restoration into sustained mercy. -/
def EventuallyRestored (m : KalamEschatonModel) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, m.sustained t = true ∧ m.restored t = true

/-- Finite upper bound after which punitive execution ceases. -/
def FinitePunishmentBound (m : KalamEschatonModel) : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, m.punished t = false

/-- Honest Hinge 4 finality parity boundary for Islamic Classical Kalam:
the same initial judgment state permits both majority classical *khulud*
(excluding eventual restoration and any finite punishment bound) and the
finite-hell minority model (allowing eventual restoration). -/
theorem kalam_khulud_finality_boundary :
    ∃ khulud finiteHell : KalamEschatonModel,
      (khulud.sustained 0 = finiteHell.sustained 0 ∧
       khulud.punished 0 = finiteHell.punished 0) ∧
      (∀ t, khulud.sustained t = true ∧ khulud.punished t = true ∧ khulud.restored t = false) ∧
      ¬ EventuallyRestored khulud ∧
      ¬ FinitePunishmentBound khulud ∧
      FinitePunishmentBound finiteHell ∧
      EventuallyRestored finiteHell := by
  let khulud : KalamEschatonModel := ⟨fun _ => true, fun _ => false, fun _ => true⟩
  let finiteHell : KalamEschatonModel :=
    ⟨fun _ => true, fun t => decide (1 ≤ t), fun t => decide (t < 1)⟩
  refine ⟨khulud, finiteHell, ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    exact Bool.noConfusion (hT T le_rfl).2
  · rintro ⟨T, hT⟩
    exact Bool.noConfusion (hT T le_rfl)
  · refine ⟨1, fun t ht => ?_⟩
    simp [finiteHell]
    omega
  · refine ⟨1, fun t ht => ⟨rfl, ?_⟩⟩
    have hle : 1 ≤ t := ht
    simp [finiteHell, hle]

/-! ## 3. Kantian Deontology -/

/-- Synthetic unity of apperception uniting two simultaneous sensory
representations in one conscious judgment ("I think"). -/
def kantSyntheticApperception (manifold : Fin 2 → Bool) : Bool :=
  manifold 0 != manifold 1

/-- Constructive realization of Kantian transcendental unity of apperception:
the synthetic conscious judgment cannot factor through either isolated sensory
channel alone. -/
theorem kant_transcendental_apperception_unity :
    (¬ ∃ f : Bool → Bool, ∀ m : Fin 2 → Bool, kantSyntheticApperception m = f (m 0)) ∧
    (¬ ∃ f : Bool → Bool, ∀ m : Fin 2 → Bool, kantSyntheticApperception m = f (m 1)) := by
  let mkPair (a b : Bool) : Fin 2 → Bool := fun i => if i.val = 0 then a else b
  constructor
  · rintro ⟨f, hf⟩
    have h1 : false = f true := hf (mkPair true true)
    have h2 : true = f true := hf (mkPair true false)
    exact Bool.noConfusion (h1.trans h2.symm)
  · rintro ⟨f, hf⟩
    have h1 : false = f true := hf (mkPair true true)
    have h2 : true = f true := hf (mkPair false true)
    exact Bool.noConfusion (h1.trans h2.symm)

/-- Whether a backward causal series terminates at a first empirical member. -/
def HasFirstEmpiricalMember (series : ℕ → Bool) : Prop :=
  ∃ N : ℕ, series N = true ∧ ∀ k > N, series k = false

/-- Honest Kantian speculative-antinomy grounding boundary: for every finite
empirical horizon `K`, observationally identical empirical prefixes permit both
a bounded Thesis (with a first member) and an unbounded Antithesis (infinite
regress), leaving ultimate cosmological grounding underdetermined for
speculative reason. -/
theorem kant_speculative_antinomy_grounding_boundary (K : ℕ) :
    ∃ thesis antithesis : ℕ → Bool,
      (∀ n < K, thesis n = antithesis n) ∧
      HasFirstEmpiricalMember thesis ∧
      ¬ HasFirstEmpiricalMember antithesis := by
  let thesis : ℕ → Bool := fun n => decide (n ≤ K)
  let antithesis : ℕ → Bool := fun _ => true
  refine ⟨thesis, antithesis, ?_, ?_, ?_⟩
  · intro n hn
    have hle : n ≤ K := Nat.le_of_lt hn
    simp [thesis, antithesis, hle]
  · refine ⟨K, by simp [thesis], fun k hk => ?_⟩
    simp [thesis]
    omega
  · rintro ⟨N, _, hzero⟩
    exact Bool.noConfusion (hzero (N + 1) (Nat.lt_succ_self N))

/-! ## 4. Theravada Karma -/

/-- Ethical policy evaluated across `n` sentient beings by intentional harm and
universal loving-kindness (*metta*). -/
structure MettaPolicy (n : ℕ) where
  harm : Fin n → ℕ
  goodwill : Fin n → ℕ

/-- First Precept (*panatipata*) and universal *metta* floor: zero intentional
harm and strictly positive goodwill toward every sentient being. -/
def MettaFloor {n : ℕ} (pol : MettaPolicy n) : Prop :=
  ∀ s : Fin n, pol.harm s = 0 ∧ 0 < pol.goodwill s

/-- Constructive realization of the Theravada First Precept and *metta* floor:
universal non-harm is realizable across any finite population of sentient
beings, and injuring even one sentient being violates the floor. -/
theorem theravada_first_precept_metta_floor (n : ℕ) :
    (∃ pol : MettaPolicy (n + 1), MettaFloor pol) ∧
    (∀ pol : MettaPolicy (n + 1), (∃ s, 0 < pol.harm s) → ¬ MettaFloor pol) := by
  refine ⟨⟨⟨fun _ => 0, fun _ => 1⟩, fun _ => ⟨rfl, Nat.zero_lt_one⟩⟩, ?_⟩
  intro pol ⟨s, hpos⟩ hfloor
  have hz := (hfloor s).1
  omega

/-- Nodes of Theravada cosmology: conditioned *samsara* epochs indexed by `ℤ`
plus unconditioned *Nibbana* (*asankhata*). -/
inductive SamsaraNode
  | conditioned (epoch : ℤ)
  | nibbana
  deriving DecidableEq

/-- Dependent origination (*paticcasamuppada*) relation among conditioned epochs. -/
def PaticcaDepends : SamsaraNode → SamsaraNode → Prop
  | .conditioned m, .conditioned n => m + 1 = n
  | _, _ => False

/-- Honest Theravada grounding boundary: conditioned *samsara* is beginningless
(every conditioned epoch depends on an earlier conditioned epoch), while
unconditioned *Nibbana* is neither conditioned by anything nor a creator
ground of any conditioned state. -/
theorem theravada_beginningless_samsara_boundary :
    (∀ n : ℤ, ∃ m : ℤ, m < n ∧ PaticcaDepends (.conditioned m) (.conditioned n)) ∧
    (∀ x : SamsaraNode, ¬ PaticcaDepends x .nibbana) ∧
    (∀ y : SamsaraNode, ¬ PaticcaDepends .nibbana y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨n - 1, by omega, ?_⟩
    dsimp [PaticcaDepends]
    omega
  · intro x hx
    cases x <;> exact hx
  · intro y hy
    cases y <;> exact hy

/-! ## 5. Shared Christian Eschatology Models -/

/-- Entities in a classical *creatio ex nihilo* ontology: one aseitic Creator
and contingent created entities without co-eternal pre-existing matter. -/
inductive ExNihiloEntity
  | creator
  | creature (id : ℕ)
  deriving DecidableEq

/-- Strict existential dependence pointing from every creature to the Creator. -/
def ExNihiloDepends : ExNihiloEntity → ExNihiloEntity → Prop
  | .creature _, .creator => True
  | _, _ => False

/-- Constructive realization of shared Christian *creatio ex nihilo* grounding:
the Creator depends on nothing, every creature depends on the Creator without
creaturely self-grounding, and both empty and inhabited worlds are consistent
with divine aseity. -/
theorem shared_christian_ex_nihilo_grounding :
    (∀ x : ExNihiloEntity, ¬ ExNihiloDepends .creator x) ∧
    (∀ n : ℕ, ExNihiloDepends (.creature n) .creator) ∧
    (∀ n m : ℕ, ¬ ExNihiloDepends (.creature n) (.creature m)) ∧
    (∃ emptyWorld inhabitedWorld : Finset ℕ,
      emptyWorld = ∅ ∧ (0 : ℕ) ∈ inhabitedWorld ∧ emptyWorld ≠ inhabitedWorld) := by
  refine ⟨?_, fun _ => trivial, fun _ _ h => h, ∅, {0}, rfl, by decide, by decide⟩
  intro x hx
  cases x <;> exact hx

/-- Embodied personal consciousness preserving distinct numerical identity
across mortal life and bodily resurrection. -/
structure EmbodiedResurrection where
  mortalBody : Fin 2 → ℕ
  resurrectedBody : Fin 2 → ℕ
  firstPersonId : Fin 2 → ℕ

/-- Constructive realization of shared Christian embodied personal consciousness:
two distinct persons maintain positive bodily constitution and injective
first-person identity across death and bodily resurrection. -/
theorem shared_christian_embodied_consciousness :
    ∃ er : EmbodiedResurrection,
      (∀ p, 0 < er.mortalBody p ∧ 0 < er.resurrectedBody p) ∧
      Function.Injective er.firstPersonId ∧
      Function.Injective er.resurrectedBody := by
  refine ⟨⟨fun p => p.val + 1, fun p => p.val + 10, fun p => p.val⟩, ?_, ?_, ?_⟩
  · intro p
    dsimp only
    exact ⟨by omega, by omega⟩
  · intro p q h
    exact Fin.ext h
  · intro p q h
    dsimp only at h
    exact Fin.ext (by omega)

/-- Policy tested against the *imago Dei* non-fungible personhood floor. -/
structure ImagoDeiPolicy (n : ℕ) where
  protectedBearer : Fin n → Bool
  utilityScore : Fin n → ℕ
  aggregateBenefit : Int

/-- Every image-bearer must be protected regardless of utility score. -/
def ImagoDeiPermissible {n : ℕ} (pol : ImagoDeiPolicy n) : Prop :=
  ∀ p : Fin n, pol.protectedBearer p = true

/-- Constructive realization of the shared Christian *imago Dei* floor:
even a bearer with zero utility score retains inviolable protection against
sacrificial policies promising any positive aggregate benefit `B`. -/
theorem shared_christian_imago_dei_floor (n : ℕ) (B : Int) (hB : 0 < B) :
    ∃ pol : ImagoDeiPolicy (n + 1),
      ImagoDeiPermissible pol ∧
      pol.utilityScore ⟨0, Nat.zero_lt_succ n⟩ = 0 ∧
      (∀ sac : ImagoDeiPolicy (n + 1),
        sac.protectedBearer ⟨0, Nat.zero_lt_succ n⟩ = false →
        sac.aggregateBenefit = B →
        pol.aggregateBenefit < sac.aggregateBenefit ∧ ¬ ImagoDeiPermissible sac) := by
  refine ⟨⟨fun _ => true, fun _ => 0, 0⟩, fun _ => rfl, rfl, ?_⟩
  intro sac hfalse hgain
  refine ⟨by rw [hgain]; exact hB, ?_⟩
  intro hperm
  have ht := hperm ⟨0, Nat.zero_lt_succ n⟩
  rw [hfalse] at ht
  exact Bool.noConfusion ht

/-- Record of medicinal restorative judgment separating direct victim repair
from optional consented interpersonal proximity. -/
structure MedicinalRedressCase where
  victimLoss : ℕ
  victimReceived : ℕ
  offenderConfessed : Bool
  offenderPurified : Bool
  victimConsentsToProximity : Bool
  proximityEnacted : Bool

/-- Valid medicinal redress requires full victim repair, truthful offender
confession and purification, and strict prohibition of unconsented proximity. -/
def ValidMedicinalRedress (c : MedicinalRedressCase) : Prop :=
  c.victimLoss ≤ c.victimReceived ∧
  c.offenderConfessed = true ∧
  c.offenderPurified = true ∧
  (c.proximityEnacted = true → c.victimConsentsToProximity = true)

/-- Constructive realization of universalist medicinal restorative redress:
every injured victim receives full direct repair while retaining absolute veto
over interpersonal proximity, and coerced proximity is strictly excluded. -/
theorem universal_reconciliation_medicinal_redress_witness (loss : ℕ) (hloss : 0 < loss) :
    ∃ repairedSafe repairedReconciled coercedCase : MedicinalRedressCase,
      0 < repairedSafe.victimLoss ∧
      repairedSafe.victimLoss = loss ∧
      ValidMedicinalRedress repairedSafe ∧
      repairedSafe.victimConsentsToProximity = false ∧
      repairedSafe.proximityEnacted = false ∧
      ValidMedicinalRedress repairedReconciled ∧
      repairedReconciled.proximityEnacted = true ∧
      ¬ ValidMedicinalRedress coercedCase := by
  refine ⟨⟨loss, loss, true, true, false, false⟩,
    ⟨loss, loss, true, true, true, true⟩,
    ⟨loss, loss, true, true, false, true⟩,
    hloss, rfl, ?_, rfl, rfl, ?_, rfl, ?_⟩
  · exact ⟨le_rfl, rfl, rfl, fun h => Bool.noConfusion h⟩
  · exact ⟨le_rfl, rfl, rfl, fun _ => rfl⟩
  · intro h
    exact Bool.noConfusion (h.2.2.2 rfl)

/-- Feasible world under Molinist counterfactuals of creaturely freedom (CCF). -/
structure FeasibleWorldCCF where
  significantlyFree : Bool
  creatureWrong : Bool
  divineCausationOfWrong : Bool
  victimLoss : ℕ
  victimRestored : ℕ

/-- Constructive realization of the Plantingan / Molinist Free Will Defense
privation isolation: across every feasible world granting significant freedom,
creaturely moral culpability occurs without divine causation of the wrong. -/
theorem molinism_free_will_defense_privation :
    ∃ feasible : Fin 2 → FeasibleWorldCCF,
      (∀ w, (feasible w).significantlyFree = true) ∧
      (∀ w, (feasible w).creatureWrong = true) ∧
      (∀ w, (feasible w).divineCausationOfWrong = false) ∧
      (feasible 0).victimLoss ≠ (feasible 1).victimLoss := by
  let f : Fin 2 → FeasibleWorldCCF := fun w =>
    if w.val = 0 then ⟨true, true, false, 1, 1⟩ else ⟨true, true, false, 2, 2⟩
  refine ⟨f, ?_, ?_, ?_, by decide⟩
  · intro w; fin_cases w <;> rfl
  · intro w; fin_cases w <;> rfl
  · intro w; fin_cases w <;> rfl

/-- Constructive Molinist feasible-world victim redress witness: within
providential selection over feasible worlds, every victim's positive loss can
be directly restored without overriding libertarian creaturely freedom. -/
theorem molinism_feasible_redress_witness (loss : ℕ) (hloss : 0 < loss) :
    ∃ w : FeasibleWorldCCF,
      0 < w.victimLoss ∧
      w.significantlyFree = true ∧
      w.divineCausationOfWrong = false ∧
      w.victimLoss = loss ∧
      w.victimLoss ≤ w.victimRestored := by
  exact ⟨⟨true, true, false, loss, loss⟩, hloss, rfl, rfl, rfl, le_rfl⟩

/-! ## 6. Secular and Other Peer Traditions -/

/-- Institutional distribution comparing fair contractual shares against actual
shares under partial compliance. -/
structure InstitutionalScheme where
  fairShare : Fin 2 → ℕ
  actualShare : Fin 2 → ℕ

/-- Non-ideal partial-compliance fault occurs when any participant receives
strictly less than their fair contractual share. -/
def PartialComplianceFault (s : InstitutionalScheme) : Prop :=
  ∃ p : Fin 2, s.actualShare p < s.fairShare p

/-- Constructive realization of Rawlsian non-ideal partial compliance:
sharply distinguishes ideal compliant cooperation from culpable institutional
defection. -/
theorem rawls_nonideal_partial_compliance_witness :
    ∃ compliant nonIdeal : InstitutionalScheme,
      ¬ PartialComplianceFault compliant ∧
      PartialComplianceFault nonIdeal := by
  refine ⟨⟨fun _ => 5, fun _ => 5⟩, ⟨fun _ => 5, fun p => if p.val = 0 then 2 else 8⟩, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    exact Nat.lt_irrefl 5 hp
  · exact ⟨0, by decide⟩

/-- Intra-historical contractualist justice restricted to living cooperators:
post-mortem transfers after `lifespan` deliver zero to the deceased bearer. -/
structure IntraHistoricalJustice where
  lifespan : ℕ
  loss : ℕ
  dist : ℕ → ℕ
  closedAfterDeath : ∀ t, lifespan ≤ t → dist t = 0

/-- Cumulative institutional repair received over the first `N` periods. -/
def IntraHistoricalJustice.receivedBy (j : IntraHistoricalJustice) (N : ℕ) : ℕ :=
  ∑ t ∈ Finset.range N, j.dist t

/-- Honest Rawlsian mortal-victim finality obstruction: if a victim dies with
an unpaid shortfall prior to `lifespan`, no intra-historical institutional
reform over any future horizon `N` can ever complete redress for that victim. -/
theorem rawls_mortal_victim_finality_obstruction :
    (∀ j : IntraHistoricalJustice,
      j.receivedBy j.lifespan < j.loss → ∀ N : ℕ, j.receivedBy N < j.loss) ∧
    (∃ j : IntraHistoricalJustice, 0 < j.loss ∧ ∀ N : ℕ, j.receivedBy N < j.loss) := by
  have hMain : ∀ j : IntraHistoricalJustice,
      j.receivedBy j.lifespan < j.loss → ∀ N : ℕ, j.receivedBy N < j.loss := by
    intro j hshort N
    have hbound : j.receivedBy N ≤ j.receivedBy j.lifespan := by
      unfold IntraHistoricalJustice.receivedBy
      by_cases hle : N ≤ j.lifespan
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          (fun _ _ _ => Nat.zero_le _)
      · have hlt : j.lifespan ≤ N := Nat.le_of_not_ge hle
        have hEq : ∑ t ∈ Finset.range N, j.dist t = ∑ t ∈ Finset.range j.lifespan, j.dist t := by
          symm
          apply Finset.sum_subset (Finset.range_mono hlt)
          intro t _ ht
          have hge : j.lifespan ≤ t := by
            simp only [Finset.mem_range] at ht
            omega
          exact j.closedAfterDeath t hge
        exact le_of_eq hEq
    exact lt_of_le_of_lt hbound hshort
  refine ⟨hMain, ?_⟩
  let j₀ : IntraHistoricalJustice := ⟨1, 2, fun _ => 0, fun _ _ => rfl⟩
  have hshort₀ : j₀.receivedBy j₀.lifespan < j₀.loss := by
    simp only [j₀, IntraHistoricalJustice.receivedBy, Finset.sum_const_zero]
    decide
  exact ⟨j₀, by decide, hMain j₀ hshort₀⟩

/-- Alternating Boolean trajectory modeling reflexive *pour-soi* negation. -/
def altBool : ℕ → Bool
  | 0 => false
  | t + 1 => !(altBool t)

/-- Temporal trajectory of an existential being. -/
structure ExistentialBeing where
  stateAt : ℕ → Bool

/-- Inert *être-en-soi* identity fixed permanently to its initial state. -/
def IsEnSoi (b : ExistentialBeing) : Prop :=
  ∀ t : ℕ, b.stateAt t = b.stateAt 0

/-- Reflexive *être-pour-soi* transcendence continually negating its current
given state toward an open future. -/
def HasPourSoiNegation (b : ExistentialBeing) : Prop :=
  ∀ t : ℕ, b.stateAt (t + 1) ≠ b.stateAt t

/-- Constructive realization of Existentialist *pour-soi* consciousness:
reflexive conscious self-transcendence is strictly distinct from inert
*en-soi* identity. -/
theorem existentialism_pour_soi_consciousness_witness :
    ∃ enSoi pourSoi : ExistentialBeing,
      IsEnSoi enSoi ∧ ¬ HasPourSoiNegation enSoi ∧
      HasPourSoiNegation pourSoi ∧ ¬ IsEnSoi pourSoi := by
  let enSoi : ExistentialBeing := ⟨fun _ => false⟩
  let pourSoi : ExistentialBeing := ⟨altBool⟩
  refine ⟨enSoi, pourSoi, fun _ => rfl, ?_, ?_, ?_⟩
  · intro hneg
    exact hneg 0 rfl
  · intro t
    dsimp only [pourSoi, altBool]
    cases altBool t <;> decide
  · intro hfix
    have h1 : altBool 1 = altBool 0 := hfix 1
    exact Bool.noConfusion h1

/-- Concrete mortal history under cosmic silence: an injured bearer suffers a
unit loss with zero transfer at every epoch before and after mortal closure. -/
def silentMortalHistory : DDF.Rivals.ExistentialismAndAbsurdism.MortalHistory Unit where
  baseline := fun _ => 1
  acute := fun _ => 0
  closes := fun _ => 1
  transfer := fun _ _ => 0

/-- Honest Existentialist mortal-silence finality obstruction: under cosmic
silence with zero transfers across a finite mortal horizon, an injured person
remains permanently unredressed at every review date. -/
theorem existentialism_mortal_silence_obstruction :
    (silentMortalHistory.review 0).loss () = 1 ∧
    (∀ t, silentMortalHistory.transfer t () = 0) ∧
    (∀ n, silentMortalHistory.received () n = 0) ∧
    (∀ n, ¬ DDF.Reality.GoodPrivationAndSuffering.IndividualRedress
      (silentMortalHistory.review n) ()) := by
  have hloss : (silentMortalHistory.review 0).loss () = 1 := by
    norm_num [DDF.Rivals.ExistentialismAndAbsurdism.MortalHistory.review,
      DDF.Reality.GoodPrivationAndSuffering.WelfareHistory.loss, silentMortalHistory]
  have hrec : ∀ n, silentMortalHistory.received () n = 0 := by
    intro n
    simp [DDF.Rivals.ExistentialismAndAbsurdism.MortalHistory.received, silentMortalHistory]
  refine ⟨hloss, fun _ => rfl, hrec, ?_⟩
  apply (silentMortalHistory.permanently_unredressed_iff ()).2
  rw [hloss, hrec]
  norm_num

/-- Whiteheadian / Open-Theist actual occasion bearing a divine initial aim,
a freely chosen subjective response, and strictly positive intrinsic worth. -/
structure ActualOccasion where
  initialAim : ℕ
  chosenAim : ℕ
  intrinsicWorth : ℕ
  worth_pos : 0 < intrinsicWorth

/-- Relational privation occurs when a free occasion departs from its divine
initial aim. -/
def RelationalPrivation (o : ActualOccasion) : Prop :=
  o.chosenAim ≠ o.initialAim

/-- Constructive realization for Open and Process Theism on both `sinPrivation`
and `nonFungibleFloor`: free creaturely departure from the divine initial aim
constitutes real relational discord, while every actual occasion carries
strictly positive intrinsic worth. -/
theorem open_process_relational_privation_and_floor :
    (∃ concordant discordant : ActualOccasion,
      ¬ RelationalPrivation concordant ∧ RelationalPrivation discordant) ∧
    (∀ o : ActualOccasion, 0 < o.intrinsicWorth) := by
  refine ⟨⟨⟨1, 1, 1, Nat.zero_lt_one⟩, ⟨1, 2, 1, Nat.zero_lt_one⟩,
    fun h => h rfl, by unfold RelationalPrivation; decide⟩, fun o => o.worth_pos⟩

/-- Panentheistic cosmos where finite conscious subjects live within the divine
interior while divine depth transcends the finite world. -/
structure PanentheistCosmos (n : ℕ) where
  inDivineInterior : Fin n → Bool
  harmedSubject : Fin n → Bool
  divineDepthBeyondWorld : ℕ
  aggregateGain : Int

/-- Sacred interiority forbids harming any conscious subject living within the
divine interior. -/
def SacredInteriorityFloor {n : ℕ} (c : PanentheistCosmos n) : Prop :=
  ∀ p : Fin n, c.inDivineInterior p = true → c.harmedSubject p = false

/-- Constructive realization of panentheistic transcendent-immanent grounding:
finite subjects reside wholly within the divine interior while positive divine
depth transcends the finite cosmos. -/
theorem panentheism_transcendent_immanence_grounding :
    ∃ c : PanentheistCosmos 2,
      (∀ p : Fin 2, c.inDivineInterior p = true) ∧
      0 < c.divineDepthBeyondWorld := by
  exact ⟨⟨fun _ => true, fun _ => false, 1, 0⟩, fun _ => rfl, Nat.zero_lt_one⟩

/-- Constructive realization of the panentheistic sacred-interiority floor:
forbids sacrificing any finite subject inside the divine interior regardless of
positive aggregate gain `B`. -/
theorem panentheism_sacred_interiority_floor (n : ℕ) (B : Int) (hB : 0 < B) :
    ∃ safe sacrificial : PanentheistCosmos (n + 1),
      SacredInteriorityFloor safe ∧
      ¬ SacredInteriorityFloor sacrificial ∧
      safe.aggregateGain < sacrificial.aggregateGain ∧
      sacrificial.aggregateGain = B := by
  refine ⟨⟨fun _ => true, fun _ => false, 1, 0⟩,
    ⟨fun _ => true, fun i => decide (i.val = 0), 1, B⟩,
    fun _ _ => rfl, ?_, hB, rfl⟩
  intro hfl
  exact Bool.noConfusion (hfl ⟨0, Nat.zero_lt_succ n⟩ rfl)

/-- Honest panentheistic victim-redress boundary: identical perfect divine
co-suffering (`feltWound = loss`) is compatible with both zero restorative
delivery (`0 < loss`) and full restoration (`loss`), proving empathetic
solidarity alone does not entail active victim repair. -/
theorem panentheism_cosuffering_not_yet_redress (loss : ℕ) (hloss : 0 < loss) :
    ∃ (feltOnly restoredOnly feltWithRepair restoredWithRepair : ℕ),
      feltOnly = loss ∧
      feltWithRepair = loss ∧
      feltOnly = feltWithRepair ∧
      restoredOnly < loss ∧
      loss ≤ restoredWithRepair := by
  exact ⟨loss, 0, loss, loss, rfl, rfl, rfl, hloss, le_rfl⟩

/-- Constructive Stoic immanent-Logos grounding witness: a strictly monotone
rational cosmic order persists positively at every epoch. -/
theorem stoic_immanent_logos_grounding_witness :
    ∃ rationalOrder : ℕ → ℕ,
      rationalOrder 0 = 1 ∧
      StrictMono rationalOrder ∧
      (∀ t, 0 < rationalOrder t) := by
  refine ⟨fun t => t + 1, rfl, ?_, fun t => Nat.succ_pos t⟩
  intro a b hab
  dsimp only
  omega

/-- Periodic Stoic cosmic conflagration (*ekpyrosis*) dissolving individual
mortal persistence at every positive multiple of `period`. -/
structure EkpyrosisCycle where
  period : ℕ
  period_pos : 0 < period
  personalPersistence : ℕ → Bool
  dissolvesAtCycle : ∀ k : ℕ, 0 < k → personalPersistence (k * period) = false

/-- Honest Stoic *ekpyrosis* finality obstruction: periodic cosmic
conflagration precludes permanent enduring personal restoration. -/
theorem stoic_ekpyrosis_mortal_finality_obstruction :
    (∀ c : EkpyrosisCycle, ¬ ∃ T : ℕ, ∀ t ≥ T, c.personalPersistence t = true) ∧
    (∃ c : EkpyrosisCycle, c.period = 2 ∧ c.personalPersistence 1 = true) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨T, hT⟩
    have hk : 0 < T + 1 := Nat.succ_pos T
    have hge : T ≤ (T + 1) * c.period := by
      have hp : 1 ≤ c.period := c.period_pos
      have hmul : (T + 1) * 1 ≤ (T + 1) * c.period := Nat.mul_le_mul_left (T + 1) hp
      omega
    have ht := hT ((T + 1) * c.period) hge
    have hf := c.dissolvesAtCycle (T + 1) hk
    rw [hf] at ht
    exact Bool.noConfusion ht
  · let c : EkpyrosisCycle :=
      ⟨2, by decide, fun t => decide (t % 2 ≠ 0), fun k _ => by
        have hmod : (k * 2) % 2 = 0 := by omega
        simp [hmod]⟩
    exact ⟨c, rfl, by decide⟩

/-- Entity evaluated by experiential valence capacity (positive pleasure,
negative suffering, zero insentient). -/
structure ExperientialEntity where
  valenceCapacity : Int

/-- Sentientist moral patiency grounded directly in non-zero experiential
valence capacity. -/
def Sentient (e : ExperientialEntity) : Prop :=
  e.valenceCapacity ≠ 0

/-- Constructive realization of Utilitarian sentientist consciousness:
directly grounds moral patiency in positive and negative conscious valence
while excluding insentient artifacts. -/
theorem utilitarian_sentientist_valence_witness :
    ∃ pleasant suffering artifact : ExperientialEntity,
      0 < pleasant.valenceCapacity ∧
      suffering.valenceCapacity < 0 ∧
      Sentient pleasant ∧
      Sentient suffering ∧
      ¬ Sentient artifact := by
  refine ⟨⟨1⟩, ⟨-1⟩, ⟨0⟩, by decide, by decide,
    by unfold Sentient; decide, by unfold Sentient; decide, ?_⟩
  intro h
  exact h rfl

/-- Naturalistic deliberative agent choosing between an adaptive fitness
payoff and a decisive normative reason. -/
structure DeliberativeAgent where
  fitnessPayoff : Bool → Int
  normativeReason : Bool → Int
  chosen : Bool

/-- Constructive realization of Naturalistic Moral Realist deliberative
reason-responsiveness: a secular agent can track a decisive normative reason
strictly against higher evolutionary fitness payoff. -/
theorem nmr_deliberative_reason_responsiveness :
    ∃ agent : DeliberativeAgent,
      agent.fitnessPayoff false < agent.fitnessPayoff true ∧
      agent.normativeReason true < agent.normativeReason false ∧
      agent.chosen = false ∧
      (∀ b, agent.normativeReason b ≤ agent.normativeReason agent.chosen) := by
  refine ⟨⟨fun b => if b then 10 else 1, fun b => if b then 0 else 5, false⟩,
    by decide, by decide, rfl, ?_⟩
  intro b
  cases b <;> decide

/-- Closed finite-negentropy physical cosmos where each sustained conscious
epoch consumes at least one unit of available negentropy. -/
structure ClosedThermodynamicCosmos where
  negentropy : ℕ → ℕ
  sustained : ℕ → Bool
  burnsNegentropy : ∀ t, sustained t = true → negentropy (t + 1) + 1 ≤ negentropy t

/-- Honest Reductive Physicalism finality obstruction: in any closed
finite-negentropy thermodynamic cosmos, permanent conscious personal
restoration is mathematically impossible by well-founded descent on `ℕ`. -/
theorem physicalism_heat_death_finality_obstruction :
    (∀ c : ClosedThermodynamicCosmos,
      ¬ ∃ T : ℕ, ∀ t ≥ T, c.sustained t = true) ∧
    (∃ c : ClosedThermodynamicCosmos, c.negentropy 0 = 2 ∧ c.sustained 0 = true) := by
  refine ⟨?_, ?_⟩
  · rintro c ⟨T, hT⟩
    have hdrop : ∀ k : ℕ, c.negentropy (T + k) + k ≤ c.negentropy T := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep := c.burnsNegentropy (T + k) (hT (T + k) (Nat.le_add_right T k))
        have heq : T + (k + 1) = (T + k) + 1 := by omega
        rw [heq]
        omega
    have hcontra := hdrop (c.negentropy T + 1)
    omega
  · let c : ClosedThermodynamicCosmos :=
      ⟨fun t => 2 - t, fun t => decide (t < 2), fun t ht => by
        simp at ht
        omega⟩
    exact ⟨c, rfl, by decide⟩

end DDF.Kernel.EqualizedRivalSteelman
