import DDF.Reality.AseityCoverage
import DDF.Reality.FullnessAndGift
import DDF.Reality.GroundAndContingency
import DDF.Rivals.MolinismAndMiddleKnowledge
import DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement
import DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity
import Mathlib.Combinatorics.SetFamily.LYM
import DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence

/-!
# What information must a universal source distinguish?

The same carrier and prior relation are used for all cases. Restrict to the
beings under discussion before applying the results. Local determination
is an additional assumption about the variation of states, across cases.
The source's information partition need not be a subject's awareness.
-/

namespace DDF.Research.AseityInformation

open Relation
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Reality.AseityCoverage
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement (Knowledge)
open DDF.UnifiedReality.QuantumAndRelativity.RelativisticProvidenceAndEternity (KnowsNow)
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {B P W V S : Type} {G : GroundOrder B P} {r : B}

/-- Every member of this fixed carrier is downstream from the source. -/
structure Source (G : GroundOrder B P) (r : B) : Prop where
  first : Aseity G r
  reaches : ∀ x, ReflTransGen G.prior r x

theorem Source.parent (h : Source G r) {x : B} (ne : x ≠ r) :
    ∃ y, G.prior y x := by
  cases h.reaches x with
  | refl => contradiction
  | tail _ e => exact ⟨_, e⟩

theorem Source.start (h : Source G r) : Acc G.prior r :=
  .intro _ fun y hy => (h.first.2 y hy).elim

/-- No unrecorded varying input at a non-source node. -/
def Local (G : GroundOrder B P) (r : B) (s : B → W → S) : Prop :=
  ∀ x, x ≠ r → ∀ u v, (∀ y, G.prior y x → s y u = s y v) → s x u = s x v

def Reads (s : B → W → S) (o : B → W → V) : Prop :=
  ∀ x u v, s x u = s x v → o x u = o x v

/-- Use the changed positions as a selector in the original recursive equation.
Paths still use the full order. -/
def Trace (G : GroundOrder B P) (s : B → W → S) (u v : W) : Prop :=
  ∃! T, Solves {G with present := fun x => s x u ≠ s x v} T

theorem trace_iff (h : Source G r) {s : B → W → S} (law : Local G r s) (u v : W) :
    Trace G s u v ↔ (s r u = s r v → ∀ x, s x u = s x v) := by
  unfold Trace
  rw [unique_iff]
  constructor
  · intro cover same x
    by_contra diff
    obtain ⟨m, hm, _⟩ := cover x diff
    have ne : m ≠ r := by
      rintro rfl
      exact hm.1 same
    exact hm.1 (law m ne u v (fun y hy => by
      by_contra d
      exact hm.2 y (.single hy) d))
  · intro determined x diff
    refine ⟨r, ⟨fun e => diff (determined e x), ?_⟩, h.reaches x⟩
    intro y path _
    cases path with
    | single e => exact h.first.2 _ e
    | tail _ e => exact h.first.2 _ e

theorem at_accessible {s : B → W → S} (law : Local G r s) {u v : W}
    (same : s r u = s r v) {x : B} (acc : Acc G.prior x) :
    s x u = s x v := by
  induction acc with
  | intro x _ ih =>
    by_cases e : x = r
    · exact e.symm ▸ same
    · exact law x e u v ih

theorem prior_outside {x : B} (bad : ¬ Acc G.prior x) :
    ∃ y, G.prior y x ∧ ¬ Acc G.prior y := by
  by_contra! no
  exact bad (.intro _ no)

/-- A single binary relay experiment suffices to detect failure of the uniform law.
It changes exactly on the inaccessible region. -/
def relay (G : GroundOrder B P) (x : B) (b : Bool) : Bool :=
  if Acc G.prior x then false else b

theorem relay_local (G : GroundOrder B P) (r : B) : Local G r (relay G) := by
  intro x _ u v eq
  by_cases a : Acc G.prior x
  · simp [relay, a]
  obtain ⟨y, hy, bad⟩ := prior_outside a
  have uv : u = v := by simpa [relay, bad] using eq y hy
  rw [uv]

/-- A frame property, in contrast to the test on one actual pair of cases. -/
theorem every_binary_iff (h : Source G r) :
    (∀ s : B → Bool → Bool, Local G r s → Trace G s false true) ↔
    (∀ E : B → Prop, ∃! T, Solves {G with present := E} T) := by
  rw [uniform_iff_wellFounded]
  constructor
  · intro all
    have law := relay_local G r
    have eq := (trace_iff h law false true).mp (all _ law) (by simp [relay, h.start])
    refine ⟨fun x => ?_⟩
    by_contra bad
    simpa [relay, bad] using eq x
  · intro wf s law
    exact (trace_iff h law _ _).mpr fun same x => at_accessible law same (wf.apply x)

theorem every_binary_iff_loeb (h : Source G r) :
    (∀ s : B → Bool → Bool, Local G r s → Trace G s false true) ↔
    ModalFormula.FrameValid (groundAccess G) (ModalFormula.loebFormula (0 : ℕ)) :=
  (every_binary_iff h).trans (uniform_iff_loeb G)

/-- The local model that shares as little information as possible with the source.
At accessible positions carry just the accessible reports. Elsewhere carry them all. -/
def leanest (G : GroundOrder B P) (o : B → W → V) (x : B) (u : W) (y : B) : Option V :=
  if Acc G.prior x ∧ ¬ Acc G.prior y then none else some (o y u)

theorem leanest_reads (G : GroundOrder B P) (o : B → W → V) :
    Reads (leanest G o) o := by
  intro x u v same
  simpa [leanest] using congrFun same x

theorem leanest_local (h : Source G r) (o : B → W → V) : Local G r (leanest G o) := by
  intro x ne u v eq
  obtain ⟨y, hy, agree⟩ : ∃ y, G.prior y x ∧ (Acc G.prior y ↔ Acc G.prior x) := by
    by_cases a : Acc G.prior x
    · obtain ⟨y, hy⟩ := h.parent ne
      exact ⟨y, hy, iff_of_true (a.inv hy) a⟩
    obtain ⟨y, hy, bad⟩ := prior_outside a
    exact ⟨y, hy, iff_of_false bad a⟩
  funext z
  simpa only [leanest, agree] using congrFun (eq y hy) z

def accessibleReport (G : GroundOrder B P) (o : B → W → V) (u : W)
    (x : {x // Acc G.prior x}) : V := o x.val u

theorem leanest_exact (h : Source G r) (o : B → W → V) (u v : W) :
    leanest G o r u = leanest G o r v ↔ accessibleReport G o u = accessibleReport G o v := by
  constructor
  · intro eq
    funext x
    exact leanest_reads G o x u v (at_accessible (leanest_local h o) eq x.property)
  · intro eq
    funext x
    by_cases a : Acc G.prior x
    · have ho : o x u = o x v := congrFun eq ⟨x,a⟩
      simp [leanest, ho]
    · simp [leanest, h.start, a]

/-- Exactly the event knowledge forced by all local completions of a report.
Knowledge here is DDF's existing information-partition semantics. -/
theorem forced_knowledge_iff (h : Source G r) (o : B → W → V) (E : W → Prop) (w : W) :
    (∀ (A : Type) (s : B → W → A), Local G r s → Reads s o →
        Knowledge (Setoid.ker (s r)) E w) ↔
    Knowledge (Setoid.ker (accessibleReport G o)) E w := by
  constructor
  · intro forced v eq
    exact forced _ _ (leanest_local h o) (leanest_reads G o) v ((leanest_exact h o w v).mpr eq)
  · intro event A s law read v eq
    apply event v
    change accessibleReport G o w = accessibleReport G o v
    funext x
    exact read x w v (at_accessible law eq x.property)

/-- A source state must support an exact readout of the case label precisely
when the accessible reports separate the cases. Time labels give KnowsNow. -/
theorem forced_readout_iff [Nonempty W] (h : Source G r) (o : B → W → V) :
    (∀ (A : Type) (s : B → W → A), Local G r s → Reads s o → KnowsNow (s r)) ↔
    Function.Injective (accessibleReport G o) := by
  constructor
  · intro forced u v eq
    obtain ⟨_, left⟩ := forced _ _ (leanest_local h o) (leanest_reads G o)
    exact left.injective ((leanest_exact h o u v).mpr eq)
  · intro inj A s law read
    apply Function.Injective.hasLeftInverse
    intro u v eq
    apply inj
    funext x
    exact read x u v (at_accessible law eq x.property)

theorem example_source : Source exampleG 0 :=
  ⟨⟨trivial, fun _ e => (Nat.lt_irrefl 0) e.1⟩, fun x =>
    if h : x = 0 then h ▸ .refl
    else .single ⟨Nat.pos_of_ne_zero h, Or.inl rfl⟩⟩

/-- The source is an essential input of each XOR gate, even though both
actual histories use the same source value. -/
def echo (n : ℕ) (b : Bool) := if n = 0 then false else b

theorem echo_local : Local exampleG 0 echo := by
  intro n ne u v same
  have e := same (n+1) ⟨Nat.pos_of_ne_zero ne, Or.inr (Nat.lt_succ_self n)⟩
  simpa [echo, ne] using e

theorem hidden_bit :
    (∃! r, Aseity exampleG r) ∧ (∃! T, Solves exampleG T) ∧
    (∀ n b, echo (n+1) b = (echo 0 b ^^ echo (n+2) b)) ∧
    (∀ n, echo (n+1) false ≠ echo (n+1) true) ∧ ¬Trace exampleG echo false true := by
  refine ⟨infinite_example.2.1, infinite_example.2.2, ?_, ?_, ?_⟩
  · intros; simp [echo]
  · intros; simp [echo]
  · intro tr
    have e := (trace_iff example_source echo_local _ _).mp tr rfl 1
    simp [echo] at e

/-! ## Different effects with the same intrinsic source -/

open DDF.Reality.GroundAndContingency

/-- If outcomes can be read at one position, a fixed intrinsic source
must leave room for a distinguishable act, a further input or an
undetermined history. Encoding the act separately is a substantive choice. -/
theorem gift_difference {I C Gift : Type} (h : Source G r) (s : B → W → S)
    (agency : CreativeAgency W Gift) (intrinsic : W → I) (act : W → C)
    (u v : W) (same : intrinsic u = intrinsic v)
    (rep : ∀ i j, intrinsic i = intrinsic j → act i = act j → s r i = s r j)
    (x : B) (output : ∀ i j, s x i = s x j → agency.outcome i = agency.outcome j)
    (diff : agency.outcome u ≠ agency.outcome v) :
    act u ≠ act v ∨ ¬Local G r s ∨ ¬Trace G s u v := by
  by_contra! neg
  exact diff (output _ _ ((trace_iff h neg.2.1 u v).mp neg.2.2 (rep u v same neg.1) x))

/-- Compare two completions of the very same optional gift. The source's
label and the relay's output label have the same type. The labels encode
the proposal, without adding or removing a being from the carrier. -/
def giftCode (recordAct : Bool) (n : ℕ) (w : Bool) : Option Unit :=
  if n = 0 ∧ recordAct = false then none else optionalGift w

theorem optional_gift_trace (flag : Bool) :
    CreativeFreedom (lovingChoice optionalGift) false (· ∈ optionalGiftMenu) ∧
    Local exampleG 0 (giftCode flag) ∧
    (∀ n w, giftCode flag (n+1) w = (lovingChoice optionalGift).outcome w) ∧
    (Trace exampleG (giftCode flag) false true ↔ flag = true) := by
  have law : Local exampleG 0 (giftCode flag) := by
    intro n ne u v same
    have e := same (n+1) ⟨Nat.pos_of_ne_zero ne, Or.inr (Nat.lt_succ_self n)⟩
    simpa [giftCode, ne] using e
  refine ⟨(free_creation_with_personal_love false).1, law, fun _ _ => rfl, ?_⟩
  rw [trace_iff example_source law]
  cases flag
  · constructor
    · intro same
      have := same rfl 1
      simp [giftCode, optionalGift] at this
    · simp
  · simp [giftCode, optionalGift]

/-! ## Quantitative persistence on acyclic orders -/

/-- A positive difference can be charged to one prior difference at a
declared multiplicative rate. This extra hypothesis excludes aggregation
that amplifies many small changes beyond every individual allowance. -/
def Hidden (G : GroundOrder B P) (r : B) (rate : B → B → ℝ) (d : B → ℝ) : Prop :=
  d r = 0 ∧ (∀ x, 0 ≤ d x ∧ d x ≤ 1) ∧
  ∀ x, 0 < d x → ∃ y, G.prior y x ∧ d x ≤ rate y x * d y

def weight (rate : B → B → ℝ) (f : ℕ → B) : ℕ → ℝ
  | 0 => 1
  | n+1 => weight rate f n * rate (f (n+1)) (f n)

def Persistent (G : GroundOrder B P) (rate : B → B → ℝ) (x : B) (t : ℝ) : Prop :=
  ∃ f : ℕ → B, f 0 = x ∧ (∀ n, G.prior (f (n+1)) (f n)) ∧
    ∀ n, t ≤ weight rate f n

theorem path_of_hidden {rate : B → B → ℝ} (nonneg : ∀ y x, 0 ≤ rate y x)
    {x : B} {t : ℝ} (pos : 0 < t) {d : B → ℝ} (hd : Hidden G r rate d) (hx : t ≤ d x) :
    Persistent G rate x t := by
  have next : ∀ z, ∃ y, 0 < d z → G.prior y z ∧ d z ≤ rate y z * d y := by
    intro z
    by_cases h : 0 < d z
    · obtain ⟨y, hy⟩ := hd.2.2 z h
      exact ⟨y, fun _ => hy⟩
    exact ⟨z, fun p => (h p).elim⟩
  choose step' hs using next
  let f : ℕ → B := Nat.rec x (fun _ y => step' y)
  have advance (n : ℕ) : 0 < d (f n) →
      G.prior (f (n+1)) (f n) ∧ d (f n) ≤ rate (f (n+1)) (f n) * d (f (n+1)) :=
    hs (f n)
  have lower (n : ℕ) : 0 ≤ weight rate f n ∧ t ≤ weight rate f n * d (f n) := by
    induction n with
    | zero => exact ⟨zero_le_one, by simpa [weight, f] using hx⟩
    | succ n ih =>
      have p := pos_of_mul_pos_right (pos.trans_le ih.2) ih.1
      rw [weight, mul_assoc]
      exact ⟨mul_nonneg ih.1 (nonneg _ _),
        ih.2.trans (mul_le_mul_of_nonneg_left (advance n p).2 ih.1)⟩
  refine ⟨f, rfl, fun n => (advance n ?_).1, fun n => ?_⟩
  · exact pos_of_mul_pos_right (pos.trans_le (lower n).2) (lower n).1
  · exact (lower n).2.trans (mul_le_of_le_one_right (lower n).1 (hd.2.1 _).2)

theorem path_injective (acyclic : ∀ x, ¬TransGen G.prior x x)
    {f : ℕ → B} (path : ∀ n, G.prior (f (n+1)) (f n)) : Function.Injective f := by
  have strict {i j : ℕ} (lt : i < j) : TransGen G.prior (f j) (f i) := by
    induction j, lt using Nat.le_induction with
    | base => exact .single (path i)
    | succ j _ ih => exact ih.head (path j)
  intro i j eq
  rcases lt_trichotomy i j with lt | e | gt
  · have loop := strict lt
    rw [eq] at loop
    exact (acyclic _ loop).elim
  · exact e
  · have loop := strict gt
    rw [eq] at loop
    exact (acyclic _ loop).elim

/-- Exact feasibility at a positive threshold, including equality.
Each path gets one amplitude schedule. All other positions stay at zero. -/
theorem hidden_iff_path (h : Source G r) (acyclic : ∀ x, ¬TransGen G.prior x x)
    {rate : B → B → ℝ} (nonneg : ∀ y x, 0 ≤ rate y x)
    (x : B) {t : ℝ} (pos : 0 < t) :
    (∃ d, Hidden G r rate d ∧ t ≤ d x) ↔ Persistent G rate x t := by
  constructor
  · rintro ⟨d, hd, hx⟩
    exact path_of_hidden nonneg pos hd hx
  rintro ⟨f, rfl, path, bound⟩
  have inj := path_injective acyclic path
  let d := Function.extend f (fun n => t / weight rate f n) (fun _ => 0)
  have val (n : ℕ) : d (f n) = t / weight rate f n := inj.extend_apply _ _ _
  have outside (z : B) (ne : ¬∃ n, f n = z) : d z = 0 :=
    Function.extend_apply' _ _ _ ne
  have wp (n) := pos.trans_le (bound n)
  refine ⟨d, ⟨outside r ?_, ?_, ?_⟩, by simp [val, weight]⟩
  · rintro ⟨n, e⟩
    exact h.first.2 (f (n+1)) (e ▸ path n)
  · intro z
    by_cases onPath : ∃ n, f n = z
    · obtain ⟨n, rfl⟩ := onPath
      rw [val]
      exact ⟨div_nonneg pos.le (wp n).le, (div_le_one (wp n)).mpr (bound n)⟩
    · rw [outside z onPath]
      exact ⟨le_rfl, zero_le_one⟩
  · intro z hz
    obtain ⟨n, rfl⟩ : ∃ n, f n = z := by
      by_contra ne
      exact (ne_of_gt hz) (outside z ne)
    refine ⟨f (n+1), path n, ?_⟩
    have p := wp (n+1)
    rw [weight] at p
    have pr := pos_of_mul_pos_right p (wp n).le
    rw [val, val, weight, ← mul_div_assoc]
    exact le_of_eq ((div_eq_div_iff (wp n).ne' p.ne').mpr (by ring))

/-- A single uniform bound below one kills all hidden variation. -/
theorem uniform_decay {rate : B → B → ℝ} (nonneg : ∀ y x, 0 ≤ rate y x)
    {c : ℝ} (lt : c < 1) (cap : ∀ y x, rate y x ≤ c)
    {d : B → ℝ} (hd : Hidden G r rate d) (x : B) : d x = 0 := by
  by_contra ne
  have pos := lt_of_le_of_ne (hd.2.1 x).1 (Ne.symm ne)
  obtain ⟨f, _, _, lower⟩ := path_of_hidden nonneg pos hd le_rfl
  have hc := (nonneg x x).trans (cap x x)
  have limit (n) : weight rate f n ≤ c^n := by
    induction n with
    | zero => simp [weight]
    | succ n ih =>
      rw [weight, pow_succ]
      exact mul_le_mul ih (cap _ _) (nonneg _ _) (pow_nonneg hc n)
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one pos lt
  exact (not_lt_of_ge ((lower n).trans (limit n))) small

/-- Every step loses something. The losses nevertheless leave half a
unit visible at position one. The hidden amplitude is n / (n + 1). -/
def fading (_y x : ℕ) : ℝ := 1 - 1 / ((x:ℝ)+1)^2

def hiddenLevel (n : ℕ) : ℝ := (n:ℝ) / (n+1 : ℝ)

theorem strict_losses_can_persist :
    (∀ y x, 0 ≤ fading y x ∧ fading y x < 1) ∧
    Hidden exampleG 0 fading hiddenLevel ∧ hiddenLevel 1 = 1/2 := by
  refine ⟨?_, ⟨by simp [hiddenLevel], ?_, ?_⟩, by norm_num [hiddenLevel]⟩
  · intro y x
    unfold fading
    refine ⟨sub_nonneg.mpr ?_, sub_lt_self _ (by positivity)⟩
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by simp))
  · intro x
    unfold hiddenLevel
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  · intro x hx
    have ne : x ≠ 0 := by rintro rfl; simp [hiddenLevel] at hx
    refine ⟨x+1, ⟨Nat.pos_of_ne_zero ne, Or.inr (Nat.lt_succ_self x)⟩, le_of_eq ?_⟩
    unfold hiddenLevel fading
    push_cast
    field_simp
    ring

end
end DDF.Research.AseityInformation

/-!
# Distinguishing information, benefit and the reasons for a gift

A response may fit a need the giver has not discriminated. A discriminator
may be used for control. We give exact separate tests and a finite example.
No rule is identified with the entire theological concept of love.
-/

namespace DDF.Research.KnowingAndGiving

open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement (Knowledge)
open DDF.Reality.FullnessAndGift
open scoped Classical
set_option autoImplicit false

variable {W A S N : Type}

/-- Each response must be chosen from information available before the choice. -/
def Serves (signal : W → S) (works : W → A → Prop) : Prop :=
  ∃ plan : S → A, ∀ w, works w (plan (signal w))

/-- Each information cell needs a common action. -/
theorem serves_iff (signal : W → S) (works : W → A → Prop) [Nonempty A] :
    Serves signal works ↔ ∀ w, ∃ a, Knowledge (Setoid.ker signal) (fun v => works v a) w := by
  constructor
  · rintro ⟨plan, ok⟩ w
    refine ⟨plan (signal w), fun v eq => ?_⟩
    change signal w = signal v at eq
    rw [eq]
    exact ok v
  · intro h
    have lift (s : S) : ∃ a, ∀ u, signal u = s → works u a := by
      by_cases e : ∃ w, signal w = s
      · obtain ⟨w, rfl⟩ := e
        obtain ⟨a, ha⟩ := h w
        exact ⟨a, fun u hu => ha u hu.symm⟩
      · exact ⟨Classical.arbitrary _, fun u eq => (e ⟨u, eq⟩).elim⟩
    choose plan valid using lift
    exact ⟨plan, fun w => valid _ w rfl⟩

def Recognizes (signal : W → S) (need : W → N) : Prop :=
  ∀ w, Knowledge (Setoid.ker signal) (fun v => need v = need w) w

/-- The converse uses a plan that merges one confusable pair and uses
any successful action elsewhere. There is no limit on the signal alphabet. -/
theorem recognition_iff (works : W → A → Prop) (need : W → N)
    (possible : ∀ w, ∃ a, works w a) :
    (∀ (T : Type) (signal : W → T), Serves signal works → Recognizes signal need) ↔
      ∀ u v a, works u a → works v a → need u = need v := by
  constructor
  · intro h u v a hu hv
    choose pick ok using possible
    let signal := fun w => if w = u ∨ w = v then a else pick w
    have valid : Serves signal works := by
      refine ⟨id, fun w => ?_⟩
      simp only [id_eq, signal]
      split
      · rename_i e
        rcases e with rfl | rfl <;> assumption
      · exact ok w
    apply h A signal valid v u
    change signal v = signal u
    simp [signal]
  · rintro exactNeed T signal ⟨plan, ok⟩ u v same
    change signal u = signal v at same
    exact exactNeed v u _ (ok v) (by rw [← same]; exact ok u)

/-- Three responses, each failing on one circumstance. Every pair can be
served by a common action, yet no single response works in all three. -/
theorem no_single_plan :
    (∀ u v : Fin 3, ∃ a : Fin 3, a ≠ u ∧ a ≠ v) ∧
    ¬ Serves (fun _ : Fin 3 => ()) (fun w a => a ≠ w) ∧
    Serves (fun w : Fin 3 => decide (w = 0)) (fun w a => a ≠ w) ∧
    ¬ Recognizes (fun w : Fin 3 => decide (w = 0)) id := by
  refine ⟨by decide, ?_, ⟨fun b => if b then 1 else 0, by decide⟩, ?_⟩
  · rintro ⟨plan, ok⟩
    exact ok (plan ()) rfl
  · intro h
    exact (by decide : (2 : Fin 3) ≠ 1) (h 1 2 rfl)

section Reasons

variable {Q B G : Type} [Preorder Q]

def observe (keep : Set B) (x : Q × Set B) : Q × Set B := (x.1, x.2 ∩ keep)

/-- Can every other beneficiary be left out of a monotone explanation?
This is a hitting-set condition, valid also for infinite records. -/
theorem beneficiaries_iff (C : Inquiry W G (Q × Set B)) (ok : C.Coherent)
    (perfect : C.Perfect) (keep : Set B) :
    (∃ R, Monotone R ∧ C.Explains (fun x => R (observe keep x))) ↔
      ∀ g, C.occurs (some g) → ∀ z, C.refused z → (C.profile g).1 ≤ z.1 →
        ∃ b ∈ keep, b ∈ (C.profile g).2 ∧ b ∉ z.2 := by
  have mono : Monotone (observe (Q := Q) keep) := by
    intro x y h
    exact ⟨h.1, fun _ m => ⟨h.2 m.1, m.2⟩⟩
  rw [C.projected_warrant_iff _ mono perfect ok]
  constructor
  · intro h g hg z hz le
    by_contra! no
    exact h g hg z hz ⟨le, fun b hb => ⟨no b hb.2 hb.1, hb.2⟩⟩
  · intro h g hg z hz le
    obtain ⟨b, kept, yes, no⟩ := h g hg z hz le.1
    exact no (le.2 (show b ∈ (observe keep (C.profile g)).2 from ⟨yes, kept⟩)).1

/-- The exact cost of ignoring names when each person counts once.
A larger population can still leave a designated person out. -/
theorem count_only_iff [Fintype B] (C : Inquiry W G (Q × Set B))
    (ok : C.Coherent) (perfect : C.Perfect) :
    (∃ R : Q × ℕ → Prop, Monotone R ∧ C.Explains
      (fun x => R (x.1, x.2.toFinset.card))) ↔
    ∀ g, C.occurs (some g) → ∀ z, C.refused z → (C.profile g).1 ≤ z.1 →
      z.2.toFinset.card < (C.profile g).2.toFinset.card := by
  let report : Q × Set B → Q × ℕ := fun x => (x.1, x.2.toFinset.card)
  have mono : Monotone report := by
    intro x y h
    refine ⟨h.1, Finset.card_le_card ?_⟩
    intro b hb
    exact Set.mem_toFinset.mpr (h.2 (Set.mem_toFinset.mp hb))
  rw [C.projected_warrant_iff report mono perfect ok]
  exact ⟨fun h g hg z hz le => lt_of_not_ge (fun bad => h g hg z hz ⟨le, bad⟩),
         fun h g hg z hz le => (not_le_of_gt (h g hg z hz le.1)) le.2⟩

end Reasons

open DDF.Reality.FullnessAndGift.Examples

inductive Motive
  | ada | either | controlOnly | both
  deriving DecidableEq

def warrants (m : Motive) (x : Profile Bool) : Prop :=
  match m with
  | .ada => false ∈ x.2
  | .either => benefit x
  | .controlOnly => control x
  | .both => false ∈ x.2 ∧ control x

/-- Every candidate fits the very same DDF agency, beneficiaries,
null exclusion, opportunity for control and reciprocal internal love. -/
theorem same_record (m : Motive) : (trial 0 1 nullVeto).Explains (warrants m) := by
  rw [trial_explains_iff]
  cases m with
  | ada => exact ⟨fun _ _ le hx => le.2 hx, by rintro _ rfl hx; exact hx, Set.mem_univ _⟩
  | either => exact (trial_explains_iff _).mp (benefit_explains 0 1)
  | controlOnly =>
    exact ⟨fun _ _ le hx => lt_of_lt_of_le hx le.1.2, by rintro _ rfl hx; exact (Nat.lt_irrefl 0) hx,
      Nat.zero_lt_one⟩
  | both =>
    exact ⟨fun _ _ le hx => ⟨le.2 hx.1, lt_of_lt_of_le hx.2 le.1.2⟩,
      by rintro _ rfl hx; exact hx.1, Set.mem_univ _, Nat.zero_lt_one⟩

def probes (m : Motive) : Prop × Prop :=
  (warrants m ((0,1), {true}), warrants m ((0,0), {false}))

def code : Motive → Bool × Bool
  | .ada => (false, true)
  | .either => (true, true)
  | .controlOnly => (true, false)
  | .both => (false, false)

theorem probe_code (m : Motive) :
    ((probes m).1 ↔ (code m).1 = true) ∧ ((probes m).2 ↔ (code m).2 = true) := by
  cases m <;> simp [probes, warrants, code, benefit, Examples.control]

theorem two_suffice : Function.Injective probes := by
  intro m n eq
  have first : (code m).1 = true ↔ (code n).1 = true := by
    rw [← (probe_code m).1, ← (probe_code n).1, eq]
  have second : (code m).2 = true ↔ (code n).2 = true := by
    rw [← (probe_code m).2, ← (probe_code n).2, eq]
  have inj : Function.Injective code := by
    intro i j
    cases i <;> cases j <;> decide
  apply inj
  exact Prod.ext (Bool.eq_iff_iff.mpr first) (Bool.eq_iff_iff.mpr second)

theorem one_never_suffices (ask : Motive → Bool) : ¬Function.Injective ask := by
  intro inj
  have ab : ask .ada ≠ ask .either := fun eq => (by decide : Motive.ada ≠ .either) (inj eq)
  have ac : ask .ada ≠ ask .controlOnly := fun eq => (by decide : Motive.ada ≠ .controlOnly) (inj eq)
  have bc : ask .either ≠ ask .controlOnly := fun eq => (by decide : Motive.either ≠ .controlOnly) (inj eq)
  have impossible : ∀ x y z : Bool, x ≠ y → x ≠ z → y ≠ z → False := by decide
  exact impossible _ _ _ ab ac bc

/-! ## What can a collection of carriers support?

A carrier is a place a record can be read. The carrier type, the alphabet
and the cases can all differ. 'Reconstruct' concerns exact discrimination,
with no probabilistic secrecy or physical implementation assumed.
-/

section Carriers

variable {I V : Type}

def readAt (o : I → W → V) (keep : Set I) (w : W) (i : keep) := o i.val w

theorem read_eq_iff (o : I → W → V) (keep : Set I) (u v : W) :
    readAt o keep u = readAt o keep v ↔ ∀ i ∈ keep, o i u = o i v :=
  ⟨fun eq i hi => congrFun eq ⟨i, hi⟩, fun h => funext (fun i => h i i.property)⟩

theorem recovers_iff (o : I → W → V) (keep : Set I) (meaning : W → N) :
    Recognizes (readAt o keep) meaning ↔
    ∀ u v, meaning u ≠ meaning v → ∃ i ∈ keep, o i u ≠ o i v := by
  constructor
  · intro h u v diff
    by_contra! same
    exact diff (h u v ((read_eq_iff _ _ _ _).mpr same)).symm
  · intro divide u v same
    by_contra ne
    obtain ⟨i, hi, diff⟩ := divide u v (Ne.symm ne)
    exact diff ((read_eq_iff _ _ _ _).mp same i hi)

/-- To support action, separate at least two cases inside each group
that admits no common successful response. Pair checks can miss a group. -/
theorem common_action_iff (o : I → W → V) (keep : Set I)
    (works : W → A → Prop) [Nonempty A] :
    Serves (readAt o keep) works ↔
    ∀ T : Set W, (¬ ∃ a, ∀ w ∈ T, works w a) →
      ∃ i ∈ keep, ∃ u ∈ T, ∃ v ∈ T, o i u ≠ o i v := by
  rw [serves_iff]
  constructor
  · intro ok T bad
    obtain ⟨u, hu⟩ : T.Nonempty := by
      by_contra none
      exact bad ⟨Classical.arbitrary _, fun w hw => (none ⟨w,hw⟩).elim⟩
    by_contra! same
    obtain ⟨a, ha⟩ := ok u
    exact bad ⟨a, fun v hv => ha v ((read_eq_iff _ _ _ _).mpr
      fun i hi => same i hi u hu v hv)⟩
  · intro separate u
    by_contra no
    let T := {v | readAt o keep u = readAt o keep v}
    obtain ⟨i, hi, v, hv, w, hw, diff⟩ := separate T no
    exact diff ((read_eq_iff o keep v w).mp (Eq.trans (Eq.symm hv) hw) i hi)

/-- A common construction for *any* upward closed pattern of carrier
sufficiency that rejects the empty collection. The zero case and a
challenge for each failing collection use only binary records. -/
def Challenge (goal : Set I → Prop) := Option {T : Set I // ¬ goal T}

def answer {goal : Set I → Prop} : Challenge goal → Bool
  | none => false
  | some _ => true

noncomputable def mark (goal : Set I → Prop) (i : I) : Challenge goal → Bool
  | none => false
  | some T => decide (i ∉ T.val)

theorem realize_access (goal : Set I → Prop) (mono : Monotone goal) (keep : Set I) :
    Recognizes (readAt (mark goal) keep) answer ↔ goal keep := by
  rw [recovers_iff]
  constructor
  · intro h
    by_contra bad
    obtain ⟨i, hi, diff⟩ := h none (some ⟨keep,bad⟩) (by simp [answer])
    simp [mark, hi] at diff
  · intro hk
    have outside (T : {T : Set I // ¬goal T}) : ∃ i ∈ keep, i ∉ T.val := by
      by_contra! no
      exact T.property (mono no hk)
    rintro (_|T) (_|U) diff
    · exact (diff rfl).elim
    · obtain ⟨i, hi, e⟩ := outside U
      exact ⟨i, hi, by simp [mark, e]⟩
    · obtain ⟨i, hi, e⟩ := outside T
      exact ⟨i, hi, by simp [mark, e]⟩
    · exact (diff rfl).elim

/-- On one unchanged creative trial, choose the access structure and
the beneficiary warrant independently. Even the *whole* table of exact
decodability does not fix whose good is a sufficient reason. -/
theorem access_and_reason (goal motive : Set I → Prop)
    (mg : Monotone goal) (mm : Monotone motive)
    (zero : ¬motive ∅) (full : motive Set.univ) :
    (∀ keep, Recognizes (readAt (mark goal) keep) answer ↔ goal keep) ∧
    (trial 0 1 ({((0, 0), ∅)} : Set (Profile I))).Explains (fun x => motive x.2) := by
  refine ⟨realize_access goal mg, (trial_explains_iff _).mpr ⟨?_, ?_, full⟩⟩
  · intro x y le
    exact mm le.2
  · rintro x rfl
    exact zero

/-- The same comparison also realizes the access pattern for a
task with a unique successful answer in each case. -/
theorem unique_action [Nonempty N] (signal : W → S) (meaning : W → N) :
    Serves signal (fun w a => a = meaning w) ↔ Recognizes signal meaning := by
  rw [serves_iff]
  constructor
  · intro h w v eq
    obtain ⟨a, ha⟩ := h w
    exact (ha v eq).symm.trans (ha w rfl)
  · intro h w
    exact ⟨meaning w, fun v eq => (h w v eq).symm⟩

end Carriers

end DDF.Research.KnowingAndGiving

/-! ## From a distributed record to an act for the sake of a named good -/

namespace DDF.Research.FromRecordToReason

open DDF.Research.AseityInformation
open DDF.Research.KnowingAndGiving
open DDF.Reality.FullnessAndGift
open DDF.Rivals.ClassicalThomisticSimplicity
open scoped Classical
set_option autoImplicit false

variable {B P W V A : Type} {G : GroundOrder B P} {r : B}

/-- The action must be available using only the information at the source,
however the latent states compatible with the published records are filled in. -/
def Robust (G : GroundOrder B P) (r : B) (o : B → W → V) (works : W → A → Prop) : Prop :=
  ∀ (S : Type) (s : B → W → S), Local G r s → Reads s o → Serves (s r) works

theorem robust_iff [Nonempty A] (h : Source G r) (o : B → W → V) (works : W → A → Prop) :
    Robust G r o works ↔ Serves (accessibleReport G o) works := by
  constructor
  · intro ok
    rw [serves_iff]
    have witness := (serves_iff _ _).mp (ok _ _ (leanest_local h o) (leanest_reads G o))
    intro u
    obtain ⟨a, ha⟩ := witness u
    exact ⟨a, fun v eq => ha v ((leanest_exact h o u v).mpr eq)⟩
  · intro ok S s law reads
    rw [serves_iff] at ok ⊢
    intro u
    obtain ⟨a, ha⟩ := ok u
    exact ⟨a, (forced_knowledge_iff h o (fun w => works w a) u).mpr ha S s law reads⟩

/-- Exact information demand at the source for a task with a unique answer. -/
theorem source_decodes_iff {N : Type} [Nonempty N] (h : Source G r)
    (o : B → W → V) (meaning : W → N) :
    Robust G r o (fun w a => a = meaning w) ↔
      ∀ u v, meaning u ≠ meaning v → ∃ i, Acc G.prior i ∧ o i u ≠ o i v :=
  (robust_iff h _ _).trans ((unique_action _ _).trans
    (recovers_iff o {i | Acc G.prior i} meaning))

/-- Remove only the named good. Every modeled other end stays fixed. -/
def remove {Q Z : Type} (b : Z) (x : Q × Set Z) : Q × Set Z := (x.1, x.2 \ {b})

variable {M Gift Q Z : Type} [Preorder Q] (C : Inquiry M Gift (Q × Set Z))
    (works : W → A → Prop) (profile : W → A → Q × Set Z) (b : Z)

/-- An independently specified task plus a stringent test of the warrant
for this particular proposal, across all explanations of the choice record. -/
def forGood (w : W) (a : A) : Prop :=
  works w a ∧ ∀ R, C.Explains R → R (profile w a) ∧ ¬ R (remove b (profile w a))

/-- Only grants, refusals and comparisons in the declared profile order. -/
def supported (w : W) (a : A) : Prop :=
  works w a ∧ C.lower (profile w a) ∧ ∃ z, C.refused z ∧ remove b (profile w a) ≤ z

/-- One criterion, from observable carriers through source states and
case-specific useful responses to the reason for granting a named good.
The observations are inputs to the comparison. It would be circular to
infer a strategy from records produced only after the act it must choose. -/
theorem record_to_reason_iff [Nonempty A] (h : Source G r) (o : B → W → V)
    (perfect : C.Perfect) (ok : C.Coherent) :
    Robust G r o (forGood C works profile b) ↔
    ∀ T : Set W, (¬ ∃ a, ∀ w ∈ T, supported C works profile b w a) →
      ∃ i, Acc G.prior i ∧ ∃ u ∈ T, ∃ v ∈ T, o i u ≠ o i v := by
  have law : forGood C works profile b = supported C works profile b := by
    funext w a
    exact propext (and_congr_right fun _ => C.contrast_iff perfect ok _ _)
  rw [law, robust_iff h]
  exact common_action_iff o {i | Acc G.prior i} _

/-- No grant or refusal can recover a distinction the carrier never makes.
If a required comparison cannot be supported even in one case, adding
arbitrary records cannot by itself repair the missing reason evidence. -/
theorem reason_gap [Nonempty A] (h : Source G r) (o : B → W → V)
    (perfect : C.Perfect) (ok : C.Coherent) (w : W)
    (gap : ∀ a, ¬ supported C works profile b w a) :
    ¬ Robust G r o (forGood C works profile b) := by
  intro feasible
  have split := (record_to_reason_iff C works profile b h o perfect ok).mp feasible
  obtain ⟨_, _, u, hu, v, hv, ne⟩ := split {w} (by
    rintro ⟨a, ha⟩
    exact gap a (ha w rfl))
  have eq : u = v := Eq.trans (show u = w from hu) (Eq.symm (show v = w from hv))
  exact ne (congrArg _ eq)

end DDF.Research.FromRecordToReason

/-! ## The two trails. A complete instance of the end-to-end criterion. -/

namespace DDF.Research.Trails

open DDF.Research.AseityInformation
open DDF.Research.KnowingAndGiving
open DDF.Research.FromRecordToReason
open DDF.Reality.FullnessAndGift
open DDF.Reality.FullnessAndGift.Examples
open DDF.Rivals.ClassicalThomisticSimplicity

set_option autoImplicit false

inductive Place
  | source | slate | copy | plain | key (n : ℕ)
  deriving DecidableEq

open Place

/-- Changing the key network never takes away direct grounding by the source. -/
def prior (echoing : Bool) : Place → Place → Prop
  | source, x => x ≠ source
  | key m, key n => echoing = true ∧ m = n+1
  | _, _ => False

def net (e : Bool) : GroundOrder Place Unit where
  present _ := True
  subsists _ := True
  prior := prior e
  properPrinciple _ _ := False
  passive _ _ := False

theorem root (e : Bool) : Source (net e) source := by
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · intro x
    cases x <;> simp [net, prior]
  · intro x
    by_cases eq : x = source
    · subst x; exact .refl
    · exact .single eq

theorem accessible (e : Bool) (x : Place) (no : ∀ n, x ≠ key n) :
    Acc (net e).prior x := by
  refine .intro _ ?_
  intro y edge
  cases y with
  | source => exact (root e).start
  | _ => cases x <;> simp_all [net, prior]

theorem key_access (e : Bool) (n : ℕ) : Acc (net e).prior (key n) ↔ e = false := by
  constructor
  · intro hx
    by_contra ne
    have ht : e = true := by cases e <;> simp_all
    have escape (z : Place) (hz : Acc (net e).prior z) : ∀ i, z ≠ key i := by
      induction hz with
      | intro z _ ih =>
        rintro i rfl
        exact ih (key (i+1)) ⟨ht,rfl⟩ (i+1) rfl
    exact escape _ hx n rfl
  · rintro rfl
    refine .intro _ ?_
    intro y edge
    cases y with
    | source => exact (root false).start
    | _ => simp [net, prior] at edge

abbrev Situation := Bool × Bool

structure View where
  slateOn : Bool
  keyOn : Bool
  copyOn : Bool
  plainOn : Bool

def screen (b : Bool) (x : Bool) : Bool := b && x

def report (c : View) (i : Place) (w : Situation) : Bool :=
  match i with
  | source => false
  | slate => screen c.slateOn (w.1 ^^ w.2)
  | copy => screen c.copyOn (w.1 ^^ w.2)
  | plain => screen c.plainOn w.1
  | key 0 => screen c.keyOn w.2
  | key (_+1) => false

def clear (c : View) (e : Bool) : Prop :=
  c.plainOn = true ∨ ((c.slateOn = true ∨ c.copyOn = true) ∧ c.keyOn = true ∧ e = false)

theorem exact_signal (c : View) (e : Bool) :
    Recognizes (accessibleReport (net e) (report c)) Prod.fst ↔ clear c e := by
  constructor
  · intro good
    by_contra missing
    have noPlain : c.plainOn = false := by
      by_contra! bad
      exact missing (.inl (by cases h : c.plainOn <;> simp_all))
    by_cases usable : c.keyOn = true ∧ e = false
    · have off : c.slateOn = false ∧ c.copyOn = false := by
        cases hs : c.slateOn <;> cases hc : c.copyOn <;> simp_all [clear]
      have eq : accessibleReport (net e) (report c) (false,false) =
          accessibleReport (net e) (report c) (true,false) := by
        funext ⟨i, _⟩
        cases i <;> simp [accessibleReport, report, screen, noPlain, off.1, off.2]
      exact Bool.noConfusion (show true = false from good _ _ eq)
    · have eq : accessibleReport (net e) (report c) (false,false) =
          accessibleReport (net e) (report c) (true,true) := by
        funext ⟨i, hi⟩
        cases i with
        | key n =>
          have hk := (key_access _ _).mp hi
          have disabled : c.keyOn = false := by
            cases h : c.keyOn
            · rfl
            exact (usable ⟨h,hk⟩).elim
          cases n <;> simp [accessibleReport, report, screen, disabled]
        | _ => simp [accessibleReport, report, screen, noPlain]
      exact Bool.noConfusion (show true = false from good _ _ eq)
  · intro possible u v eq
    change accessibleReport (net e) (report c) u = accessibleReport (net e) (report c) v at eq
    rcases possible with direct | ⟨mark, onKey, rfl⟩
    · have same := congrFun eq ⟨plain, accessible e _ (by simp)⟩
      simpa [accessibleReport, report, screen, direct] using same.symm
    · have same := congrFun eq ⟨key 0, (key_access false _).mpr rfl⟩
      have keyEq : u.2 = v.2 := by simpa [accessibleReport, report, screen, onKey] using same
      have marked : (u.1 ^^ u.2) = (v.1 ^^ v.2) := by
        rcases mark with left | right
        · simpa [accessibleReport, report, screen, left] using
            congrFun eq ⟨slate, accessible false _ (by simp)⟩
        · simpa [accessibleReport, report, screen, right] using
            congrFun eq ⟨copy, accessible false _ (by simp)⟩
      rw [keyEq] at marked
      cases h : v.2 <;> simp [h] at marked <;> exact marked.symm

def inquiry (grant veto : Bool) : Inquiry Bool Unit (Profile Unit) :=
  trial 0 (if grant then 0 else 1) (if veto then {((0,0),∅)} else ∅)

def baseline : Profile Unit := ((0,0), Set.univ)

theorem consistent (g v : Bool) : (inquiry g v).Coherent := by
  apply ((inquiry g v).exists_warrant_iff trial_perfect).mp
  refine ⟨fun x => () ∈ x.2, (trial_explains_iff _).mpr ⟨fun _ _ le hx => le.2 hx, ?_, Set.mem_univ _⟩⟩
  cases v <;> simp

theorem evidence (g v : Bool) :
    (∀ R, (inquiry g v).Explains R → R baseline ∧ ¬R (remove () baseline)) ↔
      g = true ∧ v = true := by
  rw [(inquiry g v).contrast_iff trial_perfect (consistent g v)]
  have grantTest : (inquiry g v).lower baseline ↔ g = true := by
    constructor
    · rintro ⟨_, _, le⟩
      have bound : (if g then 0 else 1 : ℕ) ≤ 0 := le.1.2
      cases g <;> simp_all
    · rintro rfl
      exact ⟨(), trial_issues, le_rfl⟩
  rw [grantTest]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z, veto | ⟨gift, _, absent, _⟩, _⟩
    · cases v <;> simp_all [inquiry, trial]
    · cases gift; exact (absent trial_issues).elim
  · rintro rfl
    refine ⟨((0,0), ∅), Or.inl rfl, le_rfl, ?_⟩
    rintro ⟨⟩ h
    exact (h.2 rfl).elim

def helps (both : Bool) (w : Situation) (a : Option Bool) : Prop :=
  a = some w.1 ∨ (both = true ∧ a = none)

theorem trail_test (c : View) (e both g v : Bool) :
    Robust (net e) source (report c)
      (forGood (inquiry g v) (helps both) (fun _ _ => baseline) ()) ↔
      g = true ∧ v = true ∧ (both = true ∨ clear c e) := by
  rw [robust_iff (root e)]
  simp only [Serves, forGood, evidence]
  constructor
  · rintro ⟨plan, ok⟩
    have yes := (ok (false,false)).2
    refine ⟨yes.1, yes.2, ?_⟩
    cases both with
    | true => exact Or.inl rfl
    | false =>
      apply Or.inr
      apply (exact_signal c e).mp
      intro u w eq
      have hu := (ok u).1.resolve_right (by simp)
      have hw := (ok w).1.resolve_right (by simp)
      change accessibleReport _ _ u = accessibleReport _ _ w at eq
      rw [eq] at hu
      exact Option.some.inj (hw.symm.trans hu)
  · rintro ⟨hg, hv, hb | hc⟩
    · exact ⟨fun _ => none, fun _ => ⟨Or.inr ⟨hb, rfl⟩, hg, hv⟩⟩
    · obtain ⟨plan, ok⟩ := (unique_action _ _).mpr ((exact_signal c e).mpr hc)
      exact ⟨fun s => some (plan s), fun w => ⟨Or.inl (congrArg some (ok w)), hg, hv⟩⟩

end DDF.Research.Trails

/-!
## A decoder for each model, or one rule that survives changes of model?

The two quantifier orders are different. In this section a calibrated readout
of the source has fixed semantics in every model. The other records may
use model-specific readouts, as in the earlier theorems. We then ask what
can be established by crossing encoders with interpreters on other occasions.
-/

namespace DDF.Research.Interpretation

open DDF.Research.AseityInformation
open DDF.Research.KnowingAndGiving
open DDF.Research.FromRecordToReason
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Reality.FullnessAndGift
open Relation
open scoped Classical

set_option autoImplicit false
noncomputable section

variable {B P S W A V H : Type} {G : GroundOrder B P} {r : B}
  {o : B → W → V} {read : S → H} {anchor : W → H}

def Fits (G : GroundOrder B P) (r : B) (o : B → W → V)
    (read : S → H) (anchor : W → H) (s : B → W → S) : Prop :=
  Local G r s ∧ Reads s o ∧ ∀ w, read (s r w) = anchor w

/-- Only the hidden source coordinates are changed. All other states
and every observed report are literally the same. -/
def change (r : B) (s : B → W → S) (p : Equiv.Perm S) (x : B) (w : W) : S :=
  if x = r then p (s x w) else s x w

theorem change_iff (r : B) (s : B → W → S) (p : Equiv.Perm S) (x : B) (u v : W) :
    change r s p x u = change r s p x v ↔ s x u = s x v := by
  by_cases e : x = r <;> simp [change, e]

theorem changed_fits {s : B → W → S} (h : Fits G r o read anchor s)
    (p : Equiv.Perm S) (fixed : ∀ z, read (p z) = read z) :
    Fits G r o read anchor (change r s p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x ne u v same
    exact (change_iff _ _ _ _ _ _).mpr
      (h.1 x ne u v fun y edge => (change_iff _ _ _ _ _ _).mp (same y edge))
  · intro x u v same
    exact h.2.1 x u v ((change_iff _ _ _ _ _ _).mp same)
  · intro w
    simpa [change, fixed] using h.2.2 w

/-- This requires a *single* preassigned plan on the same state alphabet.
The anchored signal is exactly what survives the universal quantifier. -/
theorem common_rule_iff [Nonempty A] (works : W → A → Prop)
    (inhabited : ∃ s, Fits G r o read anchor s) :
    (∃ plan : S → A, ∀ s, Fits G r o read anchor s → ∀ w, works w (plan (s r w))) ↔
    Serves anchor works := by
  constructor
  · rintro ⟨plan, ok⟩
    obtain ⟨s, hs⟩ := inhabited
    apply (serves_iff _ _).mpr
    intro w
    refine ⟨plan (s r w), fun v eq => ?_⟩
    change anchor w = anchor v at eq
    have same : read (s r w) = read (s r v) := by rw [hs.2.2, hs.2.2, eq]
    let p := Equiv.swap (s r v) (s r w)
    have fixed : ∀ z, read (p z) = read z := by
      intro z
      rw [show p = Equiv.swap (s r v) (s r w) from rfl, Equiv.swap_apply_def]
      split
      · subst z; exact same
      · split
        · subst z; exact same.symm
        · rfl
    have work := ok _ (changed_fits hs p fixed) v
    simpa [change, p] using work
  · rintro ⟨plan, ok⟩
    refine ⟨plan ∘ read, fun s hs w => ?_⟩
    simpa [hs.2.2] using ok w

/-- Combine the stronger quantifier order with the test of the reason
for a particular benefit. Calibration cannot replace a missing refusal. -/
theorem common_for_good_iff {M Gift Q Z : Type} [Preorder Q] [Nonempty A]
    (C : Inquiry M Gift (Q × Set Z)) (work : W → A → Prop)
    (profile : W → A → Q × Set Z) (b : Z) (perf : C.Perfect) (ok : C.Coherent)
    (inhabited : ∃ s, Fits G r o read anchor s) :
    (∃ plan : S → A, ∀ s, Fits G r o read anchor s → ∀ w,
      forGood C work profile b w (plan (s r w))) ↔
      ∀ w, ∃ a, ∀ v, anchor w = anchor v → supported C work profile b v a := by
  have law : forGood C work profile b = supported C work profile b := by
    funext w a
    exact propext (and_congr_right fun _ => C.contrast_iff perf ok _ _)
  rw [common_rule_iff _ inhabited, law]
  exact serves_iff _ _

section Crossed

variable {K Y : Type}

/-- Encoders are bijective. In the matched context, the receiver inverts
the encoder. A crossed comparison plugs the code into another receiver. -/
def cross (encode : K → Equiv.Perm Y) (i j : K) (y : Y) :=
  (encode j).symm (encode i y)

theorem matched (encode : K → Equiv.Perm Y) (i : K) (y : Y) :
    cross encode i i y = y := (encode i).symm_apply_apply y

def Pass (edge : K → K → Prop) (encode : K → Equiv.Perm Y) : Prop :=
  ∀ i j, edge i j → ∀ y, cross encode i j y = y

theorem pass_iff (edge : K → K → Prop) (encode : K → Equiv.Perm Y) :
    Pass edge encode ↔ ∀ i j, edge i j → encode i = encode j := by
  constructor
  · intro all i j e
    ext y
    exact (encode j).symm_apply_eq.mp (all i j e y)
  · intro equal i j e y
    rw [cross, equal i j e, Equiv.symm_apply_apply]

theorem along {T : Type} {edge : K → K → Prop} {f : K → T}
    (constant : ∀ i j, edge i j → f i = f j) {i j} (path : EqvGen edge i j) :
    f i = f j := by
  induction path with
  | rel i j e => exact constant i j e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih hj => exact ih.trans hj

/-- One port signal has one possible meaning per connected component.
Exactly those selections must each have a common successful response.
The plan can depend on the particular system, but never on its context. -/
theorem crossed_action_iff [Nonempty Y] (edge : K → K → Prop) (works : Y → A → Prop) :
    (∀ encode : K → Equiv.Perm Y, Pass edge encode →
      ∃ plan : Y → A, ∀ i y, works y (plan (encode i y))) ↔
      ∀ f : K → Y, (∀ i j, edge i j → f i = f j) → ∃ a, ∀ i, works (f i) a := by
  constructor
  · intro ok f constant
    let base : Y := Classical.arbitrary _
    let encode := fun i => Equiv.swap (f i) base
    have pass : Pass edge encode := (pass_iff _ _).mpr fun i j e =>
      congrArg (fun t => Equiv.swap t base) (constant i j e)
    obtain ⟨plan, good⟩ := ok encode pass
    exact ⟨plan base, fun i => by simpa [encode] using good i (f i)⟩
  · intro action encode pass
    have pick : ∀ z : Y, ∃ a, ∀ i, works ((encode i).symm z) a := by
      intro z
      apply action (fun i => (encode i).symm z)
      intro i j e
      rw [(pass_iff _ _).mp pass i j e]
    choose plan h using pick
    exact ⟨plan, fun i y => by simpa using h (encode i y) i⟩

theorem crossed_readout_iff [Nontrivial Y] (edge : K → K → Prop) :
    (∀ encode : K → Equiv.Perm Y, Pass edge encode →
      ∃ plan : Y → Y, ∀ i y, plan (encode i y) = y) ↔ ∀ i j, EqvGen edge i j := by
  rw [crossed_action_iff edge (fun y a : Y => a = y)]
  constructor
  · intro decode i j
    by_contra disconnected
    obtain ⟨a,b,ne⟩ := exists_pair_ne Y
    let f := fun k => if EqvGen edge i k then a else b
    have fixed : ∀ u v, edge u v → f u = f v := by
      intro u v e
      have same : EqvGen edge i u ↔ EqvGen edge i v :=
        ⟨fun p => .trans _ _ _ p (.rel _ _ e), fun p => .trans _ _ _ p (.symm _ _ (.rel _ _ e))⟩
      simp only [f, same]
    obtain ⟨z,hz⟩ := decode f fixed
    have same := (hz i).symm.trans (hz j)
    exact ne (by simpa [f, EqvGen.refl, disconnected] using same)
  · intro connected f same
    by_cases h : Nonempty K
    · let i := Classical.choice h
      exact ⟨f i, fun j => along same (connected i j)⟩
    exact ⟨Classical.arbitrary _, fun j => (h ⟨j⟩).elim⟩

/-- One calibrated encoder suffices on its component. With it, the
decoder can be fixed in advance, independently of every other encoder. -/
theorem calibrated {edge : K → K → Prop} (base : K) (reference : Equiv.Perm Y)
    (encode : K → Equiv.Perm Y) (pass : Pass edge encode) (known : encode base = reference)
    {i : K} (reached : EqvGen edge base i) (y : Y) :
    reference.symm (encode i y) = y := by
  have same := along ((pass_iff _ _).mp pass) reached
  rw [← same, known, Equiv.symm_apply_apply]

/-! ## Partial calibration and task-dependent interpretation -/

variable (edge : K → K → Prop) (pin : K → Y → Prop)

/-- A pin is an independently interpreted use of a symbol. Use the
intended reference code to label both sides, so correct pins are fixed. -/
def Allowed (encode : K → Equiv.Perm Y) : Prop :=
  Pass edge encode ∧ ∀ i y, pin i y → encode i y = y

def Unseen (i : K) (y : Y) : Prop := ∀ j, EqvGen edge i j → ¬ pin j y

/-- The two labels could be exchanged in at least one connected region. -/
def Possible (z y : Y) : Prop :=
  z = y ∨ ∃ i, Unseen edge pin i z ∧ Unseen edge pin i y

theorem pinned (encode : K → Equiv.Perm Y) (ok : Allowed edge pin encode)
    (i : K) (y : Y) (moved : encode i y ≠ y) : Unseen edge pin i y := by
  intro j path hit
  exact moved ((congrArg (fun p : Equiv.Perm Y => p y)
    (along ((pass_iff _ _).mp ok.1) path)).trans (ok.2 j y hit))

theorem possible_iff [Nonempty K] (z y : Y) :
    Possible edge pin z y ↔
      ∃ encode : K → Equiv.Perm Y, Allowed edge pin encode ∧ ∃ i, encode i y = z := by
  constructor
  · rintro (rfl | ⟨i, uz, uy⟩)
    · exact ⟨fun _ => Equiv.refl _, ⟨(pass_iff _ _).mpr fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩, Classical.arbitrary _, rfl⟩
    let enc : K → Equiv.Perm Y := fun j =>
      if EqvGen edge i j then Equiv.swap y z else Equiv.refl _
    refine ⟨enc, ⟨(pass_iff _ _).mpr ?_, ?_⟩, i, ?_⟩
    · intro a b e
      have same : EqvGen edge i a ↔ EqvGen edge i b :=
        ⟨fun p => .trans _ _ _ p (.rel _ _ e), fun p => .trans _ _ _ p (.symm _ _ (.rel _ _ e))⟩
      simp only [enc, same]
    · intro j t fixed
      by_cases path : EqvGen edge i j
      · have ny : t ≠ y := fun eq => uy j path (eq ▸ fixed)
        have nz : t ≠ z := fun eq => uz j path (eq ▸ fixed)
        simp [enc, path, Equiv.swap_apply_def, ny, nz]
      simp [enc, path]
    · simp [enc, EqvGen.refl]
  · rintro ⟨enc, ok, i, rfl⟩
    by_cases fixed : enc i y = y
    · exact Or.inl fixed
    exact Or.inr ⟨i, pinned _ _ _ ok i _ (fun h => fixed ((enc i).injective h)),
      pinned _ _ _ ok i _ fixed⟩

/-- The deciding set of meanings at a symbol is a union across components.
It need not be any one component's set of possibilities. -/
theorem fixed_action_iff [Nonempty K] (works : Y → A → Prop) :
    (∃ plan : Y → A, ∀ encode : K → Equiv.Perm Y, Allowed edge pin encode →
      ∀ i y, works y (plan (encode i y))) ↔
      ∀ z, ∃ a, ∀ y, Possible edge pin z y → works y a := by
  constructor
  · rintro ⟨plan, valid⟩ z
    refine ⟨plan z, fun y possible => ?_⟩
    obtain ⟨enc, ok, i, rfl⟩ := (possible_iff edge pin z y).mp possible
    exact valid enc ok i y
  · intro cover
    choose plan valid using cover
    exact ⟨plan, fun enc ok i y => valid _ y ((possible_iff _ _ _ _).mpr ⟨enc,ok,i,rfl⟩)⟩

/-- Each component can leave uncalibrated one whole class of meanings
with the same required answer, even if that class has many elements. -/
theorem fixed_answer_iff [Nonempty K] (target : Y → A) :
    (∃ plan : Y → A, ∀ encode : K → Equiv.Perm Y, Allowed edge pin encode →
      ∀ i y, plan (encode i y) = target y) ↔
      ∀ i y z, Unseen edge pin i y → Unseen edge pin i z → target y = target z := by
  rw [fixed_action_iff edge pin (fun y a => a = target y)]
  constructor
  · intro cover i y z uy uz
    obtain ⟨a, ha⟩ := cover y
    exact (ha y (Or.inl rfl)).symm.trans (ha z (Or.inr ⟨i, uy, uz⟩))
  · intro same z
    refine ⟨target z, fun y h => ?_⟩
    rcases h with eq | ⟨i, uz, uy⟩
    · rw [eq]
    exact same i _ _ uz uy

theorem fixed_meaning_iff [Nonempty K] :
    (∃ plan : Y → Y, ∀ encode : K → Equiv.Perm Y, Allowed edge pin encode →
      ∀ i y, plan (encode i y) = y) ↔
      ∀ i, {y | Unseen edge pin i y}.Subsingleton := by
  refine (fixed_answer_iff edge pin (fun y : Y => y)).trans ?_
  exact ⟨fun h i _ hy _ hz => h i _ _ hy hz, fun h i _ _ hy hz => h i hy hz⟩

/-- Even after setting the reference of the codes, the reason for the
response must still be established. Each possible interpretation of a
single mark must admit the same supported response. -/
theorem calibrated_good_iff [Nonempty K] {M Gift Q Z : Type} [Preorder Q]
    (C : Inquiry M Gift (Q × Set Z)) (works : Y → A → Prop)
    (profile : Y → A → Q × Set Z) (b : Z) (perf : C.Perfect) (ok : C.Coherent) :
    (∃ plan : Y → A, ∀ encode : K → Equiv.Perm Y, Allowed edge pin encode →
      ∀ i y, forGood C works profile b y (plan (encode i y))) ↔
      ∀ z, ∃ a, ∀ y, Possible edge pin z y → supported C works profile b y a := by
  have law : forGood C works profile b = supported C works profile b := by
    funext w a
    exact propext (and_congr_right fun _ => C.contrast_iff perf ok _ _)
  rw [law]
  exact fixed_action_iff edge pin _

/-- Two contexts each anchor one of three meanings. Consider an action
which helps on every meaning except its own index. Each context has a
safe response to every mark, even as the unknown encoding varies. -/
def isolated (_ _ : Bool) : Prop := False

def partialKey (i : Bool) (y : Fin 3) : Prop := y = if i then 1 else 2

theorem separate_plans (i : Bool) :
    ∃ plan : Fin 3 → Fin 3, ∀ enc : Bool → Equiv.Perm (Fin 3),
        Allowed isolated partialKey enc → ∀ y, plan (enc i y) ≠ y := by
  let a : Fin 3 := if i then 1 else 2
  have ne : a ≠ 0 := by unfold a; split <;> decide
  refine ⟨fun z => if z = a then 0 else a, ?_⟩
  intro enc ok y
  have fixed : enc i a = a := ok.2 i a rfl
  by_cases e : enc i y = a
  · have same := (enc i).injective (e.trans fixed.symm)
    simpa [fixed, same] using ne.symm
  have neq : a ≠ y := fun eq => e (by rw [← eq]; exact fixed)
  simpa [e] using neq

theorem zero_can_mean_anything (y : Fin 3) :
    Possible isolated partialKey 0 y := by
  have alone {i j} (e : EqvGen isolated i j) : i = j :=
    along (f := id) (fun _ _ bad => False.elim bad) e
  have unseen {i z} (no : ¬partialKey i z) : Unseen isolated partialKey i z := by
    intro j path
    rw [← alone path]
    exact no
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr ⟨false, unseen (by simp [partialKey]), unseen (by simp [partialKey])⟩
  · exact Or.inr ⟨true, unseen (by simp [partialKey]), unseen (by simp [partialKey])⟩

theorem no_shared_plan :
    ¬ ∃ plan : Fin 3 → Fin 3, ∀ enc : Bool → Equiv.Perm (Fin 3),
        Allowed isolated partialKey enc → ∀ i y, plan (enc i y) ≠ y := by
  rw [fixed_action_iff isolated partialKey (fun y a : Fin 3 => a ≠ y)]
  intro h
  obtain ⟨a, works⟩ := h 0
  exact works a (zero_can_mean_anything a) rfl

theorem one_cross_suffices (enc : Bool → Equiv.Perm (Fin 3))
    (ok : Allowed (fun i j => i = false ∧ j = true) partialKey enc) :
    ∀ i y, enc i y = y := by
  have eq := (pass_iff _ _).mp ok.1 false true ⟨rfl, rfl⟩
  have one : enc true 1 = 1 := ok.2 true 1 rfl
  have two : enc true 2 = 2 := by rw [← eq]; exact ok.2 false 2 rfl
  have zero : enc true 0 = 0 := by
    have ne1 := (enc true).injective.ne (by decide : (0 : Fin 3) ≠ 1)
    have ne2 := (enc true).injective.ne (by decide : (0 : Fin 3) ≠ 2)
    rw [one] at ne1
    rw [two] at ne2
    revert ne1 ne2
    generalize enc true 0 = z
    fin_cases z <;> decide
  have h (y : Fin 3) : enc true y = y := by
    fin_cases y
    · exact zero
    · exact one
    · exact two
  intro i y
  cases i
  · rw [eq]; exact h y
  exact h y

end Crossed
end
end DDF.Research.Interpretation

/-!
## Perfect self-knowledge and actual effects

A proposition about the represented history can test any feature of the
whole state vector. No inference from information to a conscious subject
is built into the definition. The information partition is supplied.
-/

namespace DDF.Research.SelfKnowledge

open DDF.Research.AseityInformation
open DDF.Reality.GroundAndContingency
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.FrontierDiscovery.EpistemicLogicCommonKnowledgeAumannAgreement (Knowledge)
set_option autoImplicit false

variable {B P W S : Type} {G : GroundOrder B P} {r : B}

def SeesHistory (I : Setoid W) (s : B → W → S) : Prop :=
  ∀ u (E : (B → S) → Prop), E (fun x => s x u) → Knowledge I (fun v => E (fun x => s x v)) u

def SeesSource (I : Setoid W) (s : B → W → S) (r : B) : Prop :=
  ∀ u v, I.r u v → s r u = s r v

theorem sees_iff (I : Setoid W) (s : B → W → S) :
    SeesHistory I s ↔ ∀ u v, I.r u v → ∀ x, s x u = s x v := by
  constructor
  · intro all u v eq x
    exact all u (fun z => s x u = z x) rfl v eq
  · intro distinguish u E hu v eq
    have same : (fun x => s x u) = (fun x => s x v) := funext (distinguish u v eq)
    exact (congrArg E same).mp hu

/-- A decomposition relative to an independently specified information
partition. Only pairs the subject cannot distinguish need be tested. -/
theorem history_iff_self_and_trace (I : Setoid W) (h : Source G r)
    {s : B → W → S} (law : Local G r s) :
    SeesHistory I s ↔ SeesSource I s r ∧ ∀ u v, I.r u v → Trace G s u v := by
  rw [sees_iff]
  constructor
  · intro all
    exact ⟨fun u v eq => all u v eq r, fun u v eq =>
      (trace_iff h law u v).mpr fun _ => all u v eq⟩
  · rintro ⟨self, tested⟩ u v eq
    exact (trace_iff h law u v).mp (tested u v eq) (self u v eq)

/-- In this pair the same propositional content of the gift menu can be
known at either world. At the source, knowing its own state discriminates
the actual outcome exactly if it carries the elective difference. -/
theorem optional_gift_knowledge (flag : Bool) :
    let I := Setoid.ker (giftCode flag 0)
    let s := giftCode flag
    SeesSource I s 0 ∧
      (∀ w (o : Option Unit), o ∈ optionalGiftMenu →
         Knowledge I (fun v => Possibly (lovingChoice optionalGift).access v
           (fun t => (lovingChoice optionalGift).outcome t = o)) w) ∧
      (SeesHistory I s ↔ flag = true) := by
  intro I s
  refine ⟨fun _ _ e => e, ?_, ?_⟩
  · rintro w (_ | ⟨⟩) _ v _
    · exact ⟨false, trivial, rfl⟩
    · exact ⟨true, trivial, rfl⟩
  · rw [sees_iff]
    cases flag
    · constructor
      · intro h
        have impossible : giftCode false 1 false = giftCode false 1 true :=
          h false true rfl 1
        simp [giftCode, optionalGift] at impossible
      · simp
    · refine ⟨fun _ => rfl, fun _ u v eq x => ?_⟩
      change giftCode true 0 u = giftCode true 0 v at eq
      change giftCode true x u = giftCode true x v
      simpa [giftCode] using eq

/-- A lower bound without probabilities or a finite universe. Distinguishing
a designated fact of the actual effect requires at least as many available
information states as there are distinct answers among fitting options. -/
theorem distinction_budget {Gift Y : Type} (A : CreativeAgency W Gift) (w : W)
    {fits : Option Gift → Prop} (laws : CreativeFreedom A w fits)
    (fact : Option Gift → Y) (signal : W → S)
    (adequate : ∀ u v, A.access w u → A.access w v → signal u = signal v →
      fact (A.outcome u) = fact (A.outcome v)) :
    Nonempty ((↥(fact '' {o | fits o})) ↪ ↥(signal '' {u | A.access w u})) := by
  have representative (y : ↥(fact '' {o | fits o})) :
      ∃ u, A.access w u ∧ fact (A.outcome u) = y.val := by
    obtain ⟨o, ho, eq⟩ := y.property
    obtain ⟨u, hu, will⟩ := laws.realizable o ho
    have outcome : A.outcome u = o := (laws.effective u hu).trans will
    exact ⟨u, hu, (congrArg fact outcome).trans eq⟩
  choose pick hp using representative
  refine ⟨⟨fun y => ⟨signal (pick y), pick y, (hp y).1, rfl⟩, ?_⟩⟩
  intro y z eq
  have same : signal (pick y) = signal (pick z) := congrArg Subtype.val eq
  exact Subtype.ext ((hp y).2.symm.trans
    ((adequate _ _ (hp y).1 (hp z).1 same).trans (hp z).2))

/-- The bound is sharp for the designated fact if all accessible choices
are perfect. This is an information minimum, with no claim of a causal
implementation by reading back an effect. -/
theorem budget_attained {Gift Y : Type} (A : CreativeAgency W Gift) (w : W)
    {fits : Option Gift → Prop} (laws : CreativeFreedom A w fits)
    (perfect : w ∈ A.frame.box A.perfect) (fact : Option Gift → Y) :
    (fact ∘ A.wills) '' {u | A.access w u} = fact '' {o | fits o} ∧
    ∀ u, A.access w u → (fact ∘ A.wills) u = fact (A.outcome u) := by
  constructor
  · ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨A.wills u, laws.sound u hu (perfect u hu), rfl⟩
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨u, hu, eq⟩ := laws.realizable o ho
      exact ⟨u, hu, congrArg fact eq⟩
  · intro u hu
    exact congrArg fact (laws.effective u hu).symm

end DDF.Research.SelfKnowledge

/-!
## A universal ground and more than one place where a difference may begin

The direct inputs sufficient to settle a state can be a proper subrelation
of ontological priority. A creature can depend for its existence while its
response is left free by those inputs. The set of exceptions marks places
where local determination is *not required*. Nothing requires them to vary.
-/

namespace DDF.Research.DivineKnowledge

open DDF.Research.SelfKnowledge
open DDF.Research.AseityInformation
open DDF.Reality.AseityCoverage
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open Relation
open scoped Classical
set_option autoImplicit false

variable {B P W S : Type} {G : GroundOrder B P} {r : B}

/-- The earlier conclusion covers every predicate of the represented history.
For it to cover every predicate of worlds, the history must distinguish worlds.
The necessity is for a guarantee across information partitions. -/
theorem history_suffices_iff (s : B → W → S) :
    (∀ I : Setoid W, SeesHistory I s → ∀ w, OmniscientAt ⟨I.r⟩ w) ↔
    Function.Injective (fun w x => s x w) := by
  constructor
  · intro all u v eq
    let I := Setoid.ker (fun w x => s x w)
    have sees : SeesHistory I s := (sees_iff _ _).mpr fun _ _ h x => congrFun h x
    exact (((omniscientAt_iff _ u).mp (all I sees u) v).mp eq).symm
  · intro distinguish I sees w
    rw [omniscientAt_iff]
    intro v
    exact ⟨fun e => (distinguish (funext ((sees_iff _ _).mp sees w v e))).symm,
      fun e => e.symm ▸ I.refl w⟩

/-- The exceptional set can include both the source and created agents. -/
def SettledAway (G : GroundOrder B P) (sites : Set B) (s : B → W → S) : Prop :=
  ∀ x, x ∉ sites → ∀ u v, (∀ y, G.prior y x → s y u = s y v) → s x u = s x v

/-- Only differences for which the specified inputs agree have to be
distinguished separately at a place of creaturely choice. -/
def SeesChoices (I : Setoid W) (G : GroundOrder B P) (choices : Set B)
    (s : B → W → S) : Prop :=
  ∀ x ∈ choices, ∀ u v, I.r u v → (∀ y, G.prior y x → s y u = s y v) → s x u = s x v

theorem with_choices_iff (r : B) (I : Setoid W) (choices : Set B)
    {s : B → W → S} (law : SettledAway G (insert r choices) s) :
    SeesHistory I s ↔ SeesSource I s r ∧ SeesChoices I G choices s ∧
      ∀ u v, I.r u v → Trace G s u v := by
  constructor
  · intro all
    have same := (sees_iff _ _).mp all
    refine ⟨fun u v e => same u v e r, fun x _ u v e _ => same u v e x, ?_⟩
    intro u v e
    apply (unique_iff _).mpr
    exact fun x diff => (diff (same u v e x)).elim
  · rintro ⟨self, known, trace⟩
    apply (sees_iff _ _).mpr
    intro u v e x
    by_contra change
    obtain ⟨m, first, _⟩ := (unique_iff _).mp (trace u v e) x change
    have inputs : ∀ y, G.prior y m → s y u = s y v := by
      intro y edge
      by_contra d
      exact first.2 y (.single edge) d
    by_cases root : m = r
    · subst m
      exact first.1 (self u v e)
    by_cases site : m ∈ choices
    · exact first.1 (known m site u v e inputs)
    exact first.1 (law m (by simp [root, site]) u v inputs)

/-- Delete every direct dependency with a known endpoint. No transitive
closure is taken before deletion. -/
def unseenOrder (G : GroundOrder B P) (seen : Set B) : GroundOrder B P :=
  {G with prior := fun y x => y ∉ seen ∧ x ∉ seen ∧ G.prior y x}

def Determines (G : GroundOrder B P) (sites seen : Set B) : Prop :=
  ∀ (T V : Type) (s : B → T → V), SettledAway G sites s →
    ∀ u v, (∀ x ∈ seen, s x u = s x v) → ∀ x, s x u = s x v

/-- A failure always has a two-case, one-bit witness. -/
def BinaryTest (G : GroundOrder B P) (sites seen : Set B) : Prop :=
  ∀ s : B → Bool → Bool, SettledAway G sites s →
    (∀ x ∈ seen, s x false = s x true) → ∀ x, s x false = s x true

theorem binary_necessary {sites seen : Set B} (test : BinaryTest G sites seen) :
    sites ⊆ seen ∧ WellFounded (unseenOrder G seen).prior := by
  constructor
  · intro x site
    by_contra missed
    let pulse : B → Bool → Bool := fun z b => if z = x then b else false
    have localLaw : SettledAway G sites pulse := by
      intro z hz u v _
      have ne : z ≠ x := fun e => hz (e.symm ▸ site)
      simp [pulse, ne]
    have same := test pulse localLaw (fun z hz => by
      have ne : z ≠ x := fun e => missed (e ▸ hz)
      simp [pulse, ne]) x
    simp [pulse] at same
  · let H := unseenOrder G seen
    have law : SettledAway G sites (relay H) := by
      intro x _ u v eq
      by_cases a : Acc H.prior x
      · simp [relay, a]
      obtain ⟨y, edge, bad⟩ := prior_outside a
      have e : u = v := by simpa [relay, bad] using eq y edge.2.2
      rw [e]
    have visible (x) (hx : x ∈ seen) : Acc H.prior x :=
      .intro x fun _ e => (e.2.1 hx).elim
    have same := test _ law (fun x hx => by simp [relay, visible x hx])
    refine ⟨fun x => ?_⟩
    change Acc H.prior x
    by_contra bad
    simpa [relay, bad] using same x

theorem determines_iff (G : GroundOrder B P) (sites seen : Set B) :
    Determines G sites seen ↔ sites ⊆ seen ∧ WellFounded (unseenOrder G seen).prior := by
  constructor
  · intro all
    exact binary_necessary fun s law => all _ _ s law false true
  · rintro ⟨includeSites, wf⟩ T V s law u v matchSeen x
    induction x using wf.induction with
    | h x ih =>
      by_cases hx : x ∈ seen
      · exact matchSeen x hx
      refine law x (fun site => hx (includeSites site)) u v ?_
      intro y edge
      by_cases hy : y ∈ seen
      · exact matchSeen y hy
      exact ih y ⟨hy, hx, edge⟩

theorem binary_complete (G : GroundOrder B P) (sites seen : Set B) :
    BinaryTest G sites seen ↔ Determines G sites seen :=
  ⟨fun t => (determines_iff _ _ _).mpr (binary_necessary t),
   fun all s law => all _ _ s law false true⟩

/-- The original recursive law, now tested on the remaining direct inputs. -/
theorem determines_iff_equations (G : GroundOrder B P) (sites seen : Set B) :
    Determines G sites seen ↔ sites ⊆ seen ∧
    ∀ E : B → Prop, ∃! T, Solves {unseenOrder G seen with present := E} T := by
  rw [determines_iff, uniform_iff_wellFounded]

/-- Knowing the selected positions yields all represented truths. -/
theorem from_known_positions (I : Setoid W) {sites seen : Set B}
    (det : Determines G sites seen) {s : B → W → S} (law : SettledAway G sites s)
    (knows : ∀ x ∈ seen, SeesSource I s x) : SeesHistory I s :=
  (sees_iff I s).mpr fun u v eq => det _ _ s law u v fun x hx => knows x hx u v eq

end DDF.Research.DivineKnowledge

/-! ## Same source, same strict ancestry, different requirements for knowledge -/

namespace DDF.Research.DivineKnowledge.Infinite

open DDF.Research.DivineKnowledge
open DDF.Research.AseityInformation
open DDF.Reality.AseityCoverage
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open Relation

set_option autoImplicit false

/-- The source and the next positive position are the only immediate inputs. -/
def chain : GroundOrder ℕ Unit :=
  {exampleG with prior := fun y x => 0 < x ∧ (y = 0 ∨ y = x+1)}

theorem root : Source chain 0 :=
  ⟨⟨trivial, fun _ e => (Nat.lt_irrefl 0) e.1⟩, fun x =>
    if h : x = 0 then h ▸ .refl
    else .single ⟨Nat.pos_of_ne_zero h, Or.inl rfl⟩⟩

private theorem wider {x y : ℕ} (e : chain.prior y x) : exampleG.prior y x := by
  change 0 < x ∧ (y = 0 ∨ y = x+1) at e
  exact ⟨e.1, e.2.imp_right (fun h => by omega)⟩

private theorem skip {x y : ℕ} (pos : 0 < x) (h : x < y) : TransGen chain.prior y x := by
  induction y, h using Nat.le_induction with
  | base => exact .single ⟨pos, Or.inr rfl⟩
  | succ j _ ih => exact ih.head (show chain.prior (j+1) j from ⟨by omega, Or.inr rfl⟩)

theorem same_ancestry (x y : ℕ) :
    groundAccess chain x y ↔ groundAccess exampleG x y := by
  constructor
  · intro path
    induction path with
    | single e => exact .single (wider e)
    | tail _ e ih => exact ih.tail (wider e)
  · intro path
    have step {a b} (p : exampleG.prior a b) : TransGen chain.prior a b :=
      p.2.elim (fun eq => .single ⟨p.1, Or.inl eq⟩) (skip p.1)
    induction path with
    | single e => exact step e
    | tail _ e ih => exact ih.trans (step e)

theorem same_equations (E T : ℕ → Prop) :
    Solves {chain with present := E} T ↔ Solves {exampleG with present := E} T := by
  change (∀ x, T x ↔ E x ∧ ∀ y, groundAccess chain x y → ¬ T y) ↔
         (∀ x, T x ↔ E x ∧ ∀ y, groundAccess exampleG x y → ¬ T y)
  simp only [same_ancestry]

theorem chain_iff (known : Set ℕ) :
    Determines chain {0} known ↔ 0 ∈ known ∧ ∀ n, ∃ k, n ≤ k ∧ k ∈ known := by
  constructor
  · intro det
    obtain ⟨sites, wf⟩ := (determines_iff _ _ _).mp det
    refine ⟨sites rfl, ?_⟩
    intro n
    by_contra! bounded
    obtain ⟨m, hm, minimal⟩ := wf.has_min {i | n < i} ⟨n+1, Nat.lt_succ_self _⟩
    change n < m at hm
    exact minimal (m+1) (show n < m+1 by omega)
      ⟨bounded _ (by omega), bounded _ hm.le, by omega, Or.inr rfl⟩
  · rintro ⟨zero, cofinal⟩ T V s law u v agree
    have step (k n : ℕ) (endSeen : n+k ∈ known) : s n u = s n v := by
      induction k generalizing n with
      | zero => exact agree n endSeen
      | succ k ih =>
        by_cases z : n = 0
        · subst n; exact agree 0 zero
        refine law n z u v ?_
        intro m e
        rcases e.2 with rfl | rfl
        · exact agree 0 zero
        · apply ih (n+1)
          rwa [show n+1+k = n+k.succ by omega]
    intro n
    obtain ⟨k, le, hk⟩ := cofinal n
    exact step (k-n) n (by rwa [Nat.add_sub_of_le le])

theorem all_deeper_iff (known : Set ℕ) :
    Determines exampleG {0} known ↔ 0 ∈ known ∧ ∃ n, ∀ k, n ≤ k → k ∈ known := by
  constructor
  · intro det
    obtain ⟨sites, wf⟩ := (determines_iff _ _ _).mp det
    have zero : 0 ∈ known := sites rfl
    refine ⟨zero, ?_⟩
    by_contra! often
    obtain ⟨i, _, hi⟩ := often 0
    obtain ⟨m, hm, minimal⟩ := wf.has_min {k | k ∉ known} ⟨i, hi⟩
    obtain ⟨k, hk, absent⟩ := often (m+1)
    have ne : m ≠ 0 := fun e => hm (e.symm ▸ zero)
    exact minimal k absent ⟨absent, hm, Nat.pos_of_ne_zero ne, Or.inr hk⟩
  · rintro ⟨zero, n, eventually⟩
    apply (determines_iff _ _ _).mpr
    refine ⟨Set.singleton_subset_iff.mpr zero, ?_⟩
    apply Subrelation.wf (r := (measure (fun i : ℕ => n-i)).rel) _ (measure _).wf
    intro a b e
    change n-a < n-b
    have hb : b < n := lt_of_not_ge fun le => e.2.1 (eventually b le)
    rcases e.2.2.2 with eq | lt
    · exact (e.1 (eq.symm ▸ zero)).elim
    · omega

theorem even_positions :
    Determines chain {0} {i | i % 2 = 0} ∧
    ¬Determines exampleG {0} {i | i % 2 = 0} := by
  constructor
  · exact (chain_iff _).mpr ⟨rfl, fun n => ⟨2*n, by omega, by change 2*n % 2 = 0; omega⟩⟩
  · intro det
    obtain ⟨_, n, h⟩ := (all_deeper_iff _).mp det
    have bad : (2*n+1) % 2 = 0 := h _ (by omega)
    omega

end DDF.Research.DivineKnowledge.Infinite

/-! ## Knowing a response and knowing the person to whom one responds -/

namespace DDF.Research.DivineKnowledge.Petitions

open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open DDF.Foundations.ModalAndOntology (KripkeFrame)
set_option autoImplicit false

variable {T : Type}

def answers (request : T → Petition) : T → Reply := fun t => responsive (request t)

/-- The conditional rule and actual replies are fixed. At each withholding
one independent choice remains between silence and an unfree request. -/
abbrev withheld (reply : T → Reply) := {t // reply t = .withhold}

def voiced : Petition → Bool
  | .silent => false
  | _ => true

def recover : Reply → Bool → Petition
  | .grant, _ => .free
  | .withhold, false => .silent
  | .withhold, true => .unfree

theorem recover_exactly (p : Petition) : recover (responsive p) (voiced p) = p := by
  cases p <;> rfl

def fill (reply : T → Reply) (bits : withheld reply → Bool) (t : T) : Petition :=
  if h : reply t = .withhold then recover .withhold (bits ⟨t,h⟩) else .free

theorem fill_answers (reply : T → Reply) (bits : withheld reply → Bool) :
    answers (fill reply bits) = reply := by
  funext t
  change responsive (fill reply bits t) = reply t
  unfold fill
  split
  · rename_i h
    cases e : bits ⟨t,h⟩ <;> exact h.symm
  · rename_i h
    cases e : reply t with
    | grant => rfl
    | withhold => contradiction

def choices (reply : T → Reply) :
    {request : T → Petition // answers request = reply} ≃ (withheld reply → Bool) where
  toFun p i := voiced (p.val i.val)
  invFun bits := ⟨fill reply bits, fill_answers _ _⟩
  left_inv p := by
    apply Subtype.ext
    funext t
    have h : responsive (p.val t) = reply t := congrFun p.property t
    change fill reply (fun i => voiced (p.val i.val)) t = p.val t
    unfold fill
    split
    · rename_i e
      exact (show recover .withhold (voiced (p.val t)) = p.val t by
        rw [← h.trans e]; exact recover_exactly _)
    · rename_i e
      cases hp : p.val t <;> simp_all [responsive]
  right_inv bits := by
    funext i
    change voiced (fill reply bits i.val) = bits i
    simp only [fill, dite_eq_left i.property]
    cases e : bits i <;> rfl

theorem count_compatible [Finite T] (reply : T → Reply) :
    Nat.card {request : T → Petition // answers request = reply} =
      2 ^ Nat.card (withheld reply) := by
  rw [Nat.card_congr (choices reply), Nat.card_fun]
  simp

/-- Even the optimal actual plan leaves the same ambiguity. Omniscience
is not used here. It was a separate premise of classicalProvidence. -/
theorem optimal_plan_fiber [Finite T] (v : Valuation) (range : v.InRange) (plan : T → Reply) :
    Nat.card {request : T → Petition // ∀ t, v.Optimal (request t) (plan t)} =
      2 ^ Nat.card (withheld plan) := by
  have eq : (fun request : T → Petition => ∀ t, v.Optimal (request t) (plan t)) =
      (fun request => answers request = plan) := by
    funext request
    apply propext
    simp only [optimal_iff_responsive range, answers, funext_iff, eq_comm]
  rw [eq]
  exact count_compatible plan

def frame (extra : (T → Petition) → Bool) : KripkeFrame (T → Petition) :=
  ⟨fun u v => answers u = answers v ∧ extra u = extra v⟩

/-- The same policy can be used at every time, even on infinite courses.
Knowledge of whether anyone asked at each withholding closes exactly the gap. -/
def supplements (test : (T → Petition) → T → Bool) : KripkeFrame (T → Petition) :=
  ⟨fun u v => answers u = answers v ∧
    ∀ t, answers u t = .withhold → test u t = test v t⟩

theorem with_utterance (request : T → Petition) :
    OmniscientAt (supplements (fun p t => voiced (p t))) request := by
  rw [omniscientAt_iff]
  intro p
  constructor
  · rintro ⟨same, known⟩
    funext t
    have eq : responsive (request t) = responsive (p t) := congrFun same t
    have bit : responsive (request t) = .withhold → voiced (request t) = voiced (p t) := known t
    cases h : request t <;> cases k : p t <;> simp_all [responsive, voiced]
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩

/-- Which actual histories can be known in full from replies alone? -/
theorem replies_alone_iff (request : T → Petition) :
    OmniscientAt (frame (fun _ => false)) request ↔ ∀ t, request t = .free := by
  rw [omniscientAt_iff]
  constructor
  · intro all t
    by_contra notFree
    have no : answers request t = .withhold := by
      unfold answers
      cases h : request t <;> simp_all [responsive]
    let b : withheld (answers request) → Bool := fun _ => !voiced (request t)
    have same := (all (fill (answers request) b)).mp ⟨(fill_answers _ _).symm, rfl⟩
    have different := congrArg (fun f : T → Petition => voiced (f t)) same
    change voiced (fill (answers request) b t) = voiced (request t) at different
    simp only [fill, dite_eq_left no, b] at different
    revert different
    generalize voiced (request t) = value
    cases value <;> decide
  · intro free v
    constructor
    · rintro ⟨same,_⟩
      funext t
      have eq : responsive (request t) = responsive (v t) := congrFun same t
      cases h : v t <;> simp [free t, h, responsive] at eq ⊢
    · rintro rfl
      exact ⟨rfl, rfl⟩

end DDF.Research.DivineKnowledge.Petitions

/-! ## Knowledge of a free response and disclosure to the responder -/

namespace DDF.Research.DivineKnowledge.Disclosure

open DDF.Rivals.MolinismAndMiddleKnowledge
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open scoped Classical
set_option autoImplicit false

variable {Act Content Signal : Type}

/-- A policy describes how the agent would respond to each received signal.
A proposed announcement is correct if the action actually taken after hearing
it has the announced property. No assumption about who selected the policy. -/
def Accurate (fact : Act → Content) (hear : Content → Signal)
    (policy : Signal → Act) (m : Content) : Prop :=
  fact (policy (hear m)) = m

/-- Exact disclosure criterion when the possible responses can be selected
independently for each distinguishable signal. If a signal admits no
response, the universal policy quantifier would be vacuous. -/
theorem disclosure_iff (fact : Act → Content) (hear : Content → Signal)
    (can : Signal → Act → Prop) :
    (∀ f : Signal → Act, (∀ k, can k (f k)) → ∃ m, Accurate fact hear f m) ↔
      ∃ k, ∀ a, can k a → hear (fact a) = k := by
  constructor
  · intro all
    by_contra! avoids
    choose f valid misses using avoids
    obtain ⟨m, hit⟩ := all f valid
    exact misses (hear m) (congrArg hear hit)
  · rintro ⟨k, fixed⟩ f valid
    have h := fixed _ (valid k)
    exact ⟨fact (f k), by unfold Accurate; rw [h]⟩

/-- For arbitrary reactions, one guaranteed accurate announcement exists
exactly when no two attainable answers can be told apart by the listener.
Then that answer is also unique for each policy. -/
theorem unrestrained_iff [Nonempty Act] (fact : Act → Content) (hear : Content → Signal) :
    (∀ f : Signal → Act, ∃ m, Accurate fact hear f m) ↔
      ∀ a b, hear (fact a) = hear (fact b) := by
  have h := disclosure_iff fact hear (fun _ _ => True)
  simp at h
  rw [h]
  constructor
  · rintro ⟨_, same⟩ a b
    exact (same a).trans (same b).symm
  · intro same
    let b : Act := Classical.arbitrary _
    exact ⟨hear (fact b), fun a => same a b⟩

theorem unique_iff_unrestrained [Nonempty Act] (fact : Act → Content)
    (hear : Content → Signal) :
    (∀ f : Signal → Act, ∃! m, Accurate fact hear f m) ↔
      ∀ a b, hear (fact a) = hear (fact b) := by
  constructor
  · exact fun h => (unrestrained_iff _ _).mp fun f => (h f).exists
  · intro same f
    obtain ⟨m, hm⟩ := (unrestrained_iff _ _).mpr same f
    refine ⟨m, hm, fun y hy => ?_⟩
    have h : hear y = hear m := (congrArg hear hy.symm).trans
      ((same (f (hear y)) (f (hear m))).trans (congrArg hear hm))
    exact hy.symm.trans ((congrArg (fun z => fact (f z)) h).trans hm)

/-- Every hidden answer is compatible with a unique correct report,
including when an exposed prediction would be defeated. -/
theorem private_knowledge (fact : Act → Content) (quiet : Signal) (f : Signal → Act) :
    ∃! m, Accurate fact (fun _ => quiet) f m :=
  ⟨fact (f quiet), rfl, fun _ e => e.symm⟩

theorem open_binary :
    (¬ ∃ m, Accurate (id : Bool → Bool) id (!·) m) ∧
    (∀ m, Accurate (id : Bool → Bool) id id m) := by
  constructor
  · rintro ⟨m,h⟩
    cases m <;> contradiction
  · exact fun _ => rfl

/-- A binary answer about what would happen if one stayed is evaluated
at that antecedent. A warning can then be the reason for leaving. -/
def warning (dangerIfStay : Bool) (message : Bool) :=
  if message then false else dangerIfStay

theorem conditional_warning :
    (∀ risk : Bool, ∃! m, risk = m) ∧
    warning true true = false ∧ warning true false = true ∧
    ¬ ∃ m, Accurate id id (warning true) m := by
  refine ⟨fun risk => ⟨risk, rfl, fun _ e => e.symm⟩, rfl, rfl, ?_⟩
  rintro ⟨m,h⟩
  cases m <;> contradiction

/-- A creature's possible reactions are the first row of the existing
middle-knowledge table. In the second row, the pursuit leads to surrender
if the first agent stays. The unvisited answer can change while every
enacted history stays exactly the same. -/
def refuge (ifStay : Bool) : CCF Unit Bool Bool :=
  ⟨fun _ => false, fun _ stays => stays && ifStay⟩

theorem same_escape :
    (∀ d, actualize (refuge true) d = actualize (refuge false) d) ∧
    (∀ d P, FreeKnowledge (refuge true) d P ↔ FreeKnowledge (refuge false) d P) ∧
    MiddleKnowledge (refuge true) (.second () true true) ∧
    ¬MiddleKnowledge (refuge false) (.second () true true) ∧
    LibertarianAt (refuge true) () ∧ LibertarianAt (refuge false) () := by
  have same (d) : actualize (refuge true) d = actualize (refuge false) d := by
    cases d <;> rfl
  refine ⟨same, fun d P => by simp only [FreeKnowledge, same d], rfl, fun e => Bool.noConfusion e,
    ?_, ?_⟩
  all_goals
    rw [libertarianAt_iff]
    exact ⟨⟨true, by decide⟩, ⟨true, by decide⟩⟩

/-- Two possible worlds share a past and an issued permission. The act
itself is contingent. A truthful answer about it varies with the act.
Fixing that answer in the alternative comparison excludes the alternative. -/
theorem alternatives_iff {W Past : Type} (past : W → Past) (act : W → Act)
    (verdict : W → Act) (right : ∀ w, verdict w = act w) (u : W) :
    (∃ v, past v = past u ∧ act v ≠ act u) ↔
    (∃ v, past v = past u ∧ verdict v ≠ verdict u) := by
  simp only [right]

end DDF.Research.DivineKnowledge.Disclosure

/-!
## From awareness of what is actual to knowledge of what is absent

A positive fact is a member of a world-dependent set. We never assume
that the complements of these facts are also recorded, or that every true
world predicate is already a positive fact.
-/

namespace DDF.Research.DivineKnowledge.Positive

open Relation
open DDF.Research.DivineKnowledge
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open scoped Classical

set_option autoImplicit false
variable {W S L B P : Type}

/-- Knowledge of each fact on the list whenever it obtains, at every world. -/
def Aware (I : KripkeFrame W) (facts : W → Set L) : Prop :=
  ∀ u v, I.access u v → facts u ⊆ facts v

theorem aware_iff_box (I : KripkeFrame W) (facts : W → Set L) :
    Aware I facts ↔ ∀ u z, z ∈ facts u → u ∈ I.box {v | z ∈ facts v} :=
  ⟨fun h u _ hu v edge => h u v edge hu, fun h u v e z hz => h u z hz v e⟩

/-- A return may use several information steps. -/
def Returns (I : KripkeFrame W) : Prop :=
  ∀ u v, I.access u v → ReflTransGen I.access v u

theorem along {I : KripkeFrame W} {facts : W → Set L} (h : Aware I facts)
    {u v} (p : ReflTransGen I.access u v) : facts u ⊆ facts v := by
  induction p with
  | refl => exact Set.Subset.rfl
  | tail _ e ih => exact ih.trans (h _ _ e)

/-- Return paths are necessary and sufficient for the uniform inference
from globally known positive truths to their known absences. -/
theorem negatives_iff_return (I : KripkeFrame W) :
    (∀ E : Set W, (∀ u ∈ E, u ∈ I.box E) → ∀ v ∉ E, v ∈ I.box Eᶜ) ↔ Returns I := by
  constructor
  · intro rule u v e
    by_contra blocked
    let E : Set W := {x | ReflTransGen I.access v x}
    have closed : ∀ a ∈ E, a ∈ I.box E :=
      fun _ ha _ step => ReflTransGen.tail ha step
    exact rule E closed u blocked v e .refl
  · intro ret E pos v no u e yes
    have pull {i j} (p : ReflTransGen I.access i j) : i ∈ E → j ∈ E := by
      induction p with
      | refl => exact id
      | tail _ step ih => exact fun start => pos _ (ih start) _ step
    exact no (pull (ret v u e) yes)

/-- Without return paths, strict extensions must be excluded separately.
With return paths, distinct profiles suffice. -/
def Separates (returning : Bool) (facts : S → Set L) : Prop :=
  ∀ a b, facts a ⊆ facts b → (returning = true → facts b ⊆ facts a) → a = b

theorem separating_with_return (facts : S → Set L) :
    Separates true facts ↔ Function.Injective facts := by
  constructor
  · intro h a b e
    exact h a b e.subset (fun _ => e.symm.subset)
  · exact fun h _ _ sub back => h (Set.Subset.antisymm sub (back rfl))

theorem separating_without_return (facts : S → Set L) :
    Separates false facts ↔ ∀ a b, facts a ⊆ facts b → a = b :=
  ⟨fun h a b sub => h a b sub (by simp), fun h a b sub _ => h a b sub⟩

def ReflexiveInfo (I : KripkeFrame W) := ∀ u, I.access u u

theorem positive_suffices_iff (returning : Bool) (facts : W → Set L) :
    (∀ I : KripkeFrame W, ReflexiveInfo I → (returning = true → Returns I) →
      Aware I facts → ∀ u, OmniscientAt I u) ↔ Separates returning facts := by
  constructor
  · intro all u v sub back
    let F : KripkeFrame W :=
      ⟨fun x y => facts x ⊆ facts y ∧ (returning = true → facts y ⊆ facts x)⟩
    have yes : ∀ x, OmniscientAt F x := all F
      (fun _ => ⟨Set.Subset.rfl, fun _ => Set.Subset.rfl⟩)
      (fun hr _ _ e => .single ⟨e.2 hr, fun _ => e.1⟩) (fun _ _ e => e.1)
    exact (((omniscientAt_iff _ _).mp (yes u) v).mp ⟨sub,back⟩).symm
  · intro sep I refl ret knows u
    rw [omniscientAt_iff]
    exact fun v => ⟨fun e => (sep u v (knows _ _ e)
      (fun h => along knows (ret h u v e))).symm, fun eq => eq.symm ▸ refl u⟩

/-- Intrinsic intellect alone and knowledge of all positive objects of
effective creation. Under the DDF simplicity laws, this already entails
collapse of the creation profile, without postulating omniscience. -/
def intrinsic (M : Agency W S L) : KripkeFrame W := ⟨fun x y => M.intellect x = M.intellect y⟩

theorem intrinsic_awareness_iff {M : Agency W S L} (simple : DivineSimplicity M)
    (laws : CreativeLaws M) :
    Aware (intrinsic M) (fun w => {c | Intends M w c}) ↔ ModalCollapse M := by
  constructor
  · intro knows w c made v
    have eq : M.intellect w = M.intellect v :=
      ((simple w).2.1.trans (simple w).1).trans ((simple v).2.1.trans (simple v).1).symm
    exact laws.efficacy (knows w v eq (laws.sourcing made))
  · intro collapse w v _ c h
    exact laws.sourcing (collapse w c (laws.efficacy h) v)

/-- If the intrinsic act fixes the object of every effective intention,
the same constraint appears on both the willing and the knowing sides. -/
theorem awareness_iff_intrinsic_content {M : Agency W S L} (simple : DivineSimplicity M)
    (laws : CreativeLaws M) :
    Aware (intrinsic M) (fun w => {c | Intends M w c}) ↔ IntrinsicContent M :=
  (intrinsic_awareness_iff simple laws).trans (modalCollapse_iff_intrinsicContent simple laws)

/-- A faithful history distinguishes worlds. At observed places only
positive facts are supplied. The subject may have additional information. -/
def Guarantees (G : GroundOrder B P) (sites seen : Set B) (returning : Bool)
    (facts : S → Set L) : Prop :=
  ∀ (T : Type) (s : B → T → S), SettledAway G sites s →
    Function.Injective (fun w x => s x w) →
    ∀ I : KripkeFrame T, ReflexiveInfo I → (returning = true → Returns I) →
    (∀ x ∈ seen, Aware I (fun w => facts (s x w))) → ∀ w, OmniscientAt I w

private theorem boolean_inj {a b : S} (ne : a ≠ b) :
    Function.Injective (fun i : Bool => if i then b else a) := by
  intro i j
  cases i <;> cases j <;> simp [ne, ne.symm]

private theorem must_determine {G : GroundOrder B P} {sites seen : Set B}
    {returning : Bool} {facts : S → Set L} [Nontrivial S]
    (all : Guarantees G sites seen returning facts) : Determines G sites seen := by
  apply (binary_complete G sites seen).mp
  intro s law matchSeen x
  by_contra diff
  obtain ⟨a,b,ne⟩ := exists_pair_ne S
  let f := fun i : Bool => if i then b else a
  have inj : Function.Injective f := boolean_inj ne
  let t := fun z i => f (s z i)
  have settled : SettledAway G sites t := fun z out i j agree =>
    congrArg f (law z out i j fun y e => inj (agree y e))
  have faithful : Function.Injective (fun i z => t z i) := by
    intro i j eq
    have same : s x i = s x j := inj (congrFun eq x)
    cases i <;> cases j
    · rfl
    · exact (diff same).elim
    · exact (diff same.symm).elim
    · rfl
  have yes : ∀ i, OmniscientAt (.universal Bool) i := by
    refine all Bool t settled faithful _ (fun _ => trivial)
      (fun _ _ _ _ => .single trivial) ?_
    intro z hz i j _
    have same : s z i = s z j := by
      cases i <;> cases j
      · rfl
      · exact matchSeen z hz
      · exact (matchSeen z hz).symm
      · rfl
    simp [t, same]
  exact Bool.noConfusion (((omniscientAt_iff _ _).mp (yes false) true).mp trivial)

private theorem must_separate {G : GroundOrder B P} {sites seen : Set B}
    {returning : Bool} {facts : S → Set L} [Nonempty S] (hasSite : sites.Nonempty)
    (all : Guarantees G sites seen returning facts) : Separates returning facts := by
  obtain ⟨x, hx⟩ := hasSite
  have know : ∀ I : KripkeFrame S, ReflexiveInfo I → (returning = true → Returns I) →
      Aware I facts → ∀ u, OmniscientAt I u := by
    intro I refl ret aware
    let s := fun y (w : S) => if y = x then w else Classical.arbitrary S
    have settled : SettledAway G sites s := by
      intro y no u v _
      have ne : y ≠ x := fun eq => no (eq.symm ▸ hx)
      simp [s, ne]
    exact all _ s settled (fun _ _ eq => by simpa [s] using congrFun eq x)
      I refl ret (fun y _ u v e => by
        by_cases hy : y = x
        · simpa [s, hy] using aware u v e
        · simp [s, hy])
  exact (positive_suffices_iff _ _).mp know

/-- Exact three-part criterion, including necessity. The model class has
at least one possible origin and at least two possible local values. -/
theorem positive_knowledge_iff [Nontrivial S] (G : GroundOrder B P)
    (sites seen : Set B) (hasSite : sites.Nonempty) (returning : Bool) (facts : S → Set L) :
    Guarantees G sites seen returning facts ↔
      sites ⊆ seen ∧ WellFounded (unseenOrder G seen).prior ∧ Separates returning facts := by
  constructor
  · intro all
    have h := (determines_iff _ _ _).mp (must_determine all)
    exact ⟨h.1, h.2, must_separate hasSite all⟩
  · rintro ⟨covered, stop, sep⟩ T s law faithful I refl ret known u
    have det := (determines_iff G sites seen).mpr ⟨covered, stop⟩
    rw [omniscientAt_iff]
    intro v
    constructor
    · intro edge
      apply Eq.symm
      apply faithful
      funext x
      exact det _ _ s law u v (fun z hz =>
        sep _ _ (known z hz u v edge) (fun back => along (known z hz) (ret back u v edge))) x
    · intro eq
      subst v
      exact refl u

end DDF.Research.DivineKnowledge.Positive

/-!
## Keeping all existing positive facts and adding only the missing distinctions

Every truth previously marked positive must remain available. How many
more binary predicates can rule out every strict extension? The answer is
controlled by the chains of strict inclusion, even for infinite families
of worlds with a bounded number of strict steps.
-/

namespace DDF.Research.DivineKnowledge.Completion

open DDF.Research.DivineKnowledge.Positive
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt)
open scoped Classical
set_option autoImplicit false

variable {W L M : Type}

def Enough (marks : W → Set L) (extra : W → Set M) : Prop :=
  ∀ u v, marks u ⊆ marks v → extra u ⊆ extra v → u = v

def pooled (marks : W → Set L) (extra : W → Set M) (w : W) : Set (L ⊕ M) :=
  {x | Sum.elim (fun a => a ∈ marks w) (fun b => b ∈ extra w) x}

/-- The combinatorial condition gives the exact promise about knowledge
on every reflexive information frame, without assuming return paths. -/
theorem enough_iff (marks : W → Set L) (extra : W → Set M) :
    Enough marks extra ↔
    ∀ I : KripkeFrame W, ReflexiveInfo I → Aware I (pooled marks extra) →
      ∀ w, OmniscientAt I w := by
  have aux : Enough marks extra ↔ Separates false (pooled marks extra) := by
    rw [separating_without_return]
    constructor
    · intro h u v sub
      exact h u v (fun x hx => sub (show Sum.inl x ∈ pooled marks extra u from hx))
        (fun x hx => sub (show Sum.inr x ∈ pooled marks extra u from hx))
    · intro h u v left right
      apply h u v
      rintro (a|b) hx
      · exact left hx
      · exact right hx
  rw [aux, ← positive_suffices_iff]
  simp

/-- If the new predicates can only grow as gifts are added, the same
strict inclusions survive. -/
theorem monotone_cannot_help {marks : W → Set L} {extra : W → Set M}
    (mon : ∀ u v, marks u ⊆ marks v → extra u ⊆ extra v)
    (enough : Enough marks extra) : Separates false marks :=
  (separating_without_return marks).mpr fun u v h => enough u v h (mon u v h)

/-- Assign the lower half of the levels one extra positive mark, then
reuse the other marks for the upper half. This complements the rank bits. -/
private theorem decreasing_codes (k : ℕ) :
    ∃ f : ℕ → Set (Fin k), ∀ i j, i < j → j < 2^k → ¬ f i ⊆ f j := by
  induction k with
  | zero =>
    refine ⟨fun _ => ∅, fun i j smaller bound => ?_⟩
    simp only [pow_zero] at bound
    omega
  | succ k ih =>
    obtain ⟨f, strict⟩ := ih
    let low := fun n : ℕ => if n < 2^k then n else n - 2^k
    let g : ℕ → Set (Fin (k+1)) := fun n =>
      {b | if h : b.val < k then (⟨b.val,h⟩ : Fin k) ∈ f (low n) else n < 2^k}
    refine ⟨g, ?_⟩
    intro i j smaller bound sub
    have lower : f (low i) ⊆ f (low j) := by
      intro z hz
      have zin : (⟨z.val, by omega⟩ : Fin (k+1)) ∈ g i := by
        simpa [g, z.isLt] using hz
      simpa [g, z.isLt] using sub zin
    rw [pow_succ] at bound
    by_cases hj : j < 2^k
    · exact strict _ _ (by simp [low, smaller.trans hj, hj, smaller])
        (by simp [low, hj]) lower
    by_cases hi : i < 2^k
    · have bit : (⟨k, Nat.lt_succ_self _⟩ : Fin (k+1)) ∈ g i := by simp [g, hi]
      exact hj (by simpa [g] using sub bit)
    exact strict _ _ (by simp only [low, hi, hj, ↓reduceIte]; omega)
      (by simp only [low, hj, ↓reduceIte]; omega) lower

/-- Only strict growth of the original facts costs rank. Incomparable
lists need no additional distinction between them. -/
def Ranked (marks : W → Set L) (height : ℕ) : Prop :=
  ∃ level : W → ℕ, (∀ w, level w < height) ∧
    ∀ u v, marks u ⊂ marks v → level u < level v

private theorem level_of_enough (marks : W → Set L) (k : ℕ) (extra : W → Set (Fin k))
    (works : Enough marks extra) : Ranked marks (2^k) := by
  let prior (v : W) : Finset (Set (Fin k)) :=
    Finset.univ.filter fun c => ∃ u, marks u ⊂ marks v ∧ extra u = c
  have earlier (v : W) (c : Set (Fin k)) :
      c ∈ prior v ↔ ∃ u, marks u ⊂ marks v ∧ extra u = c := by
    simp [prior]
  have fresh (v : W) : extra v ∉ prior v := by
    intro hit
    obtain ⟨u, lt, eq⟩ := (earlier v _).mp hit
    have same := works u v lt.1 eq.subset
    exact lt.2 (same ▸ Set.Subset.rfl)
  refine ⟨fun v => (prior v).card, ?_, ?_⟩
  · intro v
    have lt : prior v ⊂ Finset.univ :=
      ⟨Finset.subset_univ _, fun reverse => fresh v (reverse (Finset.mem_univ _))⟩
    simpa using Finset.card_lt_card lt
  · intro u v lt
    apply Finset.card_lt_card
    constructor
    · intro c hc
      obtain ⟨x, smaller, eq⟩ := (earlier u c).mp hc
      exact (earlier v c).mpr ⟨x, lt_trans smaller lt, eq⟩
    · exact fun back => fresh u (back ((earlier v _).mpr ⟨u, lt, rfl⟩))

theorem rank_iff {marks : W → Set L} (distinguishes : Function.Injective marks) (k : ℕ) :
    (∃ extra : W → Set (Fin k), Enough marks extra) ↔ Ranked marks (2^k) := by
  constructor
  · rintro ⟨extra, works⟩
    exact level_of_enough marks k extra works
  · rintro ⟨level, bound, strict⟩
    obtain ⟨f,hf⟩ := decreasing_codes k
    refine ⟨fun w => f (level w), ?_⟩
    intro u v sub check
    by_contra ne
    have proper : marks u ⊂ marks v :=
      ⟨sub, fun rev => ne (distinguishes (Set.Subset.antisymm sub rev))⟩
    exact hf _ _ (strict u v proper) (bound v) check

/-- For n independently optional gifts, add k further positive truths.
This is the systematic unidirectional error-detection bound. -/
theorem optional_gifts_iff (n k : ℕ) :
    (∃ extra : Set (Fin n) → Set (Fin k), Enough id extra) ↔ n+1 ≤ 2^k := by
  rw [rank_iff (marks := id) Function.injective_id]
  constructor
  · rintro ⟨level, bound, strict⟩
    let first (i : ℕ) := {x : Fin n | x.val < i}
    have lower (i : ℕ) (hi : i ≤ n) : i ≤ level (first i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have step : first j ⊂ first (j+1) := by
          refine ⟨fun x hx => Nat.lt_succ_of_lt hx, ?_⟩
          intro rev
          exact (Nat.lt_irrefl j) (rev (show (⟨j, hi⟩ : Fin n) ∈ first (j+1) from Nat.lt_succ_self _))
        exact Nat.lt_of_le_of_lt (ih (by omega)) (strict _ _ step)
    exact Nat.lt_of_le_of_lt (lower n le_rfl) (bound _)
  · intro bound
    refine ⟨fun s => s.toFinset.card, fun s => ?_, ?_⟩
    · exact Nat.lt_of_le_of_lt (by simpa using s.toFinset.card_le_univ) bound
    · intro u v h
      exact Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr h)

/-- An independent positive intention to refrain excludes the empty world
from comparisons with inhabited ones. It settles the entire question just
when inhabited alternatives have no remaining inclusion ambiguity. -/
def refrains (marks : W → Set L) (w : W) : Set Unit := {_unit : Unit | marks w = ∅}

theorem refrain_iff (marks : W → Set L) (distinct : Function.Injective marks) :
    Enough marks (refrains marks) ↔
      ∀ u v, (marks u).Nonempty → marks u ⊆ marks v → u = v := by
  constructor
  · intro h u v full sub
    exact h u v sub fun _ e => (full.ne_empty e).elim
  · intro h u v sub check
    rcases Set.eq_empty_or_nonempty (marks u) with empty | full
    · exact distinct (empty.trans (Eq.symm (show marks v = ∅ from check
        (show () ∈ refrains marks u from empty))))
    exact h u v full sub

end DDF.Research.DivineKnowledge.Completion

/-!
## Rigidity when a maximal chain uses every supplementary pattern

Suppose every subset of n objects is allowed. If the extra distinctions
have exactly n+1 possible joint values, every sufficient assignment of them
must classify worlds by cardinality. No symmetry of the assignment is assumed.
-/

namespace DDF.Research.DivineKnowledge.Rigidity

open DDF.Research.DivineKnowledge.Completion
open scoped Classical
set_option autoImplicit false

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

private def Different (f : Finset X → Y) : Prop :=
  ∀ s t, s ⊆ t → f s = f t → s = t

private def below (f : Finset X → Y) (s : Finset X) := s.powerset.image f

omit [DecidableEq X] in
private theorem mem_below (f : Finset X → Y) (s : Finset X) (y : Y) :
    y ∈ below f s ↔ ∃ u, u ⊆ s ∧ f u = y := by
  simp [below]

private theorem lower {f : Finset X → Y} (h : Different f) (s : Finset X) :
    s.card + 1 ≤ (below f s).card := by
  induction s using Finset.induction_on with
  | empty => simp [below]
  | @insert x s fresh ih =>
    have missing : f (insert x s) ∉ below f s := by
      intro hit
      obtain ⟨u, sub, same⟩ := (mem_below _ _ _).mp hit
      have e := h u _ (sub.trans (Finset.subset_insert _ _)) same
      exact fresh (sub (e.symm ▸ Finset.mem_insert_self _ _))
    have bigger : below f s ⊂ below f (insert x s) := by
      constructor
      · intro y hy
        obtain ⟨u, sub, same⟩ := (mem_below _ _ _).mp hy
        exact (mem_below _ _ _).mpr ⟨u, sub.trans (Finset.subset_insert _ _), same⟩
      · exact fun back => missing (back ((mem_below _ _ _).mpr ⟨_, le_rfl, rfl⟩))
    rw [Finset.card_insert_of_notMem fresh]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (Finset.card_lt_card bigger))

variable [Fintype X] [Fintype Y]

private theorem tight {f : Finset X → Y} (h : Different f)
    (size : Fintype.card Y = Fintype.card X + 1) (s : Finset X) :
    (below f s).card = s.card + 1 := by
  let g := fun t : Finset X => f tᶜ
  have dual : Different g := by
    intro u v sub eq
    have same := h vᶜ uᶜ (compl_le_compl sub) eq.symm
    simpa using congrArg (fun t : Finset X => tᶜ) same.symm
  have common : below f s ∩ below g sᶜ ⊆ {f s} := by
    intro z hz
    obtain ⟨lo, hi⟩ := Finset.mem_inter.mp hz
    obtain ⟨u, us, eu⟩ := (mem_below _ _ _).mp lo
    obtain ⟨v, vs, ev⟩ := (mem_below _ _ _).mp hi
    have sv : s ⊆ vᶜ := by simpa using compl_le_compl vs
    have e := h _ _ (us.trans sv) (eu.trans ev.symm)
    have same : u = s := le_antisymm us (by rw [e]; exact sv)
    exact Finset.mem_singleton.mpr (eu.symm.trans (congrArg f same))
  have small := Finset.card_le_card common
  rw [Finset.card_singleton] at small
  have upper := Finset.card_le_univ (below f s ∪ below g sᶜ)
  have count := Finset.card_union_add_card_inter (below f s) (below g sᶜ)
  have left := lower h s
  have right := lower dual sᶜ
  have total := Finset.card_add_card_compl s
  omega

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem upper_new {f : Finset X → Y} (h : Different f)
    {s t : Finset X} (sub : s ⊂ t) : f t ∉ below f s := by
  intro hit
  obtain ⟨u, us, eq⟩ := (mem_below _ _ _).mp hit
  have same := h u t (us.trans sub.1) eq
  exact sub.2 (by rw [← same]; exact us)

private theorem extend_one {f : Finset X → Y} (h : Different f)
    (size : Fintype.card Y = Fintype.card X + 1)
    (s : Finset X) (x : X) (fresh : x ∉ s) :
    below f (insert x s) = insert (f (insert x s)) (below f s) := by
  have sub : s ⊂ insert x s :=
    ⟨Finset.subset_insert _ _, fun back => fresh (back (Finset.mem_insert_self _ _))⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | prev
    · exact (mem_below _ _ _).mpr ⟨_, le_rfl, rfl⟩
    obtain ⟨u, su, eq⟩ := (mem_below _ _ _).mp prev
    exact (mem_below _ _ _).mpr ⟨u, su.trans sub.1, eq⟩
  · rw [Finset.card_insert_of_notMem (upper_new h sub), tight h size, tight h size,
        Finset.card_insert_of_notMem fresh]

/-- The two intermediate sets in every diamond must carry the same label. -/
private theorem exchange {f : Finset X → Y} (h : Different f)
    (size : Fintype.card Y = Fintype.card X + 1)
    (s : Finset X) (x y : X) (hx : x ∉ s) (hy : y ∉ s) :
    f (insert x s) = f (insert y s) := by
  by_cases same : x = y
  · rw [same]
  have fresh : x ∉ insert y s := by simp [same, hx]
  have join : insert x s ⊆ insert x (insert y s) :=
    Finset.insert_subset_insert x (Finset.subset_insert _ _)
  have hit : f (insert x s) ∈ below f (insert x (insert y s)) :=
    (mem_below _ _ _).mpr ⟨_, join, rfl⟩
  rw [extend_one h size _ _ fresh, extend_one h size _ _ hy] at hit
  rcases Finset.mem_insert.mp hit with top | rest
  · have eq := h _ _ join top
    have mem : y ∈ insert x s := by rw [eq]; simp
    simp [Ne.symm same, hy] at mem
  rcases Finset.mem_insert.mp rest with e | old
  · exact e
  · exact (upper_new h (show s ⊂ insert x s from
      ⟨Finset.subset_insert _ _, fun back => hx (back (Finset.mem_insert_self _ _))⟩) old).elim

private theorem same_size {f : Finset X → Y} (h : Different f)
    (size : Fintype.card Y = Fintype.card X + 1)
    (s t : Finset X) (counts : s.card = t.card) : f s = f t := by
  by_cases sub : s ⊆ t
  · rw [Finset.eq_of_subset_of_card_le sub counts.ge]
  have rev : ¬t ⊆ s := fun back => sub (Finset.eq_of_subset_of_card_le back counts.le).ge
  obtain ⟨x, xs, xt⟩ := Finset.not_subset.mp sub
  obtain ⟨y, yt, ys⟩ := Finset.not_subset.mp rev
  have fresh : y ∉ s.erase x := fun hy => ys (Finset.mem_of_mem_erase hy)
  let next := insert y (s.erase x)
  have eq : f s = f next := by
    simpa [next, Finset.insert_erase xs] using
      exchange h size (s.erase x) x y (Finset.notMem_erase _ _) fresh
  have same : next.card = t.card := by
    unfold next
    rw [Finset.card_insert_of_notMem fresh, Finset.card_erase_add_one xs, counts]
  have less : next \ t ⊂ s \ t := by
    constructor
    · intro z hz
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp hz
      rcases Finset.mem_insert.mp inside with rfl | kept
      · contradiction
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase kept, outside⟩
    · intro back
      have xin := (Finset.mem_sdiff.mp (back (Finset.mem_sdiff.mpr ⟨xs,xt⟩))).1
      rcases Finset.mem_insert.mp xin with e | kept
      · exact xt (e.symm ▸ yt)
      exact Finset.notMem_erase x s kept
  exact eq.trans (same_size h size next t same)
termination_by (s \ t).card
decreasing_by exact Finset.card_lt_card less

/-- At saturation even an asymmetric family of checks encodes exactly
the number of gifts. The claim concerns their joint pattern. -/
theorem forced_count {k : ℕ} (size : 2^k = Fintype.card X + 1)
    (extra : Set X → Set (Fin k)) (ok : Enough id extra) (s t : Set X) :
    extra s = extra t ↔ s.toFinset.card = t.toFinset.card := by
  let f := fun u : Finset X => extra (u : Set X)
  have h : Different f := by
    intro u v sub eq
    apply Finset.coe_injective
    exact ok _ _ (Finset.coe_subset.mpr sub) eq.subset
  have total : Fintype.card (Set (Fin k)) = Fintype.card X + 1 := by simpa using size
  have bySize := same_size h total
  have leOfEq (u v : Finset X) (same : f u = f v) (le : u.card ≤ v.card) : u.card = v.card := by
    obtain ⟨p, pv, cnt⟩ := Finset.exists_subset_card_eq le
    have eq := h p v pv ((bySize p u cnt).trans same)
    exact cnt.symm.trans (congrArg Finset.card eq)
  have result : f s.toFinset = f t.toFinset ↔ s.toFinset.card = t.toFinset.card := by
    refine ⟨fun e => ?_, bySize _ _⟩
    rcases le_total s.toFinset.card t.toFinset.card with le | le
    · exact leOfEq _ _ e le
    exact (leOfEq _ _ e.symm le).symm
  simpa [f] using result

end DDF.Research.DivineKnowledge.Rigidity

/-! ## A person can remain the same while what the person does varies. -/

namespace DDF.Research.DivineKnowledge.Encounter

open DDF.Research.DivineKnowledge
open DDF.Research.DivineKnowledge.Positive
open DDF.Research.DivineKnowledge.Petitions
open DDF.Theology.PrayerPetitionAndProvidentialInteraction
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt omniscientAt_iff)
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Research.AseityInformation (Source)
open DDF.UnifiedReality.MetaphysicsAndTheology.SimulationConservatioConcurrenceAndPresence
  (PresenceFrame IsNonCompetingConcurrence verticalConcurrence)
set_option autoImplicit false

inductive Place
  | source | person | address | reply
  deriving DecidableEq

open Place

/-- The last two positions record relational facts, including their absence.
Only the source and the person are designated subsisting individuals. -/
def order : GroundOrder Place Unit where
  present _ := True
  subsists x := x = source ∨ x = person
  prior y x := (y = source ∧ x ≠ source) ∨ (y = person ∧ (x = address ∨ x = reply))
  properPrinciple _ _ := False
  passive _ _ := False

theorem laws : GroundLaws order where
  sustains _ _ := trivial
  partPriority h := h.elim
  reception h := h.elim
  subsistsOrDepends := by
    intro x _
    by_cases e : x = source
    · exact .inl (.inl e)
    exact .inr ⟨source, .inl ⟨rfl,e⟩⟩

theorem universal : Source order source := by
  constructor
  · refine ⟨trivial, ?_⟩
    intro x
    simp [order]
  · intro x
    by_cases e : x = source
    · subst x; exact .refl
    exact .single (.inl ⟨rfl,e⟩)

theorem unique_simple :
    (∀ x, Aseity order x ↔ x = source) ∧
    NonComposition order source ∧ ActusPurus order source := by
  refine ⟨?_, simplicity_of_aseity laws universal.first⟩
  intro x
  exact ⟨fun a => by
    by_contra ne
    exact a.2 source (.inl ⟨rfl,ne⟩), fun e => e.symm ▸ universal.first⟩

/-- The creative intention concerns the existence of the one person.
It deliberately leaves that person's response unspecified. -/
def maker : Agency Petition Place Unit where
  essence := source
  esse _ := source
  intellect _ := source
  will _ := source
  terminates _ a _ := a = source
  created _ _ := True

theorem fixed_creation :
    DivineSimplicity maker ∧ CreativeLaws maker ∧
    Aware (intrinsic maker) (fun w => {c | Intends maker w c}) ∧
    ¬ OmniscientAt (intrinsic maker) .silent := by
  have simple : DivineSimplicity maker := fun _ => ⟨rfl, rfl, rfl⟩
  have creates : CreativeLaws maker := ⟨fun _ => trivial, fun _ => rfl⟩
  refine ⟨simple, creates, (intrinsic_awareness_iff simple creates).mpr
    (fun _ _ _ _ => trivial), fun knows => ?_⟩
  have eq := ((omniscientAt_iff _ _).mp knows .free).mp rfl
  contradiction

/-- The variation persists at full support. Withdrawal removes the
realization of every response. This is the existing DDF concurrence test. -/
theorem full_support_keeps_variation :
    IsNonCompetingConcurrence (verticalConcurrence (fun _ : Unit => responsive) ()) .full ∧
    (∀ p, verticalConcurrence (fun _ : Unit => responsive) () .withdrawn p = none) :=
  ⟨⟨.silent,.free,by decide⟩, fun _ => rfl⟩

inductive State
  | constant
  | request (p : Petition)
  | contact (yes : Bool)
  | disposition (decision : Reply)
  deriving DecidableEq

def history : Place → Petition → State
  | source, _ => .constant
  | person, p => .request p
  | address, p => .contact (voiced p)
  | reply, p => .disposition (responsive p)

theorem determined_outside_choice :
    SettledAway order {source,person} history ∧ ¬ SettledAway order {source} history := by
  constructor
  · intro x other u v eq
    have last : x = address ∨ x = reply := by
      cases x <;> simp_all
    have same : State.request u = State.request v := eq person (.inr ⟨rfl,last⟩)
    cases same
    rfl
  · intro only
    have same := only person (by decide) .silent .free (by
      intro y edge
      have e : y = source := by simpa [order] using edge
      rw [e]
      rfl)
    contradiction

/-- One fact describes whether there was an address. The other describes
the actual reply. Neither is a world label. -/
inductive Fact
  | addressed | granted
  deriving DecidableEq

def profile (p : Petition) : Set Fact := {z | match z with
  | .addressed => voiced p = true
  | .granted => responsive p = .grant}

theorem profile_separates : Function.Injective profile := by
  intro a b same
  have voice : voiced a = voiced b := Bool.eq_iff_iff.mpr
    (show Fact.addressed ∈ profile a ↔ Fact.addressed ∈ profile b by rw [same])
  have granted : responsive a = .grant ↔ responsive b = .grant :=
    show Fact.granted ∈ profile a ↔ Fact.granted ∈ profile b by rw [same]
  have decision : responsive a = responsive b := by
    cases ha : responsive a <;> cases hb : responsive b <;> simp_all
  exact (recover_exactly a).symm.trans
    ((congrArg₂ recover decision voice).trans (recover_exactly b))

/-- This uses global awareness of just the positive facts. No knowledge
of absent facts or of the petition category is assumed. -/
theorem all_petition_truths (I : KripkeFrame Petition)
    (refl : ReflexiveInfo I) (back : Returns I) (yes : Aware I profile) :
    ∀ w, OmniscientAt I w :=
  (positive_suffices_iff true profile).mpr
    ((separating_with_return _).mpr profile_separates) I refl (fun _ => back) yes

theorem no_return_failure :
    ∃ I : KripkeFrame Petition, ReflexiveInfo I ∧ (∀ {a b c}, I.access a b → I.access b c → I.access a c) ∧ Aware I profile ∧
      ¬ OmniscientAt I .silent := by
  let I : KripkeFrame Petition := ⟨fun p q => profile p ⊆ profile q⟩
  refine ⟨I, fun _ => Set.Subset.rfl, fun a b => Set.Subset.trans a b,
    fun _ _ e => e, ?_⟩
  intro all
  have allowed : I.access .silent .free := by
    intro f h
    cases f <;> contradiction
  have eq := ((omniscientAt_iff _ _).mp all .free).mp allowed
  contradiction

/-- Knowing either relational fact alone at every world is insufficient,
even with equivalence relations as information frames. -/
theorem both_needed (f : Fact) :
    ∃ I : KripkeFrame Petition, Equivalence I.access ∧
      (∀ u v, I.access u v → (f ∈ profile u ↔ f ∈ profile v)) ∧
      ∃ w, ¬ OmniscientAt I w := by
  let I : KripkeFrame Petition := ⟨fun u v => f ∈ profile u ↔ f ∈ profile v⟩
  refine ⟨I, ⟨fun _ => Iff.rfl, fun h => Iff.symm h, fun h k => Iff.trans h k⟩,
    fun _ _ h => h, ?_⟩
  cases f
  · refine ⟨.free, fun all => ?_⟩
    have eq := ((omniscientAt_iff _ _).mp all .unfree).mp Iff.rfl
    contradiction
  · refine ⟨.silent, fun all => ?_⟩
    have eq := ((omniscientAt_iff _ _).mp all .unfree).mp Iff.rfl
    contradiction

/-- A way to discharge the knowledge conjunct of the library's presence
model from a specified information relation. Power and sustenance are
independent premises. This statement works for arbitrary event types. -/
theorem triad_from_relations {W L Event Observer Entity Region : Type}
    (F : PresenceFrame Event Observer (Set W) Entity Region) (I : KripkeFrame W)
    (w : W) (contacts : W → Set L) (distinct : Function.Injective contacts)
    (refl : ReflexiveInfo I) (back : Returns I) (aware : Aware I contacts)
    (power : ∀ e, F.powerOver e) (sustains : ∀ e, F.sustains e)
    (truth : ∀ p, F.trueFact p ↔ w ∈ p) (meaning : ∀ p, F.knows p ↔ w ∈ I.box p) :
    F.triadAndKnowledge := by
  have omn := (positive_suffices_iff true contacts).mpr
    ((separating_with_return _).mpr distinct) I refl (fun _ => back) aware w
  have all (p : Set W) : F.knows p ↔ F.trueFact p := (meaning p).trans ((omn p).trans (truth p).symm)
  exact ⟨fun e => ⟨power e, (all _).mpr (F.actual e), sustains e⟩, all⟩

end DDF.Research.DivineKnowledge.Encounter

/-! ## How many positive distinctions suffice?

In a finite model a profile consists of the positive predicates that hold.
Under factivity alone they must form an antichain. With return paths an
ordinary injective assignment suffices. No individual predicate is assumed
to supply its own negation.
-/

namespace DDF.Research.DivineKnowledge.Positive
open DDF.Rivals.ClassicalThomisticSimplicity
open scoped Classical
set_option autoImplicit false

variable {S L B P : Type}

theorem finite_one_way [Fintype S] [Fintype L] :
    (∃ facts : S → Set L, Separates false facts) ↔
      Fintype.card S ≤ (Fintype.card L).choose (Fintype.card L / 2) := by
  constructor
  · rintro ⟨facts, sep⟩
    have reflect := (separating_without_return facts).mp sep
    let f : S → Finset L := fun s => (facts s).toFinset
    have order (i j : S) (sub : f i ⊆ f j) : i = j :=
      reflect i j (fun _ h => Set.mem_toFinset.mp (sub (Set.mem_toFinset.mpr h)))
    have inj : Function.Injective f := fun i j eq => order i j (le_of_eq eq)
    let records := Finset.univ.image f
    have anti : IsAntichain (· ⊆ ·) (records : Set (Finset L)) := by
      intro x hx y hy ne incl
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact ne (congrArg f (order i j incl))
    simpa only [records, Finset.card_image_of_injective _ inj, Finset.card_univ] using anti.sperner
  · intro bound
    let n := Fintype.card L / 2
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card {s : Finset L // s.card = n} by
        rw [Fintype.card_finset_len]; exact bound)
    refine ⟨fun a => ((f a).val : Set L), (separating_without_return _).mpr ?_⟩
    intro a b incl
    apply f.injective
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le incl (by rw [(f a).property, (f b).property])

theorem finite_return [Fintype S] [Fintype L] :
    (∃ facts : S → Set L, Separates true facts) ↔
      Fintype.card S ≤ 2 ^ Fintype.card L := by
  simp only [separating_with_return]
  rw [← Fintype.card_set, ← Function.Embedding.nonempty_iff_card_le]
  exact ⟨fun ⟨f,h⟩ => ⟨⟨f,h⟩⟩, fun ⟨f⟩ => ⟨f, f.injective⟩⟩

theorem capacity [Nontrivial S] [Fintype S] [Fintype L] (G : GroundOrder B P)
    (sites seen : Set B) (hasSite : sites.Nonempty) (returning : Bool) :
    (∃ facts : S → Set L, Guarantees G sites seen returning facts) ↔
      sites ⊆ seen ∧ WellFounded (unseenOrder G seen).prior ∧
      Fintype.card S ≤ if returning then 2 ^ Fintype.card L
        else (Fintype.card L).choose (Fintype.card L / 2) := by
  have count : (∃ facts : S → Set L, Separates returning facts) ↔
      Fintype.card S ≤ if returning then 2 ^ Fintype.card L
        else (Fintype.card L).choose (Fintype.card L / 2) := by
    cases returning
    · exact finite_one_way
    · exact finite_return
  rw [← count]
  constructor
  · rintro ⟨facts, h⟩
    obtain ⟨cover, wf, sep⟩ := (positive_knowledge_iff G sites seen hasSite returning facts).mp h
    exact ⟨cover, wf, facts, sep⟩
  · rintro ⟨cover, wf, facts, sep⟩
    exact ⟨facts, (positive_knowledge_iff G sites seen hasSite returning facts).mpr ⟨cover,wf,sep⟩⟩

theorem eight_states :
    (∃ f : Fin 8 → Set (Fin 3), Separates true f) ∧
    (¬∃ f : Fin 8 → Set (Fin 2), Separates true f) ∧
    (∃ f : Fin 8 → Set (Fin 5), Separates false f) ∧
    (¬∃ f : Fin 8 → Set (Fin 4), Separates false f) := by
  rw [finite_return, finite_return, finite_one_way, finite_one_way]
  simp only [Fintype.card_fin]
  decide

end DDF.Research.DivineKnowledge.Positive

/-!
## Can a subject know particular effects by knowing its own activity?

An element of D is a description under which the activity is known. The
elements need not be distinct acts. We compare every subset of a fixed set
of possible occurrences. Monotonicity is an assumption about descriptions.
-/

namespace DDF.Research.DivineKnowledge.Particulars

open DDF.Research.DivineKnowledge.Positive
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Theology.ClassicalAttributesCoherence (OmniscientAt)
set_option autoImplicit false

variable {E D : Type}

/-- A description is true of the exercise of activity exactly when this
occurrence obtains. This is an extensional test, independent of a knower. -/
def Specific (activity : Set E → Set D) (e : E) : Prop :=
  ∃ d, ∀ s, d ∈ activity s ↔ e ∈ s

/-- Positive self-knowledge forces positive knowledge of this particular
occurrence on every factive frame. -/
def Carries (activity : Set E → Set D) (e : E) : Prop :=
  ∀ I : KripkeFrame (Set E), ReflexiveInfo I → Aware I activity →
    ∀ s t, I.access s t → e ∈ s → e ∈ t

/-- For a monotone family it suffices to compare the occurrence by itself
with the situation in which everything else occurs. -/
theorem carries_iff {activity : Set E → Set D} (growth : Monotone activity) (e : E) :
    Carries activity e ↔ Specific activity e := by
  classical
  constructor
  · intro all
    let I : KripkeFrame (Set E) := ⟨fun s t => activity s ⊆ activity t⟩
    have impossible : ¬ activity {e} ⊆ activity ({e}ᶜ) := by
      intro sub
      exact (all I (fun _ => Set.Subset.rfl) (fun _ _ h => h) _ _ sub rfl) rfl
    obtain ⟨d, here, away⟩ := Set.not_subset.mp impossible
    refine ⟨d, fun s => ⟨fun seen => ?_, fun yes => growth (Set.singleton_subset_iff.mpr yes) here⟩⟩
    by_contra no
    apply away
    have sub : s ⊆ ({e}ᶜ : Set E) := by
      intro x hx eq
      exact no ((Set.mem_singleton_iff.mp eq) ▸ hx)
    exact growth sub seen
  · rintro ⟨d, exactAt⟩ I _ knows s t edge present
    exact (exactAt t).mp (knows s t edge ((exactAt s).mpr present))

/-- The subject's descriptions for several simultaneous effects are just
the union of the descriptions for each effect considered alone. -/
def joined (uses : E → Set D) (s : Set E) : Set D :=
  {d | ∃ e ∈ s, d ∈ uses e}

def Exclusive (uses : E → Set D) (e : E) : Prop :=
  ∃ d ∈ uses e, ∀ j, d ∈ uses j → j = e

theorem joined_iff (uses : E → Set D) :
    Function.Injective (joined uses) ↔ ∀ e, Exclusive uses e := by
  classical
  constructor
  · intro inj e
    by_contra missing
    have eq : joined uses Set.univ = joined uses ({e}ᶜ) := by
      ext d
      constructor
      · rintro ⟨j, _, hj⟩
        by_cases same : j = e
        · subst j
          by_contra none
          apply missing
          refine ⟨d, hj, fun i hi => ?_⟩
          by_contra ne
          exact none ⟨i, ne, hi⟩
        · exact ⟨j, same, hj⟩
      · rintro ⟨j, _, hj⟩
        exact ⟨j, Set.mem_univ _, hj⟩
    have absent : e ∈ ({e}ᶜ : Set E) := inj eq ▸ Set.mem_univ e
    exact absent rfl
  · intro privateFor s t eq
    have recover (e : E) (u : Set E) : e ∈ u ↔ uses e ⊆ joined uses u := by
      constructor
      · exact fun h d hd => ⟨e,h,hd⟩
      · intro h
        obtain ⟨d, hd, unique⟩ := privateFor e
        obtain ⟨j, hj, occurs⟩ := h hd
        exact unique j occurs ▸ hj
    ext e
    rw [recover e s, recover e t, eq]

/-- With return paths, individual descriptions are still necessary for
independently optional effects if the descriptions combine by union. -/
theorem knowledge_iff_exclusive (uses : E → Set D) :
    (∀ I : KripkeFrame (Set E), ReflexiveInfo I → Returns I → Aware I (joined uses) →
      ∀ w, OmniscientAt I w) ↔ ∀ e, Exclusive uses e := by
  have h := (positive_suffices_iff true (joined uses)).trans
    ((separating_with_return _).trans (joined_iff uses))
  simpa using h

/-- A joint description can avoid this requirement. Record A, at least
one, and both. No single description says exactly that B occurs. -/
def joint (s : Set Bool) : Set (Option Bool) :=
  {d | match d with
    | none => true ∈ s
    | some true => true ∈ s ∨ false ∈ s
    | some false => true ∈ s ∧ false ∈ s}

theorem joint_example :
    Monotone joint ∧ ¬ Carries joint false ∧
    (∀ I : KripkeFrame (Set Bool), ReflexiveInfo I → Returns I → Aware I joint →
      ∀ w, OmniscientAt I w) := by
  have growth : Monotone joint := by
    intro s t sub d
    match d with
    | none => exact fun h => sub h
    | some true => exact fun h => Or.imp (@sub true) (@sub false) h
    | some false => exact fun h => ⟨sub h.1, sub h.2⟩
  refine ⟨growth, ?_, ?_⟩
  · rw [carries_iff growth]
    rintro ⟨d, desc⟩
    have a := desc {true}
    have b := desc {false}
    cases d with
    | none => simp [joint] at b
    | some x => cases x <;> simp [joint] at a b
  · have inj : Function.Injective joint := by
      intro s t eq
      have read (d : Option Bool) : d ∈ joint s ↔ d ∈ joint t := by rw [eq]
      have a := read none
      have b := read (some true)
      have c := read (some false)
      simp only [joint, Set.mem_ofPred_eq] at a b c
      ext x
      cases x <;> tauto
    exact fun I refl ret yes => (positive_suffices_iff true _).mpr
      ((separating_with_return _).mpr inj) I refl (fun _ => ret) yes

end DDF.Research.DivineKnowledge.Particulars
