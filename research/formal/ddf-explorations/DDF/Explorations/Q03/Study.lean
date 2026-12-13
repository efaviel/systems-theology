import DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
import DDF.Foundations.ModalAndOntology
import Lean.Util.CollectAxioms

/-!
# Could Balaam see the angel in the donkey's eye?

Numbers 22:21-35 and 2 Kings 6:8-23. Before the LORD opened his eyes, could
Balaam have caught a reflection of the angel in the eye of the donkey who
already saw him? How deep would selective access have to go to close mirrors,
shadows, instruments and later records while leaving bodily effects public?

My best reading is that bending down to look would have given Balaam no
assurance of seeing the angel. I would expect no recognizable figure if the
donkey was granted a sight addressed to her. The ordinary glint in her eye
could still show Balaam himself. An eye reflects part of the light incident
on its surface. It does not project a picture of everything its owner sees.
If the angel did contribute ordinary light, an adequately resolved reflection
could instead have been there. A restriction specific to the direct view
would then be insufficient. Neither narrator describes the experiment.

The nearest thing to a picture in Numbers is drawn by the animal's course.
Where she has room she leaves the road. Between walls she squeezes against
one, pressing her rider's foot. With no way round she lies down. The narrowing
space changes her available responses. Her mouth is opened before his eyes.
She appeals to the history of their rides and he concedes this is unusual.
She never names the angel in that exchange. Only later does the angel explain
whose life her turns spared. Balaam already had grounds to reconsider his
treatment of a faithful creature while still unable to identify the cause.
The text leaves the sight of the two servants in v. 22 unspecified.

At Dothan the servant sees one host, hears Elisha's assurance, then sees the
fiery horses and chariots. The prophet's earlier warnings in vv. 8-12 already
change what other people do. The Arameans can be led while their sight is
impaired. On its restoration they recognize their location in Samaria.
The outcome is a meal and release. These episodes distinguish perceiving,
being told, acting on a report and recognizing one's situation. They do not
settle the optical mechanism or say that every possible indirect test failed.

## What the proofs buy

* In DDF's flat spacetime model a signal with an intermediate point has an
  exact travel budget. That buys a possible causal route. Reflection angle,
  illumination, contrast and the rider's actual line of sight remain open.
* The quantitative model starts from calibrated readings. A scene adds a
  channel signal to one unknown common offset and independently bounded
  residuals. Allow every value inside the bounds. The offset can differ
  between candidate explanations, but is fixed across readings within each.
  A reference with known zero signal can constrain it. A channel can be a
  pressure trace, a shadow, an image feature, or an accessible stored sample.
  Only use common units after calibration to the same nuisance. This is an
  illustrative instrument model, with no estimates for either biblical event.
* Even for infinitely many such readings, two rival scenes are certainly
  distinguishable precisely when some pair of channels has a change in
  contrast exceeding twice the sum of its two error bounds. At equality a
  common record exists. The pair can depend on the rivals. In contrast,
  equality of the sets of possible records requires *every* contrast to be
  unchanged. Between these boundaries some readings are informative while
  others leave ambiguity. No frequency law or probabilities are presumed.
* With uniform error ε, a pressure change over 4ε certifies the diversion
  in the road example. An ordinary obstruction produces the same motion.
  To identify the messenger against that rival, the weaker of two possible
  glints must exceed 4ε. Even then the two appearances can remain ambiguous
  if their difference is at most 4ε. Here those glints are stipulated
  signatures of the candidate scenes. Another source with the same glint
  and motion would invalidate that identification. In a separate example
  a rise of 3 and a darkening of 3 each fail against a reference at ε = 1,
  yet their joint contrast changes by 6 and settles the comparison.
* For changing systems, every allowed sequence of probes, including actions
  chosen from the replies so far, is covered by a one-step condition that
  also has to hold in the successor states. A camera with an initially blank
  display can fail that condition. The audit must follow accessible copies
  and combinations for the protected duration. There is no requirement to
  erase a record that never reaches any allowed observation.

The two mathematical models have separate assumptions. The noisy model
compares sets of possible records. The intervention model compares exact
replies of deterministic systems. The latter can protect finer differences
between two appearances with the same public effects. If one instead compares
a road with an observable diversion to one without it, concealing every
difference while preserving that diversion is impossible. A leak about an
obstruction still falls short of a unique diagnosis or a visual experience.
No theorem equates a successful report with conscious sight or establishes
which physical records the LORD chose to provide.

To test the optical premise, image a convex reflecting surface with a known
target and background, vary viewpoint, and compare the archived image,
direct view and a calibrated reference. Try pairs of individually ambiguous
records. To improve the model, estimate whether the nuisance is really
one-dimensional, constrain joint errors, then include storage and future
read permissions in the intervention model. A human cornea experiment
demonstrates recovery under favorable photographic conditions. It supplies
no measurement of unaided vision on that road.

Primary texts and experiment

* https://www.biblegateway.com/passage/?search=Numbers+22%3A21-35&version=KJV
* https://bible.usccb.org/bible/2kings/6
* R. Jenkins and C. Kerr (2013), Identifiable Images of Bystanders Extracted
  from Corneal Reflections. https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0083325
-/

namespace DDF.Explorations.Q03

open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.Foundations.ModalAndOntology

noncomputable section

/-! ## An intermediate event in a fixed frame, with light speed one -/

/-- Each leg may use any plan that is sequential in every inertial frame. -/
def Leg (p e : Event31) : Prop :=
  ∃ P : Plan31, (∀ f, SequentialIn31 f P) ∧ Influences31 P p e

/-- Earliest admissible arrival via the specified location. Distinct positions
make the two strictly positive travel times automatic at the optimum. -/
theorem via_point_iff (p e : Event31) (x : Space3) (hx : x ≠ p.2) (he : e.2 ≠ x) :
    (∃ t : ℝ, Leg p (t, x) ∧ Leg (t, x) e) ↔
      ‖x - p.2‖ + ‖e.2 - x‖ ≤ e.1 - p.1 := by
  simp only [Leg, possible_relay_iff, causalFuture31_iff]
  constructor
  · rintro ⟨t, ⟨_, h⟩, _, k⟩
    linarith
  · intro h
    have h₁ : 0 < ‖x - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have h₂ : 0 < ‖e.2 - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    exact ⟨p.1 + ‖x - p.2‖, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ## The complete accessible record, with one shared unknown offset -/

structure Instrument (W I : Type*) where
  signal : W → I → ℝ
  radius : I → ℝ
  nonneg : ∀ i, 0 ≤ radius i

namespace Instrument

variable {W I L : Type*} (M : Instrument W I)

/-- A record fits a scene if a *single* offset works simultaneously. -/
def Fits (x : W) (r : I → ℝ) : Prop :=
  ∃ z : ℝ, ∀ i, |r i - (M.signal x i + z)| ≤ M.radius i

def contrast (x : W) (i j : I) := M.signal x i - M.signal x j

/-- Every fitted record bounds the actual channel contrast. -/
theorem contrast_bound {x : W} {r : I → ℝ} (h : M.Fits x r) (i j : I) :
    |r i - r j - M.contrast x i j| ≤ M.radius i + M.radius j := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨a, b⟩ := abs_le.mp (hz i)
  obtain ⟨c, d⟩ := abs_le.mp (hz j)
  unfold contrast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Closed intervals in one dimension have a joint point whenever all lower
ends lie below all upper ends. No finiteness of the index set is needed. -/
private theorem common_point (lo hi : I → ℝ) (h : ∀ i j, lo i ≤ hi j) :
    ∃ z, ∀ i, lo i ≤ z ∧ z ≤ hi i := by
  by_cases hn : Nonempty I
  · obtain ⟨k⟩ := hn
    have bound : ∀ j, ∀ a ∈ Set.range lo, a ≤ hi j := by
      rintro j _ ⟨i, rfl⟩
      exact h i j
    exact ⟨sSup (Set.range lo), fun i =>
      ⟨le_csSup ⟨hi k, bound k⟩ (Set.mem_range_self i),
        csSup_le ⟨lo k, Set.mem_range_self k⟩ (bound i)⟩⟩
  · exact ⟨0, fun i => (hn ⟨i⟩).elim⟩

/-- Eliminate the nuisance and all residual errors. Sufficiency uses a common
offset difference and one midpoint reading at every channel. -/
theorem common_record_iff (x y : W) :
    (∃ r, M.Fits x r ∧ M.Fits y r) ↔
      ∀ i j, |M.contrast x i j - M.contrast y i j| ≤ 2 * (M.radius i + M.radius j) := by
  constructor
  · rintro ⟨r, hx, hy⟩ i j
    obtain ⟨a, b⟩ := abs_le.mp (M.contrast_bound hx i j)
    obtain ⟨c, d⟩ := abs_le.mp (M.contrast_bound hy i j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hc
    let g (i : I) := M.signal x i - M.signal y i
    obtain ⟨z, hz⟩ := common_point (fun i => g i - 2 * M.radius i)
        (fun i => g i + 2 * M.radius i) (by
          intro i j
          have up := (abs_le.mp (hc i j)).2
          unfold contrast at up
          dsimp [g]
          linarith)
    refine ⟨fun i => (M.signal x i + (M.signal y i + z)) / 2, ⟨0, ?_⟩, z, ?_⟩
    all_goals
      intro i
      obtain ⟨lo, hi⟩ := hz i
      dsimp [g] at lo hi
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The observer may apply any total report function to the readout. -/
def Recovers (target : W → L) : Prop :=
  ∃ report : (I → ℝ) → L, ∀ x r, M.Fits x r → report r = target x

/-- Apply the DDF fiber criterion to realizable scene-record pairs. The
answer on impossible records has no evidential role. -/
theorem recovery_iff [Nonempty L] (target : W → L) :
    M.Recovers target ↔ ∀ x y, target x ≠ target y →
      ∃ i j, 2 * (M.radius i + M.radius j) < |M.contrast x i j - M.contrast y i j| := by
  constructor
  · rintro ⟨report, ok⟩ x y different
    by_contra! same
    obtain ⟨r, hx, hy⟩ := (M.common_record_iff x y).mpr same
    exact different ((ok x r hx).symm.trans (ok y r hy))
  · intro sep
    let S := {p : W × (I → ℝ) // M.Fits p.1 p.2}
    obtain ⟨f, hf⟩ := (factors_through_fun_iff (fun p : S => p.val.2)
        (fun p => target p.val.1)).mpr (by
          rintro ⟨⟨x, r⟩, hx⟩ ⟨⟨y, q⟩, hy⟩ eq
          change r = q at eq
          subst q
          by_contra h
          obtain ⟨i, j, gt⟩ := sep x y h
          exact (not_lt_of_ge ((M.common_record_iff x y).mp ⟨r, hx, hy⟩ i j)) gt)
    exact ⟨f, fun x r h => hf ⟨(x, r), h⟩⟩

/-- If every possible record of x can be reproduced under y, the upper
extreme of each contrast for x is attainable under y too. -/
private theorem contrast_le_of_inclusion {x y : W} (h : ∀ r, M.Fits x r → M.Fits y r)
    (i j : I) : M.contrast x i j ≤ M.contrast y i j := by
  classical
  by_cases eq : j = i
  · simp [eq, contrast]
  let r (k : I) := M.signal x k + if k = i then M.radius k else -M.radius k
  have hx : M.Fits x r := by
    refine ⟨0, fun k => ?_⟩
    by_cases hk : k = i <;> simp [r, hk, abs_of_nonneg, M.nonneg]
  have up := (abs_le.mp (M.contrast_bound (h r hx) i j)).2
  simp [r, eq] at up
  unfold contrast at *
  linarith

/-- Exact possibilistic opacity is stronger than the absence of a decoder.
All scene dependence must be a common shift, which a reference can pin. -/
theorem same_records_iff (x y : W) :
    (∀ r, M.Fits x r ↔ M.Fits y r) ↔
      ∀ i j, M.contrast x i j = M.contrast y i j := by
  constructor
  · intro h i j
    exact le_antisymm (M.contrast_le_of_inclusion (fun r => (h r).mp) i j)
      (M.contrast_le_of_inclusion (fun r => (h r).mpr) i j)
  · intro h r
    by_cases hn : Nonempty I
    · obtain ⟨k⟩ := hn
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨z + (M.signal x k - M.signal y k), fun i => ?_⟩
        have e := h i k
        unfold contrast at e
        rw [show M.signal y i + (z + (M.signal x k - M.signal y k)) =
              M.signal x i + z by linarith]
        exact hz i
      · rintro ⟨z, hz⟩
        refine ⟨z - (M.signal x k - M.signal y k), fun i => ?_⟩
        have e := h i k
        unfold contrast at e
        rw [show M.signal x i + (z - (M.signal x k - M.signal y k)) =
              M.signal y i + z by linarith]
        exact hz i
    · exact ⟨fun _ => ⟨0, fun i => (hn ⟨i⟩).elim⟩, fun _ => ⟨0, fun i => (hn ⟨i⟩).elim⟩⟩

end Instrument

/-! ## Road experiments

Allow an ordinary reason for exactly the same evasive motion. This is a
counterfactual rival for the rider, distinct from the narrator's account.
The two appearances could differ by a luminous detail. The model tests a
binary feature and makes no assumption about an angel's actual morphology.
-/

namespace Road

inductive Scene where
  | clear | ordinary | first | second

inductive Port where
  | reference | pressure | glint

def diverts : Scene → Bool
  | .clear => false
  | _ => true

def present : Scene → Bool
  | .clear | .ordinary => false
  | .first | .second => true

/-- The two optical levels are separated by d. A closed route can have
zero gain despite a nonzero physical signal at the cornea. -/
def feature (a d : ℝ) : Scene → ℝ
  | .clear | .ordinary => 0
  | .first => a
  | .second => a + d

def road (b a d ε : ℝ) (he : 0 ≤ ε) : Instrument Scene Port where
  signal x
    | .reference => 0
    | .pressure => if diverts x then b else 0
    | .glint => feature a d x
  radius _ := ε
  nonneg _ := he

variable (b a d ε : ℝ) (he : 0 ≤ ε)

/-- The reference and the physical effect can certify a diversion even
when the optical channel gives no information. -/
theorem diversion_iff (hb : 0 ≤ b) :
    (road b a d ε he).Recovers diverts ↔ 4 * ε < b := by
  rw [Instrument.recovery_iff]
  constructor
  · intro h
    obtain ⟨i, j, gt⟩ := h .clear .ordinary (by decide)
    cases i <;> cases j <;>
      simp [Instrument.contrast, road, diverts, feature, abs_of_nonneg hb] at gt <;> linarith
  · intro h x y ne
    refine ⟨.pressure, .reference, ?_⟩
    cases x <;> cases y <;> simp [diverts] at ne <;>
      simp [Instrument.contrast, road, diverts, abs_of_nonneg hb] <;> linarith

/-- Against the ordinary rival the common physical effect cancels exactly. -/
theorem same_motion_iff (x y : Scene) (same : diverts x = diverts y) :
    (∃ r, (road b a d ε he).Fits x r ∧ (road b a d ε he).Fits y r) ↔
      |feature a d x - feature a d y| ≤ 4 * ε := by
  rw [Instrument.common_record_iff]
  constructor
  · intro h
    have up := h .glint .reference
    simp [Instrument.contrast, road] at up
    linarith
  · intro h i j
    obtain ⟨lo, hi⟩ := abs_le.mp h
    apply abs_le.mpr
    cases i <;> cases j <;> simp only [Instrument.contrast, road, same] <;>
      constructor <;> linarith

/-- Presence can be certified before the two appearances can be resolved. -/
theorem presence_iff (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (road b a d ε he).Recovers present ↔ 4 * ε < a := by
  constructor
  · rintro ⟨report, ok⟩
    by_contra! le
    obtain ⟨r, ho, hf⟩ := (same_motion_iff b a d ε he .ordinary .first rfl).mpr
      (by simp [feature, abs_of_nonneg ha, le])
    exact Bool.false_ne_true ((ok .ordinary r ho).symm.trans (ok .first r hf))
  · intro h
    apply (Instrument.recovery_iff _ _).mpr
    intro x y ne
    refine ⟨.glint, .reference, ?_⟩
    have neg : -d + -a ≤ 0 := by linarith
    cases x <;> cases y <;> simp [present] at ne <;>
      simp [Instrument.contrast, road, feature, abs_of_nonneg ha,
        abs_of_nonneg (add_nonneg ha hd), abs_of_nonpos neg] <;> linarith

/-- An unresolved detail can already leak. Equality of possible records
requires zero contrast change. Mere overlap persists at the endpoint. -/
theorem detail_boundaries (hd : 0 ≤ d) :
    ((∀ r, (road b a d ε he).Fits .first r ↔ (road b a d ε he).Fits .second r) ↔ d = 0) ∧
    ((∃ r, (road b a d ε he).Fits .first r ∧ (road b a d ε he).Fits .second r) ↔
      d ≤ 4 * ε) := by
  constructor
  · rw [Instrument.same_records_iff]
    constructor
    · intro h
      have eq := h .glint .reference
      simp [Instrument.contrast, road, feature] at eq
      linarith
    · intro eq i j
      cases i <;> cases j <;> simp [Instrument.contrast, road, feature, eq, diverts]
  · rw [same_motion_iff b a d ε he .first .second rfl]
    simp [feature, abs_of_nonneg hd]

/-- Measurement gain and physical reflection strength enter through their
product. The same pressure response survives either change. -/
theorem reflection_or_access (raw gain : ℝ) (hr : 0 ≤ raw) (hg : 0 ≤ gain) :
    (road b (gain * raw) 0 ε he).Recovers present ↔ 4 * ε < gain * raw :=
  presence_iff b _ _ ε he (mul_nonneg hg hr) le_rfl

/-- Retain a reference and one other sensor. -/
def withReference (M : Instrument Scene Port) (p : Port) : Instrument Scene Bool where
  signal x t := M.signal x (if t then p else .reference)
  radius t := M.radius (if t then p else .reference)
  nonneg _ := M.nonneg _

/-- A pressure increase and a darkening each look inconclusive against a
reference, yet together they settle this pair of rivals. Calibration makes
the opposite directions meaningful. -/
theorem two_inconclusive_tests :
    let M := road 3 (-3) 0 1 (by norm_num)
    (∃ r, (withReference M .pressure).Fits .clear r ∧
      (withReference M .pressure).Fits .first r) ∧
    (∃ r, (withReference M .glint).Fits .clear r ∧
      (withReference M .glint).Fits .first r) ∧
    ¬ (∃ r, M.Fits .clear r ∧ M.Fits .first r) := by
  dsimp only
  simp only [Instrument.common_record_iff]
  refine ⟨?_, ?_, fun h => ?_⟩
  · intro i j
    cases i <;> cases j <;> norm_num [Instrument.contrast, withReference, road, diverts, feature]
  · intro i j
    cases i <;> cases j <;> norm_num [Instrument.contrast, withReference, road, diverts, feature]
  · have bad := h .pressure .glint
    norm_num [Instrument.contrast, road, diverts, feature] at bad

end Road

/-! ## Intervening, recording and waiting

Here an action can change subsequent replies. Restrict the action type to
what this observer can do, and include a clock in the state if access expires.
-/

structure System (S A O : Type*) where
  read : S → A → O
  next : S → A → S

/-- A terminating test may choose each new action from the previous reply. -/
inductive Test (A O : Type*) where
  | done (answer : Bool)
  | ask (action : A) (branch : O → Test A O)

namespace System

variable {S A O : Type*} (D : System S A O)

def perform : Test A O → S → Bool
  | .done b, _ => b
  | .ask a branch, s => perform (branch (D.read s a)) (D.next s a)

/-- Exact coverage of all adaptive Boolean tests by closure of a relation
on pairs of states. The relation is constructed from the tests in the
forward direction, so no preferred access rule is built into the system. -/
theorem adaptive_blindness_iff (x y : S) :
    (∀ p, D.perform p x = D.perform p y) ↔
      ∃ R : S → S → Prop, R x y ∧ ∀ s t, R s t → ∀ a,
        D.read s a = D.read t a ∧ R (D.next s a) (D.next t a) := by
  constructor
  · intro h
    refine ⟨fun s t => ∀ p, D.perform p s = D.perform p t, h, ?_⟩
    intro s t same a
    constructor
    · classical
      by_contra ne
      have no := same (.ask a (fun o => .done (decide (o = D.read t a))))
      simp [perform, ne] at no
    · intro p
      exact same (.ask a (fun _ => p))
  · rintro ⟨R, xy, closed⟩ p
    induction p generalizing x y with
    | done _ => rfl
    | ask a branch ih =>
      obtain ⟨eq, step⟩ := closed x y xy a
      simp only [perform, eq]
      exact ih _ _ _ step

end System

namespace Archive

inductive Action where
  | expose | inspect

/-- A physical feature and the content of the plate are separate. -/
structure State where
  feature : Bool
  plate : Option Bool

def camera (writes : Bool) : System State Action (Option Bool) where
  read s a := match a with
    | .expose => none
    | .inspect => s.plate
  next s a := match a with
    | .expose => if writes then {s with plate := some s.feature} else s
    | .inspect => s

/-- Every first response is identical, including when the plate can record.
The two-step experiment succeeds exactly when the plate can record. -/
theorem stored_bypass (writes : Bool) :
    (∀ a, (camera writes).read ⟨false, none⟩ a = (camera writes).read ⟨true, none⟩ a) ∧
    ((∀ p, (camera writes).perform p ⟨false, none⟩ =
      (camera writes).perform p ⟨true, none⟩) ↔ writes = false) := by
  refine ⟨fun a => by cases a <;> rfl, ?_⟩
  constructor
  · intro h
    cases hw : writes with
    | false => rfl
    | true =>
      have bad := h (.ask .expose (fun _ => .ask .inspect (fun o => .done (o.getD false))))
      simp [hw, camera, System.perform] at bad
  · rintro rfl
    apply (System.adaptive_blindness_iff _ _ _).mpr
    refine ⟨fun s t => s.plate = t.plate, rfl, ?_⟩
    intro s t eq a
    cases a <;> simp [camera, eq]

end Archive

end

end DDF.Explorations.Q03

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
