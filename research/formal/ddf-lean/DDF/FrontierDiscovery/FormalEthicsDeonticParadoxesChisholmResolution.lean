import DDF.Reality.JusticeRedressAndFinality

/-!
# Chisholm's contrary-to-duty problem

The monadic operator ranges over the ideal successors of the actual world.
The dyadic operator first restricts the comparison to worlds satisfying its condition.
Lower numerical rank means better, and equal ranks permit genuine ties.
-/

namespace DDF.FrontierDiscovery.FormalEthicsDeonticParadoxesChisholmResolution

structure SerialFrame (W : Type*) where
  rel : W → W → Prop
  serial : ∀ w, ∃ u, rel w u

namespace SerialFrame

variable {W : Type*} (F : SerialFrame W)

def O (p : W → Prop) (w : W) : Prop := ∀ u, F.rel w u → p u

theorem distribution {a b : W → Prop} {w : W}
    (rule : F.O (fun u => a u → b u) w) (duty : F.O a w) : F.O b w :=
  fun u hu => rule u hu (duty u hu)

theorem serial_consistency {p : W → Prop} {w : W} (duty : F.O p w) :
    ¬ F.O (fun u => ¬ p u) w := by
  obtain ⟨u, hu⟩ := F.serial w
  exact fun opposite => opposite u hu (duty u hu)

def WideReading (a b : W → Prop) (w : W) : Prop :=
  F.O a w ∧ F.O (fun u => a u → b u) w ∧ (¬ a w → F.O (fun u => ¬ b u) w) ∧ ¬ a w

def NarrowReading (a b : W → Prop) (w : W) : Prop :=
  F.O a w ∧ (a w → F.O b w) ∧ F.O (fun u => ¬ a u → ¬ b u) w ∧ ¬ a w

theorem narrow_conditional_of_breach {a b : W → Prop} {w : W} (breach : ¬ a w) :
    a w → F.O b w := fun performed => (breach performed).elim

end SerialFrame

/-- Distribution gives the conflicting duties. Seriality rules out their joint truth.
In the other reading, deleting the second premise preserves precisely the same models. -/
theorem chisholm_sdl_inconsistency_or_redundancy {W : Type*} (F : SerialFrame W)
    (a b : W → Prop) (w : W) :
    ((F.WideReading a b w → F.O b w ∧ F.O (fun u => ¬ b u) w) ∧
      (F.WideReading a b w → False)) ∧
    (F.NarrowReading a b w ↔ F.O a w ∧ F.O (fun u => ¬ a u → ¬ b u) w ∧ ¬ a w) := by
  have conflict : F.WideReading a b w → F.O b w ∧ F.O (fun u => ¬ b u) w := by
    rintro ⟨duty, rule, contrary, breach⟩
    exact ⟨F.distribution rule duty, contrary breach⟩
  refine ⟨⟨conflict, fun h => F.serial_consistency (conflict h).1 (conflict h).2⟩, ?_⟩
  constructor
  · rintro ⟨duty, _, contrary, breach⟩
    exact ⟨duty, contrary, breach⟩
  · rintro ⟨duty, contrary, breach⟩
    exact ⟨duty, F.narrow_conditional_of_breach breach, contrary, breach⟩

/-- The narrow reading can hold even when the secondary act fails at every ideal successor. -/
theorem narrow_reading_model :
    ∃ (F : SerialFrame Bool) (a b : Bool → Prop),
      F.NarrowReading a b false ∧ F.O (fun u => ¬ b u) false := by
  let F : SerialFrame Bool := ⟨fun _ u => u = true, fun _ => ⟨true, rfl⟩⟩
  refine ⟨F, (· = true), fun _ => False, ⟨fun _ hu => hu, ?_, ?_, by decide⟩, ?_⟩
  · exact F.narrow_conditional_of_breach (by decide : false ≠ true)
  · exact fun _ _ _ => id
  · exact fun _ _ => id

structure RankedFrame (W : Type*) [Finite W] where
  rank : W → ℕ

namespace RankedFrame

variable {W : Type*} [Finite W] (F : RankedFrame W)

def Best (condition : W → Prop) (w : W) : Prop :=
  condition w ∧ ∀ u, condition u → F.rank w ≤ F.rank u

def O (duty condition : W → Prop) : Prop := ∀ w, F.Best condition w → duty w

theorem exists_best {condition : W → Prop} (possible : ∃ w, condition w) :
    ∃ w, F.Best condition w :=
  Set.exists_min_image {w | condition w} F.rank (Set.toFinite _) possible

/-- On an inhabited condition the best-worlds clause has a strict preference cutoff.
One compliant witness must outrank every exception, including any putative tied exception. -/
theorem obligation_iff_beats_exceptions {duty condition : W → Prop}
    (possible : ∃ w, condition w) :
    F.O duty condition ↔ ∃ w, condition w ∧ duty w ∧
      ∀ u, condition u → ¬ duty u → F.rank w < F.rank u := by
  constructor
  · intro oblig
    obtain ⟨w, hw⟩ := F.exists_best possible
    refine ⟨w, hw.1, oblig w hw, ?_⟩
    intro u hu fails
    apply lt_of_not_ge
    intro le
    exact fails (oblig u ⟨hu, fun v hv => le.trans (hw.2 v hv)⟩)
  · rintro ⟨w, hw, _, better⟩ u hu
    by_contra fails
    exact (not_lt_of_ge (hu.2 w hw)) (better u hu.1 fails)

theorem conditional_consistency {duty condition : W → Prop}
    (possible : ∃ w, condition w) (oblig : F.O duty condition) :
    ¬ F.O (fun w => ¬ duty w) condition := by
  obtain ⟨w, hw⟩ := F.exists_best possible
  exact fun contrary => contrary w hw (oblig w hw)

end RankedFrame

/-- Coordinates record performance of the primary act and of the secondary act. -/
abbrev Outcome := Bool × Bool

def primary (w : Outcome) : Prop := w.1 = true
def secondary (w : Outcome) : Prop := w.2 = true

def ranks (both primaryOnly secondaryOnly neither : ℕ) : RankedFrame Outcome where
  rank
    | (true, true) => both
    | (true, false) => primaryOnly
    | (false, true) => secondaryOnly
    | (false, false) => neither

inductive Premise
  | primaryDuty | secondaryDuty | repairDuty | breachFact
  deriving DecidableEq

def Premise.Holds (F : RankedFrame Outcome) (actual : Outcome) : Premise → Prop
  | .primaryDuty => F.O primary (fun _ => True)
  | .secondaryDuty => F.O secondary primary
  | .repairDuty => F.O (fun w => ¬ secondary w) (fun w => ¬ primary w)
  | .breachFact => ¬ primary actual

/-- Arbitrary ranks, including ties. Each duty compares the best compliant outcome
in its context against the best exception in that same context. -/
theorem four_world_rank_test (x y z t : ℕ) (actual : Outcome) (p : Premise) :
    p.Holds (ranks x y z t) actual ↔
      match p with
      | .primaryDuty => min x y < min z t
      | .secondaryDuty => x < y
      | .repairDuty => t < z
      | .breachFact => actual.1 = false := by
  cases p <;> simp [Premise.Holds, RankedFrame.O, RankedFrame.Best, primary, secondary,
    Prod.forall, Bool.forall_bool, ranks]
  omega

def complianceRanking : RankedFrame Outcome := ranks 0 1 3 2

/-- The designated breach also violates the repair duty. This leaves a real improvement
available among breach worlds. Each countermodel keeps both atomic valuations fixed. -/
theorem dyadic_chisholm_consistent_and_independent :
    (∀ p : Premise, p.Holds complianceRanking (false, true)) ∧
    (∀ omitted : Premise, ∃ (F : RankedFrame Outcome) (actual : Outcome),
      ¬ omitted.Holds F actual ∧ ∀ p : Premise, p ≠ omitted → p.Holds F actual) := by
  constructor
  · intro p
    cases p <;> rw [complianceRanking, four_world_rank_test] <;> decide
  · intro omitted
    let witness : Premise → RankedFrame Outcome × Outcome
      | .primaryDuty => (ranks 2 3 1 0, (false, true))
      | .secondaryDuty => (ranks 1 0 3 2, (false, true))
      | .repairDuty => (ranks 0 1 2 3, (false, true))
      | .breachFact => (ranks 0 1 3 2, (true, true))
    refine ⟨(witness omitted).1, (witness omitted).2, ?_, ?_⟩
    · cases omitted <;> simp only [witness, four_world_rank_test] <;> decide
    · intro p
      cases omitted <;> cases p <;> simp only [witness, four_world_rank_test] <;> decide

theorem best_breach_iff (w : Outcome) :
    complianceRanking.Best (fun u => ¬ primary u) w ↔ w = (false, false) := by
  obtain ⟨a, b⟩ := w
  cases a <;> cases b <;>
    simp [RankedFrame.Best, complianceRanking, ranks, primary, Prod.forall, Bool.forall_bool]

/-- The repair obligation cannot be detached as an unconditional prohibition. -/
theorem repair_is_contextual :
    complianceRanking.O (fun w => ¬ secondary w) (fun w => ¬ primary w) ∧
    complianceRanking.O secondary (fun _ => True) ∧
    ¬ complianceRanking.O (fun w => ¬ secondary w) (fun _ => True) := by
  have ordinary : complianceRanking.O secondary (fun _ => True) := by
    intro w hw
    have ideal := hw.2 (true, true) trivial
    obtain ⟨a, b⟩ := w
    cases a <;> cases b <;> simp_all [secondary, complianceRanking, ranks]
  exact ⟨dyadic_chisholm_consistent_and_independent.1 .repairDuty, ordinary,
    complianceRanking.conditional_consistency ⟨(true, true), trivial⟩ ordinary⟩

open DDF.Reality.JusticeRedressAndFinality

/-- In the best breach world a delivered shipment repairs the victim's loss. At the
actual breach a delivered shipment meets every redress condition except restored agency. -/
theorem post_breach_effective_redress :
    ∃ (schedule : Outcome → DeliverySchedule Bool Bool Bool Bool Bool)
      (parcel : Outcome → Redress Bool Bool Bool Bool Bool),
      (∀ w, (schedule w).delivered 0 = [parcel w]) ∧
      complianceRanking.O (fun w => EffectiveRedress (schedule w).verdict deniedCare (parcel w))
        (fun w => ¬ primary w) ∧
      (∀ c : RedressCondition, c.Holds (schedule (false, true)).verdict deniedCare
        (parcel (false, true)) ↔ c ≠ .restoresAgency) ∧
      ¬ EffectiveRedress (schedule (false, true)).verdict deniedCare (parcel (false, true)) := by
  obtain ⟨good, g, hg, effective⟩ := effective_redress_possible
  obtain ⟨poor, r, hr, _, profile⟩ :=
    redress_profiles_realizable {c | c ≠ .restoresAgency}
  let schedule (w : Outcome) := if w = (false, false) then good else poor
  let parcel (w : Outcome) := if w = (false, false) then g else r
  refine ⟨schedule, parcel, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases best : w = (false, false) <;> simp [schedule, parcel, best, hg, hr]
  · intro w hw
    obtain rfl := (best_breach_iff w).1 hw
    simpa [schedule, parcel] using effective
  · intro c
    simpa [schedule, parcel] using profile c
  · intro h
    have restored := h .restoresAgency
    exact (profile .restoresAgency).1 (by simpa [schedule, parcel] using restored) rfl

end DDF.FrontierDiscovery.FormalEthicsDeonticParadoxesChisholmResolution
