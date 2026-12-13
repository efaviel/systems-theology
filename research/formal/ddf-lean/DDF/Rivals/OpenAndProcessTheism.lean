import Mathlib.Data.Set.Card

/-!
# Open theism and process metaphysics

Creaturely decisions supply genuinely different continuations of one past. An appeal can
make a difference to a deliberating agent even though every appeal can be refused.
Present protection, final redress, and the grounding of creative capacity are separate
questions. The comparison varies their premises explicitly.
-/

namespace DDF.Rivals.OpenAndProcessTheism

/-! ## An appeal, a free response, and a remembered past -/

inductive Appeal
  | invite | renew
  deriving DecidableEq

/-- These are acts available to the creature at this occasion. Deliberating on the
appeal leaves room for its content to matter. Either outright answer is also available. -/
inductive Choice
  | welcome | deliberate | refuse
  deriving DecidableEq

def cooperates : Appeal → Choice → Bool
  | _, .welcome => true
  | _, .refuse => false
  | .invite, .deliberate => false
  | .renew, .deliberate => true

def UnilateralControl {Move Reply : Type*} (goal : Move → Reply → Prop) : Prop :=
  ∃ m, ∀ r, goal m r

def PersuasiveOnly {Move Reply : Type*} (answer : Move → Reply → Bool) : Prop :=
  (∀ m, (∃ r, answer m r = true) ∧ (∃ r, answer m r = false)) ∧
    ∃ m₁ m₂ r, answer m₁ r ≠ answer m₂ r

theorem appeals_are_persuasive : PersuasiveOnly cooperates := by
  refine ⟨fun _ => ⟨⟨.welcome, rfl⟩, ⟨.refuse, rfl⟩⟩, ?_⟩
  exact ⟨.invite, .renew, .deliberate, by decide⟩

theorem persuasion_cannot_settle_the_answer {M R : Type*} {answer : M → R → Bool}
    (h : PersuasiveOnly answer) (b : Bool) :
    ¬ UnilateralControl (fun m r => answer m r = b) := by
  rintro ⟨m, forces⟩
  obtain ⟨⟨yes, hy⟩, ⟨no, hn⟩⟩ := h.1 m
  cases b with
  | false => exact Bool.noConfusion (hy.symm.trans (forces yes))
  | true => exact Bool.noConfusion (hn.symm.trans (forces no))

/-- The policy remembers cooperation or refusal at each date. Distinct acts can give the same answer. -/
abbrev Past := List Bool
abbrev AppealPolicy := Past → Appeal

/-- Newest answers come first. The policy observes only answers already given. -/
def pastAt (p : AppealPolicy) (initial : Past) (choices : ℕ → Choice) : ℕ → Past
  | 0 => initial
  | n + 1 =>
    let past := pastAt p initial choices n
    cooperates (p past) (choices n) :: past

theorem past_depends_only_on_prior_choices (p : AppealPolicy) (initial : Past)
    {x y : ℕ → Choice} (n : ℕ) (same : ∀ i < n, x i = y i) :
    pastAt p initial x n = pastAt p initial y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier := ih (fun i hi => same i (Nat.lt_succ_of_lt hi))
    simp only [pastAt, earlier, same n (Nat.lt_succ_self n)]

/-- Every later stage retains the entire received past, including a painful refusal. -/
theorem past_is_retained (p : AppealPolicy) (initial : Past) (x : ℕ → Choice) (n k : ℕ) :
    ∃ recent : Past, recent.length = k ∧ pastAt p initial x (n + k) =
      recent ++ pastAt p initial x n := by
  induction k with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    obtain ⟨recent, len, h⟩ := ih
    refine ⟨cooperates (p (pastAt p initial x (n + k))) (x (n + k)) :: recent, ?_, ?_⟩
    · simp [len]
    · exact congrArg (fun older => cooperates (p (pastAt p initial x (n + k)))
        (x (n + k)) :: older) h

/-- Even a complete past and a fixed divine policy leave incompatible answers possible
at any specified date. The witnesses agree on all earlier creaturely choices as well. -/
theorem open_at_every_date (p : AppealPolicy) (initial : Past) (x : ℕ → Choice) (n : ℕ) :
    ∀ b : Bool, ∃ y : ℕ → Choice, (∀ i < n, y i = x i) ∧
      pastAt p initial y n = pastAt p initial x n ∧
      pastAt p initial y (n + 1) = b :: pastAt p initial x n := by
  intro b
  let y i := if i = n then (if b then Choice.welcome else .refuse) else x i
  have same : ∀ i < n, y i = x i := fun i hi => ite_eq_right (Nat.ne_of_lt hi)
  have past := past_depends_only_on_prior_choices p initial n same
  refine ⟨y, same, past, ?_⟩
  rw [pastAt, past]
  cases b <;> simp [y, cooperates]

def responsiveAppeal : AppealPolicy
  | false :: _ => .renew
  | _ => .invite

/-- A first refusal changes the next appeal. With the second creaturely act held
fixed, this changes the second answer. The earlier answer is retained in both runs. -/
theorem responsive_interaction (tailChoices : ℕ → Choice) :
    let play := fun first => pastAt responsiveAppeal []
      (fun | 0 => first | 1 => .deliberate | n + 2 => tailChoices n) 2
    play .refuse = [true, false] ∧ play .welcome = [false, true] ∧
      play .refuse ≠ play .welcome := by
  exact ⟨rfl, rfl, by change [true, false] ≠ [false, true]; decide⟩

/-! ## Counterfactual prevention on the same loss -/

variable {I M A : Type*}

/-- An index identifies a threatened loss to a particular victim. A shield can
protect the victim even if the agent declines the appeal. -/
structure Intervention (I : Type*) where
  appeal : Appeal
  shield : Set I

def Safe (m : Intervention I) (r : Choice) (i : I) : Prop :=
  i ∈ m.shield ∨ cooperates m.appeal r = true

def losses (m : Intervention I) (r : I → Choice) : Set I :=
  {i | ¬ Safe m (r i) i}

/-- A local permission question arises here when a realized loss had a sure preventive
alternative. The sets measure this specific burden, without assigning culpability. -/
def permissionBurden (moves : M → Intervention I) (actual : Set I) : Set I :=
  {i | i ∈ actual ∧ UnilateralControl (fun m r => Safe (moves m) r i)}

theorem permission_burden_exact (moves : M → Intervention I) (actual : Set I) :
    permissionBurden moves actual = actual ∩ ⋃ m, (moves m).shield := by
  ext i
  constructor
  · rintro ⟨injured, m, safe⟩
    have covered : i ∈ (moves m).shield := (safe .refuse).resolve_right Bool.false_ne_true
    exact ⟨injured, Set.mem_iUnion.mpr ⟨m, covered⟩⟩
  · rintro ⟨injured, available⟩
    obtain ⟨m, covered⟩ := Set.mem_iUnion.mp available
    exact ⟨injured, m, fun _ => Or.inl covered⟩

/-- An available shield may be deployed or withheld. The appeal remains a separate act. -/
def interventions (scope : Set I) (m : Appeal × Bool) : Intervention I :=
  ⟨m.1, if m.2 then scope else ∅⟩

theorem burden_in_scope (scope actual : Set I) :
    permissionBurden (interventions scope) actual = actual ∩ scope := by
  rw [permission_burden_exact]
  congr 1
  ext i
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    cases b with
    | false => exact h.elim
    | true => exact h
  · exact fun h => ⟨(.renew, true), h⟩

/-- The very same shielded victim is safe under both consent and refusal. -/
theorem protection_without_compelling_consent (i : I) (a : Appeal) :
    let m := interventions ({i} : Set I) (a, true)
    (∀ r, Safe m r i) ∧ (∃ r, cooperates m.appeal r = true) ∧
      (∃ r, cooperates m.appeal r = false) :=
  ⟨fun _ => Or.inl rfl, (appeals_are_persuasive.1 a)⟩

/-- Even with no shield the renewed appeal strictly enlarges the set of creaturely
responses under which the victim is safe. There is still a better act to consider. -/
theorem persuasion_strictly_improves_safety (i : I) :
    {r | Safe (interventions ∅ (.invite, false)) r i} ⊂
      {r | Safe (interventions ∅ (.renew, false)) r i} := by
  constructor
  · intro r h
    cases r <;> simp_all [Safe, interventions, cooperates]
  · intro h
    have bad := h (show Choice.deliberate ∈ {r | Safe (interventions ∅ (.renew, false)) r i}
      from Or.inr rfl)
    simp [Safe, interventions, cooperates] at bad

theorem unshielded_refusals_realize_all_losses (scope : Set I) :
    losses (interventions scope (.renew, false)) (fun _ => .refuse) = Set.univ := by
  ext i
  simp [losses, interventions, Safe, cooperates]

/-- For arbitrarily many actual injuries the number with a sure preventive alternative
can range from zero to the whole population, on precisely the same refusal history. -/
theorem matched_permission_counts (n : ℕ) :
    let actual := losses (interventions (Set.univ : Set (Fin n)) (.renew, false)) (fun _ => .refuse)
    (permissionBurden (interventions ∅) actual).ncard = 0 ∧
      (permissionBurden (interventions Set.univ) actual).ncard = n := by
  simp [unshielded_refusals_realize_all_losses, burden_in_scope]

/-! ## Final refusal, entropy, and the injured person's future

Each index keeps its victim and deprivation fixed through time. Desistance concerns
the obstructing agent. Viability records whether the bearer and means of enjoyment
can endure without sustaining aid. The law on histories determines whether unaided
viability can recover. Lasting repair requires an effective remedy for that person.
-/

structure Conditions (I : Type*) where
  desists : Set I
  viable : Set I

structure Aid (I : Type*) where
  protects : Set I
  sustains : Set I
  /-- The matching remedy is supplied to this victim, subject to access and viability. -/
  remedy : Set I

abbrev Future (I : Type*) := ℕ → Conditions I
abbrev FinalPolicy (I A : Type*) := (t : ℕ) → (Fin t → Conditions I) → A

/-- For each threatened loss, the agent receives an appeal informed by that agent's
past. Viability is a separate physical condition. -/
def responseCourse (appeal : I → AppealPolicy) (choices : I → ℕ → Choice)
    (viability : ℕ → Set I) : Future I := fun t =>
  ⟨{i | cooperates (appeal i (pastAt (appeal i) [] (choices i) t)) (choices i t) = true},
    viability t⟩

/-- Even an indefinitely renewed appeal admits a creaturely realization of any
specified pattern of desistance, including cooperation forever and refusal forever. -/
theorem every_course_realizable (appeal : I → AppealPolicy) (w : Future I) :
    ∃ choices : I → ℕ → Choice, responseCourse appeal choices (fun t => (w t).viable) = w := by
  classical
  let choices i t := if i ∈ (w t).desists then Choice.welcome else .refuse
  refine ⟨choices, ?_⟩
  funext t
  have same : (responseCourse appeal choices (fun s => (w s).viable) t).desists =
      (w t).desists := by
    ext i
    by_cases h : i ∈ (w t).desists <;> simp [responseCourse, choices, h, cooperates]
  exact congrArg (fun d => Conditions.mk d (w t).viable) same

def deployment (acts : A → Aid I) (p : FinalPolicy I A) (w : Future I) (t : ℕ) : Aid I :=
  acts (p t (fun i => w i.val))

def EffectiveAt (a : Aid I) (c : Conditions I) (i : I) : Prop :=
  (i ∈ a.protects ∨ i ∈ c.desists) ∧ (i ∈ a.sustains ∨ i ∈ c.viable) ∧ i ∈ a.remedy

def LastingRedress (injured : Set I) (a : ℕ → Aid I) (w : Future I) : Prop :=
  ∀ i ∈ injured, ∃ T, ∀ t ≥ T, EffectiveAt (a t) (w t) i

/-- Triumph has a common horizon of safety and viability. It also requires a
matching remedy for every actual injury. A possibly different horizon per victim
suffices for lasting personal redress. -/
def Triumph (injured : Set I) (a : ℕ → Aid I) (w : Future I) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ i, (i ∈ (a t).protects ∨ i ∈ (w t).desists) ∧
    (i ∈ (a t).sustains ∨ i ∈ (w t).viable) ∧ (i ∈ injured → i ∈ (a t).remedy)

theorem triumph_gives_lasting_redress {injured : Set I} {a : ℕ → Aid I} {w : Future I}
    (h : Triumph injured a w) : LastingRedress injured a w := by
  obtain ⟨T, hT⟩ := h
  intro i hi
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨access, viable, remedy⟩ := hT t ht i
  exact ⟨access, viable, remedy hi⟩

def persistentObstruction : Future I := fun _ => ⟨∅, ∅⟩

def CanGuarantee (acts : A → Aid I) (goal : (ℕ → Aid I) → Future I → Prop)
    (admissible : Future I → Prop := fun _ => True) : Prop :=
  ∃ p : FinalPolicy I A, ∀ w, admissible w → goal (deployment acts p w) w

/-- Quantifying over the free acts of agents under the chosen appeals gives exactly
the same guarantee test as quantifying over the resulting future conditions. -/
theorem guarantee_on_free_responses (appeal : I → AppealPolicy) (acts : A → Aid I)
    (goal : (ℕ → Aid I) → Future I → Prop) (admissible : Future I → Prop := fun _ => True) :
    CanGuarantee acts goal admissible ↔ ∃ p : FinalPolicy I A, ∀ choices viability,
      let w := responseCourse appeal choices viability
      admissible w → goal (deployment acts p w) w := by
  constructor
  · rintro ⟨p, wins⟩
    exact ⟨p, fun choices viability => wins (responseCourse appeal choices viability)⟩
  · rintro ⟨p, wins⟩
    refine ⟨p, fun w => ?_⟩
    obtain ⟨choices, realizes⟩ := every_course_realizable appeal w
    simpa only [realizes] using wins choices (fun t => (w t).viable)

/-- Necessity tests any adaptive policy against an admissible maximally hostile run.
Sufficiency replays its schedule. This works when feasible acts stay available and
improving the environment under a fixed schedule preserves the objective. -/
private theorem guarantee_iff_obstruction_schedule (acts : A → Aid I)
    (goal : (ℕ → Aid I) → Future I → Prop)
    (admissible : Future I → Prop) (hostile : admissible persistentObstruction)
    (improves : ∀ a w, goal a persistentObstruction → goal a w) :
    CanGuarantee acts goal admissible ↔
      ∃ s : ℕ → A, goal (fun t => acts (s t)) persistentObstruction := by
  constructor
  · rintro ⟨p, wins⟩
    exact ⟨fun t => p t (fun i => persistentObstruction i.val), wins persistentObstruction hostile⟩
  · rintro ⟨s, wins⟩
    exact ⟨fun t _ => s t, fun w _ => improves _ w wins⟩

/-- One feasible schedule must eventually secure access, viability, and a matching
remedy together for each victim, even on the history of unending obstruction. -/
theorem guaranteed_redress_iff (acts : A → Aid I) (injured : Set I)
    (admissible : Future I → Prop := fun _ => True)
    (hostile : admissible persistentObstruction := by trivial) :
    CanGuarantee acts (LastingRedress injured) admissible ↔
      ∃ s : ℕ → A, ∀ i ∈ injured, ∃ T, ∀ t ≥ T,
        i ∈ (acts (s t)).protects ∧ i ∈ (acts (s t)).sustains ∧ i ∈ (acts (s t)).remedy := by
  have lift (a : ℕ → Aid I) (w : Future I) (h : LastingRedress injured a persistentObstruction) :
      LastingRedress injured a w := by
    intro i hi
    obtain ⟨T, hT⟩ := h i hi
    refine ⟨T, fun t ht => ?_⟩
    obtain ⟨hp, hs, hr⟩ := hT t ht
    exact ⟨Or.inl (hp.resolve_right id), Or.inl (hs.resolve_right id), hr⟩
  simpa [LastingRedress, EffectiveAt, persistentObstruction] using
    guarantee_iff_obstruction_schedule acts (LastingRedress injured) admissible hostile lift

theorem guaranteed_triumph_iff (acts : A → Aid I) (injured : Set I)
    (admissible : Future I → Prop := fun _ => True)
    (hostile : admissible persistentObstruction := by trivial) :
    CanGuarantee acts (Triumph injured) admissible ↔
      ∃ (s : ℕ → A) (T : ℕ), ∀ t ≥ T, ∀ i, i ∈ (acts (s t)).protects ∧
        i ∈ (acts (s t)).sustains ∧ (i ∈ injured → i ∈ (acts (s t)).remedy) := by
  have lift (a : ℕ → Aid I) (w : Future I) (h : Triumph injured a persistentObstruction) :
      Triumph injured a w := by
    obtain ⟨T, hT⟩ := h
    refine ⟨T, fun t ht i => ?_⟩
    obtain ⟨hp, hs, hr⟩ := hT t ht i
    exact ⟨Or.inl (hp.resolve_right id), Or.inl (hs.resolve_right id), hr⟩
  simpa [Triumph, persistentObstruction] using
    guarantee_iff_obstruction_schedule acts (Triumph injured) admissible hostile lift

/-- With a fixed menu and an admissible history of persistent obstruction, the act
at the common horizon must cover everyone. Repeating that act suffices on every history. -/
theorem guaranteed_triumph_iff_single_act (acts : A → Aid I) (injured : Set I)
    (admissible : Future I → Prop := fun _ => True)
    (hostile : admissible persistentObstruction := by trivial) :
    CanGuarantee acts (Triumph injured) admissible ↔ ∃ a : A, ∀ i,
      i ∈ (acts a).protects ∧ i ∈ (acts a).sustains ∧ (i ∈ injured → i ∈ (acts a).remedy) := by
  rw [guaranteed_triumph_iff acts injured admissible hostile]
  constructor
  · rintro ⟨s, T, covers⟩
    exact ⟨s T, covers T le_rfl⟩
  · rintro ⟨a, covers⟩
    exact ⟨fun _ => a, 0, fun _ _ => covers⟩

/-- Reserve powers can be independently present. Ordinary aid is always tendered.
The chosen act determines whether any available reserve is actually exercised. -/
def finalActs (protect sustain useReserve : Bool) : Aid I where
  protects := { _i | protect = true ∧ useReserve = true }
  sustains := { _i | sustain = true ∧ useReserve = true }
  remedy := Set.univ

def exerciseReserve : FinalPolicy I Bool := fun _ _ => true

theorem exercising_both_secures_triumph (injured : Set I) (w : Future I) :
    Triumph injured (deployment (finalActs true true) exerciseReserve w) w :=
  ⟨0, fun _ _ _ => ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, fun _ => Set.mem_univ _⟩⟩

theorem reserve_hinge_for_injured (injured : Set I) (h : injured.Nonempty) (p s : Bool) :
    CanGuarantee (finalActs p s) (LastingRedress injured) ↔ p = true ∧ s = true := by
  constructor
  · intro wins
    obtain ⟨i, hi⟩ := h
    obtain ⟨schedule, secure⟩ := (guaranteed_redress_iff _ _).mp wins
    obtain ⟨T, hT⟩ := secure i hi
    obtain ⟨hp, hs, _⟩ := hT T le_rfl
    exact ⟨hp.1, hs.1⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨exerciseReserve, fun w _ => triumph_gives_lasting_redress
      (exercising_both_secures_triumph injured w)⟩

/-- With all matching remedies offered and both reserves available, declining to
exercise them can still leave a victim permanently without redress. -/
theorem capacity_without_fulfilment (i : I) :
    CanGuarantee (finalActs true true) (LastingRedress {i}) ∧
      ¬ LastingRedress {i} (deployment (finalActs true true) (fun _ _ => false)
        persistentObstruction) persistentObstruction := by
  refine ⟨(reserve_hinge_for_injured _ ⟨i, rfl⟩ _ _).2 ⟨rfl, rfl⟩, ?_⟩
  intro h
  obtain ⟨T, hT⟩ := h i rfl
  exact Bool.false_ne_true ((hT T le_rfl).1.resolve_right id).2

/-- Either obstruction alone defeats ordinary aid, even if the other is absent.
The first history retains a viable bearer, the second has a willing community. -/
theorem independent_obstructions (i : I) (p : FinalPolicy I Bool) :
    let blocked : Future I := fun _ => ⟨∅, Set.univ⟩
    let lost : Future I := fun _ => ⟨Set.univ, ∅⟩
    (¬ LastingRedress {i} (deployment (finalActs false true) p blocked) blocked) ∧
      (¬ LastingRedress {i} (deployment (finalActs true false) p lost) lost) := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := h i rfl
    exact Bool.false_ne_true ((hT T le_rfl).1.resolve_right id).1
  · intro h
    obtain ⟨T, hT⟩ := h i rfl
    exact Bool.false_ne_true ((hT T le_rfl).2.1.resolve_right id).1

def EventuallyHospitable (w : Future I) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ i, i ∈ (w t).desists ∧ i ∈ (w t).viable

/-- A law excluding final obstruction is an alternative hinge. With it, ordinary
aid brings triumph without ever assuming a unilateral reserve. -/
theorem persuasion_triumph_iff_hospitable (injured : Set I) (p : FinalPolicy I Bool)
    (w : Future I) :
    Triumph injured (deployment (finalActs false false) p w) w ↔ EventuallyHospitable w := by
  simp [Triumph, EventuallyHospitable, finalActs, deployment]

/-- With ordinary aid, the guarantee turns on which complete futures the law admits. -/
theorem ordinary_guarantee_iff_hospitable (injured : Set I) (admissible : Future I → Prop) :
    CanGuarantee (finalActs false false) (Triumph injured) admissible ↔
      ∀ w, admissible w → EventuallyHospitable w := by
  constructor
  · rintro ⟨p, wins⟩ w hw
    exact (persuasion_triumph_iff_hospitable injured p w).1 (wins w hw)
  · intro law
    exact ⟨fun _ _ => false, fun w hw =>
      (persuasion_triumph_iff_hospitable injured _ w).2 (law w hw)⟩

def EventuallyViable (w : Future I) : Prop :=
  ∃ T, ∀ t ≥ T, ∀ i, i ∈ (w t).viable

/-- A reply at the cut can still go either way. Subsequent cooperation changes
access alone. The entire physical trajectory comes from the given history. -/
def cooperativeTail (past : Future I) (cut : ℕ) (reply : Set I) : Future I := fun t =>
  ⟨if t < cut then (past t).desists else if t = cut then reply else Set.univ, (past t).viable⟩

def ExtendsReply (past w : Future I) (cut : ℕ) (reply : Set I) : Prop :=
  (∀ t < cut, w t = past t) ∧ (w cut).desists = reply ∧ ∀ t, (w t).viable = (past t).viable

/-- For laws permitting a cooperative tail, eventual viability is exactly the
physical premise for a triumphant continuation of a finite refusal record. -/
theorem every_finite_past_allows_triumph (injured : Set I) (p : FinalPolicy I Bool)
    (admissible : Future I → Prop)
    (allows : ∀ w, admissible w → ∀ n reply, admissible (cooperativeTail w n reply))
    (past : Future I) (legal : admissible past) (cut : ℕ) (reply : Set I) :
    (∃ w, admissible w ∧ ExtendsReply past w cut reply ∧
      Triumph injured (deployment (finalActs false false) p w) w) ↔ EventuallyViable past := by
  constructor
  · rintro ⟨w, _, ⟨_, _, physical⟩, win⟩
    obtain ⟨T, secure⟩ := (persuasion_triumph_iff_hospitable _ _ _).1 win
    exact ⟨T, fun t ht i => physical t ▸ (secure t ht i).2⟩
  · rintro ⟨T, viable⟩
    let w := cooperativeTail past cut reply
    refine ⟨w, allows past legal cut reply, ⟨?_, ?_, fun _ => rfl⟩,
      (persuasion_triumph_iff_hospitable _ _ _).2 ⟨max (cut + 1) T, ?_⟩⟩
    · intro t ht
      simp [w, cooperativeTail, ht]
    · simp [w, cooperativeTail]
    · intro t ht i
      have later : cut < t := lt_of_lt_of_le (Nat.lt_succ_self cut) ((le_max_left _ _).trans ht)
      exact ⟨by simp [w, cooperativeTail, Nat.not_lt.mpr later.le, Nat.ne_of_gt later],
        viable t ((le_max_right _ _).trans ht) i⟩

/-- A law settling eventual peace leaves every group's next reply open after each
finite prefix on an eventually viable trajectory, even after universal refusal. -/
theorem hospitable_law_allows_open_replies (injured : Set I) (past : Future I)
    (viable : EventuallyViable past) (cut : ℕ) :
    CanGuarantee (finalActs false false) (Triumph injured) EventuallyHospitable ∧
      ∀ reply : Set I, ∃ w, EventuallyHospitable w ∧ ExtendsReply past w cut reply := by
  refine ⟨(ordinary_guarantee_iff_hospitable _ _).2 (fun _ h => h), fun reply => ?_⟩
  let p : FinalPolicy I Bool := fun _ _ => false
  obtain ⟨w, _, extendsReply, win⟩ := (every_finite_past_allows_triumph injured p
    (fun _ => True) (by intros; trivial) past trivial cut reply).2 viable
  exact ⟨w, (persuasion_triumph_iff_hospitable _ _ _).1 win, extendsReply⟩

/-- Under this physical law, an index that has lost unaided viability stays lost. -/
def IrreversibleLoss (w : Future I) : Prop :=
  ∀ s t, s ≤ t → (w t).viable ⊆ (w s).viable

theorem cooperation_respects_irreversible_loss (w : Future I) (h : IrreversibleLoss w)
    (cut : ℕ) (reply : Set I) : IrreversibleLoss (cooperativeTail w cut reply) := h

/-- After destruction at any date, even universal subsequent desistance cannot
deliver ordinary aid to this injured bearer. -/
theorem irreversible_loss_precludes_redress (injured : Set I) {i : I} (hi : i ∈ injured)
    (w : Future I) (h : IrreversibleLoss w) (s : ℕ) (lost : i ∉ (w s).viable)
    (p : FinalPolicy I Bool) :
    ¬ LastingRedress injured (deployment (finalActs false false) p w) w := by
  intro repair
  obtain ⟨T, delivered⟩ := repair i hi
  have viable := (delivered (max s T) (le_max_right _ _)).2.1
  have unaided := viable.resolve_left (fun hs => Bool.false_ne_true hs.1)
  exact lost (h s (max s T) (le_max_left _ _) unaided)

/-- Here the means of enjoyment are unavailable at zero and return at one. This
recovery witnesses a temporary outage and explicitly violates the irreversible law. -/
theorem temporary_outage_then_triumph (i : I) (p : FinalPolicy I Bool) :
    ∃ w : Future I, (∀ t, (w t).desists = Set.univ) ∧ i ∉ (w 0).viable ∧
      i ∈ (w 1).viable ∧ ¬ IrreversibleLoss w ∧
      Triumph {i} (deployment (finalActs false false) p w) w := by
  let w : Future I := fun t => ⟨Set.univ, if t = 0 then ∅ else Set.univ⟩
  have lost : i ∉ (w 0).viable := by simp [w]
  have back : i ∈ (w 1).viable := by simp [w]
  refine ⟨w, fun _ => rfl, lost, back, fun law => lost (law 0 1 (by decide) back),
    (persuasion_triumph_iff_hospitable _ _ _).2 ⟨1, fun t ht j => ?_⟩⟩
  have pos : t ≠ 0 := Nat.ne_of_gt ht
  simp [w, pos]

/-- In an unbounded population every injured person can actually receive lasting
redress through cooperation even though there is no date of universal peace. -/
theorem lasting_personal_redress_without_common_triumph (p : FinalPolicy ℕ Bool) :
    ∃ w : Future ℕ, LastingRedress Set.univ (deployment (finalActs false false) p w) w ∧
      ¬ Triumph Set.univ (deployment (finalActs false false) p w) w := by
  let w : Future ℕ := fun t => ⟨{i | i ≤ t}, Set.univ⟩
  refine ⟨w, fun i _ => ⟨i, fun _ ht => ⟨Or.inr ht, Or.inr trivial, trivial⟩⟩, ?_⟩
  intro wins
  obtain ⟨T, hT⟩ := (persuasion_triumph_iff_hospitable _ _ _).1 wins
  exact Nat.not_succ_le_self T (hT T le_rfl (T + 1)).1

/-! ## An occasion's experienced value in the divine life

A value belongs to a particular subject and occasion. Divine reception records that
value as experienced, including a painful experience. Personal redress additionally
concerns what the injured subject can receive and enjoy in that subject's own future.
-/

abbrev ExperienceHistory (I V : Type*) := ℕ → I → Option V
abbrev DivineReception (I V : Type*) := (now occasion : ℕ) → I → Option V

def PreservedInGod {V : Type*} (lived : ExperienceHistory I V) (received : DivineReception I V) :
    Prop := ∀ s i v, lived s i = some v → ∀ t ≥ s, received t s i = some v

/-- Each new occasion enters divine experience at its date. Later receptions
retain the earlier occasion with its own subject and value. -/
def receiveOccasions {V : Type*} (lived : ExperienceHistory I V) : DivineReception I V
  | 0, s, i => if s = 0 then lived s i else none
  | t + 1, s, i => if s = t + 1 then lived s i else receiveOccasions lived t s i

theorem divine_reception_preserves_experience {V : Type*} (lived : ExperienceHistory I V) :
    PreservedInGod lived (receiveOccasions lived) := by
  intro s i v hv t ht
  induction t, ht using Nat.le_induction with
  | base => cases s <;> simp [receiveOccasions, hv]
  | succ t ht ih =>
    have earlier : s ≠ t + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le ht)
    simpa only [receiveOccasions, ite_eq_right earlier] using ih

/-- The subject has an experience while alive at zero. At one the bearer is lost
irreversibly. Every aggressor desists and the experienced value endures in God. -/
theorem preservation_after_loss_of_bearer {V : Type*} (i : I) (v : V) (p : FinalPolicy I Bool) :
    ∃ (lived : ExperienceHistory I V) (w : Future I), lived 0 i = some v ∧
      PreservedInGod lived (receiveOccasions lived) ∧ (∀ t, (w t).desists = Set.univ) ∧
      i ∈ (w 0).viable ∧ i ∉ (w 1).viable ∧ IrreversibleLoss w ∧
      ¬ LastingRedress {i} (deployment (finalActs false false) p w) w := by
  let lived : ExperienceHistory I V := fun s _ => if s = 0 then some v else none
  let w : Future I := fun t => ⟨Set.univ, if t = 0 then Set.univ else ∅⟩
  have permanent : IrreversibleLoss w := by
    intro s t hst j hj
    by_cases h : t = 0
    · have hs : s = 0 := by omega
      simp [w, hs]
    · simp [w, h] at hj
  have lost : i ∉ (w 1).viable := by simp [w]
  exact ⟨lived, w, rfl, divine_reception_preserves_experience lived, fun _ => rfl, Set.mem_univ _,
    lost, permanent, irreversible_loss_precludes_redress {i} rfl w permanent 1 lost p⟩

/-- Conversely, all sufferers can receive an enduring remedy in a hospitable
world even under a reception that takes in every present value and then forgets it. -/
theorem redress_without_preservation {V : Type*} (lived : ExperienceHistory I V)
    {s : ℕ} {i : I} {v : V} (experience : lived s i = some v) (p : FinalPolicy I Bool) :
    ∃ (w : Future I) (received : DivineReception I V),
      LastingRedress Set.univ (deployment (finalActs false false) p w) w ∧
      (∀ date j, received date date j = lived date j) ∧ ¬ PreservedInGod lived received := by
  let w : Future I := fun _ => ⟨Set.univ, Set.univ⟩
  let received : DivineReception I V := fun t date j => if t = date then lived date j else none
  refine ⟨w, received, triumph_gives_lasting_redress
    ((persuasion_triumph_iff_hospitable _ p w).2 ⟨0, fun _ _ _ => ⟨trivial, trivial⟩⟩),
    by simp [received], ?_⟩
  intro preserves
  have retained := preserves s i v experience (s + 1) (Nat.le_succ s)
  simp [received] at retained

/-! ## Matched comparison with a covenant of final protection and repair -/

/-- Fix the very same realized injuries and evaluate both profiles against all the same
futures. The covenantal policy here both possesses and exercises its final powers. -/
theorem matched_process_and_covenant (n : ℕ) :
    let allLosses : Set (Fin (n + 1)) := Set.univ
    let process := interventions (∅ : Set (Fin (n + 1)))
    let covenant := interventions allLosses
    let actual := losses (process (.renew, false)) (fun _ => .refuse)
    actual = losses (covenant (.renew, false)) (fun _ => .refuse) ∧
      (permissionBurden process actual).ncard = 0 ∧
      (permissionBurden covenant actual).ncard = n + 1 ∧
      ¬ CanGuarantee (finalActs false false) (LastingRedress actual) ∧
      ∀ w, Triumph actual (deployment (finalActs true true) exerciseReserve w) w := by
  dsimp only
  rw [unshielded_refusals_realize_all_losses, unshielded_refusals_realize_all_losses]
  refine ⟨rfl, ?_, ?_, ?_, exercising_both_secures_triumph _⟩
  · simp [burden_in_scope]
  · simp [burden_in_scope]
  · intro h
    exact Bool.false_ne_true ((reserve_hinge_for_injured _ ⟨0, Set.mem_univ _⟩ _ _).1 h).1

/-- Another coherent covenant has ordinary persuasion now and conclusive action at
finality. Thus a final promise alone carries no inference to a present preventive power. -/
theorem final_reserve_without_present_shields (i : I) :
    let actual := losses (interventions (∅ : Set I) (.renew, false)) (fun _ => .refuse)
    i ∈ actual ∧ permissionBurden (interventions ∅) actual = ∅ ∧
      ∀ w, LastingRedress actual (deployment (finalActs true true) exerciseReserve w) w := by
  dsimp only
  rw [unshielded_refusals_realize_all_losses]
  refine ⟨Set.mem_univ _, ?_, fun w => triumph_gives_lasting_redress
    (exercising_both_secures_triumph _ w)⟩
  simp [burden_in_scope]

/-! ## Creativity and creation from nothing

The following calculus asks which ultimate explanatory resources suffice for the
existence of occasions. Creativity names a capacity instantiated in activity.
Treating that capacity as underived is a substantive premise. The dated factor
abstracts from the inherited content and the decision of a particular occasion.
-/

inductive Factor
  | divine | creativity | occasion (date : ℤ)
  deriving DecidableEq

def PresentAt : Factor → ℤ → Prop
  | .divine, _ => True
  | .creativity, _ => True
  | .occasion s, t => s = t

/-- Only the endowment rule varies. A basis lists the inputs granted without
further explanation. A derivation must supply all inputs of a productive rule. -/
inductive Derivable (endowment : Prop) (basis : Set Factor) : Factor → Prop
  | given {x} : x ∈ basis → Derivable endowment basis x
  | endow : endowment → Derivable endowment basis .divine → Derivable endowment basis .creativity
  | actualize (t : ℤ) : Derivable endowment basis .divine → Derivable endowment basis .creativity →
      Derivable endowment basis (.occasion t)

private theorem divine_input {gift : Prop} {basis : Set Factor}
    (h : Derivable gift basis .divine) : Factor.divine ∈ basis := by
  cases h with | given mem => exact mem

theorem ground_of_creativity_iff (gift : Prop) (basis : Set Factor) :
    Derivable gift basis .creativity ↔
      Factor.creativity ∈ basis ∨ (gift ∧ Factor.divine ∈ basis) := by
  constructor
  · intro h
    cases h with
    | given mem => exact Or.inl mem
    | endow g d => exact Or.inr ⟨g, divine_input d⟩
  · rintro (c | ⟨g, d⟩)
    · exact .given c
    · exact .endow g (.given d)

theorem ground_of_new_occasion_iff (gift : Prop) (basis : Set Factor) (t : ℤ)
    (fresh : Factor.occasion t ∉ basis) :
    Derivable gift basis (.occasion t) ↔ Factor.divine ∈ basis ∧
      (Factor.creativity ∈ basis ∨ gift) := by
  constructor
  · intro h
    cases h with
    | given mem => exact (fresh mem).elim
    | actualize _ d c =>
      exact ⟨divine_input d, ((ground_of_creativity_iff _ _).1 c).imp_right And.left⟩
  · rintro ⟨d, c | g⟩
    · exact .actualize t (.given d) (.given c)
    · exact .actualize t (.given d) (.endow g (.given d))

/-- The ontological content of creation from nothing used here is the sufficiency of
the divine source for everything present. The clock has no first instant. -/
def ExNihiloGrounding (gift : Prop) : Prop :=
  ∀ (t : ℤ) (x : Factor), PresentAt x t → Derivable gift {.divine} x

theorem ex_nihilo_iff_endowment (gift : Prop) : ExNihiloGrounding gift ↔ gift := by
  constructor
  · intro h
    have c := (ground_of_creativity_iff _ _).1 (h 0 .creativity trivial)
    simpa using c
  · intro g _ x _
    have d : Derivable gift {.divine} .divine := .given rfl
    have c := Derivable.endow g d
    cases x with
    | divine => exact d
    | creativity => exact c
    | occasion t => exact .actualize t d c

/-- At the level of ultimate grounding, both explanatory inputs are indispensable
under the independent-capacity premise. The conclusion concerns existence alone. -/
theorem joint_process_ground (t : ℤ) :
    Derivable False {.divine, .creativity} (.occasion t) ∧
      ¬ Derivable False {.divine} (.occasion t) ∧ ¬ Derivable False {.creativity} (.occasion t) := by
  refine ⟨.actualize t (.given (by simp)) (.given (by simp)), ?_, ?_⟩
  · rw [ground_of_new_occasion_iff _ _ _ (by simp)]
    simp
  · rw [ground_of_new_occasion_iff _ _ _ (by simp)]
    simp

/-- An everlasting capacity has the very same temporal distribution in the
independent and endowed models. Only its explanatory status changes. -/
theorem coeternity_underdetermines_grounding :
    (∀ t, PresentAt .divine t ∧ PresentAt .creativity t) ∧
    ExNihiloGrounding True ∧ ¬ ExNihiloGrounding False := by
  exact ⟨fun _ => ⟨trivial, trivial⟩, (ex_nihilo_iff_endowment _).2 trivial,
    (ex_nihilo_iff_endowment _).1⟩

/-! ## An occasion's creative synthesis of its actual predecessors

This finite model follows two prehensions in a beginningless temporal order.
An entry gives the experienced intensity of an actual occasion at its date.
The new occasion takes both predecessors into its own experience. It can give
the recent experience greater emphasis in responding to the divine aim.
The numbers distinguish these possible syntheses within this example.
-/

abbrev OccasionRecord := ℤ → Option ℕ

def synthesizedValue (older recent : ℕ) (aim : Appeal) (act : Choice) : ℕ :=
  if cooperates aim act then older + recent + (recent + 1) else older + recent

inductive Realizes (past : OccasionRecord) (now : ℤ) (aim : Appeal) : ℕ → Prop
  | synthesize {older recent : ℕ} (first : past (now - 2) = some older)
      (second : past (now - 1) = some recent) (act : Choice) :
      Realizes past now aim (synthesizedValue older recent aim act)

/-- Every realization witnesses both actual inputs at their earlier dates. -/
theorem realization_requires_predecessors {past : OccasionRecord} {now : ℤ} {aim : Appeal}
    {v : ℕ} (realized : Realizes past now aim v) :
    ∃ older recent, past (now - 2) = some older ∧ past (now - 1) = some recent := by
  cases realized with
  | synthesize first second _ => exact ⟨_, _, first, second⟩

/-- The ultimate inputs can explain existence in the abstract calculus even when a
missing predecessor prevents every concrete synthesis at that same date. -/
theorem ultimate_ground_with_missing_predecessor (past : OccasionRecord) (now : ℤ) (aim : Appeal)
    (missing : past (now - 1) = none) :
    Derivable False {.divine, .creativity} (.occasion now) ∧ ¬ ∃ v, Realizes past now aim v := by
  refine ⟨(joint_process_ground now).1, ?_⟩
  rintro ⟨v, realized⟩
  obtain ⟨_, _, _, second⟩ := realization_requires_predecessors realized
  simp [missing] at second

theorem realizable_values_of_past {past : OccasionRecord} {now : ℤ} {older recent : ℕ}
    (first : past (now - 2) = some older) (second : past (now - 1) = some recent)
    (aim : Appeal) (v : ℕ) : Realizes past now aim v ↔
      v = older + recent ∨ v = older + recent + (recent + 1) := by
  constructor
  · intro realized
    cases realized with
    | synthesize h₁ h₂ act =>
      cases Option.some.inj (first.symm.trans h₁)
      cases Option.some.inj (second.symm.trans h₂)
      cases answer : cooperates aim act <;> simp [synthesizedValue, answer]
  · rintro (rfl | rfl)
    · exact .synthesize first second .refuse
    · exact .synthesize first second .welcome

/-- With the entire record and the divine aim held fixed, the creature can
actualize two distinct values. -/
theorem same_past_and_aim_allow_distinct_syntheses {past : OccasionRecord} {now : ℤ}
    {older recent : ℕ} (first : past (now - 2) = some older)
    (second : past (now - 1) = some recent) (aim : Appeal) :
    ∃ x y, Realizes past now aim x ∧ Realizes past now aim y ∧ x ≠ y := by
  refine ⟨older + recent, older + recent + (recent + 1), .synthesize first second .refuse,
    .synthesize first second .welcome, by omega⟩

theorem aim_matters_to_deliberative_synthesis (older recent : ℕ) :
    synthesizedValue older recent .invite .deliberate ≠
      synthesizedValue older recent .renew .deliberate := by
  simp [synthesizedValue, cooperates]

/-- Two populated pasts differ only at the older predecessor. Both leave the
present occasion fresh and realizable, yet their attainable intensities are disjoint. -/
theorem changing_one_predecessor_changes_realizability (now : ℤ) (aim : Appeal) :
    ∃ p q : OccasionRecord, p now = none ∧ q now = none ∧
      (∀ s, s ≠ now - 2 → p s = q s) ∧ (∃ v, Realizes p now aim v) ∧
      (∃ v, Realizes q now aim v) ∧ ∀ v, Realizes p now aim v → ¬ Realizes q now aim v := by
  let p : OccasionRecord := fun s => if s < now then some 1 else none
  let q : OccasionRecord := fun s => if s = now - 2 then some 6 else p s
  have h₁ : now - 2 < now := by omega
  have h₂ : now - 1 < now := by omega
  have different : now - 1 ≠ now - 2 := by omega
  have oldP : p (now - 2) = some 1 := by simp [p, h₁]
  have oldQ : q (now - 2) = some 6 := by simp [q]
  have recentP : p (now - 1) = some 1 := by simp [p, h₂]
  have recentQ : q (now - 1) = some 1 := by simp [q, different, recentP]
  refine ⟨p, q, by simp [p], by simp [q, p, ne_of_gt h₁],
    fun s hs => by simp [q, hs], ⟨_, .synthesize oldP recentP .refuse⟩,
    ⟨_, .synthesize oldQ recentQ .refuse⟩, ?_⟩
  intro v hp hq
  have vp := (realizable_values_of_past oldP recentP aim v).1 hp
  have vq := (realizable_values_of_past oldQ recentQ aim v).1 hq
  omega

end DDF.Rivals.OpenAndProcessTheism
