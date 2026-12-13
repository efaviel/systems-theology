import DDF.Reality.TimeCausationAndPersistence
import DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
import DDF.Extensions.HistoricalTestimonyAndChainOfWitness
import DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting

/-!
# Q14. Who spoke at Endor?

In 1 Samuel 28:3-20, how could Saul possibly have known that the figure was
Samuel? The narrator identifies Samuel. Saul has the woman's report. If a
spiritual being could reproduce appearance, memory, personality, speech and
knowledge, what would remain impossible to impersonate? Could a witness test
identity through continuity, a private challenge, or a relational or causal
credential?

## Reading the scene

My best reading is that Samuel spoke and Saul recognized him. The narrator
names Samuel when the woman sees him (v. 12), before Saul's recognition
(v. 14), then attributes the speech and its effect to Samuel (vv. 15-16, 20).
An impersonation reading needs an additional reason to take those narrative
attributions as descriptions of appearances. The hypothetical rival below
tests Saul's evidence. Its logical possibility gives no evidence it occurred.

Saul himself has just supplied the name (v. 11). The woman cries out and
identifies her disguised visitor. That is a recognition of *Saul*. He in
turn asks what she sees and what the figure looks like. Her account of an
old man wrapped in a robe is enough for him to bow. No direct inspection by
Saul is reported there. The robe has particular force for this man. It was
Saul who seized Samuel's robe when it tore, and Samuel who told him what
would be torn away (15:27-28). The judgment at Endor returns to that very
loss and to Amalek (28:17-18). Nothing says she saw a tear in this robe.
The remembered relation explains why a sparse cue could matter so much
without turning the cue into an exclusive mark.

The rebuke and prediction follow the recognition. The defeat and deaths in
31:1-6 can corroborate the message for a later reader. Saul cannot use the
outcome of his own death as a check before bowing. The text can report true
recognition without describing an infallible identification procedure.
The same prophet can pronounce the judgment Saul has already resisted even
as Saul fails to get the guidance he wants (28:6, 15-19). The condemnation
of his consultation in 1 Chronicles 10:13-14 stands with that reading. It
does not settle how the appearance came about or confer power over Samuel
on the woman.

## What the models decide

* What a second subject cannot acquire by mimicry is *having been the one*
  who addressed Saul before. DDF models this as attribution to a bearer
  through time. A record of that encounter, the witness's access to it and
  her words can all travel independently of the bearer. We run any such
  state machine on two DDF lineages. Only one inherits the earlier episode,
  even when every adaptive probe agrees. This uses a specific persistence
  model. It supplies no theory of how a human survives death.
* In the binary testimony model a positive report can exclude a less likely
  rival only if that rival had zero source probability for the cue, the
  whole reporting chain never creates that positive from a negative, and
  the chain retains positive contrast. These are shared conditional laws
  for a specified cue, with no numerical estimates for this woman.
* Reproducing one performance is weaker than matching all possible replies.
  Yet even if each rival fails some private question, one interview may
  still be impossible. For a specified deterministic target, a successful
  finite adaptive interview exists exactly when a single sequence of
  questions separates its successive replies from every rival. Two rivals
  suffice to break the inference from individual tests. A first question
  can change what is subsequently available. We also exhibit the gain from
  being able to start over.
* A private memory can be copied under the proposed hypothesis. A fresh
  challenge whose answer depends on an independently controlled source
  can do better. In a ranked graph with fixed local rules away from that
  source, a changed answer entails a causal route. Conversely, one local
  signal propagation rule realizes all reachable endpoints. Adding just
  one relay lets a different bearer answer the live challenge too. A
  successful guess on a single trial is weaker still than observing the
  controlled dependence used here. Among equally likely private keys a
  guesser can succeed on exactly one key per distinct leaked value at best.
  Even a quantum token can be passed on
  intact without making a second copy. No premise identifies souls with
  quantum states.

An independently trusted divine identification of the particular speaker
could warrant belief for its recipient. Accepting the narrator's testimony
gives the reader such an identification on a theological reading. The
passage gives Saul no separately described attestation of this kind. The
remaining question is which sources a rival can actually access, including
the witness's reporting channel. To test a proposed credential, specify
that access, vary the private input after any copy was made, allow relays,
and ask whether a different presenter can still produce the observed
dependence. Extending the model to noisy replies would require conditional
laws for guessing, leakage and repeated challenges.

## Primary texts checked in Hebrew and English

* https://mechon-mamre.org/p/pt/pt08a28.htm
* https://mechon-mamre.org/p/pt/pt08a15.htm
* https://mechon-mamre.org/p/pt/pt08a31.htm
* https://mechon-mamre.org/p/pt/pt25a10.htm

For the physical distinction between sending one system and producing two
outputs, see Barnum et al., https://arxiv.org/abs/quant-ph/9511010 .
The narrower linear copying obstruction used below is DDF's own proof.
-/

namespace DDF.Explorations.Q14

open DDF.Reality.TimeCausationAndPersistence
open DDF.MindAndLanguage.ConsciousnessQualiaAndIntentionality
open DDF.Extensions.HistoricalTestimonyAndChainOfWitness
open DDF.Foundations.CausalGraphsAndProvenance

/-! ## One history can be related by two speakers -/

section Encounter

variable {I S Record Seen Report Speech : Type}

/-- A record can expose only part of the episode, and a report only part of
what was seen. Speech is retained separately for a later conversation. -/
structure Encounter (I S Record Seen Report Speech : Type) where
  start : S
  respond : S → I → S
  imprint : S → Record
  access : Record → Seen
  tell : Seen → Report
  speak : S → Speech

variable (e : Encounter I S Record Seen Report Speech)

def Encounter.publicMachine : Machine I S Speech Report where
  initial := e.start
  step := e.respond
  act := e.speak
  monitor s := e.tell (e.access (e.imprint s))

/-- A copied process can be run by a second subject. This construction
assumes access to its initial information and its entire response law. -/
def Encounter.presented (who : RenewalStage) :
    Machine I (RenewalStage × S) Speech Report where
  initial := (who, e.start)
  step x i := (x.1.next, e.respond x.2 i)
  act x := e.speak x.2
  monitor x := e.tell (e.access (e.imprint x.2))

theorem Encounter.projection (who : RenewalStage) :
    (e.presented who).profile = e.publicMachine.profile :=
  profile_eq_of_projection _ _ Prod.snd rfl (fun _ _ => rfl) (fun _ => rfl)

def earlier : RenewalStage := ⟨false, 0⟩

def later (line : Bool) (n : ℕ) : RenewalStage := ⟨line, n + 1⟩

theorem earlier_belongs_iff (b : Bool) (n : ℕ) :
    AttributableAt earlier (later b n) ↔ b = false := by
  constructor
  · exact fun h => ((RenewalStage.lineage_iff_stock _ _).mp h.2).symm
  · rintro rfl
    exact ⟨Nat.zero_le _, (RenewalStage.lineage_iff_stock _ _).mpr rfl⟩

theorem same_interview_different_past (n : ℕ) :
    AttributableAt earlier (later false n) ∧
    ¬ AttributableAt earlier (later true n) ∧
    ∀ p, Probe.run (e.presented (later false n)).profile [] p =
      Probe.run (e.presented (later true n)).profile [] p := by
  refine ⟨(earlier_belongs_iff ..).mpr rfl, fun h => Bool.noConfusion
    ((earlier_belongs_iff ..).mp h), (Probe.indistinguishable_iff ..).mpr ?_⟩
  rw [e.projection, e.projection]

end Encounter

/-! ## How much can one affirmative report establish? -/

/-- The source cue is more probable for the target. An affirmative report
is possible for the target and impossible for the rival exactly in this case.
Zero probability is interpreted as exclusion in the binary support model. -/
theorem conclusive_report_iff (links : List Channel) (p q : unitInterval)
    (ordered : q.val < p.val) :
    0 < (transmitChain links p).val ∧ (transmitChain links q).val = 0 ↔
      q.val = 0 ∧ (transmitChain links 0).val = 0 ∧
        0 < (links.map Channel.slope).prod := by
  have diff := chain_contrast links p q
  have base := chain_contrast links q 0
  rw [show (0 : unitInterval).val = 0 from rfl, sub_zero] at base
  constructor
  · rintro ⟨positive, excluded⟩
    rw [excluded, sub_zero] at diff
    have rise := pos_of_mul_pos_left (diff ▸ positive :
      0 < (links.map Channel.slope).prod * (p.val - q.val)) (sub_pos.mpr ordered).le
    rw [excluded] at base
    have floor : (transmitChain links 0).val = 0 := by
      apply le_antisymm _ (transmitChain links 0).property.1
      exact sub_nonneg.mp (base.symm ▸ mul_nonneg rise.le q.property.1)
    rw [floor, sub_self] at base
    exact ⟨(mul_eq_zero.mp base.symm).resolve_left rise.ne', floor, rise⟩
  · rintro ⟨absent, floor, rise⟩
    rw [floor, sub_zero, absent, mul_zero] at base
    rw [base, sub_zero] at diff
    exact ⟨diff.symm ▸ mul_pos rise (sub_pos.mpr ordered), base⟩

/-! ## One encounter, with access to the entire sequence of replies -/

section Interview

variable {I V R : Type}

/-- The first observation is free. Subsequent questions can depend on
previous answers, and we grant the questioner a perfect record of them. -/
def transcript (f : List I → V) (h : List I) : Probe I V → List V
  | .read => [f h]
  | .ask i k => f h :: transcript f (h ++ [i]) (k (f (h ++ [i])))

def questions (f : List I → V) (h : List I) : Probe I V → List I
  | .read => []
  | .ask i k => i :: questions f (h ++ [i]) (k (f (h ++ [i])))

def AgreeAlong (f g : List I → V) (h : List I) : List I → Prop
  | [] => f h = g h
  | i :: rest => f h = g h ∧ AgreeAlong f g (h ++ [i]) rest

theorem transcript_head (f : List I → V) (h : List I) (p : Probe I V) :
    (transcript f h p).head? = some (f h) := by cases p <;> rfl

theorem AgreeAlong.now {f g : List I → V} {h script : List I}
    (agree : AgreeAlong f g h script) : f h = g h := by
  cases script with
  | nil => exact agree
  | cons _ _ => exact agree.1

theorem transcript_eq_iff (f g : List I → V) (h : List I) (p : Probe I V) :
    transcript f h p = transcript g h p ↔ AgreeAlong f g h (questions f h p) := by
  induction p generalizing h with
  | read => simp [transcript, questions, AgreeAlong]
  | ask i k ih =>
    simp only [transcript, questions, AgreeAlong, List.cons.injEq]
    constructor
    · rintro ⟨now, rest⟩
      have eq := congrArg List.head? rest
      rw [transcript_head, transcript_head, Option.some.injEq] at eq
      rw [← eq] at rest
      exact ⟨now, (ih _ _).mp rest⟩
    · rintro ⟨now, rest⟩
      rw [← rest.now]
      exact ⟨now, (ih _ _).mpr rest⟩

theorem questions_script (f : List I → V) (h script : List I) :
    questions f h (Probe.script script) = script := by
  induction script generalizing h with
  | nil => rfl
  | cons i tail ih => simp only [Probe.script, questions, ih]

/-- Exact recognition of one fixed target against an arbitrary family.
An adaptive interview has a unique branch while the target's replies match.
Every rival has to leave that same branch somewhere. -/
theorem one_interview_iff (f : List I → V) (rival : R → List I → V) :
    (∃ p : Probe I V, ∀ r, transcript f [] p ≠ transcript (rival r) [] p) ↔
    ∃ script : List I, ∀ r, ¬ AgreeAlong f (rival r) [] script := by
  constructor
  · rintro ⟨p, wins⟩
    exact ⟨questions f [] p, fun r eq => wins r ((transcript_eq_iff ..).mpr eq)⟩
  · rintro ⟨script, wins⟩
    refine ⟨Probe.script script, fun r eq => wins r ?_⟩
    simpa only [questions_script] using (transcript_eq_iff ..).mp eq

/-- The first question opens one of two mutually exclusive lines of
inquiry. Subsequent questions cannot undo the choice in this session. -/
def firstOnly (r : Bool) (h : List Bool) : Bool := decide (h.head? = some r)

def quiet (_ : List Bool) : Bool := false

theorem locked_branch (i r : Bool) (ne : i ≠ r) (past rest : List Bool) :
    AgreeAlong quiet (firstOnly r) (i :: past) rest := by
  induction rest generalizing past with
  | nil => simp [AgreeAlong, quiet, firstOnly, ne]
  | cons q qs ih =>
    exact ⟨by simp [quiet, firstOnly, ne], ih (past ++ [q])⟩

theorem each_rival_testable_but_no_single_interview :
    (∀ r, ∃ p : Probe Bool Bool, Probe.run quiet [] p ≠ Probe.run (firstOnly r) [] p) ∧
    ¬ ∃ p : Probe Bool Bool, ∀ r, transcript quiet [] p ≠ transcript (firstOnly r) [] p := by
  constructor
  · intro r
    exact ⟨Probe.script [r], by simp [Probe.run_script, quiet, firstOnly]⟩
  · rw [one_interview_iff]
    rintro ⟨_ | ⟨i, rest⟩, wins⟩
    · exact wins false rfl
    · exact wins (!i) ⟨rfl, locked_branch i (!i) (by cases i <;> decide) [] rest⟩

/-- With a genuine reset between tests and a finite rival class, the
individual DDF discrimination criterion becomes sufficient. -/
theorem reset_battery_iff [Fintype R] (f : List I → V) (rival : R → List I → V) :
    (∃ scripts : Finset (List I), ∀ r, ∃ s ∈ scripts,
      Probe.run f [] (Probe.script s) ≠ Probe.run (rival r) [] (Probe.script s)) ↔
    ∀ r, f ≠ rival r := by
  classical
  constructor
  · rintro ⟨tests, wins⟩ r eq
    obtain ⟨s, _, diff⟩ := wins r
    exact diff (by rw [eq])
  · intro different
    have sep (r : R) : ∃ s, f s ≠ rival r s := by
      by_contra! h
      exact different r (funext h)
    choose script hit using sep
    refine ⟨Finset.univ.image script, fun r =>
      ⟨script r, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    simpa only [Probe.run_script, List.nil_append] using hit r

end Interview

/-! ## How private is a private question? -/

section Guesses

variable {Key View : Type} [Fintype Key] [DecidableEq Key] [DecidableEq View]

/-- The key is the expected private answer. The rival sees only a function
of it. A fixed response rule is chosen before the key is selected. -/
def hits (leak : Key → View) (guess : View → Key) : Finset Key :=
  Finset.univ.filter fun k => guess (leak k) = k

/-- Count actual successes. For a uniform draw, division by the number
of keys gives the optimal success probability. Full access permits perfect
reproduction. A constant leak allows one correct key. -/
theorem sharp_guess_count [Nonempty Key] (leak : Key → View) :
    (∀ guess, (hits leak guess).card ≤ (Finset.univ.image leak).card) ∧
    ∃ guess, (hits leak guess).card = (Finset.univ.image leak).card := by
  have bound (guess : View → Key) :
      (hits leak guess).card ≤ (Finset.univ.image leak).card := by
    refine Finset.card_le_card_of_injOn leak
      (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)) ?_
    intro a ha b hb same
    exact (Finset.mem_filter.mp ha).2.symm.trans
      ((congrArg guess same).trans (Finset.mem_filter.mp hb).2)
  have chooseKey (v : View) : ∃ k : Key, v ∈ Finset.univ.image leak → leak k = v := by
    by_cases h : v ∈ Finset.univ.image leak
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact ⟨k, fun _ => hk⟩
    · exact ⟨Classical.arbitrary Key, fun contained => False.elim (h contained)⟩
  choose pick right using chooseKey
  refine ⟨bound, pick, le_antisymm (bound pick) ?_⟩
  refine Finset.card_le_card_of_injOn pick ?_ ?_
  · intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg pick (right v hv)⟩
  · intro v hv w hw eq
    exact (right v hv).symm.trans ((congrArg leak eq).trans (right w hw))

end Guesses

/-! ## A fresh signal can show provenance. Who can relay it? -/

section Signals

variable {V : Type} (G : RankedDAG V)

/-- Compare two interventions on the same graph. Every other local rule
is held fixed. Values are propositions representing binary signals. -/
def CanSignal (root out : V) : Prop :=
  ∃ f g : ∀ v, G.Rule Prop v, (∀ v, v ≠ root → f v = g v) ∧
    G.evaluate f out ≠ G.evaluate g out

/-- Send a bit at the source. Every node also forwards any input that
is on. No node gets to inspect the graph's transitive closure. -/
def pulse (root : V) (bit : Prop) (v : V) : G.Rule Prop v :=
  fun incoming => (v = root ∧ bit) ∨ ∃ p, incoming p

theorem pulse_iff (root out : V) (bit : Prop) :
    G.evaluate (pulse G root bit) out ↔ bit ∧ G.Reach root out := by
  constructor
  · induction out using G.wellFounded.induction with
    | h v ih =>
      rw [RankedDAG.evaluate]
      rintro (⟨rfl, on⟩ | ⟨p, received⟩)
      · exact ⟨on, .refl⟩
      · obtain ⟨on, path⟩ := ih p.val p.property received
        exact ⟨on, path.tail p.property⟩
  · rintro ⟨on, path⟩
    induction path with
    | refl =>
      rw [RankedDAG.evaluate]
      exact Or.inl ⟨rfl, on⟩
    | tail _ edge ih =>
      rw [RankedDAG.evaluate]
      exact Or.inr ⟨⟨_, edge⟩, ih⟩

/-- DDF bounds the effect of an intervention by its causal future. The
converse here is existential over local rules, even on an infinite graph. -/
theorem signal_iff_reach (root out : V) : CanSignal G root out ↔ G.Reach root out := by
  constructor
  · rintro ⟨f, g, fixed, changed⟩
    exact G.blastRadius_sound f g root fixed out changed
  · intro path
    refine ⟨pulse G root True, pulse G root False, ?_, ?_⟩
    · intro v ne
      funext incoming
      simp [pulse, ne]
    · intro eq
      have on := (pulse_iff G root out True).mpr ⟨trivial, path⟩
      exact ((pulse_iff G root out False).mp (eq ▸ on)).1

end Signals

/-- The two lineages keep their own records. One optional extra wire
forwards the private input to the other speaker. Information flow is
specified separately from the identity relation on RenewalStage. -/
def traffic (relay : Bool) : RankedDAG RenewalStage where
  edges s t := s.next = t ∨ (relay = true ∧ s = earlier ∧ t = later true 0)
  rank := RenewalStage.tick
  rank_lt := by
    rintro s t (rfl | ⟨_, rfl, rfl⟩)
    · exact Nat.lt_succ_self _
    · exact Nat.zero_lt_one

theorem signal_in_two_lines (relay b : Bool) (n : ℕ) :
    CanSignal (traffic relay) earlier (later b n) ↔ b = false ∨ relay = true := by
  rw [signal_iff_reach]
  constructor
  · intro path
    have closed : ForwardClosed (traffic relay).edges
        (fun s => s.stock = false ∨ relay = true) := by
      intro x y inside edge
      rcases edge with rfl | bridge
      · exact inside
      · exact Or.inr bridge.1
    exact closed.mem_of_path (Or.inl rfl) path
  · intro allowed
    induction n with
    | zero =>
      apply Relation.ReflTransGen.single
      rcases allowed with rfl | on
      · exact Or.inl rfl
      · cases b with
        | false => exact Or.inl rfl
        | true => exact Or.inr ⟨on, rfl, rfl⟩
    | succ n ih => exact ih.tail (Or.inl rfl)

/-- One fixed mechanism delivers *every* bit to each reachable presenter.
Even unpredictability and a live answer fail if that signal can cross. -/
theorem live_reply_iff (relay b : Bool) (n : ℕ) :
    (∀ bit : Prop, (traffic relay).evaluate (pulse (traffic relay) earlier bit)
      (later b n) ↔ bit) ↔ AttributableAt earlier (later b n) ∨ relay = true := by
  rw [earlier_belongs_iff, ← signal_in_two_lines relay b n, signal_iff_reach]
  constructor
  · intro delivered
    exact ((pulse_iff ..).mp ((delivered True).mpr trivial)).2
  · intro path bit
    rw [pulse_iff]
    exact ⟨And.left, fun on => ⟨on, path⟩⟩

theorem credential_iff_no_relay (relay : Bool) (n : ℕ) :
    (∀ b, (∀ bit : Prop, (traffic relay).evaluate (pulse (traffic relay) earlier bit)
      (later b n) ↔ bit) ↔ AttributableAt earlier (later b n)) ↔ relay = false := by
  simp only [live_reply_iff, earlier_belongs_iff]
  constructor
  · intro h
    cases hr : relay with
    | false => rfl
    | true => exact Bool.noConfusion ((h true).mp (Or.inr hr))
  · rintro rfl b
    simp

/-! ## A physical check on the proposed escape through no-cloning -/

namespace Token

open DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
open scoped InnerProductSpace

noncomputable section

abbrev Pair := Ket (Fin 2 × Fin 2)

/-- Exchange the two registers. -/
def exchange : Pair →ₗ[ℂ] Pair where
  toFun x := WithLp.toLp 2 fun ij => x ij.swap
  map_add' := by intros; ext i; rfl
  map_smul' := by intros; ext i; rfl

/-- The same reversible, inner-product-preserving operation transfers every
unknown input. A universal linear operation preserving the original while
also delivering an exact second vector is impossible. -/
theorem transfer_without_cloning (blank : Qubit) :
    Function.Involutive exchange ∧
    (∀ x y, ⟪exchange x, exchange y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
    (∀ ψ, exchange (tensor ψ blank) = tensor blank ψ) ∧
    ¬ ∃ L : Pair →ₗ[ℂ] Pair, ∀ ψ : Qubit, ‖ψ‖ = 1 →
      L (tensor ψ blank) = tensor ψ ψ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    ext ⟨i, j⟩
    rfl
  · intro x y
    simp only [PiLp.inner_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rfl
  · intro ψ
    ext ⟨i, j⟩
    exact mul_comm (ψ j) (blank i)
  · rintro ⟨L, copies⟩
    exact no_universal_linear_cloner blank
      ⟨L, copies ketZero (six_unit 0), copies ketOne (six_unit 1), copies ketPlus (six_unit 2)⟩

end

end Token

#print axioms same_interview_different_past
#print axioms conclusive_report_iff
#print axioms one_interview_iff
#print axioms each_rival_testable_but_no_single_interview
#print axioms reset_battery_iff
#print axioms sharp_guess_count
#print axioms signal_iff_reach
#print axioms credential_iff_no_relay
#print axioms Token.transfer_without_cloning

end DDF.Explorations.Q14
