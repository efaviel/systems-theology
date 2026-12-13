import Mathlib.Logic.Encodable.Basic

/-!
# Deterministic asynchronous binary consensus

An envelope is identified by its sender and its position in that sender's send
log. The buffer consists of sent envelopes absent from the receiver's delivery
ledger. Only the payload is visible to the protocol. The logs distinguish
identical copies without imposing FIFO delivery. A null receive is always legal.
-/

namespace DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility

variable {n : ℕ} {S M : Type*}

abbrev Address (n : ℕ) := Fin n × ℕ
abbrev Event (n : ℕ) (M : Type*) := Fin n × Option (Address n × M)

structure Response (n : ℕ) (S M : Type*) where
  state : S
  proposal : Option Bool
  sends : List (Fin n × M)

structure Protocol (n : ℕ) (S M : Type*) where
  start : Fin n → Bool → S
  act : Fin n → S → Option M → Response n S M

structure Frame (n : ℕ) (S M : Type*) where
  state : S
  vote : Option Bool
  sent : List (Fin n × M)
  received : Set (Option (Address n × M))

abbrev Config (n : ℕ) (S M : Type*) := Fin n → Frame n S M

variable (P : Protocol n S M)

def initial (x : Fin n → Bool) : Config n S M :=
  fun p => ⟨P.start p (x p), none, [], ∅⟩

def Enabled (C : Config n S M) (e : Event n M) : Prop :=
  match e.2 with
  | none => True
  | some ((s, i), m) =>
    (C s).sent[i]? = some (e.1, m) ∧ e.2 ∉ (C e.1).received

def step (C : Config n S M) (e : Event n M) : Config n S M :=
  let old := C e.1
  let r := P.act e.1 old.state (e.2.map Prod.snd)
  Function.update C e.1
    ⟨r.state, old.vote.or r.proposal, old.sent ++ r.sends, insert e.2 old.received⟩

theorem disjoint_steps_commute (C : Config n S M) (e f : Event n M) (h : e.1 ≠ f.1) :
    step P (step P C e) f = step P (step P C f) e := by
  unfold step
  simp only [Function.update_of_ne h, Function.update_of_ne h.symm]
  apply Function.update_comm
  exact h

private theorem sent_persists {C : Config n S M} {s : Fin n} {i : ℕ} {packet : Fin n × M}
    (h : (C s).sent[i]? = some packet) (f : Event n M) :
    (step P C f s).sent[i]? = some packet := by
  by_cases hs : s = f.1
  · subst s
    simp only [step, Function.update_self]
    rw [List.getElem?_append_left]
    · exact h
    · exact (List.getElem?_eq_some_iff.mp h).1
  · simpa [step, Function.update_of_ne hs] using h

private theorem enabled_persists {C : Config n S M} {e f : Event n M}
    (he : Enabled C e) (hne : f ≠ e) : Enabled (step P C f) e := by
  obtain ⟨p, _ | ⟨⟨s, i⟩, m⟩⟩ := e
  · trivial
  obtain ⟨q, input⟩ := f
  obtain ⟨hs, hu⟩ := he
  refine ⟨sent_persists P hs _, ?_⟩
  by_cases hp : p = q
  · subst q
    simpa [step, eq_comm, Set.mem_insert_iff] using
      And.intro (show some ((s, i), m) ≠ input from fun h => hne (by simp [h])) hu
  · simpa [step, Function.update_of_ne hp] using hu

/-- A legal finite schedule, in chronological order. -/
inductive Exec : Config n S M → List (Event n M) → Config n S M → Prop
  | nil (C) : Exec C [] C
  | cons {C D e l} : Enabled C e → Exec (step P C e) l D → Exec C (e :: l) D

def Reach (C D : Config n S M) := ∃ l, Exec P C l D
def Accessible (C : Config n S M) := ∃ x, Reach P (initial P x) C

private theorem Exec.append {C D F : Config n S M} {l k}
    (a : Exec P C l D) (b : Exec P D k F) : Exec P C (l ++ k) F := by
  induction a with
  | nil => exact b
  | cons he _ ih => exact .cons he (ih b)

private theorem one {C : Config n S M} {e} (he : Enabled C e) :
    Exec P C [e] (step P C e) := .cons he (.nil _)

private theorem Accessible.after {C D : Config n S M} {l}
    (a : Accessible P C) (h : Exec P C l D) : Accessible P D := by
  obtain ⟨x, k, hk⟩ := a
  exact ⟨x, _, hk.append P h⟩

private theorem initial_accessible (x : Fin n → Bool) : Accessible P (initial P x) :=
  ⟨x, [], .nil _⟩

def Decided (C : Config n S M) (b : Bool) := ∃ p, (C p).vote = some b

private theorem decision_step {C : Config n S M} {b} (h : Decided C b) (e : Event n M) :
    Decided (step P C e) b := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  by_cases he : q = e.1
  · subst q
    simp [step, hq]
  · simpa [step, Function.update_of_ne he] using hq

private theorem decision_exec {C D : Config n S M} {b l} (h : Exec P C l D) :
    Decided C b → Decided D b := by
  induction h with
  | nil => exact id
  | cons _ _ ih => exact fun hd => ih (decision_step P hd _)

def CanDecide (C : Config n S M) (b : Bool) :=
  ∃ l D, Exec P C l D ∧ Decided D b

def Bivalent (C : Config n S M) := CanDecide P C false ∧ CanDecide P C true

def Univalent (C : Config n S M) (b : Bool) :=
  CanDecide P C b ∧ ∀ v, CanDecide P C v → v = b

def Agreement := ∀ C, Accessible P C → ∀ b v, Decided C b → Decided C v → b = v

def NontrivialDecisions := ∀ b, ∃ x, CanDecide P (initial P x) b

/-- Unanimous inputs constrain every reachable decision. -/
def Validity := ∀ b C, Reach P (initial P fun _ => b) C → ∀ v, Decided C v → v = b

private theorem can_now {C : Config n S M} {b} (h : Decided C b) : CanDecide P C b :=
  ⟨[], C, .nil _, h⟩

private theorem can_before {C D : Config n S M} {l b}
    (h : Exec P C l D) (hd : CanDecide P D b) : CanDecide P C b := by
  obtain ⟨k, F, hk, hv⟩ := hd
  exact ⟨_, F, h.append P hk, hv⟩

theorem bivalent_before {C D : Config n S M} {l} (h : Exec P C l D) (hb : Bivalent P D) :
    Bivalent P C := ⟨can_before P h hb.1, can_before P h hb.2⟩

theorem bivalent_undecided (safe : Agreement P) {C : Config n S M}
    (a : Accessible P C) (hb : Bivalent P C) (b : Bool) : ¬ Decided C b := by
  intro hd
  have contra (v : Bool) (hv : CanDecide P C v) : b = v := by
    obtain ⟨l, D, h, d⟩ := hv
    exact safe D (a.after P h) b v (decision_exec P h hd) d
  have h₀ := contra false hb.1
  have h₁ := contra true hb.2
  simp_all

private theorem unique_of_not_bivalent {C : Config n S M} {b}
    (h : ¬ Bivalent P C) (hc : CanDecide P C b) : Univalent P C b := by
  refine ⟨hc, fun v hv => ?_⟩
  cases b <;> cases v <;> first | rfl | exact False.elim (h ⟨hc, hv⟩) | exact False.elim (h ⟨hv, hc⟩)

/-- Finite progress when a designated process takes no more steps. Below this
property is derived from termination on admissible infinite schedules. -/
def CrashProgress := ∀ C, Accessible P C → ∀ p : Fin n,
  ∃ l D b, Exec P C l D ∧ (∀ f ∈ l, f.1 ≠ p) ∧ Decided D b

private theorem move_past {C D : Config n S M} {e l}
    (run : Exec P C l D) (he : Enabled C e) (apart : ∀ f ∈ l, f.1 ≠ e.1) :
    Enabled D e ∧ Exec P (step P C e) l (step P D e) := by
  induction run with
  | nil => exact ⟨he, .nil _⟩
  | @cons C D f l hf _ ih =>
    have hp := apart f (by simp)
    have hfe : f ≠ e := fun h => hp (congrArg Prod.fst h)
    obtain ⟨hend, hrun⟩ := ih (enabled_persists P he hfe)
      (fun g hg => apart g (by simp [hg]))
    refine ⟨hend, .cons (enabled_persists P hf hfe.symm) ?_⟩
    rwa [disjoint_steps_commute P C e f hp.symm]

/-- Independent legal schedules can be replayed in either order, with the
same endpoint including all local states, send logs, and delivery ledgers. -/
theorem disjoint_schedules_commute {C A B : Config n S M} {u v}
    (hu : Exec P C u A) (hv : Exec P C v B)
    (apart : ∀ e ∈ u, ∀ f ∈ v, e.1 ≠ f.1) :
    ∃ D, Exec P A v D ∧ Exec P B u D := by
  induction hu generalizing B with
  | nil => exact ⟨B, hv, .nil _⟩
  | @cons C A e l he _ ih =>
    obtain ⟨enabled, replayed⟩ := move_past P hv he
      (fun f hf => (apart e (by simp) f hf).symm)
    obtain ⟨D, left, right⟩ := ih replayed (fun g hg => apart g (by simp [hg]))
    exact ⟨D, left, .cons enabled right⟩

/-- Off the silent process, frames agree. Its send log must agree as well,
since envelopes already sent by a stopped process remain deliverable. -/
private def Twins (p : Fin n) (C D : Config n S M) :=
  (∀ q, q ≠ p → C q = D q) ∧ (C p).sent = (D p).sent

private theorem replay {p : Fin n} {C A D : Config n S M} {l}
    (run : Exec P C l A) (apart : ∀ f ∈ l, f.1 ≠ p) (tw : Twins p C D) :
    ∃ B, Exec P D l B ∧ Twins p A B ∧ A p = C p := by
  induction run generalizing D with
  | nil => exact ⟨D, .nil _, tw, rfl⟩
  | @cons C A f l hf _ ih =>
    have hp := apart f (by simp)
    have same := tw.1 f.1 hp
    have sent (s : Fin n) : (C s).sent = (D s).sent := by
      by_cases h : s = p
      · simpa [h] using tw.2
      · rw [tw.1 s h]
    have legal : Enabled D f := by
      obtain ⟨q, _ | ⟨⟨s, i⟩, m⟩⟩ := f
      · trivial
      · simpa only [Enabled, ← sent s, ← same] using hf
    have next : Twins p (step P C f) (step P D f) := by
      constructor
      · intro q hq
        by_cases h : q = f.1
        · subst q
          simp [step, same]
        · simpa [step, Function.update_of_ne h] using tw.1 q hq
      · simpa [step, Function.update_of_ne hp.symm] using tw.2
    obtain ⟨B, hr, ht, hi⟩ := ih (fun g hg => apart g (by simp [hg])) next
    exact ⟨B, .cons legal hr, ht, hi.trans (Function.update_of_ne hp.symm ..)⟩

/-- Adjacent inputs share a possible decision by running the differing process silently. -/
private theorem adjacent_common (progress : CrashProgress P) {x y : Fin n → Bool} (p : Fin n)
    (adj : ∀ q, q ≠ p → x q = y q) :
    ∃ b, CanDecide P (initial P x) b ∧ CanDecide P (initial P y) b := by
  obtain ⟨l, D, b, hr, ha, q, hq⟩ := progress _ (initial_accessible P x) p
  have tw : Twins p (initial P x) (initial P y) :=
    ⟨fun q h => by simp [initial, adj q h], rfl⟩
  obtain ⟨B, hs, ht, hi⟩ := replay P hr ha tw
  have hqp : q ≠ p := by
    rintro rfl
    rw [hi] at hq
    contradiction
  exact ⟨b, ⟨l, D, hr, q, hq⟩, ⟨l, B, hs, q, ht.1 q hqp ▸ hq⟩⟩

theorem exists_bivalent_initial_config (progress : CrashProgress P)
    (nontrivial : NontrivialDecisions P) : ∃ x, Bivalent P (initial P x) := by
  classical
  by_contra! mono
  obtain ⟨x, hx⟩ := nontrivial false
  obtain ⟨y, hy⟩ := nontrivial true
  let mix (k : ℕ) (q : Fin n) := if q.val < k then y q else x q
  have chain (k : ℕ) (hk : k ≤ n) : CanDecide P (initial P (mix k)) false := by
    induction k with
    | zero => simpa [mix] using hx
    | succ k ih =>
      let p : Fin n := ⟨k, by omega⟩
      have adj (q : Fin n) (h : q ≠ p) : mix k q = mix (k + 1) q := by
        have hne : q.val ≠ k := fun he => h (Fin.ext he)
        simp only [mix]
        split_ifs <;> first | rfl | omega
      obtain ⟨b, left, right⟩ := adjacent_common P progress p adj
      have eqv := (unique_of_not_bivalent P (mono _) (ih (by omega))).2 b left
      simpa [eqv] using right
  have last : mix n = y := funext fun q => by simp [mix, q.isLt]
  exact mono y ⟨last ▸ chain n (le_refl _), hy⟩


/-- Compare the two configurations obtained by delivering the reserved event
just before or just after a neighboring step in an avoiding schedule. -/
private theorem neighboring_common (progress : CrashProgress P) {C : Config n S M}
    (a : Accessible P C) {e f : Event n M} (he : Enabled C e) (hf : Enabled C f)
    (hne : f ≠ e) :
    ∃ b, CanDecide P (step P C e) b ∧ CanDecide P (step P (step P C f) e) b := by
  have he' := enabled_persists P he hne
  by_cases hp : f.1 = e.1
  · obtain ⟨l, A, b, hr, apart, hd⟩ := progress C a e.1
    obtain ⟨_, re⟩ := move_past P hr he apart
    obtain ⟨_, rf⟩ := move_past P hr hf (by simpa [hp] using apart)
    obtain ⟨_, rfe⟩ := move_past P rf he' apart
    exact ⟨b, ⟨l, _, re, decision_step P hd e⟩,
      ⟨l, _, rfe, decision_step P (decision_step P hd f) e⟩⟩
  · have common := disjoint_steps_commute P C f e hp
    obtain ⟨l, A, b, hr, _, hd⟩ :=
      progress _ ((a.after P (one P hf)).after P (one P he')) e.1
    have right : CanDecide P (step P (step P C f) e) b := ⟨l, A, hr, hd⟩
    exact ⟨b, can_before P (one P (enabled_persists P hf hne.symm)) (common ▸ right), right⟩

/-- Reserve an enabled event, then deliver it as the final step. Both decision
values remain reachable. All intervening configurations are bivalent as well. -/
theorem bivalent_step_preserving_event (progress : CrashProgress P) {C : Config n S M}
    (a : Accessible P C) (hb : Bivalent P C) (e : Event n M) (he : Enabled C e) :
    ∃ l D, Exec P C l D ∧ e ∉ l ∧ Enabled D e ∧ Bivalent P (step P D e) := by
  classical
  by_contra missing
  have mono {D : Config n S M} {l} (hr : Exec P C l D) (avoid : e ∉ l)
      (h : Enabled D e) : ¬ Bivalent P (step P D e) :=
    fun bv => missing ⟨l, D, hr, avoid, h, bv⟩
  obtain ⟨l, D, b, hr, _, hd⟩ := progress _ (a.after P (one P he)) e.1
  have start := unique_of_not_bivalent P (mono (.nil _) (by simp) he)
    (show CanDecide P (step P C e) b from ⟨l, D, hr, hd⟩)
  have follow {A F : Config n S M} {k v} (r : Exec P A k F) (dv : Decided F v)
      {pre} (rp : Exec P C pre A) (avoid : e ∉ pre) (enabled : Enabled A e)
      (u : Univalent P (step P A e) b) : v = b := by
    induction r generalizing pre with
    | nil => exact u.2 v (can_now P (decision_step P dv e))
    | @cons A F f k hf tail ih =>
      by_cases eqf : f = e
      · subst f
        exact u.2 v ⟨k, F, tail, dv⟩
      · have rn := rp.append P (one P hf)
        have avoided : e ∉ pre ++ [f] := by simp [avoid, Ne.symm eqf]
        have hn := enabled_persists P enabled eqf
        obtain ⟨w, left, right⟩ := neighboring_common P progress (a.after P rp) enabled hf eqf
        have eqw := u.2 w left
        exact ih dv rn avoided hn (eqw ▸ unique_of_not_bivalent P (mono rn avoided hn) right)
  have oppose : CanDecide P C (!b) := by cases b <;> first | exact hb.1 | exact hb.2
  obtain ⟨k, F, rk, dv⟩ := oppose
  have impossible := follow rk dv (.nil _) (by simp) he start
  cases b <;> contradiction


/-- An infinite execution is indexed by individual atomic events. -/
structure Run where
  state : ℕ → Config n S M
  event : ℕ → Event n M
  legal : ∀ t, Enabled (state t) (event t)
  advance : ∀ t, state (t + 1) = step P (state t) (event t)

def Correct (r : Run P) (p : Fin n) := ∀ t, ∃ j ≥ t, (r.event j).1 = p

structure Admissible (r : Run P) : Prop where
  atMostOneCrash : ∀ p q, ¬ Correct P r p → ¬ Correct P r q → p = q
  fairDelivery : ∀ t e, e.2 ≠ none → Enabled (r.state t) e → Correct P r e.1 →
    ∃ j ≥ t, r.event j = e

def Terminates := ∀ x (r : Run P), r.state 0 = initial P x → Admissible P r →
  ∃ t b, Decided (r.state t) b

private theorem Run.interval (r : Run P) (t : ℕ) :
    ∀ k, ∃ l, Exec P (r.state t) l (r.state (t + k)) ∧
      ∀ f ∈ l, ∃ j ≥ t, r.event j = f := by
  intro k
  induction k with
  | zero => exact ⟨[], .nil _, by simp⟩
  | succ k ih =>
    obtain ⟨l, hr, cover⟩ := ih
    refine ⟨l ++ [r.event (t + k)], ?_, ?_⟩
    · rw [show t + (k + 1) = (t + k) + 1 by omega, r.advance]
      exact hr.append P (one P (r.legal _))
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact cover _ h
      · exact ⟨t + k, by omega, (List.mem_singleton.mp h).symm⟩

private theorem Run.pending_later (r : Run P) (t j : ℕ) (ht : t ≤ j) (e : Event n M)
    (he : Enabled (r.state t) e) (miss : ∀ k ≥ t, r.event k ≠ e) : Enabled (r.state j) e := by
  induction j, ht using Nat.le_induction with
  | base => exact he
  | succ j hj ih => rw [r.advance]; exact enabled_persists P ih (miss j hj)

/-- Addresses and process polls are countable even for an arbitrary payload type. -/
private abbrev Ticket (n : ℕ) := Fin n × Option (Address n)
private def key (e : Event n M) : Ticket n := (e.1, e.2.map Prod.fst)

private theorem key_unique {C : Config n S M} {e f : Event n M}
    (he : Enabled C e) (hf : Enabled C f) (h : key e = key f) : e = f := by
  obtain ⟨p, a⟩ := e
  obtain ⟨q, b⟩ := f
  obtain rfl : p = q := congrArg Prod.fst h
  cases a with
  | none => cases b <;> simp_all [key]
  | some a =>
    obtain ⟨⟨s, i⟩, m⟩ := a
    cases b with
    | none => simp [key] at h
    | some b =>
      obtain ⟨⟨u, j⟩, v⟩ := b
      obtain ⟨rfl, rfl⟩ : s = u ∧ i = j := by simpa [key] using h
      obtain rfl : m = v := by simpa using he.1.symm.trans hf.1
      rfl

private def ticketAt (n k : ℕ) : Option (Ticket n) := Encodable.decode k.unpair.1

private theorem recurring (u : Ticket n) (t : ℕ) : ∃ k ≥ t, ticketAt n k = some u :=
  ⟨Nat.pair (Encodable.encode u) t, Nat.right_le_pair .., by simp [ticketAt]⟩

/-- A stage services the indexed envelope if enabled. A fallback null receive
keeps stages nonempty when a ticket has no matching live destination. -/
private noncomputable def request (active : Fin n → Prop) (fallback : Fin n)
    (C : Config n S M) (k : ℕ) : Event n M := by
  classical
  exact if h : ∃ e, ticketAt n k = some (key e) ∧ active e.1 ∧ Enabled C e
    then h.choose else (fallback, none)

private theorem request_legal (active : Fin n → Prop) (q : Fin n) (hq : active q)
    (C : Config n S M) (k : ℕ) :
    Enabled C (request active q C k) ∧ active (request active q C k).1 := by
  classical
  unfold request
  split
  next h => exact ⟨h.choose_spec.2.2, h.choose_spec.2.1⟩
  next => exact ⟨trivial, hq⟩

private theorem request_eq {active : Fin n → Prop} {q : Fin n} {C : Config n S M}
    {e : Event n M} {k} (ht : ticketAt n k = some (key e)) (ha : active e.1)
    (he : Enabled C e) : request active q C k = e := by
  classical
  unfold request
  split
  next h => exact key_unique h.choose_spec.2.2 he (Option.some.inj (h.choose_spec.1.symm.trans ht))
  next h => exact (h ⟨e, ht, ha, he⟩).elim

/-- Nonempty finite stages are concatenated below into a single atomic run. -/
private structure Blocks where
  boundary : ℕ → Config n S M
  block : ℕ → List (Event n M)
  execute : ∀ k, Exec P (boundary k) (block k) (boundary (k + 1))
  nonempty : ∀ k, block k ≠ []

namespace Blocks

variable (B : Blocks P)

private def history : ℕ → List (Event n M)
  | 0 => []
  | k + 1 => history k ++ B.block k

private theorem history_exec (k : ℕ) :
    Exec P (B.boundary 0) (B.history P k) (B.boundary k) := by
  induction k with
  | zero => exact .nil _
  | succ k ih => exact ih.append P (B.execute k)

private theorem length_bound (k : ℕ) : k ≤ (B.history P k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have pos := List.length_pos_iff.mpr (B.nonempty k)
    simp only [history, List.length_append]
    omega

private theorem extends_history {k j : ℕ} (h : k ≤ j) :
    ∃ tail, B.history P j = B.history P k ++ tail := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ j _ ih =>
    obtain ⟨tail, he⟩ := ih
    exact ⟨tail ++ B.block j, by simp [history, he]⟩

private def event (t : ℕ) : Event n M :=
  (B.history P (t + 1))[t]'(by have := B.length_bound P (t + 1); omega)

private theorem event_in_history (k i : ℕ) (hi : i < (B.history P k).length) :
    B.event P i = (B.history P k)[i] := by
  unfold event
  rcases le_total (i + 1) k with h | h
  · obtain ⟨tail, eqn⟩ := B.extends_history P h
    generalize_proofs h₁ h₂
    rw [getElem_congr_coll eqn]
    exact (List.getElem_append_left h₁).symm
  · obtain ⟨tail, eqn⟩ := B.extends_history P h
    generalize_proofs h₁ h₂
    rw [getElem_congr_coll eqn]
    exact List.getElem_append_left hi

private def state : ℕ → Config n S M
  | 0 => B.boundary 0
  | t + 1 => step P (state t) (B.event P t)

private theorem track {C D : Config n S M} {l} (hr : Exec P C l D) (t : ℕ)
    (hs : B.state P t = C) (events : ∀ i (hi : i < l.length), B.event P (t + i) = l[i]) :
    B.state P (t + l.length) = D ∧
    ∀ i < l.length, Enabled (B.state P (t + i)) (B.event P (t + i)) := by
  induction hr generalizing t with
  | nil => exact ⟨by simpa using hs, by simp⟩
  | @cons C D e l he _ ih =>
    have first : B.event P t = e := by
      have h := events 0 (by simp)
      exact h.trans (by rfl)
    have next : B.state P (t + 1) = step P C e := by simp [state, hs, first]
    have rest (i) (hi : i < l.length) : B.event P (t + 1 + i) = l[i] := by
      have h := events (i + 1) (by simpa using hi)
      rw [show t + 1 + i = t + (i + 1) by omega]
      exact h.trans (by rfl)
    obtain ⟨last, legal⟩ := ih (t + 1) next rest
    constructor
    · simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using last
    · intro i hi
      cases i with
      | zero => simpa [hs, first] using he
      | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using legal i (by simpa using hi)

private theorem indexed_history (k : ℕ) :
    B.state P (B.history P k).length = B.boundary k ∧
    ∀ i < (B.history P k).length, Enabled (B.state P i) (B.event P i) := by
  simpa using B.track P (B.history_exec P k) 0 rfl
    (fun i hi => by simpa using B.event_in_history P k i hi)

private def run : Run P where
  state := B.state P
  event := B.event P
  legal t := (B.indexed_history P (t + 1)).2 t (by have := B.length_bound P (t + 1); omega)
  advance _ := rfl

private theorem occurs {k : ℕ} {e : Event n M} (he : e ∈ B.block k) :
    ∃ j ≥ (B.history P k).length, (B.run P).event j = e := by
  obtain ⟨i, hi, eqn⟩ := List.mem_iff_getElem.mp he
  let cut := (B.history P k).length
  have h : cut + i < (B.history P (k + 1)).length := by simpa [history, cut] using hi
  refine ⟨cut + i, by omega, (B.event_in_history P (k + 1) _ h).trans ?_⟩
  simpa [history, cut, List.getElem_append_right] using eqn

end Blocks


private structure Scheduled (active : Fin n → Prop) (invariant : Config n S M → Prop)
    (C : Config n S M) (r : Run P) : Prop where
  start : r.state 0 = C
  onlyActive : ∀ t, active (r.event t).1
  cofinal : ∀ t, ∃ j ≥ t, invariant (r.state j)
  service : ∀ t e, active e.1 → Enabled (r.state t) e → ∃ j ≥ t, r.event j = e

private theorem schedule (active : Fin n → Prop) (q : Fin n) (hq : active q)
    (invariant : Config n S M → Prop) (C : Config n S M) (hc : invariant C)
    (extend : ∀ A, invariant A → ∀ e, Enabled A e → active e.1 →
      ∃ l D, Exec P A l D ∧ e ∈ l ∧ invariant D ∧ ∀ f ∈ l, active f.1) :
    ∃ r, Scheduled P active invariant C r := by
  classical
  have stage (k : ℕ) (a : {A // invariant A}) := extend a a.property
    (request active q a.val k) (request_legal active q hq a.val k).1
    (request_legal active q hq a.val k).2
  choose events dest run served good live using stage
  let checkpoint : ℕ → {A // invariant A} := Nat.rec ⟨C, hc⟩
    (fun k a => ⟨dest k a, good k a⟩)
  let B : Blocks P := {
    boundary := fun k => (checkpoint k).val
    block := fun k => events k (checkpoint k)
    execute := fun k => run k (checkpoint k)
    nonempty := fun k h => by simpa [h] using served k (checkpoint k) }
  have each (k) (f) (hf : f ∈ B.history P k) : active f.1 := by
    induction k with
    | zero => simp [Blocks.history] at hf
    | succ k ih =>
      rcases List.mem_append.mp hf with h | h
      · exact ih h
      · exact live k (checkpoint k) f h
  refine ⟨B.run P, rfl, ?_, ?_, ?_⟩
  · intro t
    exact each (t + 1) _ (List.getElem_mem ..)
  · intro t
    refine ⟨_, B.length_bound P t, ?_⟩
    change invariant (B.state P (B.history P t).length)
    rw [(B.indexed_history P t).1]
    exact (checkpoint t).property
  · intro t e ha he
    obtain ⟨k, hk, ht⟩ := recurring (key e) t
    by_contra! miss
    let cut := (B.history P k).length
    have later : t ≤ cut := hk.trans (B.length_bound P k)
    have atCut := (B.run P).pending_later P t cut later e he miss
    change Enabled (B.state P cut) e at atCut
    rw [show B.state P cut = B.boundary k from (B.indexed_history P k).1] at atCut
    have fixed := request_eq (q := q) ht ha atCut
    have mem : request active q (B.boundary k) k ∈ B.block k := served k (checkpoint k)
    obtain ⟨j, hj, hit⟩ := B.occurs P (fixed ▸ mem)
    exact miss j (later.trans hj) hit

private theorem Scheduled.correct {active invariant C} {r : Run P}
    (s : Scheduled P active invariant C r) (p : Fin n) : Correct P r p ↔ active p := by
  constructor
  · intro h
    obtain ⟨j, _, eqn⟩ := h 0
    exact eqn ▸ s.onlyActive j
  · intro hp t
    obtain ⟨j, hj, hit⟩ := s.service t (p, none) hp trivial
    exact ⟨j, hj, congrArg Prod.fst hit⟩

private theorem Scheduled.admissible {active invariant C} {r : Run P}
    (s : Scheduled P active invariant C r)
    (faults : ∀ p q, ¬ active p → ¬ active q → p = q) : Admissible P r where
  atMostOneCrash p q hp hq :=
    faults p q (fun h => hp ((s.correct P p).2 h)) (fun h => hq ((s.correct P q).2 h))
  fairDelivery t e _ he hp := s.service t e ((s.correct P e.1).1 hp) he

/-- Once every reachable state permits finite progress with one silent process,
the adversary can keep both decisions possible at every atomic time. The
constructed run actually schedules every process infinitely often. -/
theorem fair_bivalent_execution (hn : 2 ≤ n) (progress : CrashProgress P)
    (nontrivial : NontrivialDecisions P) :
    ∃ (x : Fin n → Bool) (r : Run P), r.state 0 = initial P x ∧ Admissible P r ∧
      (∀ p, Correct P r p) ∧ ∀ t, Bivalent P (r.state t) := by
  obtain ⟨x, hx⟩ := exists_bivalent_initial_config P progress nontrivial
  let inv (A : Config n S M) := Accessible P A ∧ Bivalent P A
  obtain ⟨r, s⟩ := schedule P (fun _ => True) ⟨0, by omega⟩ trivial inv (initial P x)
    ⟨initial_accessible P x, hx⟩ (by
      intro A h e he _
      obtain ⟨l, D, hr, _, hd, hb⟩ := bivalent_step_preserving_event P progress h.1 h.2 e he
      have whole := hr.append P (one P hd)
      exact ⟨_, _, whole, by simp, ⟨h.1.after P whole, hb⟩, by simp⟩)
  refine ⟨x, r, s.start, s.admissible P (by simp), fun p => (s.correct P p).2 trivial, ?_⟩
  intro t
  obtain ⟨j, hj, _, bv⟩ := s.cofinal t
  obtain ⟨l, hr, _⟩ := r.interval P t (j - t)
  rw [Nat.add_sub_of_le hj] at hr
  exact bivalent_before P hr bv


private def Run.prepend (r : Run P) {C : Config n S M} {e}
    (he : Enabled C e) (next : r.state 0 = step P C e) : Run P where
  state | 0 => C | t + 1 => r.state t
  event | 0 => e | t + 1 => r.event t
  legal | 0 => he | t + 1 => r.legal t
  advance | 0 => next | t + 1 => r.advance t

private theorem prepend_correct (r : Run P) {C : Config n S M} {e} (he : Enabled C e)
    (next : r.state 0 = step P C e) (p : Fin n) :
    Correct P (r.prepend P he next) p ↔ Correct P r p := by
  constructor
  · intro h t
    obtain ⟨j, hj, hit⟩ := h (t + 1)
    cases j with
    | zero => omega
    | succ j => exact ⟨j, by omega, hit⟩
  · intro h t
    obtain ⟨j, hj, hit⟩ := h t
    exact ⟨j + 1, by omega, hit⟩

private theorem prepend_admissible (r : Run P) {C : Config n S M} {e} (he : Enabled C e)
    (next : r.state 0 = step P C e) (a : Admissible P r) :
    Admissible P (r.prepend P he next) := by
  constructor
  · intro p q hp hq
    exact a.atMostOneCrash _ _ (hp ∘ (prepend_correct P r he next p).2)
      (hq ∘ (prepend_correct P r he next q).2)
  · intro t f msg hf hp
    have live := (prepend_correct P r he next f.1).1 hp
    cases t with
    | zero =>
      by_cases eqf : e = f
      · exact ⟨0, le_refl _, eqf⟩
      · have enabled : Enabled (r.state 0) f := next ▸ enabled_persists P hf eqf
        obtain ⟨j, _, hit⟩ := a.fairDelivery 0 f msg enabled live
        exact ⟨j + 1, Nat.zero_le _, hit⟩
    | succ t =>
      obtain ⟨j, hj, hit⟩ := a.fairDelivery t f msg hf live
      exact ⟨j + 1, by omega, hit⟩

private def StallsFrom (C : Config n S M) :=
  ∃ r : Run P, r.state 0 = C ∧ Admissible P r ∧ ∀ t b, ¬ Decided (r.state t) b

private theorem stalls_before {C D : Config n S M} {l} (hr : Exec P C l D) :
    StallsFrom P D → StallsFrom P C := by
  induction hr with
  | nil => exact id
  | @cons C D e l he _ ih =>
    intro stalled
    obtain ⟨r, next, fair, quiet⟩ := ih stalled
    refine ⟨r.prepend P he next, rfl, prepend_admissible P r he next fair, ?_⟩
    intro t b
    cases t with
    | zero =>
      intro hd
      exact quiet 0 b (next ▸ decision_step P hd e)
    | succ t => exact quiet t b

/-- Failure of finite crash progress already gives a fair nondeciding execution:
run all other processes forever and dovetail their pending envelopes. -/
private theorem stalled_initial (hn : 2 ≤ n) (stuck : ¬ CrashProgress P) :
    ∃ x, StallsFrom P (initial P x) := by
  classical
  unfold CrashProgress at stuck
  push Not at stuck
  obtain ⟨C, ⟨x, pre, hpre⟩, p, stop⟩ := stuck
  have other : ∃ q : Fin n, q ≠ p := by
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    by_cases ha : a = p
    · exact ⟨b, fun h => by have eqn := congrArg Fin.val (ha.trans h.symm); simp [a, b] at eqn⟩
    · exact ⟨a, ha⟩
  obtain ⟨q, hq⟩ := other
  obtain ⟨r, s⟩ := schedule P (fun i => i ≠ p) q hq (fun _ => True) C trivial (by
    intro A _ e he live
    exact ⟨[e], _, one P he, by simp, trivial, by simpa using live⟩)
  refine ⟨x, stalls_before P hpre ⟨r, s.start, s.admissible P (by
    intro i j hi hj
    simp only [not_not] at hi hj
    exact hi.trans hj.symm), ?_⟩⟩
  intro t b hd
  obtain ⟨l, hr, cover⟩ := r.interval P 0 t
  simp only [Nat.zero_add, s.start] at hr
  apply stop l _ b hr _ hd
  intro f hf
  obtain ⟨j, _, hit⟩ := cover f hf
  exact hit ▸ s.onlyActive j

theorem crash_progress_of_termination (hn : 2 ≤ n) (total : Terminates P) :
    CrashProgress P := by
  by_contra stuck
  obtain ⟨x, r, h₀, fair, quiet⟩ := stalled_initial P hn stuck
  obtain ⟨t, b, decided⟩ := total x r h₀ fair
  exact quiet t b decided

/-- Asynchronous deterministic consensus impossibility. Every safe, nontrivial
protocol has an admissible nondeciding execution. If finite crash progress
holds, the witness has zero crashes and is bivalent at every atomic time. -/
theorem flp_impossibility (hn : 2 ≤ n) (safe : Agreement P)
    (nontrivial : NontrivialDecisions P) :
    ∃ (x : Fin n → Bool) (r : Run P), r.state 0 = initial P x ∧ Admissible P r ∧
      (∀ t b, ¬ Decided (r.state t) b) ∧
      (CrashProgress P → (∀ p, Correct P r p) ∧ ∀ t, Bivalent P (r.state t)) := by
  classical
  by_cases progress : CrashProgress P
  · obtain ⟨x, r, start, fair, live, both⟩ := fair_bivalent_execution P hn progress nontrivial
    refine ⟨x, r, start, fair, ?_, fun _ => ⟨live, both⟩⟩
    intro t
    obtain ⟨l, hr, _⟩ := r.interval P 0 t
    simp only [Nat.zero_add, start] at hr
    exact bivalent_undecided P safe ⟨x, l, hr⟩ (both t)
  · obtain ⟨x, r, start, fair, quiet⟩ := stalled_initial P hn progress
    exact ⟨x, r, start, fair, quiet, fun h => (progress h).elim⟩

/-- Even the weak liveness demand that some process decide conflicts with
agreement and unanimous-input validity when one silent crash is permitted. -/
theorem no_consensus (hn : 2 ≤ n) (safe : Agreement P) (valid : Validity P) :
    ¬ Terminates P := by
  intro total
  have progress := crash_progress_of_termination P hn total
  have nontrivial : NontrivialDecisions P := by
    intro b
    let x : Fin n → Bool := fun _ => b
    obtain ⟨l, D, v, hr, _, hd⟩ := progress _ (initial_accessible P x) ⟨0, by omega⟩
    obtain rfl := valid b D ⟨l, hr⟩ v hd
    exact ⟨x, l, D, hr, hd⟩
  obtain ⟨x, r, h₀, fair, quiet, _⟩ := flp_impossibility P hn safe nontrivial
  obtain ⟨t, b, hd⟩ := total x r h₀ fair
  exact quiet t b hd

end DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility

