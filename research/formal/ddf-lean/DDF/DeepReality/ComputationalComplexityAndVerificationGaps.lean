module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public meta import Lean.Util.CollectAxioms

/-!
# Certificate verification and blind search

A positive certificate supplies a witness. A refutation supplies a witness for
the complement. The first part measures checking time with polynomially bounded
Turing machines on encoded words. The second counts calls to an unknown Boolean
verifier. A query tree can choose its next candidate from all previous answers.

At the proof interface, successful evaluation supplies the premise of a Lean
existential introduction. The exponential bound concerns discovery with only
oracle access. Kernel reduction, proof elaboration, and tactics have their own
costs, and a visible description of a verifier can reveal a witness directly.
-/

@[expose] public section

namespace DDF.DeepReality.ComputationalComplexityAndVerificationGaps

universe u v

abbrev Verify (Instance : Type u) (Witness : Type v) := Instance → Witness → Bool

def ExistsWitness {I W : Type*} (V : Verify I W) (x : I) : Prop :=
  ∃ w, V x w = true

/-- A witness accepted by the refutation checker invalidates safety. -/
def ForallSafe {I W : Type*} (V : Verify I W) (x : I) : Prop :=
  ∀ w, V x w = false

theorem certificate_refutation_duality {I W : Type*} (V : Verify I W) (x : I) :
    ¬ ExistsWitness V x ↔ ForallSafe V x := by
  constructor
  · intro h w
    cases e : V x w with
    | false => rfl
    | true => exact (h ⟨w, e⟩).elim
  · rintro safe ⟨w, hw⟩
    exact Bool.noConfusion ((safe w).symm.trans hw)

/-! ## Polynomial checking and many-one reductions on binary strings -/

abbrev Word := List Bool
abbrev Language := Word → Prop

/-- A delimiter outside the bit alphabet separates the instance from the witness. -/
def encodePair (xw : Word × Word) : List (Option Bool) :=
  xw.1.map some ++ none :: xw.2.map some

private theorem eval_nat_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial i c =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h i)

/-- A transducer carries a machine, its running-time bound, and an output-size bound. -/
structure WordStage where
  transform : Word → Word
  machine : Turing.TM2ComputableInPolyTime id id transform
  growth : Polynomial ℕ
  length_le : ∀ x, (transform x).length ≤ growth.eval x.length

namespace WordStage

/-- Each stage receives the whole output of its predecessor. -/
def run : List WordStage → Word → Word
  | [], x => x
  | s :: ss, x => run ss (s.transform x)

/-- Sum of the certified machine step budgets on the actual intermediate words. -/
noncomputable def charge : List WordStage → Word → ℕ
  | [], _ => 0
  | s :: ss, x => s.machine.time.eval x.length + charge ss (s.transform x)

noncomputable def budget : List WordStage → Polynomial ℕ
  | [] => Polynomial.X
  | s :: ss => s.machine.time + (budget ss).comp s.growth

theorem charge_add_length_le (ss : List WordStage) (x : Word) :
    charge ss x + (run ss x).length ≤ (budget ss).eval x.length := by
  induction ss generalizing x with
  | nil => simp [run, charge, budget]
  | cons s ss ih =>
    simp only [run, charge, budget, Polynomial.eval_add, Polynomial.eval_comp, Nat.add_assoc]
    exact Nat.add_le_add_left ((ih _).trans (eval_nat_mono _ (s.length_le x))) _

theorem run_append (xs ys : List WordStage) (x : Word) :
    run (xs ++ ys) x = run ys (run xs x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons s ss ih => exact ih (s.transform x)

end WordStage

open WordStage (run charge budget)

/-- A reduction is a fixed finite sequence of polynomial-time word transductions. -/
structure ManyOne (L K : Language) where
  stages : List WordStage
  correct : ∀ x, L x ↔ K (run stages x)

def ManyOne.refl (L : Language) : ManyOne L L := ⟨[], fun _ => Iff.rfl⟩

def ManyOne.trans {L K M : Language} (f : ManyOne L K) (g : ManyOne K M) :
    ManyOne L M where
  stages := f.stages ++ g.stages
  correct x := by
    rw [WordStage.run_append]
    exact (f.correct x).trans (g.correct _)

def ManyOne.complement {L K : Language} (f : ManyOne L K) :
    ManyOne (fun x => ¬ L x) (fun x => ¬ K x) :=
  ⟨f.stages, fun x => not_congr (f.correct x)⟩

/-- Only the instance is preprocessed. The same certificate goes to the final machine. -/
structure CertificateChecker where
  stages : List WordStage
  judge : Verify Word Word
  machine : Turing.TM2ComputableInPolyTime encodePair (fun b : Bool => [b])
    (fun xw => judge xw.1 xw.2)

def CertificateChecker.verify (C : CertificateChecker) : Verify Word Word :=
  fun x w => C.judge (run C.stages x) w

/-- A polynomial in the combined input length pays the preprocessing and checking
budgets. The additional linear term pays for writing the delimited machine input. -/
theorem CertificateChecker.polynomial_checking (C : CertificateChecker) :
    ∃ p : Polynomial ℕ, ∀ x w : Word,
      let m := (encodePair (run C.stages x, w)).length
      charge C.stages x + m + C.machine.time.eval m ≤ p.eval (x.length + w.length) := by
  let b := budget C.stages
  let q := b + Polynomial.X + 1
  refine ⟨b + q + C.machine.time.comp q, ?_⟩
  intro x w
  let n := x.length + w.length
  have h := (WordStage.charge_add_length_le C.stages x).trans
    (eval_nat_mono b (Nat.le_add_right x.length w.length))
  have hm : (encodePair (run C.stages x, w)).length ≤ q.eval n := by
    simp only [encodePair, List.length_append, List.length_map, List.length_cons,
      q, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    dsimp [n, b] at *
    omega
  have hc : charge C.stages x ≤ b.eval n := (Nat.le_add_right _ _).trans h
  simpa only [Polynomial.eval_add, Polynomial.eval_comp] using
    Nat.add_le_add (Nat.add_le_add hc hm) (eval_nat_mono C.machine.time hm)

/-- Soundness applies to all witnesses. Every member has a polynomial-size one. -/
def PolyCertificates (L : Language) : Prop :=
  ∃ (C : CertificateChecker) (p : Polynomial ℕ),
    (∀ x w, C.verify x w = true → L x) ∧
    ∀ x, L x → ∃ w : Word, w.length ≤ p.eval x.length ∧ C.verify x w = true

def PolyRefutations (L : Language) : Prop := PolyCertificates (fun x => ¬ L x)

theorem PolyCertificates.exact_language {L : Language} (h : PolyCertificates L) :
    ∃ C : CertificateChecker, ∀ x, L x ↔ ExistsWitness C.verify x := by
  obtain ⟨C, _, sound, complete⟩ := h
  refine ⟨C, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨w, _, hw⟩ := complete x hx
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact sound x w hw

theorem PolyRefutations.safe_language {L : Language} (h : PolyRefutations L) :
    ∃ C : CertificateChecker, ∀ x, L x ↔ ForallSafe C.verify x := by
  classical
  obtain ⟨C, hC⟩ := PolyCertificates.exact_language h
  refine ⟨C, fun x => ?_⟩
  rw [← certificate_refutation_duality, ← hC x, not_not]

theorem ManyOne.certificates {L K : Language} (f : ManyOne L K) (h : PolyCertificates K) :
    PolyCertificates L := by
  obtain ⟨C, p, sound, complete⟩ := h
  let D := { C with stages := f.stages ++ C.stages }
  have check (x w : Word) : D.verify x w = C.verify (run f.stages x) w := by
    simp [D, CertificateChecker.verify, WordStage.run_append]
  refine ⟨D, p.comp (budget f.stages), ?_, ?_⟩
  · intro x w hw
    exact (f.correct x).mpr (sound _ w ((check x w).symm ▸ hw))
  · intro x hx
    obtain ⟨w, hs, hw⟩ := complete _ ((f.correct x).mp hx)
    have hlen := WordStage.charge_add_length_le f.stages x
    refine ⟨w, ?_, (check x w).trans hw⟩
    rw [Polynomial.eval_comp]
    exact hs.trans (eval_nat_mono p (by omega))

theorem ManyOne.refutations {L K : Language} (f : ManyOne L K) (h : PolyRefutations K) :
    PolyRefutations L := f.complement.certificates h

/-! ## Adaptive oracle queries -/

/-- The continuation may depend on the answer to the current query. -/
inductive QueryTree (W : Type u) (R : Type v) where
  | done (result : R)
  | ask (candidate : W) (next : Bool → QueryTree W R)

namespace QueryTree

variable {W R : Type*}

def answer (t : QueryTree W R) (o : W → Bool) : R :=
  match t with
  | .done r => r
  | .ask w next => (next (o w)).answer o

/-- Repeated queries each contribute one entry to the transcript. -/
def queries (t : QueryTree W R) (o : W → Bool) : List W :=
  match t with
  | .done _ => []
  | .ask w next => w :: (next (o w)).queries o

theorem answer_congr (t : QueryTree W R) (p q : W → Bool)
    (agree : ∀ w ∈ t.queries p, p w = q w) : t.answer p = t.answer q := by
  induction t with
  | done => rfl
  | ask w next ih =>
    have hw := agree w (by simp [queries])
    change (next (p w)).answer p = (next (q w)).answer q
    rw [← hw]
    exact ih (p w) (fun v hv => agree v (List.mem_cons_of_mem _ hv))

/-- Agreement on the first k answers determines the location of the next query. -/
theorem queries_take_succ_congr (t : QueryTree W R) (p q : W → Bool) (k : ℕ)
    (agree : ∀ w ∈ (t.queries p).take k, p w = q w) :
    (t.queries p).take (k + 1) = (t.queries q).take (k + 1) := by
  induction t generalizing k with
  | done => rfl
  | ask w next ih =>
    cases k with
    | zero => simp [queries]
    | succ k =>
      have hw := agree w (by simp [queries])
      simp only [queries, List.take_succ_cons, ← hw, List.cons.injEq, true_and]
      exact ih (p w) k (fun v hv => agree v (List.mem_cons_of_mem _ hv))

/-- One supplied candidate costs one evaluation. -/
def check (w : W) : QueryTree W Bool := .ask w .done

theorem check_spec (w : W) (o : W → Bool) :
    (check w).answer o = o w ∧ (check w).queries o = [w] := ⟨rfl, rfl⟩

/-- A decision procedure may return a Boolean or any result encoding acceptance. -/
def Recognizes (t : QueryTree W R) (accept : R → Prop) : Prop :=
  ∀ o, accept (t.answer o) ↔ ∃ w, o w = true

def rejectAll : W → Bool := fun _ => false

def singletonOracle [DecidableEq W] (hidden : W) : W → Bool :=
  fun w => decide (w = hidden)

/-- An unqueried candidate can be made the unique success without changing the answer. -/
theorem missed_singleton [DecidableEq W] (t : QueryTree W R) (w : W)
    (miss : w ∉ t.queries rejectAll) :
    t.answer rejectAll = t.answer (singletonOracle w) := by
  apply answer_congr
  intro v hv
  have hne : v ≠ w := fun e => miss (e ▸ hv)
  simp [rejectAll, singletonOracle, hne]

theorem Recognizes.covers [DecidableEq W] {t : QueryTree W R} {accept : R → Prop}
    (correct : t.Recognizes accept) (w : W) : w ∈ t.queries rejectAll := by
  by_contra miss
  have yes := (correct (singletonOracle w)).mpr ⟨w, by simp [singletonOracle]⟩
  rw [← t.missed_singleton w miss] at yes
  obtain ⟨_, impossible⟩ := (correct rejectAll).mp yes
  exact Bool.noConfusion impossible

private theorem card_le_length_of_covers [Fintype W] [DecidableEq W] (l : List W)
    (h : ∀ w, w ∈ l) : Fintype.card W ≤ l.length := by
  have full : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun w => List.mem_toFinset.mpr (h w)
  simpa only [full, Finset.card_univ] using l.toFinset_card_le

theorem Recognizes.negative_lower_bound [Fintype W] [DecidableEq W]
    {t : QueryTree W R} {accept : R → Prop} (correct : t.Recognizes accept) :
    Fintype.card W ≤ (t.queries rejectAll).length :=
  card_le_length_of_covers _ correct.covers

/-- Certifying universal safety through oracle access requires visiting every candidate. -/
theorem safety_query_lower_bound [Fintype W] [DecidableEq W] (t : QueryTree W Bool)
    (correct : ∀ o, t.answer o = true ↔ ForallSafe (fun q : W → Bool => q) o) :
    Fintype.card W ≤ (t.queries rejectAll).length := by
  classical
  apply Recognizes.negative_lower_bound (accept := fun b => b ≠ true)
  intro o
  change (¬ t.answer o = true) ↔ ExistsWitness (fun q : W → Bool => q) o
  rw [not_congr (correct o), ← certificate_refutation_duality, not_not]

/-- Choose a word missing from the first k negative answers. The altered run still
makes query k + 1, even though a valid witness now exists. -/
theorem Recognizes.late_singleton [Fintype W] [DecidableEq W] {t : QueryTree W R}
    {accept : R → Prop} (correct : t.Recognizes accept) {k : ℕ} (hk : k < Fintype.card W) :
    ∃ w, k < (t.queries (singletonOracle w)).length := by
  have short : ((t.queries rejectAll).take k).length < Fintype.card W :=
    (List.length_take_le _ _).trans_lt hk
  have missing : ∃ w, w ∉ (t.queries rejectAll).take k := by
    by_contra! all
    exact (Nat.not_le_of_gt short) (card_le_length_of_covers _ all)
  obtain ⟨w, miss⟩ := missing
  have same := t.queries_take_succ_congr rejectAll (singletonOracle w) k (by
    intro v hv
    have hne : v ≠ w := fun e => miss (e ▸ hv)
    simp [rejectAll, singletonOracle, hne])
  have sizes := congrArg List.length same
  simp only [List.length_take] at sizes
  have hneg := correct.negative_lower_bound
  exact ⟨w, by omega⟩

/-- A total search procedure returns an accepted candidate or correctly reports absence. -/
def Finds (t : QueryTree W (Option W)) : Prop :=
  (∀ o w, t.answer o = some w → o w = true) ∧
  (∀ o, t.answer o = none → ∀ w, o w = false)

theorem Finds.recognizes {t : QueryTree W (Option W)} (h : t.Finds) :
    t.Recognizes (· ≠ none) := by
  intro o
  constructor
  · intro hn
    cases e : t.answer o with
    | none => exact (hn e).elim
    | some w => exact ⟨w, h.1 o w e⟩
  · rintro ⟨w, hw⟩ hn
    exact Bool.noConfusion ((h.2 o hn w).symm.trans hw)

def scan : List W → QueryTree W (Option W)
  | [] => .done none
  | w :: ws => .ask w fun b => if b then .done (some w) else scan ws

theorem scan_spec (ws : List W) (o : W → Bool) :
    (scan ws).answer o = ws.find? o ∧ (queries (scan ws) o).length ≤ ws.length := by
  induction ws with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons w ws ih =>
    cases hw : o w <;> simp [scan, answer, queries, hw, ih.1, ih.2]

theorem scan_finds (ws : List W) (covers : ∀ w, w ∈ ws) : (scan ws).Finds := by
  constructor
  · intro o w hw
    exact List.find?_some ((scan_spec ws o).1.symm.trans hw)
  · intro o hn w
    have h := List.find?_eq_none.mp ((scan_spec ws o).1.symm.trans hn) w (covers w)
    simpa using h

end QueryTree

/-! ## The cost of finding an n-bit certificate -/

abbrev Bits (n : ℕ) := Fin n → Bool

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits]

/-- Lexicographic enumeration, including the unique word of length zero. -/
def words : (n : ℕ) → List (Bits n)
  | 0 => [Fin.elim0]
  | n + 1 => (words n).map (Fin.cons false) ++ (words n).map (Fin.cons true)

theorem words_length (n : ℕ) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, pow_succ, Nat.mul_two]

theorem mem_words (n : ℕ) (w : Bits n) : w ∈ words n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have ht := ih (Fin.tail w)
    have join := Fin.cons_self_tail w
    cases hb : w 0 with
    | false =>
      exact List.mem_append_left _ (List.mem_map.mpr ⟨Fin.tail w, ht, hb ▸ join⟩)
    | true =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨Fin.tail w, ht, hb ▸ join⟩)

open QueryTree

/-- An explicit witness-producing algorithm achieves the lower bound on the empty oracle. -/
theorem exhaustive_search_tight (n : ℕ) :
    let t := scan (words n)
    t.Finds ∧ (∀ o, (t.queries o).length ≤ 2 ^ n) ∧
      (t.queries rejectAll).length = 2 ^ n := by
  dsimp only
  have finds := scan_finds (words n) (mem_words n)
  have upper (o : Bits n → Bool) := (scan_spec (words n) o).2.trans_eq (words_length n)
  have lower := finds.recognizes.negative_lower_bound
  rw [card_bits] at lower
  exact ⟨finds, upper, Nat.le_antisymm (upper _) lower⟩

/-- Read a serial witness in increasing bit order, then pass it to the continuation. -/
def readBits {Q R : Type*} : (n : ℕ) → (Fin n → Q) → (Bits n → QueryTree Q R) → QueryTree Q R
  | 0, _, k => k Fin.elim0
  | n + 1, pos, k => .ask (pos 0) fun b =>
    readBits n (fun i => pos i.succ) (fun tail => k (Fin.cons b tail))

theorem readBits_spec {Q R : Type*} (o : Q → Bool) (n : ℕ) (pos : Fin n → Q)
    (k : Bits n → QueryTree Q R) :
    (readBits n pos k).answer o = (k (fun i => o (pos i))).answer o ∧
    ((readBits n pos k).queries o).length = n + ((k (fun i => o (pos i))).queries o).length := by
  induction n with
  | zero =>
    have he : (Fin.elim0 : Bits 0) = (fun i => o (pos i)) := funext fun i => Fin.elim0 i
    simp [readBits, he]
  | succ n ih =>
    obtain ⟨ha, hl⟩ := ih (fun i => pos i.succ) (fun tail => k (Fin.cons (o (pos 0)) tail))
    have he : Fin.cons (o (pos 0)) (fun i => o (pos i.succ)) = (fun i => o (pos i)) :=
      Fin.cons_self_tail (α := fun _ => Bool) (fun i : Fin (n + 1) => o (pos i))
    rw [he] at ha hl
    refine ⟨ha, ?_⟩
    simp only [readBits, queries, List.length_cons, hl]
    omega

/-- The left port reads one supplied bit. The right port evaluates the assembled candidate. -/
def serialCheck (n : ℕ) : QueryTree (Fin n ⊕ Bits n) Bool :=
  readBits n Sum.inl fun w => check (Sum.inr w)

theorem serialCheck_spec {n : ℕ} (w : Bits n) (o : Bits n → Bool) :
    let ports := Sum.elim w o
    (serialCheck n).answer ports = o w ∧ ((serialCheck n).queries ports).length = n + 1 :=
  readBits_spec (Sum.elim w o) n Sum.inl (fun v => check (Sum.inr v))

/-! ## Replaying an existential proof -/

/-- This is Lean's existential introduction applied to one verified candidate. -/
theorem proofOfCheck {I W : Type*} (V : Verify I W) (x : I) (w : W)
    (accepted : (check w).answer (V x) = true) : ExistsWitness V x :=
  ⟨w, accepted⟩

/-- Replay a supplied witness and return a Lean proof precisely on acceptance. -/
def replayProof {I W : Type*} (V : Verify I W) (x : I) (w : W) :
    Option (PLift (ExistsWitness V x)) :=
  if h : (check w).answer (V x) = true then some ⟨proofOfCheck V x w h⟩ else none

theorem replayProof_isSome {I W : Type*} (V : Verify I W) (x : I) (w : W) :
    (replayProof V x w).isSome = V x w := by
  cases h : V x w <;> simp [replayProof, check, answer, h]

theorem QueryTree.Finds.returns_singleton {W : Type*} [DecidableEq W]
    {t : QueryTree W (Option W)} (h : t.Finds) (w : W) :
    t.answer (singletonOracle w) = some w := by
  cases e : t.answer (singletonOracle w) with
  | none => simpa [singletonOracle] using h.2 _ e w
  | some v =>
    have hv : v = w := of_decide_eq_true (h.1 _ v e)
    exact congrArg some hv

/-- On the same positive input, a supplied proof witness takes one checker call
and any exact blind finder can be forced to use at least two to the width. -/
theorem proof_discovery_gap {n : ℕ} (t : QueryTree (Bits n) (Option (Bits n))) (exactSearch : t.Finds) :
    ∃ w : Bits n,
      (∃! v, singletonOracle w v = true) ∧
      (check w).answer (singletonOracle w) = true ∧
      ((check w).queries (singletonOracle w)).length = 1 ∧
      t.answer (singletonOracle w) = some w ∧
      2 ^ n ≤ (t.queries (singletonOracle w)).length := by
  have pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hk : 2 ^ n - 1 < Fintype.card (Bits n) := by rw [card_bits]; omega
  obtain ⟨w, late⟩ := exactSearch.recognizes.late_singleton hk
  have hw : singletonOracle w w = true := by simp [singletonOracle]
  exact ⟨w, ⟨w, hw, fun _ hv => of_decide_eq_true hv⟩, hw, rfl,
    exactSearch.returns_singleton w, by omega⟩

/-- A public description naming the accepting word supplies a proof term directly. -/
theorem publicWitnessProof {n : ℕ} (w : Bits n) : ∃ v, singletonOracle w v = true :=
  proofOfCheck (fun hidden => singletonOracle hidden) w w (by simp [check, answer, singletonOracle])

/-- With the word available from syntax, a searcher can return it at a leaf. -/
theorem visible_singleton_countermodel {n : ℕ} (w : Bits n) :
    let t : QueryTree (Bits n) (Bits n) := .done w
    singletonOracle w (t.answer (singletonOracle w)) = true ∧
      t.queries (singletonOracle w) = [] := by
  simp [answer, queries, singletonOracle]

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"

end DDF.DeepReality.ComputationalComplexityAndVerificationGaps
