import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import Explorations.Q06.Study
import Explorations.Q16.Study
import Explorations.Q10.Study
import Lean.Util.CollectAxioms

/-!
# Bridge I. Can other people's histories settle who continued?

Read Q08, Q12, Q18 and Q19 alongside this section. The DDF allocation
result used below was written for nonfungible claims. We borrow its mathematics,
not a premise that persons can be exchanged like stock.

A is a set of earlier individuals, B the later claimants. Each row E a is a
finite list of permitted links supplied from outside the matching procedure.
A link can be permissible on the evidence without being true. The model
assumes distinct individuals at each end and survival of each earlier one.
A later arrival need not have an earlier counterpart. Neither the existence
of a consistent identity relation nor the occupant of any slot is assumed.

What can be forced when every local list is ambiguous? Delete a proposed
link. If and only if some finite group would then have too few candidates,
the link is necessary in every account. A stronger result produces an
explanation for that necessity in the original graph. A group has just
enough candidates, and only that earlier individual can take this particular
candidate within the group. The argument allows infinitely many earlier
individuals with finite lists. The certificate of necessity is finite.
-/

namespace DDF.Explorations.Continuity

open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
open Finset

variable {A B : Type*}

/-- Numerical identity is represented by an equivalence relation. Injectivity
of a cross-time assignment is derived here from separation at the two ends. -/
structure Account (E : A → Finset B) (I : Setoid (A ⊕ B)) : Prop where
  earlier : ∀ i j, I.r (.inl i) (.inl j) → i = j
  later : ∀ u v, I.r (.inr u) (.inr v) → u = v
  survival : ∀ i, ∃ u, I.r (.inl i) (.inr u)
  evidence : ∀ i u, I.r (.inl i) (.inr u) → u ∈ E i

def byMap (f : A → B) : Setoid (A ⊕ B) := Setoid.ker (Sum.elim f id)

theorem account_byMap {E : A → Finset B} {f : A → B}
    (inj : Function.Injective f) (ok : ∀ i, f i ∈ E i) : Account E (byMap f) := by
  refine ⟨fun _ _ h => inj h, fun _ _ h => h, fun i => ⟨f i, rfl⟩, ?_⟩
  intro i u h
  exact (show f i = u from h) ▸ ok i

theorem account_assignment {E : A → Finset B} {I : Setoid (A ⊕ B)} (h : Account E I) :
    ∃ f : A → B, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧
      ∀ i u, I.r (.inl i) (.inr u) ↔ f i = u := by
  choose f hf using h.survival
  refine ⟨f, ?_, fun i => h.evidence _ _ (hf i), fun i u => ⟨?_, ?_⟩⟩
  · intro i j same
    exact h.earlier _ _ (I.trans (hf i) (I.symm (same.symm ▸ hf j)))
  · exact fun r => h.later _ _ (I.trans (I.symm (hf i)) r)
  · rintro rfl
    exact hf i

variable [DecidableEq B]

theorem accounts_iff (E : A → Finset B) :
    (∃ I, Account E I) ↔ ∀ S : Finset A, S.card ≤ (S.biUnion E).card := by
  rw [← feasible_iff_hall]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, inj, ok, _⟩ := account_assignment h
    exact ⟨f, inj, ok⟩
  · rintro ⟨f, inj, ok⟩
    exact ⟨byMap f, account_byMap inj ok⟩

variable [DecidableEq A]

def cut (E : A → Finset B) (a : A) (b : B) (i : A) :=
  (E i).filter (fun j => i ≠ a ∨ j ≠ b)

def Required (E : A → Finset B) (a : A) (b : B) : Prop :=
  ∀ I, Account E I → I.r (.inl a) (.inr b)

/-- Use with accounts_iff. A contradictory data set entails anything. -/
theorem delete_iff (E : A → Finset B) (a : A) (b : B) :
    Required E a b ↔ ¬ Feasible (cut E a b) := by
  constructor
  · rintro h ⟨f, inj, ok⟩
    have eq : f a = b := h (byMap f) (account_byMap inj
      (fun i => (mem_filter.mp (ok i)).1))
    exact ((mem_filter.mp (ok a)).2.resolve_left (not_not.mpr rfl)) eq
  · intro veto I h
    obtain ⟨f, inj, ok, link⟩ := account_assignment h
    apply (link a b).mpr
    by_contra ne
    refine veto ⟨f, inj, fun i => mem_filter.mpr ⟨ok i, ?_⟩⟩
    by_cases hi : i = a
    · exact Or.inr (hi ▸ ne)
    · exact Or.inl hi

/-- A finite explanation that can be checked independently of the solver. -/
def Certificate (E : A → Finset B) (a : A) (b : B) (S : Finset A) : Prop :=
  (S.biUnion E).card = S.card ∧ b ∈ S.biUnion E ∧
    ∀ i ∈ S, b ∈ E i → i = a

theorem required_iff_tight {E : A → Finset B} (existsAccount : ∃ I, Account E I)
    (a : A) (b : B) :
    Required E a b ↔ ∃ S, Certificate E a b S := by
  classical
  rw [delete_iff, feasible_iff_hall]
  constructor
  · intro fail
    push Not at fail
    obtain ⟨S, deficit⟩ := fail
    have enough := (accounts_iff E).mp existsAccount S
    have keep : (S.biUnion E).erase b ⊆ S.biUnion (cut E a b) := by
      intro v hv
      obtain ⟨ne, member⟩ := mem_erase.mp hv
      obtain ⟨i, hi, row⟩ := mem_biUnion.mp member
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨row, Or.inr ne⟩⟩
    have included : b ∈ S.biUnion E := by
      by_contra absent
      rw [erase_eq_of_notMem absent] at keep
      exact deficit.not_ge (enough.trans (card_le_card keep))
    have unused : b ∉ S.biUnion (cut E a b) := by
      intro hit
      have sub : S.biUnion E ⊆ S.biUnion (cut E a b) := by
        intro v hv
        by_cases h : v = b
        · exact h.symm ▸ hit
        exact keep (mem_erase.mpr ⟨h,hv⟩)
      exact deficit.not_ge (enough.trans (card_le_card sub))
    have count := card_erase_add_one included
    have weak := card_le_card keep
    refine ⟨S, by omega, included, ?_⟩
    intro i hi row
    by_contra ne
    exact unused (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨row, Or.inl ne⟩⟩)
  · rintro ⟨S, tight, included, only⟩ enough
    have sub : S.biUnion (cut E a b) ⊆ (S.biUnion E).erase b := by
      intro v hv
      obtain ⟨i, hi, row⟩ := mem_biUnion.mp hv
      obtain ⟨orig, changed⟩ := mem_filter.mp row
      refine mem_erase.mpr ⟨?_, mem_biUnion.mpr ⟨i,hi,orig⟩⟩
      intro same
      subst v
      exact (changed.resolve_right (not_not.mpr rfl)) (only i hi orig)
    have count := card_erase_add_one included
    have weak := card_le_card sub
    specialize enough S
    omega

/- The two populations differ only in the evidence for the first two
earlier people. Every earlier individual has several candidates, every
later one has several possible origins and there is room for a newcomer.
A decision about the third earlier individual nevertheless reverses. -/

def panel (p : Bool) : Fin 5 → Finset (Fin 6) :=
  let k : Fin 6 := if p then 2 else 1
  ![{0,k}, {0,k}, {1,2}, {1,2,3,4,5}, {1,2,3,4,5}]

def link (p swapFirst : Bool) : Fin 5 → Fin 6 :=
  let k : Fin 6 := if p then 2 else 1
  ![if swapFirst then k else 0, if swapFirst then 0 else k, if p then 1 else 2, 3, 4]

theorem live_panel (p swapFirst : Bool) : Account (panel p) (byMap (link p swapFirst)) := by
  apply account_byMap
  · exact (show ∀ q r, ∀ i j, link q r i = link q r j → i = j from by decide) p swapFirst
  · exact (show ∀ q r i, link q r i ∈ panel q i from by decide) p swapFirst

theorem both_sides_ambiguous :
    (∀ p i, 2 ≤ (panel p i).card) ∧
    (∀ p b, ∃ i j, i ≠ j ∧ b ∈ panel p i ∧ b ∈ panel p j) := by decide

theorem third_forced (p : Bool) : Required (panel p) 2 (if p then 1 else 2) := by
  apply (required_iff_tight ⟨_, live_panel p false⟩ _ _).mpr
  refine ⟨{0,1,2}, ?_⟩
  cases p <;> unfold Certificate <;> decide

theorem others_open (p : Bool) : ¬ Required (panel p) 0 0 ∧
    ∃ I, Account (panel p) I ∧ I.r (.inl 0) (.inr 0) := by
  refine ⟨fun sure => ?_, byMap (link p false), live_panel p false, ?_⟩
  · have bad : link p true 0 = 0 := sure _ (live_panel p true)
    cases p <;> revert bad <;> decide
  · exact (show link p false 0 = 0 from rfl)

theorem own_row_cannot_decide :
    ¬ ∃ read : Finset (Fin 6) → Fin 6, ∀ p, Required (panel p) 2 (read (panel p 2)) := by
  rintro ⟨read, ok⟩
  have one : link false false 2 = read (panel false 2) := ok false _ (live_panel false false)
  have two : link true false 2 = read (panel true 2) := ok true _ (live_panel true false)
  exact (show (2 : Fin 6) ≠ 1 from by decide) (one.trans two.symm)

end DDF.Explorations.Continuity

/-!
# Bridge II. Exactly which indirect disclosures matter?

Q16 gives a sufficient condition for secrecy under adaptive observation.
It quantifies over every history, including histories which cannot occur.
Here the record can depend on the entire past. No change of input is
assumed to leave the system untouched. We characterize indistinguishability
up to any finite budget using just the histories reachable in one world.

The one-sided statement is deliberate. To look for the first difference,
replay the actual past in the rival. No claim about other pasts is needed.
Every next question is assumed available. Where permission to ask differs,
make refusal, delay or unavailability an observable reply if it is visible.
-/

namespace DDF.Explorations.DynamicAccess

open DDF.Explorations.Q16

variable {W Q O R : Type*}
variable (act : W → List (Q × O) → Q → R) (read : R → O)

def SameThrough (x y : W) (n : ℕ) : Prop :=
  ∀ choose m, m ≤ n → history choose act read x m = history choose act read y m

theorem clock_length (choose : List (Q × O) → Q) (x : W) (n : ℕ) :
    (history choose act read x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

/-- A policy may be changed at one depth without changing its earlier replies. -/
theorem switch_at (choose : List (Q × O) → Q) (x : W) (k : ℕ) (q : Q)
    (m : ℕ) (bound : m ≤ k) :
    history (fun h => if h.length = k then q else choose h) act read x m =
      history choose act read x m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ne : m ≠ k := by omega
    simp only [history, ih (by omega), clock_length, ite_eq_right ne]

/-- It suffices to check next replies on histories reachable in x. Conversely
every violating reply at depth k can be exposed with at most k+1 questions. -/
theorem reachable_iff (x y : W) (n : ℕ) :
    SameThrough act read x y n ↔
      ∀ choose k, k < n → ∀ q,
        let h := history choose act read x k
        read (act x h q) = read (act y h q) := by
  constructor
  · intro same choose k small q
    let alt := fun h : List (Q × O) => if h.length = k then q else choose h
    have old := same alt k small.le
    have next := same alt (k+1) small
    rw [history, history, ← old] at next
    have sw : history alt act read x k = history choose act read x k :=
      switch_at act read choose x k q k le_rfl
    rw [sw] at next
    have pick : alt (history choose act read x k) = q := by
      simp [alt, clock_length]
    rw [pick] at next
    exact congrArg Prod.snd (List.cons.inj next).1
  · intro localLaw choose m bound
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [history, history, ← ih (by omega)]
      have eq := localLaw choose m bound (choose (history choose act read x m))
      dsimp only at eq
      rw [eq]

theorem first_leak (x y : W) (n : ℕ) :
    ¬ SameThrough act read x y (n + 1) ∧ SameThrough act read x y n ↔
      SameThrough act read x y n ∧ ∃ choose q,
        let h := history choose act read x n
        read (act x h q) ≠ read (act y h q) := by
  classical
  constructor
  · rintro ⟨fail, same⟩
    refine ⟨same, ?_⟩
    by_contra! no
    apply fail
    rw [reachable_iff]
    intro choose k hk q
    by_cases now : k = n
    · subst k
      exact Classical.byContradiction (no choose q)
    · exact (reachable_iff act read x y n).mp same choose k (by omega) q
  · rintro ⟨same, choose, q, leak⟩
    exact ⟨fun h => leak ((reachable_iff act read x y (n+1)).mp h choose n
      (Nat.lt_succ_self n) q), same⟩

/-- A counterexample to requiring equality on impossible pasts. The first
difference in the rule needs a previous true reply. There is no first true
reply. Two raw rules therefore differ with no accessible distinction. -/
def sleeping (w : Bool) (h : List (Unit × Bool)) (_ : Unit) : Bool :=
  match h with
  | [] => false
  | (_,v) :: _ => v && w

theorem impossible_past :
    sleeping true [((),true)] () ≠ sleeping false [((),true)] () ∧
    ∀ n, SameThrough sleeping id true false n := by
  refine ⟨by decide, ?_⟩
  have sleep (choose : List (Unit × Bool) → Unit) (k : ℕ) (q : Unit) :
      sleeping true (history choose sleeping id true k) q = false := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      rw [history]
      change (sleeping true _ _ && true) = false
      rw [ih]
      rfl
  intro n
  rw [reachable_iff]
  intro choose k _ q
  dsimp only [id]
  rw [sleep choose k q]
  cases history choose sleeping id true k <;> simp [sleeping]

/-- Both worlds give the same answer to every isolated first query. The
second interaction reveals the hidden bit even with only one possible query. -/
def delayed (w : Bool) (h : List (Unit × Bool)) (_ : Unit) : Bool :=
  if h.isEmpty then false else w

theorem first_response_is_insufficient :
    SameThrough delayed id true false 1 ∧ ¬ SameThrough delayed id true false 2 := by
  have same : SameThrough delayed id true false 1 := by
    rw [reachable_iff]
    intro choose k hk q
    have : k = 0 := by omega
    subst k
    rfl
  exact ⟨same, ((first_leak delayed id true false 1).mpr
    ⟨same, fun _ => (), (), by decide⟩).1⟩

end DDF.Explorations.DynamicAccess

/-!
# Bridge III. A lawful action from partial evidence

Q10 distinguishes an authorized agent from an outcome selector. Add an
access boundary. Multiple reports can come from one world. A single report
can also fit multiple worlds. A rule that uses just the report must choose
an action safe in every compatible world and respect every symmetry of the
report. Both requirements are necessary. Together they suffice.

Use a type of reachable reports, with unattainable inputs removed. Otherwise
covariance on a fictitious report can cause a spurious obstruction. The
result tests existence of a deterministic equivariant rule. It supplies
neither a probability law nor an account of why a possible history happens.
-/

namespace DDF.Explorations.PublicChoice

open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection

section Masked

variable (G : Type*) [Group G] {W V A P : Type*}
  [MulAction G W] [MulAction G V] [MulAction G A] [MulAction G P]

def safe (can : W → V → Prop) (permit : W → A → Prop) (v : V) (a : A) : Prop :=
  ∀ w, can w v → permit w a

theorem common_action_iff (can : W → V → Prop) (permit : W → A → Prop)
    (reports : ∀ (g : G) w v, can w v → can (g • w) (g • v))
    (law : ∀ (g : G) w a, permit w a → permit (g • w) (g • a)) :
    (∃ act : V → A, (∀ w v, can w v → permit w (act v)) ∧
      ∀ (g : G) v, act (g • v) = g • act v) ↔
    ∀ v, ∃ a, (∀ w, can w v → permit w a) ∧ ∀ g : G, g • v = v → g • a = a := by
  have transport : ∀ (g : G) v a, safe can permit v a → safe can permit (g • v) (g • a) := by
    intro g v a ok w seen
    have prior := reports g⁻¹ w _ seen
    rw [inv_smul_smul] at prior
    simpa only [smul_inv_smul] using law g _ a (ok _ prior)
  refine Iff.trans ?_ (selector_iff G (safe can permit) transport)
  exact ⟨fun ⟨f,h,e⟩ => ⟨f,fun v w => h w v,e⟩, fun ⟨f,h,e⟩ => ⟨f,fun w v => h v w,e⟩⟩

/-- The Q10 result for unique credentials still holds across uncertain
reports. An intention affecting the permitted actions would be extra data. -/
theorem named_actor_iff (can : W → V → Prop) (permit : W → A → Prop)
    (worthy : V → P → Prop) (one : ∀ v, ∃! p, worthy v p)
    (respects : ∀ (g : G) v p, worthy v p → worthy (g • v) (g • p))
    (reports : ∀ (g : G) w v, can w v → can (g • w) (g • v))
    (law : ∀ (g : G) w a, permit w a → permit (g • w) (g • a)) :
    (∃ f : V → P × A, (∀ v, worthy v (f v).1 ∧ safe can permit v (f v).2) ∧
      ∀ (g : G) v, f (g • v) = g • f v) ↔
    ∀ v, ∃ a, safe can permit v a ∧ ∀ g : G, g • v = v → g • a = a := by
  rw [Q10.credential_iff G worthy (safe can permit) one respects]
  refine Iff.trans ?_ (common_action_iff G can permit reports law)
  exact ⟨fun ⟨f,h,e⟩ => ⟨f,fun w v => h v w,e⟩, fun ⟨f,h,e⟩ => ⟨f,fun v w => h w v,e⟩⟩

end Masked

/-- Each pair of rival worlds permits a common action. A single report
compatible with all three still admits no action guaranteed to be lawful. -/
theorem pairwise_actions_fail :
    (∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j) ∧
      ¬ ∃ k : Fin 3, safe (fun _ _ => True) (fun i a => a ≠ i) () k := by
  exact ⟨by decide, fun ⟨k,h⟩ => h k trivial rfl⟩

end DDF.Explorations.PublicChoice

/-!
# Bridge IV. Testing a whole network of relabelings

On DDF's balanced qubit, the tag may add information to a context that by
itself has a flip symmetry. Suppose an independently supplied relation on
accessible records states which pairs arise under an exchange of the two
labels. The relation can be many-to-many after information is lost. Every
such exchange must reverse a deterministic selected label, if the proposed
rule respects that exchange. The precise test is absence of a closed walk
with an odd number of exchanges. This is the familiar two-coloring criterion
applied to the records, including possible loops caused by forgotten data.
The triangle example is stronger than the single indistinguishable pair test.

An edge is a comparison across descriptions. It is not a causal journey,
a new physical transition, or a simultaneous measurement of both outcomes.
The sufficiency result concerns these binary exchange constraints alone.
A selector in a more complete theory could face additional principles.
-/

namespace DDF.Explorations.Exchange

open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)

variable {V : Type*} (edge : V → V → Prop)

/-- The final bit records parity. Reversal of a comparison has the same cost. -/
inductive Walk : V → V → Bool → Prop where
  | stay (x) : Walk x x false
  | cross {x y} : edge x y → Walk x y true
  | rev {x y p} : Walk x y p → Walk y x p
  | join {x y z p q} : Walk x y p → Walk y z q → Walk x z (p ^^ q)

def connected : Setoid V where
  r x y := ∃ p, Walk edge x y p
  iseqv := ⟨fun x => ⟨false, .stay x⟩, fun ⟨p,h⟩ => ⟨p,.rev h⟩,
    fun ⟨p,h⟩ ⟨q,k⟩ => ⟨p ^^ q,.join h k⟩⟩

def Respects (f : V → Bool) : Prop := ∀ x y, edge x y → f y = !(f x)

theorem along {f : V → Bool} (ok : Respects edge f) {x y : V} {p : Bool}
    (walk : Walk edge x y p) : f y = (f x ^^ p) := by
  induction walk with
  | stay => simp
  | cross h => simpa using ok _ _ h
  | @rev x y p _ ih =>
    rw [ih]
    cases p <;> cases f x <;> rfl
  | @join x y z p q _ _ ih ij =>
    rw [ij, ih]
    cases p <;> cases q <;> cases f x <;> rfl

/-- No chosen individual is built into the input. The witness uses classical
choice of a basepoint and an orientation in each connected component. -/
theorem orientation_iff :
    (∃ f, Respects edge f) ↔ ∀ x, ¬ Walk edge x x true := by
  classical
  constructor
  · rintro ⟨f, ok⟩ x walk
    have bad := along edge ok walk
    cases e : f x <;> rw [e] at bad <;> contradiction
  · intro no
    let cls := fun x => Quotient.mk (connected edge) x
    let base := fun x => (cls x).out
    have paths : ∀ x, ∃ p, Walk edge (base x) x p :=
      fun x => Quotient.exact (Quotient.out_eq (cls x))
    choose f hf using paths
    refine ⟨f, ?_⟩
    intro x y xy
    have same : cls x = cls y := Quotient.sound (s := connected edge) ⟨true,.cross xy⟩
    have fixed : base x = base y := congrArg Quotient.out same
    have hy := hf y
    rw [← fixed] at hy
    have loop := Walk.join (Walk.join (hf x) (.cross xy)) (.rev hy)
    cases ex : f x <;> cases ey : f y <;> try rfl
    all_goals
      rw [ex,ey] at loop
      exact (no _ loop).elim

/-- Both qubit outcomes have the same nonzero Born weight and the flip is
a genuine symmetry of DDF's calibrated device. Feasibility of a consistent
labeling of the additional records has an independent graph condition. -/
theorem balanced_tags :
    Related (qubitState false) (qubitState false) (Device.measure Z) (Device.measure Z) flip ∧
    (∀ b, (Device.measure Z).prob (qubitState false) b = 1/2) ∧
    ((∃ pick : V → Bool, ∀ v w, edge v w → pick w = flip (pick v)) ↔
      ∀ x, ¬ Walk edge x x true) :=
  ⟨balanced_symmetry, balanced_probability, orientation_iff edge⟩

/-- Three paired calibrations can each visibly change their records yet
admit no common binary rule. Six oriented underlying states suffice. -/
theorem triangle :
    let E := fun i j : Fin 3 => i ≠ j
    (∀ i j, E i j → i ≠ j) ∧ ¬ ∃ f, Respects E f := by
  intro E
  refine ⟨fun _ _ e => e, ?_⟩
  rw [orientation_iff]
  intro clean
  have a : Walk E 0 1 true := .cross (by decide)
  have b : Walk E 1 2 true := .cross (by decide)
  have c : Walk E 2 0 true := .cross (by decide)
  exact clean 0 ((a.join b).join c)

/-- Even when a consistent orientation exists, its complement is another
one. Additional structure is needed to prefer either one. -/
theorem reverse_also {f : V → Bool} (ok : Respects edge f) (v : V) :
    Respects edge (fun x => !(f x)) ∧ (fun x => !(f x)) v ≠ f v := by
  constructor
  · intro i j e
    exact congrArg Bool.not (ok i j e)
  · change (!(f v)) ≠ f v
    cases f v <;> decide

/-- This obstruction can be created by forgetting information. On the
underlying ordered pairs the exchange is an involution and can be oriented.
Keeping just the first endpoint preserves every pairwise difference. -/
abbrev Pair := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}

def exchangePair (p : Pair) : Pair := ⟨(p.val.2,p.val.1), p.property.symm⟩

theorem forgetful_triangle :
    Function.Involutive exchangePair ∧
    (∀ p : Pair, p.val.1 ≠ (exchangePair p).val.1) ∧
    (∃ f : Pair → Bool, ∀ p, f (exchangePair p) = !(f p)) ∧
    ¬ ∃ g : Fin 3 → Bool, ∀ p : Pair, g (exchangePair p).val.1 = !(g p.val.1) := by
  refine ⟨fun _ => rfl, fun p => p.property, ⟨fun p => decide (p.val.1 < p.val.2), ?_⟩, ?_⟩
  · intro p
    rcases lt_or_gt_of_ne p.property with lt | gt
    · simp [exchangePair, lt, lt.asymm]
    · simp [exchangePair, gt, gt.asymm]
  · rintro ⟨g, ok⟩
    exact triangle.2 ⟨g, fun x y h => ok ⟨(x,y),h⟩⟩

/-- An anchor is a separately supplied bit constraint at a record. No
anchor is generated by the orientation theorem. Conflicts are allowed. -/
def Extends (pin : V → Bool → Prop) (f : V → Bool) : Prop :=
  Respects edge f ∧ ∀ x b, pin x b → f x = b

def Agrees (pin : V → Bool → Prop) : Prop :=
  ∀ x y a b p, pin x a → pin y b → Walk edge x y p → b = (a ^^ p)

def Reached (pin : V → Bool → Prop) (x : V) : Prop :=
  ∃ y b, (connected edge).r x y ∧ pin y b

private theorem connected_iff {x y : V} (h : edge x y) (z : V) :
    (connected edge).r x z ↔ (connected edge).r y z := by
  have t : (connected edge).r x y := ⟨true,.cross h⟩
  exact ⟨fun r => (connected edge).trans ((connected edge).symm t) r,
    fun r => (connected edge).trans t r⟩

/-- Choose the orientation independently on each component that needs
reversal. Every old constraint is retained if the anchors agree by parity. -/
theorem extend_iff (pin : V → Bool → Prop) :
    (∃ f, Extends edge pin f) ↔ (∀ x, ¬ Walk edge x x true) ∧ Agrees edge pin := by
  classical
  constructor
  · rintro ⟨f, ok, hits⟩
    refine ⟨(orientation_iff edge).mp ⟨f,ok⟩, ?_⟩
    intro x y a b p ha hb path
    rw [← hits _ _ ha, ← hits _ _ hb]
    exact along edge ok path
  · rintro ⟨clean, consistent⟩
    obtain ⟨f, ok⟩ := (orientation_iff edge).mpr clean
    let need (x : V) := ∃ y b, (connected edge).r x y ∧ pin y b ∧ f y ≠ b
    refine ⟨fun x => if need x then !(f x) else f x, ?_, ?_⟩
    · intro x y h
      have eq : need x ↔ need y := by
        unfold need
        simp only [connected_iff edge h]
      simp only [← eq, ok x y h]
      split <;> rfl
    · intro x a ha
      change (if need x then !(f x) else f x) = a
      by_cases hn : need x
      · rw [ite_eq_left hn]
        obtain ⟨y,b,⟨p,walk⟩,hb,ne⟩ := hn
        have change : f x ≠ a := by
          intro eq
          apply ne
          rw [along edge ok walk, eq, consistent x y a b p ha hb walk]
        cases e : f x <;> cases a <;> first | rfl | exact (change e).elim
      · rw [ite_eq_right hn]
        exact Classical.byContradiction fun conflict =>
          hn ⟨x,a,(connected edge).refl x,ha,conflict⟩

/-- Exactly one orientation requires and suffices that the anchors extend
consistently and meet every component. This does not establish a physical
source of the anchors, or select a run from a probability distribution. -/
theorem unique_extension_iff (pin : V → Bool → Prop) :
    (∃! f, Extends edge pin f) ↔
      ((∀ x, ¬ Walk edge x x true) ∧ Agrees edge pin) ∧ ∀ x, Reached edge pin x := by
  classical
  constructor
  · rintro ⟨f, valid, unique⟩
    refine ⟨(extend_iff edge pin).mp ⟨f,valid⟩, ?_⟩
    intro x
    by_contra unhit
    let g (y : V) := if (connected edge).r y x then !(f y) else f y
    have also : Extends edge pin g := by
      constructor
      · intro i j e
        unfold g
        rw [connected_iff edge e x, valid.1 i j e]
        split <;> rfl
      · intro i b hi
        have apart : ¬ (connected edge).r i x :=
          fun r => unhit ⟨i,b,(connected edge).symm r,hi⟩
        exact (ite_eq_right apart).trans (valid.2 i b hi)
    have impossible : g x = f x := congrFun (unique g also) x
    unfold g at impossible
    rw [ite_eq_left ((connected edge).refl x)] at impossible
    cases eq : f x <;> rw [eq] at impossible <;> contradiction
  · rintro ⟨can, reach⟩
    obtain ⟨f, valid⟩ := (extend_iff edge pin).mpr can
    refine ⟨f,valid,?_⟩
    intro g other
    funext x
    obtain ⟨y,b,⟨_,path⟩,hb⟩ := reach x
    rw [along edge other.1 (.rev path), along edge valid.1 (.rev path),
      other.2 _ _ hb, valid.2 _ _ hb]

open DDF.Explorations.Q16
open DDF.Explorations.DynamicAccess

/-- Join the dynamic test to the exchange test. A deterministic selector
computed from an actual finite record requires a reachable difference in
that very observation protocol. Past-dependent replies are allowed. -/
theorem selection_requires_leak {W Q O R : Type*}
    (act : W → List (Q × O) → Q → R) (read : R → O)
    (choose : List (Q × O) → Q) (pick : List (Q × O) → Bool)
    (x y : W) (n : ℕ)
    (exchange : pick (history choose act read y n) = !(pick (history choose act read x n))) :
    ∃ k < n, let h := history choose act read x k
             read (act x h (choose h)) ≠ read (act y h (choose h)) := by
  classical
  by_contra! no
  have agree (m : ℕ) (le : m ≤ n) :
      history choose act read x m = history choose act read y m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [history, history, ← ih (by omega)]
      let h := history choose act read x m
      have eq : read (act x h (choose h)) = read (act y h (choose h)) :=
        Classical.byContradiction (no m le)
      rw [eq]
  rw [← agree n le_rfl] at exchange
  cases e : pick (history choose act read x n) <;> rw [e] at exchange <;> contradiction

end DDF.Explorations.Exchange

/-!
# Bridge V. How often could a private record be exactly right?

The word "sometimes" changes the physical test. A reliable private report
may say nothing on most trials. Q06 already proves the exact visibility
interval given both complete calibration laws. Here we eliminate almost
all that data. We keep only how often a binary answer is given and how often
it is wrong, averaged over equally likely single-arm preparations. Silence
is a third possible output. Errors are counted over ALL trials.

For coverage a, wrong-answer mass e, and unconditional visibility v, the
upper limit is 1 - a + 2 sqrt(a - e) sqrt(e). Even strongly asymmetric
detectors obey this bound. A symmetric three-output model with just one
additional qubit attains every visibility from zero to the limit. Thus the
bound cannot be improved from these two summaries. At e = 0 it is v+a ≤ 1.

The physics assumes the same balanced, normalized, coherent two-arm setup
and fixed pure conditional tags as Q06. The statistics are unconditional.
These are calibrations of a physical record, including any private detector.
Calling the binary answers "mine" and "yours" requires an independently
established arm-to-owner link. Labels, attention, being known by God, or a
decision to tell someone else do not supply that link.

Compare the established fixed-inconclusive-rate state discrimination problem.
E. Bagan et al., https://arxiv.org/abs/1206.4145
U. Herzog, https://arxiv.org/abs/1206.4412
The statement below is a feasibility region derived from Q06. It ranges
over compatible preparations and residual tags. The cited optimization
problem fixes the input states. No priority claim is made.
-/

namespace DDF.Explorations.PartialReadout

open DDF.Explorations.Q06
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement (Device)

noncomputable section

abbrev Reply := Option Bool

def coverage (p q : Reply → ℝ) : ℝ := 1 - (p none + q none) / 2

def errors (p q : Reply → ℝ) : ℝ := (p (some true) + q (some false)) / 2

def ceiling (a e : ℝ) : ℝ := 1 - a + 2 * Real.sqrt (a - e) * Real.sqrt e

theorem rate_bounds {p q : Reply → ℝ} (hp : Probability p) (hq : Probability q) :
    0 ≤ errors p q ∧ errors p q ≤ coverage p q ∧ coverage p q ≤ 1 ∧
      coverage p q - errors p q = (p (some false) + q (some true)) / 2 := by
  have sumL := hp.2
  have sumR := hq.2
  rw [Fintype.sum_option, Fintype.sum_bool] at sumL sumR
  unfold coverage errors
  have lp := hp.1 (some true)
  have lq := hq.1 (some true)
  have rp := hp.1 (some false)
  have rq := hq.1 (some false)
  have np := hp.1 none
  have nq := hq.1 none
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem silent_term {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Real.sqrt r * Real.sqrt s ≤ (r+s)/2 := by
  nlinarith [Real.sq_sqrt hr, Real.sq_sqrt hs, sq_nonneg (Real.sqrt r - Real.sqrt s)]

/-- The two conclusive terms pair the right-answer amplitudes with those
of the wrong answers. Their total obeys a two-dimensional Cauchy bound. -/
private theorem paired {r s u z : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u) (hz : 0 ≤ z) :
    Real.sqrt r * Real.sqrt u + Real.sqrt s * Real.sqrt z ≤
      2 * Real.sqrt ((r+s)/2) * Real.sqrt ((u+z)/2) := by
  have a : 0 ≤ (r+s)/2 := by positivity
  have b : 0 ≤ (u+z)/2 := by positivity
  have iden :
      (Real.sqrt r * Real.sqrt u + Real.sqrt s * Real.sqrt z)^2 +
      (Real.sqrt r * Real.sqrt z - Real.sqrt s * Real.sqrt u)^2 =
      (2 * Real.sqrt ((r+s)/2) * Real.sqrt ((u+z)/2))^2 := by
    calc
      _ = (Real.sqrt r ^ 2 + Real.sqrt s ^ 2) * (Real.sqrt u ^ 2 + Real.sqrt z ^ 2) := by ring
      _ = _ := by
        rw [Real.sq_sqrt hr, Real.sq_sqrt hs, Real.sq_sqrt hu, Real.sq_sqrt hz,
          mul_pow, mul_pow, Real.sq_sqrt a, Real.sq_sqrt b]
        ring
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    rw [← iden]
    exact le_add_of_nonneg_right (sq_nonneg _))

theorem affinity_ceiling {p q : Reply → ℝ} (hp : Probability p) (hq : Probability q) :
    affinity p q ≤ ceiling (coverage p q) (errors p q) := by
  have blank := silent_term (hp.1 none) (hq.1 none)
  have answers := paired (hp.1 (some false)) (hq.1 (some true))
    (hq.1 (some false)) (hp.1 (some true))
  unfold affinity ceiling
  rw [Fintype.sum_option, Fintype.sum_bool, (rate_bounds hp hq).2.2.2]
  unfold coverage errors
  rw [add_comm (q (some false)) (p (some true))] at answers
  linarith

theorem for_any_instrument {E R : Type*} [Fintype E] [Fintype R] [DecidableEq E]
    (M : Device E R Reply) {t : Bool → E → ℂ} (h : Normalized t) :
    let p := law (readout M t false)
    let q := law (readout M t true)
    visibility t ≤ ceiling (coverage p q) (errors p q) := by
  obtain ⟨n, eq⟩ := readout_invariant M h
  exact eq ▸ (report_bound _).trans
    (affinity_ceiling (law_probability (n false)) (law_probability (n true)))

def symmetric (a e : ℝ) (b : Bool) : Reply → ℝ
  | none => 1 - a
  | some guess => if b = guess then a - e else e

theorem symmetric_valid {a e : ℝ} (he : 0 ≤ e) (ha : e ≤ a) (hu : a ≤ 1)
    (b : Bool) : Probability (symmetric a e b) := by
  constructor
  · rintro (_ | g)
    · exact sub_nonneg.mpr hu
    · simp only [symmetric]
      split
      · exact sub_nonneg.mpr ha
      · exact he
  · rw [Fintype.sum_option, Fintype.sum_bool]
    cases b <;> simp [symmetric]

theorem symmetric_summary (a e : ℝ) (hu : a ≤ 1) :
    coverage (symmetric a e false) (symmetric a e true) = a ∧
    errors (symmetric a e false) (symmetric a e true) = e ∧
    affinity (symmetric a e false) (symmetric a e true) = ceiling a e := by
  unfold coverage errors affinity ceiling
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [symmetric, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hu)]
  exact ⟨by ring, by ring, by ring⟩

/-- Each reported trial is either correct or wrong. A non-answer always
contributes zero to the error mass, even when its rate itself is informative. -/
def Attainable (a e v : ℝ) : Prop :=
  ∃ t : Bool → Reply × Bool → ℂ, Normalized t ∧
    coverage (law (t false)) (law (t true)) = a ∧
    errors (law (t false)) (law (t true)) = e ∧ visibility t = v

theorem attainable_iff (a e v : ℝ) :
    Attainable a e v ↔
      0 ≤ e ∧ e ≤ a ∧ a ≤ 1 ∧ 0 ≤ v ∧ v ≤ ceiling a e := by
  constructor
  · rintro ⟨t,h,rfl,rfl,rfl⟩
    have left := law_probability (h false)
    have right := law_probability (h true)
    obtain ⟨he,ha,hu,_⟩ := rate_bounds left right
    exact ⟨he,ha,hu,norm_nonneg _,(report_bound t).trans (affinity_ceiling left right)⟩
  · rintro ⟨he,ha,hu,hv,top⟩
    obtain ⟨c,r,ap⟩ := symmetric_summary a e hu
    obtain ⟨t, norm, hits, vis⟩ := (calibration_iff (symmetric a e)
      (symmetric_valid he ha hu) v).mpr ⟨hv, by rwa [ap]⟩
    exact ⟨t,norm,by rw [hits,hits,c],by rw [hits,hits,r],vis⟩

theorem perfect_when_answered (a v : ℝ) :
    Attainable a 0 v ↔ 0 ≤ a ∧ 0 ≤ v ∧ a + v ≤ 1 := by
  rw [attainable_iff]
  simp only [ceiling, Real.sqrt_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨_,ha,_,hv,h⟩
    exact ⟨ha,hv,by linarith⟩
  · rintro ⟨ha,hv,h⟩
    exact ⟨le_rfl,ha,by linarith,hv,by linarith⟩

/-- A private answer on one trial in ten, always right when it speaks,
is compatible with 90 percent visibility. At 91 percent it fails. -/
theorem rare_and_exact :
    Attainable (1/10) 0 (9/10) ∧ ¬ Attainable (1/10) 0 (91/100) := by
  norm_num [perfect_when_answered]

/-- A perfectly legible constant name can coexist with full visibility.
Here both calibration arms produce the same name. Interpreting this as an
identification of different owners would be a change of question. -/
theorem same_name_full_visibility :
    ∃ t : Bool → Reply × Bool → ℂ, Normalized t ∧
      (∀ b, law (t b) (some true) = 1) ∧ visibility t = 1 := by
  let p : Bool → Reply → ℝ := fun _ w => if w = some true then 1 else 0
  have valid (b) : Probability (p b) := by
    constructor
    · intro w
      unfold p
      split <;> norm_num
    · simp [p]
  have overlap : affinity (p false) (p true) = 1 := by
    simp [affinity, Fintype.sum_option, p]
  obtain ⟨t, ht, hits, h⟩ := (calibration_iff p valid 1).mpr ⟨zero_le_one, overlap.ge⟩
  exact ⟨t,ht,fun b => by rw [hits]; simp [p], h⟩

end
end DDF.Explorations.PartialReadout

/-!
# Bridge VI. What does rejecting a quantum history cost?

This is the strongest constraint on the proposed research program. Start
with a finite experiment and a set of acceptable records. The least total
variation change needed to support only acceptable records is exactly the
mass originally rejected, provided at least one acceptable record exists.
The sharpness example redistributes that mass. It need not be physically
realizable by the original instrument.

Now give each earlier individual a calibrated readout of the same sharp
quantity on one device. The eligibility of that individual's possible
continuations depends on that readout. We allow a different list per person
and value. No pairwise agreement is assumed. DDF's calibration theorem
forces agreement on outcomes with positive weight. The exact discarded
mass is then the Born weight of those values at which some finite group
has too few possible continuations. This aggregate is independent of how
the device refines its internal record.

A relation between a pointer and an identity list is an explicit additional
premise. It must be justified outside this theorem. The result adjudicates
a proposed link. It does not derive a link from a wavefunction. The result
also leaves room for a hidden refinement inside one observed outcome. If
the observed distribution is unchanged, at least one allowable refinement
must remain over each positive outcome.
-/

namespace DDF.Explorations.HistoryCost

open DDF.Explorations.Q06 (Probability variation)
open DDF.Explorations.Continuity
open DDF.Physics.QuantumCore
open DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
open DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection
open DDF.Physics.QuantumDecoherenceAndMeasurement (qubitState)
open Finset

noncomputable section
open scoped Classical

variable {W : Type*} [Fintype W]

def removed (p : W → ℝ) (ok : W → Prop) (w : W) : ℝ := if ok w then 0 else p w

def loss (p : W → ℝ) (ok : W → Prop) : ℝ := ∑ w, removed p ok w

def Admissible (q : W → ℝ) (ok : W → Prop) : Prop :=
  Probability q ∧ ∀ w, ¬ok w → q w = 0

theorem distance_floor {p q : W → ℝ} {ok : W → Prop}
    (hp : Probability p) (hq : Admissible q ok) :
    loss p ok ≤ variation p q := by
  have point (w : W) : 2 * removed p ok w ≤ |p w - q w| + (p w - q w) := by
    by_cases good : ok w
    · simp only [removed, ite_eq_left good]
      linarith [neg_le_abs (p w - q w)]
    · simp only [removed, ite_eq_right good, hq.2 w good, sub_zero, abs_of_nonneg (hp.1 w)]
      linarith
  have all := sum_le_sum (s := univ) fun w _ => point w
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, hp.2, hq.1.2] at all
  unfold loss variation
  linarith

/-- The lower bound is attained among probability laws on the same finite
set. No claim that a probability reassignment preserves the old device. -/
theorem best_change {p : W → ℝ} {ok : W → Prop}
    (hp : Probability p) (live : ∃ w, ok w) :
    IsLeast {r | ∃ q, Admissible q ok ∧ variation p q = r} (loss p ok) := by
  obtain ⟨a,ha⟩ := live
  let boost (w : W) := if w = a then loss p ok else 0
  have positive : 0 ≤ loss p ok := sum_nonneg fun w _ => by
    unfold removed
    split
    · exact le_rfl
    · exact hp.1 w
  have add : (∑ w, boost w) = loss p ok := by simp [boost]
  let q (w : W) := p w - removed p ok w + boost w
  have bad (w : W) (h : ¬ok w) : q w = 0 := by
    have diff : w ≠ a := by rintro rfl; contradiction
    simp [q, removed, h, boost, diff]
  have extra (w : W) : 0 ≤ boost w := by
    unfold boost
    split
    · exact positive
    · exact le_rfl
  have hq : Admissible q ok := by
    refine ⟨⟨?_, ?_⟩, bad⟩
    · intro w
      by_cases good : ok w
      · simp only [q, removed, ite_eq_left good, sub_zero]
        exact add_nonneg (hp.1 _) (extra _)
      · exact (bad w good).ge
    · unfold q
      rw [sum_add_distrib, sum_sub_distrib, hp.2, add]
      change 1 - loss p ok + loss p ok = 1
      ring
  have value (w : W) : |p w - q w| = removed p ok w + boost w := by
    by_cases good : ok w
    · simp only [q, removed, ite_eq_left good, sub_zero, zero_add, sub_add_cancel_left,
        abs_neg, abs_of_nonneg (extra w)]
    · have diff : w ≠ a := by rintro rfl; contradiction
      simp [bad w good, removed, good, boost, diff, abs_of_nonneg (hp.1 w)]
  refine ⟨⟨q,hq,?_⟩, ?_⟩
  · unfold variation
    simp_rw [value]
    rw [sum_add_distrib, add]
    change (loss p ok + loss p ok) / 2 = loss p ok
    ring
  · rintro _ ⟨r,hr,rfl⟩
    exact distance_floor hp hr

theorem no_loss_iff {p : W → ℝ} (hp : Probability p) (ok : W → Prop) :
    loss p ok = 0 ↔ ∀ w, 0 < p w → ok w := by
  have nn (w : W) : 0 ≤ removed p ok w := by
    unfold removed
    split
    · exact le_rfl
    · exact hp.1 w
  unfold loss
  rw [sum_eq_zero_iff_of_nonneg (fun w _ => nn w)]
  constructor
  · intro zero w pos
    by_contra bad
    have eq := zero w (mem_univ _)
    exact pos.ne' (by simpa [removed, bad] using eq)
  · intro all w _
    by_cases h : ok w
    · simp [removed, h]
    · have eq := le_antisymm (le_of_not_gt (fun hit => h (all w hit))) (hp.1 w)
      simp [removed, h, eq]

variable {S R T A B : Type*} [Fintype S] [DecidableEq S] [Fintype R]
    [Fintype T] [DecidableEq T] [DecidableEq B]

def admits (E : T → A → Finset B) (read : A → W → T) (w : W) : Prop :=
  ∃ I, Account (fun i => E (read i w) i) I

def enough (E : T → A → Finset B) (t : T) : Prop :=
  ∀ s : Finset A, s.card ≤ (s.biUnion (E t)).card

variable {D : Device S R W} {P : ProjectiveMeasurement S T} {read : A → W → T}

theorem record_iff (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) (w : W) (pos : 0 < D.prob ρ w) :
    admits E read w ↔ enough E (read d w) := by
  have equal (i : A) : read i w = read d w := by
    by_contra diff
    exact pos.ne' ((D.zero_iff _ _).mpr (by rw [(cal i).agreement (cal d) diff, Matrix.zero_mul]))
  have eq : (fun i => E (read i w) i) = E (read d w) := by
    funext i
    rw [equal i]
  unfold admits
  rw [eq]
  exact accounts_iff _

private theorem pushed (p : W → ℝ) (q : T → ℝ) (r : W → T)
    (marginal : ∀ t, (∑ w, if r w = t then p w else 0) = q t) (ok : T → Prop) :
    loss p (fun w => ok (r w)) = loss q ok := by
  have one (t) : removed q ok t = ∑ w, if r w = t then removed p (fun u => ok (r u)) w else 0 := by
    unfold removed
    rw [← marginal t]
    split
    · rename_i h
      symm
      apply sum_eq_zero
      intro w _
      split
      · rename_i hw
        simp [hw,h]
      · rfl
    · rename_i h
      refine sum_congr rfl fun w _ => ?_
      split
      · rename_i hw
        simp [hw,h]
      · rfl
  unfold loss
  simp_rw [one]
  rw [sum_comm]
  simp

/-- Exact rejection cost. Even the internal instrument outcomes and
the number of redundant readouts disappear from the right hand side. -/
theorem born_cost (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) :
    loss (D.prob ρ) (admits E read) = loss (fun t => ρ.expect (P.proj t)) (enough E) := by
  refine Eq.trans ?_ (pushed (D.prob ρ) _ (read d) ((cal d).born_marginal ρ) (enough E))
  apply sum_congr rfl
  intro w _
  rcases (D.nonneg ρ w).eq_or_lt with zero | pos
  · simp [removed, ← zero]
  · simp only [removed, record_iff ρ cal E d w pos]

/-- Exact price of a restriction stated on the observed answers. -/
theorem least_cost (ρ : Density S) (cal : ∀ i, D.Calibrated (read i) P)
    (E : T → A → Finset B) (d : A) (live : ∃ w, admits E read w) :
    IsLeast {r | ∃ q, Admissible q (admits E read) ∧ variation (D.prob ρ) q = r}
      (loss (fun t => ρ.expect (P.proj t)) (enough E)) := by
  rw [← born_cost ρ cal E d]
  exact best_change ⟨D.nonneg ρ,D.total ρ⟩ live

/-- Two possibly inaccurate binary readers. Replacing the second answer
by the first changes a rejection rate by at most the disagreement rate.
The calibration errors here use DDF's specified sequential test. -/
theorem imperfect (M : Device S R W) (ρ : Density S) (P : ProjectiveMeasurement S Bool)
    (f g : W → Bool) (test : Bool → Bool → Prop) :
    |loss (M.prob ρ) (fun w => test (f w) (g w)) -
     loss (M.prob ρ) (fun w => test (f w) (f w))| ≤
        2 * (M.errorRate ρ P f + M.errorRate ρ P g) := by
  refine le_trans ?_ (Device.disagreement_bound M ρ P f g)
  unfold loss Device.disagreement
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun w _ => ?_))
  by_cases h : f w = g w
  · simp [removed, h]
  · rw [ite_eq_right h]
    unfold removed
    split <;> split <;> simp [abs_of_nonneg (M.nonneg ρ w), M.nonneg ρ w]

/-- Two earlier individuals. Each has a nonempty list in both cases.
One report gives them only one common possible successor, the other two.
The imbalance is supplied by the list sizes, never inferred from the bit. -/
def slots (b : Bool) (_ : Bool) : Finset (Fin 3) := if b then {1,2} else {0}

theorem both_locally_possible : ∀ b i, (slots b i).Nonempty := by
  intro b i
  cases b
  · exact ⟨0, by simp [slots]⟩
  · exact ⟨1, by simp [slots]⟩

theorem slots_iff (b : Bool) : admits slots (fun _ => id) b ↔ b = true := by
  constructor
  · rintro ⟨I,h⟩
    obtain ⟨f,inj,ok,_⟩ := account_assignment h
    cases b
    · have l : f false = 0 := mem_singleton.mp (ok false)
      have r : f true = 0 := mem_singleton.mp (ok true)
      exact (Bool.false_ne_true (inj (l.trans r.symm))).elim
    · rfl
  · rintro rfl
    let f : Bool → Fin 3 := fun i => if i then 2 else 1
    exact ⟨byMap f, account_byMap
      (show Function.Injective f from by intro i j; cases i <;> cases j <;> decide)
      (by intro i; cases i <;> decide)⟩

/-- Both outcomes are present before imposing the identity restriction.
Keeping only the admitted one has an exact minimal variation cost of 1/2.
This makes an empirically unchanged deterministic filter impossible here. -/
theorem balanced_price :
    let p := (Device.measure Z).prob (qubitState false)
    (∀ b, p b = 1/2) ∧
    IsLeast {r | ∃ q, Admissible q (admits slots (fun _ => id)) ∧ variation p q = r} (1/2) := by
  intro p
  refine ⟨balanced_probability, ?_⟩
  have live : ∃ b, admits slots (fun _ => id) b := ⟨true, (slots_iff true).mpr rfl⟩
  have valid : Probability p :=
    ⟨(Device.measure Z).nonneg (qubitState false), (Device.measure Z).total (qubitState false)⟩
  have half : loss p (admits slots (fun _ => id)) = 1/2 := by
    simp only [loss, Fintype.sum_bool, removed, slots_iff, ↓reduceIte, Bool.false_eq_true]
    simp [p,balanced_probability]
  rw [← half]
  exact best_change valid live

/-- The same price for ANY two readouts separately calibrated to this
observable on the common instrument. Their agreement is derived. The proof
does not postulate either a joint assignment or a surviving outcome. -/
theorem calibrated_price {M : Device Bool R W} {f : Bool → W → Bool}
    (cal : ∀ i, M.Calibrated (f i) Z) :
    let p := M.prob (qubitState false)
    loss p (admits slots f) = 1/2 ∧
      IsLeast {r | ∃ q, Admissible q (admits slots f) ∧ variation p q = r} (1/2) := by
  intro p
  have left : loss p (admits slots f) = 1/2 := by
    have ref : ∀ _ : Bool, (Device.measure Z).Calibrated id Z :=
      fun _ => Device.measure_calibrated Z
    have identical := born_cost (qubitState false) cal slots false
    have base := born_cost (read := fun _ : Bool => id) (qubitState false) ref slots false
    rw [← base] at identical
    rw [show p = M.prob (qubitState false) from rfl, identical]
    simp only [loss, Fintype.sum_bool, removed, slots_iff, ↓reduceIte, Bool.false_eq_true]
    simp [balanced_probability]
  have live : ∃ w, admits slots f w := by
    by_contra! none
    have full : loss p (admits slots f) = 1 := by
      unfold loss removed
      simp only [none, ↓reduceIte]
      exact M.total _
    linarith
  refine ⟨left, ?_⟩
  rw [← left]
  exact best_change ⟨M.nonneg _, M.total _⟩ live

/-- A refinement is a joint distribution with exactly the given record
marginal, carried only by permitted record and hidden-state pairs.
Normalization of the joint table follows from the marginal and hp. -/
def Refines {H : Type*} [Fintype H] (p : W → ℝ) (compatible : W → H → Prop)
    (mass : W → H → ℝ) : Prop :=
  (∀ w h, 0 ≤ mass w h) ∧ (∀ w, ∑ h, mass w h = p w) ∧
    ∀ w h, ¬compatible w h → mass w h = 0

theorem refinement_iff {H : Type*} [Fintype H] {p : W → ℝ} (hp : Probability p)
    (compatible : W → H → Prop) :
    (∃ mass, Refines p compatible mass) ↔ loss p (fun w => ∃ h, compatible w h) = 0 := by
  rw [no_loss_iff hp]
  constructor
  · rintro ⟨m,_,marginal,respect⟩ w pos
    by_contra! empty
    have zero : ∑ h, m w h = 0 := sum_eq_zero fun h _ => respect w h (empty h)
    exact pos.ne' ((marginal w).symm.trans zero)
  · intro fibers
    let m (w : W) (h : H) : ℝ :=
      if pos : 0 < p w then if h = (fibers w pos).choose then p w else 0 else 0
    refine ⟨m,?_,?_,?_⟩
    · intro w h
      unfold m
      split
      · split
        · exact hp.1 w
        · exact le_rfl
      · exact le_rfl
    · intro w
      by_cases pos : 0 < p w
      · simp [m, pos]
      · have zero := le_antisymm (le_of_not_gt pos) (hp.1 w)
        simp [m, zero]
    · intro w h no
      by_cases pos : 0 < p w
      · have neq : h ≠ (fibers w pos).choose := fun eq =>
          no (eq.symm ▸ (fibers w pos).choose_spec)
        simp [m, pos, neq]
      · simp [m, pos]

/-- A single record-compatible refinement per outcome can exist when an
earlier unconditioned identity assignment is impossible. This uses the
live five-person example, with the third person's own evidence unchanged. -/
theorem after_is_weaker_than_before :
    (∀ b, ∃ I, Account (panel b) I) ∧
    (∀ b, 0 < (Device.measure Z).prob (qubitState false) b) ∧
    ¬ ∃ I, ∀ b, Account (panel b) I := by
  refine ⟨fun b => ⟨_,live_panel b false⟩, fun b => by rw [balanced_probability]; norm_num, ?_⟩
  rintro ⟨I,h⟩
  have p : I.r (.inl 2) (.inr 2) := third_forced false I (h false)
  have q : I.r (.inl 2) (.inr 1) := third_forced true I (h true)
  exact (show (2 : Fin 6) ≠ 1 from by decide) ((h true).later _ _ (I.trans (I.symm p) q))

end
end DDF.Explorations.HistoryCost

/-! # Kernel check for every declaration in this compilation unit -/

open Lean in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems := 0
  let mut total := 0
  for (n, info) in (← getEnv).constants.map₂.toList do
    total := total + 1
    if info matches .thmInfo _ then theorems := theorems + 1
    if info matches .axiomInfo _ then throwError "Local axiom {n}"
    for ax in ← collectAxioms n do
      unless permitted.contains ax do throwError "{n} relies on {ax}"
  if theorems == 0 then throwError "No theorem declarations found."
  logInfo m!"Dependency audit passed for {total} local declarations including {theorems} theorem declarations and generated helpers."
