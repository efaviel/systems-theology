import DDF.Reality.TimeCausationAndPersistence
import Mathlib.Data.Set.Finite.Basic

/-!
# Two natures and one subject of predication

A nature supplies a profile. A person bears the nature. This gives two different
equality questions: whether two attributions concern one subject and whether
they evaluate a predicate at one profile. The semantics below keeps both visible.

Facts are indexed by natural numbers. Completeness is relative to the signature
of knowledge and bodily history specified here. A mortal history has a dead
stage, and the human specification also exhibits a transition into that stage.
The final existence theorem concerns satisfiability of these specifications.
-/

namespace DDF.Theology.IncarnationTwoNaturesLogicalConsistency

inductive BodyState where
  | unembodied | well | suffering | dead
  deriving DecidableEq

structure Profile where
  known : ℕ → Set ℕ
  body : ℕ → BodyState

def Omniscient (x : Profile) : Prop := ∀ t k, k ∈ x.known t
def Immortal (x : Profile) : Prop := ∀ t, x.body t ≠ .dead
def Mortal (x : Profile) : Prop := ∃ t, x.body t = .dead
def EmbodiedSuffering (x : Profile) : Prop := ∃ t, x.body t = .suffering

/-- Each stock of knowledge is finite. Earlier knowledge persists, and at
least one step strictly increases the stock. -/
structure FiniteGrowth (x : Profile) : Prop where
  finiteAt : ∀ t, (x.known t).Finite
  retains : Monotone x.known
  grows : ∃ t, x.known t ⊂ x.known (t + 1)

structure DivineNature (x : Profile) : Prop where
  knowledge : Omniscient x
  immortality : Immortal x
  impassible : ∀ t, x.body t ≠ .suffering

structure HumanNature (x : Profile) : Prop where
  knowledge : FiniteGrowth x
  passion : ∃ t, x.body t = .suffering ∧ x.body (t + 1) = .dead

/-- At every stage there is a fact that separates the two profiles. The human
also acquires a specific fact between two successive stages. -/
theorem knowledge_separation {d h : Profile} (hd : DivineNature d) (hh : HumanNature h) :
    (∀ t, (d.known t).Infinite ∧ ∃ k, k ∈ d.known t ∧ k ∉ h.known t) ∧
      ∃ t k, k ∉ h.known t ∧ k ∈ h.known (t + 1) := by
  constructor
  · intro t
    have full : d.known t = Set.univ := Set.eq_univ_of_forall (hd.knowledge t)
    obtain ⟨k, hk⟩ := (hh.knowledge.finiteAt t).exists_notMem
    exact ⟨full ▸ Set.infinite_univ, k, hd.knowledge t k, hk⟩
  · obtain ⟨t, ht⟩ := hh.knowledge.grows
    obtain ⟨k, hnew, hold⟩ := (Set.ssubset_iff_of_subset (hh.knowledge.retains
      (Nat.le_succ t))).mp ht
    exact ⟨t, k, hold, hnew⟩

/-- A nature token has one bearer and one profile. The designated tokens can
coincide in the ambient semantics, and their bearers can differ. -/
structure Frame (Person Nature : Type*) where
  divine : Nature
  human : Nature
  bearer : Nature → Person
  profile : Nature → Profile

namespace Frame

variable {Person Nature : Type*} (m : Frame Person Nature)

def HasVia (p : Person) (n : Nature) (P : Profile → Prop) : Prop :=
  m.bearer n = p ∧ P (m.profile n)

def Complete : Prop := DivineNature (m.profile m.divine) ∧ HumanNature (m.profile m.human)

def Realizes (p : Person) : Prop :=
  m.HasVia p m.divine DivineNature ∧ m.HasVia p m.human HumanNature

def MonophysiteCollapse : Prop := m.divine = m.human

def NestorianSplit : Prop :=
  ∃ p q, m.HasVia p m.divine DivineNature ∧ m.HasVia q m.human HumanNature ∧ p ≠ q

/-- Common ownership is exactly what is needed, in addition to both complete
profiles, for existence and uniqueness of the subject of both predications. -/
theorem unique_realizer_iff :
    (∃! p, m.Realizes p) ↔ m.Complete ∧ m.bearer m.divine = m.bearer m.human := by
  constructor
  · rintro ⟨p, ⟨⟨hd, d⟩, ⟨hh, h⟩⟩, _⟩
    exact ⟨⟨d, h⟩, hd.trans hh.symm⟩
  · rintro ⟨⟨d, h⟩, same⟩
    exact ⟨m.bearer m.divine, ⟨⟨rfl, d⟩, ⟨same.symm, h⟩⟩, fun _ hp => hp.1.1.symm⟩

/-- Opposite predications about one person can be witnessed by some predicate
exactly when both tokens belong to that person and their profiles differ. -/
theorem opposition_iff (p : Person) (n k : Nature) :
    (∃ P : Profile → Prop, m.HasVia p n P ∧ m.HasVia p k (fun x => ¬ P x)) ↔
      m.bearer n = p ∧ m.bearer k = p ∧ m.profile n ≠ m.profile k := by
  constructor
  · rintro ⟨P, ⟨hn, pos⟩, ⟨hk, neg⟩⟩
    exact ⟨hn, hk, fun eq => neg (eq ▸ pos)⟩
  · rintro ⟨hn, hk, ne⟩
    exact ⟨(· = m.profile n), ⟨hn, rfl⟩, ⟨hk, Ne.symm ne⟩⟩

/-- A predicate can be expressed solely as a predicate of persons if and
only if it agrees on every pair of natures borne by the same person. -/
theorem descends_to_person_iff (P : Profile → Prop) :
    (∃ Q : Person → Prop, ∀ n, Q (m.bearer n) ↔ P (m.profile n)) ↔
      ∀ n k, m.bearer n = m.bearer k → (P (m.profile n) ↔ P (m.profile k)) := by
  constructor
  · rintro ⟨Q, hQ⟩ n k same
    calc
      P (m.profile n) ↔ Q (m.bearer n) := (hQ n).symm
      _ ↔ Q (m.bearer k) := by rw [same]
      _ ↔ P (m.profile k) := hQ k
  · intro agrees
    refine ⟨fun p => ∃ n, m.HasVia p n P, fun k => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn, pos⟩
      exact (agrees n k hn).mp pos
    · exact fun pos => ⟨k, rfl, pos⟩

/-- The complete profiles themselves force distinction of the nature tokens,
even in frames where nothing requires the tokens to be distinct. -/
theorem complete_excludes_collapse (hc : m.Complete) : ¬ m.MonophysiteCollapse := by
  obtain ⟨k, yes, no⟩ := ((knowledge_separation hc.1 hc.2).1 0).2
  intro same
  exact no (show k ∈ (m.profile m.human).known 0 from
    (congrArg (fun n => (m.profile n).known 0) same) ▸ yes)

/-- In the presence of complete profiles, a split is precisely a difference
of numerical bearers. Distinct descriptions alone do not imply a split. -/
theorem split_iff_distinct_bearers (hc : m.Complete) :
    m.NestorianSplit ↔ m.bearer m.divine ≠ m.bearer m.human := by
  constructor
  · rintro ⟨p, q, dp, hq, ne⟩ same
    exact ne (dp.1.symm.trans (same.trans hq.1))
  · exact fun ne => ⟨_, _, ⟨rfl, hc.1⟩, ⟨rfl, hc.2⟩, ne⟩

/-- Unpacking one realization gives opposite evaluations of immortality and
omniscience at two respects, including positive human suffering and death. -/
theorem qualified_predications {p : Person} (hp : m.Realizes p) :
    (m.HasVia p m.divine Omniscient ∧ m.HasVia p m.human (fun x => ¬ Omniscient x)) ∧
    (m.HasVia p m.divine Immortal ∧ m.HasVia p m.human (fun x => ¬ Immortal x)) ∧
    m.HasVia p m.human FiniteGrowth ∧ m.HasVia p m.human Mortal ∧
    m.HasVia p m.human EmbodiedSuffering := by
  obtain ⟨⟨dp, d⟩, ⟨hp', h⟩⟩ := hp
  obtain ⟨k, _, missing⟩ := ((knowledge_separation d h).1 0).2
  obtain ⟨t, pain, death⟩ := h.passion
  exact ⟨⟨⟨dp, d.knowledge⟩, hp', fun all => missing (all 0 k)⟩,
    ⟨⟨dp, d.immortality⟩, hp', fun never => never (t + 1) death⟩,
    ⟨hp', h.knowledge⟩, ⟨hp', t + 1, death⟩, ⟨hp', t, pain⟩⟩

/-- The two opposite qualified evaluations obstruct *every* proposed
person-only interpretation that purports to recover both truth values. -/
theorem immortality_cannot_descend {p : Person} (hp : m.Realizes p) :
    ¬ ∃ Q : Person → Prop, ∀ n, Q (m.bearer n) ↔ Immortal (m.profile n) := by
  intro descends
  have ⟨pos, neg⟩ := (m.qualified_predications hp).2.1
  have agrees := (m.descends_to_person_iff Immortal).mp descends
  exact neg.2 ((agrees m.divine m.human (pos.1.trans neg.1.symm)).mp pos.2)

open DDF.Reality.TimeCausationAndPersistence

/-- When the two attributions are reported at different stages, the
persistence relation decides exactly whether they concern one realizer. -/
theorem unique_realizer_at_stages_iff {S T N : Type*} [Preorder T] [PersistenceModel S T]
    (f : Frame (Bearer S) N) {s t : S}
    (hd : f.HasVia (bearerOf s) f.divine DivineNature)
    (hh : f.HasVia (bearerOf t) f.human HumanNature) :
    (∃! p, f.Realizes p) ↔ SameBearer s t := by
  rw [f.unique_realizer_iff]
  constructor
  · rintro ⟨_, same⟩
    exact Quotient.exact (hd.1.symm.trans (same.trans hh.1))
  · intro same
    exact ⟨⟨hd.2, hh.2⟩, hd.1.trans ((Quotient.sound same).trans hh.1.symm)⟩

end Frame

/-- There is another person in the domain, so uniqueness of the common
bearer will require more than the cardinality of the person type. -/
inductive Person where
  | christ | neighbor
  deriving DecidableEq

inductive Nature where
  | divine | human
  deriving DecidableEq

def divineProfile : Profile where
  known := fun _ => Set.univ
  body := fun _ => .unembodied

/-- Learning continues up to a positive cutoff. The subject suffers at the
cutoff and dies at the next stage. The knowledge sets then remain constant. -/
def humanProfile (delay : ℕ) : Profile where
  known t := {k | k ≤ min t (delay + 1)}
  body t := if t < delay + 1 then .well else if t = delay + 1 then .suffering else .dead

/-- Exact growth criterion, including comparisons across the cutoff. -/
theorem human_knowledge_strict_iff (delay t u : ℕ) :
    (humanProfile delay).known t ⊂ (humanProfile delay).known u ↔
      t < u ∧ t < delay + 1 := by
  rw [Set.ssubset_iff_exists]
  constructor
  · rintro ⟨_, k, later, earlier⟩
    change k ≤ min u (delay + 1) at later
    change ¬ k ≤ min t (delay + 1) at earlier
    omega
  · rintro ⟨htu, htd⟩
    constructor
    · intro k hk
      change k ≤ min t (delay + 1) at hk
      change k ≤ min u (delay + 1)
      omega
    · refine ⟨t + 1, ?_, ?_⟩
      · change t + 1 ≤ min u (delay + 1)
        omega
      · change ¬ t + 1 ≤ min t (delay + 1)
        omega

def incarnation (delay : ℕ) : Frame Person Nature where
  divine := .divine
  human := .human
  bearer := fun _ => .christ
  profile
    | .divine => divineProfile
    | .human => humanProfile delay

theorem incarnation_complete (delay : ℕ) : (incarnation delay).Complete := by
  constructor
  · exact ⟨fun _ _ => Set.mem_univ _,
      fun _ => (by decide : BodyState.unembodied ≠ .dead),
      fun _ => (by decide : BodyState.unembodied ≠ .suffering)⟩
  · change HumanNature (humanProfile delay)
    constructor
    · refine ⟨fun t => Set.finite_le_nat (min t (delay + 1)), ?_, ?_⟩
      · intro t u htu k hk
        change k ≤ min t (delay + 1) at hk
        change k ≤ min u (delay + 1)
        omega
      · exact ⟨0, (human_knowledge_strict_iff delay 0 1).mpr (by omega)⟩
    · exact ⟨delay + 1, by simp [humanProfile], by simp [humanProfile]⟩

/-- There is exactly one realizer, with both complete profiles. At this
person, the named qualifications hold, neither deformation holds, and for
every predicate a contradiction at one and the same respect is impossible. -/
theorem chalcedonian_logical_consistency (delay : ℕ) :
    let m := incarnation delay
    (∃! p, m.Realizes p) ∧ m.Realizes .christ ∧
    m.HasVia .christ .divine Omniscient ∧ m.HasVia .christ .divine Immortal ∧
    m.HasVia .christ .human FiniteGrowth ∧ m.HasVia .christ .human Mortal ∧
    m.HasVia .christ .human EmbodiedSuffering ∧
    (∀ n (P : Profile → Prop),
      ¬ (m.HasVia .christ n P ∧ m.HasVia .christ n (fun x => ¬ P x))) ∧
    ¬ m.MonophysiteCollapse ∧ ¬ m.NestorianSplit := by
  let m := incarnation delay
  have hc : m.Complete := incarnation_complete delay
  have hp : m.Realizes .christ := ⟨⟨rfl, hc.1⟩, ⟨rfl, hc.2⟩⟩
  obtain ⟨⟨all, _⟩, ⟨imm, _⟩, grows, dies, suffers⟩ := m.qualified_predications hp
  refine ⟨m.unique_realizer_iff.mpr ⟨hc, rfl⟩, hp, all, imm, grows, dies, suffers,
    ?_, m.complete_excludes_collapse hc, fun split => (m.split_iff_distinct_bearers hc).mp split rfl⟩
  intro n P pair
  exact ((m.opposition_iff .christ n n).mp ⟨P, pair⟩).2.2 rfl

/-- There is just one token in the entire domain of natures. Its profile
satisfies the full divine specification. -/
def collapsed : Frame Person Unit where
  divine := ()
  human := ()
  bearer := fun _ => .christ
  profile := fun _ => divineProfile

theorem collapsed_countermodel :
    let m := collapsed
    m.MonophysiteCollapse ∧ m.bearer m.divine = m.bearer m.human ∧
    m.HasVia .christ m.divine DivineNature ∧ ¬ m.Complete ∧
    (¬ ∃ p n, m.HasVia p n HumanNature) ∧ ¬ ∃ p, m.Realizes p := by
  let m := collapsed
  have divine : DivineNature (m.profile m.divine) := (incarnation_complete 0).1
  have incomplete : ¬ m.Complete := fun hc => m.complete_excludes_collapse hc rfl
  have noHuman : ¬ ∃ p n, m.HasVia p n HumanNature := by
    rintro ⟨p, n, _, h⟩
    exact incomplete ⟨divine, h⟩
  exact ⟨rfl, rfl, ⟨rfl, divine⟩, incomplete, noHuman,
    fun ⟨p, _, h⟩ => noHuman ⟨p, m.human, h⟩⟩

/-- Changing only the bearer assignment preserves both complete profiles. -/
def divided (delay : ℕ) : Frame Person Nature :=
  { incarnation delay with bearer := fun | .divine => .christ | .human => .neighbor }

theorem divided_countermodel (delay : ℕ) :
    let m := divided delay
    m.Complete ∧ ¬ m.MonophysiteCollapse ∧ m.NestorianSplit ∧ ¬ ∃ p, m.Realizes p := by
  let m := divided delay
  have hc : m.Complete := incarnation_complete delay
  have distinct : m.bearer m.divine ≠ m.bearer m.human :=
    (by decide : Person.christ ≠ .neighbor)
  refine ⟨hc, m.complete_excludes_collapse hc, (m.split_iff_distinct_bearers hc).mpr distinct, ?_⟩
  rintro ⟨_, d, h⟩
  exact distinct (d.1.trans h.1.symm)

end DDF.Theology.IncarnationTwoNaturesLogicalConsistency
