import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Coalition rigidity, intersecting quorums, stage dilemmas, and trap basins

Foundational abstractions for collective decision rigidity, quorum-based agreement under faults,
symmetric two-player stage dilemmas, and positively invariant trap basins:

1. **Finite coalition-filter ultrafilter rigidity**: any decisive family of coalitions closed under
   supersets and binary intersection that excludes `∅` and decides every coalition against its
   complement defines a Mathlib `Ultrafilter`. On any finite electorate it collapses to a unique
   dictator, precluding permutation-invariant (anonymous) decisive families on every finite
   electorate of size at least two.
2. **Intersecting-quorum safety and availability thresholds**: pairwise quorum overlap of at least
   `f + 1` members under at most `f` faulty members forces an honest common witness and unique
   certified verdicts. Combined with availability under `f` withholding faults (`q ≤ n - f`),
   a safe and available quorum threshold exists if and only if `3 * f < n`.
3. **Canonical stage Prisoner's Dilemma and trap basins**: a universe-polymorphic `Dilemma K`
   over any linearly ordered payoff carrier `K` establishes strict dominance of defection alongside
   strict Pareto superiority of mutual cooperation; `TrapBasin S U` formalizes positive invariance
   under internal controls, unreachability of disjoint targets, necessity of exogenous controls for
   escape, and autonomous post-withdrawal persistence in a disjoint restored basin.
-/

namespace DDF.Foundations.CoalitionRigidity

/-! ## Section 1: Finite Coalition-Filter Ultrafilter Rigidity -/

/-- A decisive family of coalitions over a voter type `I`: a proper, upward-closed,
intersection-closed family that decides every coalition against its complement. -/
structure DecisiveFamily (I : Type*) where
  sets : Set (Set I)
  empty_not_mem : ∅ ∉ sets
  univ_mem : Set.univ ∈ sets
  upward : ∀ {s t : Set I}, s ∈ sets → s ⊆ t → t ∈ sets
  inter_mem : ∀ {s t : Set I}, s ∈ sets → t ∈ sets → s ∩ t ∈ sets
  compl_or : ∀ s : Set I, s ∈ sets ∨ sᶜ ∈ sets

namespace DecisiveFamily

/-- Reconstruct a decisive coalition family from any Mathlib `Ultrafilter`. -/
def ofUltrafilter {I : Type*} (u : Ultrafilter I) : DecisiveFamily I where
  sets := u.toFilter.sets
  empty_not_mem := Ultrafilter.empty_notMem (f := u)
  univ_mem := u.toFilter.univ_sets
  upward := u.toFilter.sets_of_superset
  inter_mem := u.toFilter.inter_sets
  compl_or := u.mem_or_compl_mem

variable {I : Type*} (𝒟 : DecisiveFamily I)

/-- The underlying Mathlib `Filter` determined by a decisive coalition family. -/
def toFilter : Filter I where
  sets := 𝒟.sets
  univ_sets := 𝒟.univ_mem
  sets_of_superset := 𝒟.upward
  inter_sets := 𝒟.inter_mem

/-- Every decisive coalition family canonically induces a Mathlib `Ultrafilter`. -/
def toUltrafilter : Ultrafilter I :=
  Ultrafilter.ofComplNotMemIff 𝒟.toFilter fun s =>
    ⟨fun hsc => (𝒟.compl_or s).resolve_right hsc,
      fun hs hsc => 𝒟.empty_not_mem (Set.inter_compl_self s ▸ 𝒟.inter_mem hs hsc)⟩

@[simp] theorem mem_toFilter (s : Set I) : s ∈ 𝒟.toFilter ↔ s ∈ 𝒟.sets :=
  Iff.rfl

@[simp] theorem mem_toUltrafilter (s : Set I) : s ∈ 𝒟.toUltrafilter ↔ s ∈ 𝒟.sets :=
  Iff.rfl

@[simp] theorem toUltrafilter_ofUltrafilter (u : Ultrafilter I) :
    (ofUltrafilter u).toUltrafilter = u :=
  Ultrafilter.ext fun _ => Iff.rfl

@[simp] theorem ofUltrafilter_toUltrafilter :
    ofUltrafilter 𝒟.toUltrafilter = 𝒟 := by
  cases 𝒟
  rfl

/-- Exclusive complementation: a coalition's complement is decisive iff the coalition is not. -/
theorem compl_mem_iff_notMem (s : Set I) : sᶜ ∈ 𝒟.sets ↔ s ∉ 𝒟.sets :=
  Ultrafilter.compl_mem_iff_notMem (f := 𝒟.toUltrafilter)

/-- Every decisive coalition is nonempty. -/
theorem nonempty_of_mem {s : Set I} (hs : s ∈ 𝒟.sets) : s.Nonempty :=
  Ultrafilter.nonempty_of_mem (f := 𝒟.toUltrafilter) hs

/-- Primality: a union of two coalitions is decisive iff at least one of them is decisive. -/
theorem union_mem_iff (s t : Set I) : s ∪ t ∈ 𝒟.sets ↔ s ∈ 𝒟.sets ∨ t ∈ 𝒟.sets :=
  Ultrafilter.union_mem_iff (f := 𝒟.toUltrafilter)

/-- A decisive coalition family is anonymous when every permutation of voters preserves
decisiveness. -/
def IsAnonymous : Prop :=
  ∀ (e : Equiv.Perm I) (s : Set I), s ∈ 𝒟.sets → e '' s ∈ 𝒟.sets

/-- Point generation equivalence: `𝒟.toUltrafilter = pure d` iff `d` is a dictator for `𝒟`. -/
theorem toUltrafilter_eq_pure_iff (d : I) :
    𝒟.toUltrafilter = pure d ↔ ∀ s : Set I, s ∈ 𝒟.sets ↔ d ∈ s := by
  constructor
  · intro h s
    change s ∈ 𝒟.toUltrafilter ↔ d ∈ s
    rw [h]
    exact Ultrafilter.mem_pure
  · intro h
    exact Ultrafilter.ext fun s => (h s).trans Ultrafilter.mem_pure.symm

/-- A voter `d` is a dictator for `𝒟` iff the singleton coalition `{d}` is decisive. -/
theorem singleton_mem_iff_dictator (d : I) :
    {d} ∈ 𝒟.sets ↔ ∀ s : Set I, s ∈ 𝒟.sets ↔ d ∈ s := by
  constructor
  · intro hsing s
    constructor
    · intro hs
      by_contra hnd
      exact 𝒟.empty_not_mem (Set.singleton_inter_eq_empty.mpr hnd ▸ 𝒟.inter_mem hsing hs)
    · intro hd
      exact 𝒟.upward hsing (Set.singleton_subset_iff.mpr hd)
  · intro h
    exact (h {d}).mpr (Set.mem_singleton d)

end DecisiveFamily

/-- **Finite Coalition-Ultrafilter Dictatorship Collapse.**
Every decisive coalition family on a finite electorate `I` collapses to a unique dictator
`d : I` such that a coalition is decisive if and only if it contains `d`. -/
theorem coalition_ultrafilter_dictator {I : Type*} [Finite I] (𝒟 : DecisiveFamily I) :
    ∃! d : I, ∀ s : Set I, s ∈ 𝒟.sets ↔ d ∈ s := by
  obtain ⟨d, hd⟩ := Ultrafilter.eq_pure_of_finite 𝒟.toUltrafilter
  refine ⟨d, (𝒟.toUltrafilter_eq_pure_iff d).mp hd, fun e he => ?_⟩
  exact Ultrafilter.pure_injective (((𝒟.toUltrafilter_eq_pure_iff e).mpr he).symm.trans hd)

/-- **Anonymity Impossibility on Finite Nontrivial Electorates.**
No decisive coalition family on a finite nontrivial electorate `I` can be invariant under all
voter permutations. -/
theorem no_anonymous_decisiveFamily {I : Type*} [Finite I] [Nontrivial I]
    (𝒟 : DecisiveFamily I)
    (hanon : ∀ (e : Equiv.Perm I) (s : Set I), s ∈ 𝒟.sets → e '' s ∈ 𝒟.sets) :
    False := by
  classical
  obtain ⟨d, hd, _⟩ := coalition_ultrafilter_dictator 𝒟
  obtain ⟨e, hed⟩ := exists_ne d
  have hsing : ({d} : Set I) ∈ 𝒟.sets := (hd {d}).mpr (Set.mem_singleton d)
  have hswap : Equiv.swap d e '' ({d} : Set I) ∈ 𝒟.sets := hanon (Equiv.swap d e) {d} hsing
  rw [Set.image_singleton, Equiv.swap_apply_left] at hswap
  have hd_in_e : d ∈ ({e} : Set I) := (hd {e}).mp hswap
  exact hed (Set.mem_singleton_iff.mp hd_in_e).symm

/-- Cardinality form of `no_anonymous_decisiveFamily`: no decisive coalition family on a finite
electorate with `2 ≤ Fintype.card I` can be anonymous. -/
theorem no_anonymous_decisiveFamily_of_two_le_card {I : Type*} [Fintype I]
    (hcard : 2 ≤ Fintype.card I) (𝒟 : DecisiveFamily I)
    (hanon : ∀ (e : Equiv.Perm I) (s : Set I), s ∈ 𝒟.sets → e '' s ∈ 𝒟.sets) :
    False :=
  @no_anonymous_decisiveFamily I _ (Fintype.one_lt_card_iff_nontrivial.mp (by omega)) 𝒟 hanon

/-- Ultrafilter form of anonymity impossibility: no ultrafilter on a finite nontrivial carrier
is invariant under all permutations. -/
theorem no_anonymous_ultrafilter {I : Type*} [Finite I] [Nontrivial I]
    (u : Ultrafilter I)
    (hanon : ∀ (e : Equiv.Perm I) (s : Set I), s ∈ u → e '' s ∈ u) :
    False :=
  no_anonymous_decisiveFamily (DecisiveFamily.ofUltrafilter u) hanon

/-- Fiberwise dictatorship collapse: any world-indexed family of decisive coalition families
over a finite domain `I` selects a unique generating individual at each world `w`. -/
theorem fiberwise_coalition_dictator {W I : Type*} [Finite I]
    (𝒟 : W → DecisiveFamily I) (w : W) :
    ∃! d : I, ∀ s : Set I, s ∈ (𝒟 w).sets ↔ d ∈ s :=
  coalition_ultrafilter_dictator (𝒟 w)

/-! ## Section 2: Intersecting-Quorum Safety and Availability Thresholds -/

/-- Every pair of quorums in `Q` overlaps in at least `k` members. -/
def PairwiseOverlap {I : Type*} [DecidableEq I] (Q : Finset (Finset I)) (k : ℕ) : Prop :=
  ∀ A ∈ Q, ∀ B ∈ Q, k ≤ (A ∩ B).card

/-- **Honest Overlap Witness.**
If every pair of quorums in `Q` overlaps in at least `f + 1` members and at most `f` members
are faulty (`bad`), then any two quorums `A, B ∈ Q` share at least one honest member. -/
theorem quorum_overlap_honest_witness {I : Type*} [DecidableEq I]
    {Q : Finset (Finset I)} {bad : Finset I} {f : ℕ}
    (hover : PairwiseOverlap Q (f + 1)) (hbad : bad.card ≤ f)
    {A B : Finset I} (hA : A ∈ Q) (hB : B ∈ Q) :
    ∃ i ∈ A ∩ B, i ∉ bad := by
  have hcard : f + 1 ≤ (A ∩ B).card := hover A hA B hB
  have hle : (A ∩ B).card - bad.card ≤ ((A ∩ B) \ bad).card := Finset.le_card_sdiff bad (A ∩ B)
  have hpos : 0 < ((A ∩ B) \ bad).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨hinter, hgood⟩ := Finset.mem_sdiff.mp hi
  exact ⟨i, hinter, hgood⟩

/-- **Quorum-Certified Verdict Agreement.**
Under pairwise overlap `f + 1` and fault budget `bad.card ≤ f`, if every honest member
(`i ∉ bad`) certifies at most one verdict, then any two quorums `A, B ∈ Q` certifying verdicts
`v₁` and `v₂` must agree (`v₁ = v₂`). -/
theorem quorum_certified_agreement {I V : Type*} [DecidableEq I]
    {Q : Finset (Finset I)} {bad : Finset I} {f : ℕ} {cert : I → V → Prop}
    (hover : PairwiseOverlap Q (f + 1)) (hbad : bad.card ≤ f)
    (hhonest : ∀ i, i ∉ bad → ∀ v₁ v₂, cert i v₁ → cert i v₂ → v₁ = v₂)
    {A B : Finset I} (hA : A ∈ Q) (hB : B ∈ Q)
    {v₁ v₂ : V} (hcA : ∀ i ∈ A, cert i v₁) (hcB : ∀ i ∈ B, cert i v₂) :
    v₁ = v₂ := by
  obtain ⟨i, hi, hgood⟩ := quorum_overlap_honest_witness hover hbad hA hB
  obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
  exact hhonest i hgood v₁ v₂ (hcA i hiA) (hcB i hiB)

/-- Committee-scoped variant of `quorum_certified_agreement` for quorums contained in a finite
committee `M` where honesty is assumed for members of `M \ bad`. -/
theorem quorum_certified_agreement_on {I V : Type*} [DecidableEq I]
    {M : Finset I} {Q : Finset (Finset I)} {bad : Finset I} {f : ℕ} {cert : I → V → Prop}
    (hsub : ∀ A ∈ Q, A ⊆ M) (hover : PairwiseOverlap Q (f + 1)) (hbad : bad.card ≤ f)
    (hhonest : ∀ i ∈ M, i ∉ bad → ∀ v₁ v₂, cert i v₁ → cert i v₂ → v₁ = v₂)
    {A B : Finset I} (hA : A ∈ Q) (hB : B ∈ Q)
    {v₁ v₂ : V} (hcA : ∀ i ∈ A, cert i v₁) (hcB : ∀ i ∈ B, cert i v₂) :
    v₁ = v₂ := by
  obtain ⟨i, hi, hgood⟩ := quorum_overlap_honest_witness hover hbad hA hB
  obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
  exact hhonest i (hsub A hA hiA) hgood v₁ v₂ (hcA i hiA) (hcB i hiB)

/-- Inclusion-exclusion overlap lower bound for two subsets of an ambient finite committee `M`. -/
theorem card_inter_ge_of_subset_card_ge {I : Type*} [DecidableEq I]
    {M A B : Finset I} {a b : ℕ}
    (hAM : A ⊆ M) (hBM : B ⊆ M) (ha : a ≤ A.card) (hb : b ≤ B.card) :
    a + b - M.card ≤ (A ∩ B).card := by
  have hu : (A ∪ B).card ≤ M.card := Finset.card_le_card (Finset.union_subset hAM hBM)
  have he : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  omega

/-- **Universe Quorum Overlap Bound (`ℕ` form).**
Any two quorums `A, B : Finset I` of size at least `q` in a finite universe `I` intersect in
at least `2 * q - Fintype.card I` members. -/
theorem card_inter_ge_of_card_ge {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Finset I} {q : ℕ} (hA : q ≤ A.card) (hB : q ≤ B.card) :
    2 * q - Fintype.card I ≤ (A ∩ B).card := by
  have h := card_inter_ge_of_subset_card_ge (Finset.subset_univ A) (Finset.subset_univ B) hA hB
  rw [Finset.card_univ] at h
  omega

/-- **Universe Quorum Overlap Bound (`ℤ` form).**
Non-truncating integer version of `card_inter_ge_of_card_ge`. -/
theorem card_inter_ge_of_card_ge_int {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Finset I} {q : ℕ} (hA : q ≤ A.card) (hB : q ≤ B.card) :
    2 * (q : ℤ) - (Fintype.card I : ℤ) ≤ ((A ∩ B).card : ℤ) := by
  have hu : (A ∪ B).card ≤ Fintype.card I := Finset.card_le_univ (A ∪ B)
  have he : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  omega

/-- Under the strict overlap threshold `Fintype.card I + f < 2 * q`, any two quorums of size
at least `q` overlap in at least `f + 1` members. -/
theorem card_inter_ge_succ_of_quorum_threshold {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Finset I} {q f : ℕ}
    (hA : q ≤ A.card) (hB : q ≤ B.card) (hthresh : Fintype.card I + f < 2 * q) :
    f + 1 ≤ (A ∩ B).card := by
  have h := card_inter_ge_of_card_ge hA hB
  omega

/-- Any family of quorums each of size at least `q` satisfies `PairwiseOverlap Q (f + 1)`
whenever `Fintype.card I + f < 2 * q`. -/
theorem pairwiseOverlap_of_card_ge {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Finset (Finset I)} {q f : ℕ}
    (hQ : ∀ A ∈ Q, q ≤ A.card) (hthresh : Fintype.card I + f < 2 * q) :
    PairwiseOverlap Q (f + 1) :=
  fun _ hA _ hB => card_inter_ge_succ_of_quorum_threshold (hQ _ hA) (hQ _ hB) hthresh

/-- Availability under withholding: if at most `f` members are faulty and `q ≤ Fintype.card I - f`,
the honest members alone form a quorum of size at least `q`. -/
theorem honest_quorum_available {I : Type*} [Fintype I] [DecidableEq I]
    {bad : Finset I} {q f : ℕ} (hbad : bad.card ≤ f) (hlive : q ≤ Fintype.card I - f) :
    q ≤ (Finset.univ \ bad).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ]
  omega

/-- **Sharp BFT Safety-and-Availability Threshold.**
A quorum size `q` simultaneously satisfying availability under `f` withholding faults
(`q ≤ n - f`) and honest-overlap safety under `f` Byzantine equivocators (`n + f < 2 * q`)
exists if and only if `3 * f < n`. -/
theorem sharp_bft_threshold_iff (n f : ℕ) :
    (∃ q : ℕ, q ≤ n - f ∧ n + f < 2 * q) ↔ 3 * f < n := by
  constructor
  · rintro ⟨q, hlive, hsafe⟩
    omega
  · intro h
    exact ⟨n - f, le_rfl, by omega⟩

/-- **BFT Impossibility at or Below `3 * f`.**
Whenever `n ≤ 3 * f`, no quorum threshold `q` can simultaneously satisfy availability
(`q ≤ n - f`) and Byzantine overlap safety (`n + f < 2 * q`). -/
theorem no_bft_quorum_of_le_three_mul {n f : ℕ} (h : n ≤ 3 * f) :
    ¬ ∃ q : ℕ, q ≤ n - f ∧ n + f < 2 * q := by
  rw [sharp_bft_threshold_iff]
  omega

/-! ## Section 3: Canonical Prisoner's Dilemma and Trap-Basin Abstraction -/

/-- Canonical pure stage actions for a symmetric two-player social dilemma. -/
inductive StageAction
  | cooperate
  | defect
  deriving DecidableEq, Repr

instance : Fintype StageAction where
  elems := {.cooperate, .defect}
  complete := fun x => by cases x <;> simp

theorem StageAction.card_eq_two : Fintype.card StageAction = 2 := rfl

/-- Canonical symmetric two-player Prisoner's Dilemma over any linearly ordered payoff carrier `K`,
encoding the strict payoff ranking `S < P < R < T`. -/
structure Dilemma (K : Type*) [LinearOrder K] where
  T : K
  R : K
  P : K
  S : K
  hRT : R < T
  hPR : P < R
  hSP : S < P

namespace Dilemma

variable {K : Type*} [LinearOrder K] (d : Dilemma K)

/-- Row-player stage payoff from playing the first action against a column player playing the
second action. -/
def payoff : StageAction → StageAction → K
  | .cooperate, .cooperate => d.R
  | .cooperate, .defect => d.S
  | .defect, .cooperate => d.T
  | .defect, .defect => d.P

@[simp] theorem payoff_cooperate_cooperate : d.payoff .cooperate .cooperate = d.R := rfl
@[simp] theorem payoff_cooperate_defect : d.payoff .cooperate .defect = d.S := rfl
@[simp] theorem payoff_defect_cooperate : d.payoff .defect .cooperate = d.T := rfl
@[simp] theorem payoff_defect_defect : d.payoff .defect .defect = d.P := rfl

/-- Transitive inequalities implied by `S < P < R < T`. -/
theorem hPT : d.P < d.T := lt_trans d.hPR d.hRT
theorem hSR : d.S < d.R := lt_trans d.hSP d.hPR
theorem hST : d.S < d.T := lt_trans d.hSP d.hPT

/-- Defection strictly dominates cooperation against every opponent action. -/
theorem defect_strictly_dominates :
    ∀ other : StageAction, d.payoff .cooperate other < d.payoff .defect other
  | .cooperate => d.hRT
  | .defect => d.hSP

/-- Mutual cooperation strictly Pareto-dominates mutual defection. -/
theorem mutual_cooperation_beats_defection :
    d.payoff .defect .defect < d.payoff .cooperate .cooperate :=
  d.hPR

/-- Binary-action strict dominance form: every alternative distinct from `.defect` yields a
strictly lower stage payoff against every opponent action. -/
theorem defect_strict_dominance (other alt : StageAction) (halt : alt ≠ .defect) :
    d.payoff alt other < d.payoff .defect other := by
  cases alt with
  | cooperate => exact d.defect_strictly_dominates other
  | defect => exact (halt rfl).elim

/-- Mutual defection is the unique symmetric stage Nash equilibrium. -/
theorem mutual_defect_unique_nash (a : StageAction) :
    (∀ b : StageAction, d.payoff b a ≤ d.payoff a a) ↔ a = .defect := by
  constructor
  · intro hnash
    cases a with
    | cooperate =>
      exact False.elim ((d.defect_strictly_dominates .cooperate).not_ge (hnash .defect))
    | defect => rfl
  · rintro rfl b
    cases b with
    | cooperate => exact (d.defect_strictly_dominates .defect).le
    | defect => exact le_rfl

/-- Social-dilemma tension: mutual defection is a symmetric stage Nash equilibrium, yet mutual
cooperation strictly improves both players' payoffs. -/
theorem dilemma_nash_pareto_gap :
    (∀ b : StageAction, d.payoff b .defect ≤ d.payoff .defect .defect) ∧
    d.payoff .defect .defect < d.payoff .cooperate .cooperate :=
  ⟨(d.mutual_defect_unique_nash .defect).mpr rfl, d.mutual_cooperation_beats_defection⟩

end Dilemma

/-- Discrete-time dynamical system `(S, U, step)` carrying a trap basin `inBasin ⊆ S` that is
positively invariant under every internal control in `internal ⊆ U`. -/
structure TrapBasin (S U : Type*) where
  step : U → S → S
  inBasin : Set S
  internal : Set U
  closed : ∀ s ∈ inBasin, ∀ u ∈ internal, step u s ∈ inBasin

namespace TrapBasin

/-- Control schedule following `u₁` for `t < T` and switching to `u₂` (reindexed from `0`) for
`T ≤ t`. -/
def spliceSchedule {U : Type*} (T : ℕ) (u₁ u₂ : ℕ → U) (t : ℕ) : U :=
  if t < T then u₁ t else u₂ (t - T)

variable {S U : Type*} (B : TrapBasin S U)

/-- Discrete-time trajectory from initial state `s₀` driven by control schedule `u : ℕ → U`. -/
def traj (u : ℕ → U) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => B.step (u t) (traj u s₀ t)

@[simp] theorem traj_zero (u : ℕ → U) (s₀ : S) : B.traj u s₀ 0 = s₀ := rfl

@[simp] theorem traj_succ (u : ℕ → U) (s₀ : S) (t : ℕ) :
    B.traj u s₀ (t + 1) = B.step (u t) (B.traj u s₀ t) := rfl

/-- Semigroup shift identity for discrete trajectories. -/
theorem traj_add (u : ℕ → U) (s₀ : S) (k t : ℕ) :
    B.traj u s₀ (k + t) = B.traj (fun n => u (k + n)) (B.traj u s₀ k) t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, traj_succ, traj_succ, ih]

/-- Two schedules agreeing on all steps strictly before `k` produce identical states at time `k`. -/
theorem traj_congr {u v : ℕ → U} {s₀ : S} {k : ℕ}
    (h : ∀ t < k, u t = v t) : B.traj u s₀ k = B.traj v s₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [traj_succ, traj_succ, h m (Nat.lt_succ_self m),
      ih fun t ht => h t (Nat.lt_succ_of_lt ht)]

/-- **Trap-Basin Positive Invariance.**
Starting inside `B.inBasin` under any all-internal control schedule keeps the trajectory inside
`B.inBasin` for every `t : ℕ`. -/
theorem trapped_forever {u : ℕ → U} {s₀ : S}
    (hs₀ : s₀ ∈ B.inBasin) (hu : ∀ t, u t ∈ B.internal) :
    ∀ t, B.traj u s₀ t ∈ B.inBasin := by
  intro t
  induction t with
  | zero => exact hs₀
  | succ m ih => exact B.closed _ ih (u m) (hu m)

/-- **Disjoint-Target Unreachability Under Internal Controls.**
No all-internal control schedule starting inside `B.inBasin` can ever enter any target set
disjoint from `B.inBasin`. -/
theorem cannot_reach_disjoint {Target : Set S} {u : ℕ → U} {s₀ : S}
    (hdisj : Disjoint B.inBasin Target)
    (hs₀ : s₀ ∈ B.inBasin) (hu : ∀ t, u t ∈ B.internal) :
    ∀ t, B.traj u s₀ t ∉ Target :=
  fun t => Set.disjoint_left.mp hdisj (B.trapped_forever hs₀ hu t)

/-- **Necessity of Exogenous Control for Basin Escape.**
Any trajectory starting in `B.inBasin` that leaves `B.inBasin` by time `T` must apply at least
one non-internal (exogenous) control at some step `t < T`. -/
theorem exists_exogenous_step_of_escape {u : ℕ → U} {s₀ : S} {T : ℕ}
    (hs₀ : s₀ ∈ B.inBasin) (hesc : B.traj u s₀ T ∉ B.inBasin) :
    ∃ t < T, u t ∉ B.internal := by
  by_contra h
  have hall : ∀ t < T, u t ∈ B.internal := fun t ht =>
    Classical.byContradiction fun hni => h ⟨t, ht, hni⟩
  have hstay : ∀ k ≤ T, B.traj u s₀ k ∈ B.inBasin := by
    intro k hk
    induction k with
    | zero => exact hs₀
    | succ m ih => exact B.closed _ (ih (Nat.le_of_succ_le hk)) (u m) (hall m hk)
  exact hesc (hstay T le_rfl)

/-- Any trajectory from `B.inBasin` that enters a disjoint target at time `T` must apply at least
one exogenous control at some step `t < T`. -/
theorem exists_exogenous_step_of_reach_disjoint {Target : Set S} {u : ℕ → U} {s₀ : S} {T : ℕ}
    (hdisj : Disjoint B.inBasin Target) (hs₀ : s₀ ∈ B.inBasin) (hT : B.traj u s₀ T ∈ Target) :
    ∃ t < T, u t ∉ B.internal :=
  B.exists_exogenous_step_of_escape hs₀ fun hmem => Set.disjoint_left.mp hdisj hmem hT

theorem traj_spliceSchedule_le (T : ℕ) (u₁ u₂ : ℕ → U) (s₀ : S) {k : ℕ} (hk : k ≤ T) :
    B.traj (spliceSchedule T u₁ u₂) s₀ k = B.traj u₁ s₀ k := by
  apply B.traj_congr
  intro t ht
  dsimp only [spliceSchedule]
  exact ite_eq_left (Nat.lt_of_lt_of_le ht hk)

theorem traj_spliceSchedule_add (T : ℕ) (u₁ u₂ : ℕ → U) (s₀ : S) (m : ℕ) :
    B.traj (spliceSchedule T u₁ u₂) s₀ (T + m) = B.traj u₂ (B.traj u₁ s₀ T) m := by
  rw [B.traj_add, B.traj_spliceSchedule_le T u₁ u₂ s₀ le_rfl]
  apply B.traj_congr
  intro t _
  dsimp only [spliceSchedule]
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right T t)), Nat.add_sub_cancel_left]

/-- **Exogenous Escape, Entry, and Post-Withdrawal Persistence (General Post-Control Set).**
If a schedule `u` drives a trapped state `s₀ ∈ B.inBasin` into a disjoint target basin `Healthy`
at time `T` and thereafter uses controls from `Persist` under which `Healthy` is positively
invariant, then:
1. escaping strictly required at least one exogenous control `u t ∉ B.internal` with `t < T`, and
2. for all `t ≥ T`, the trajectory persists inside `Healthy` and outside `B.inBasin`. -/
theorem exogenous_escape_enters_and_persists_under
    {Healthy : Set S} {Persist : Set U} {u : ℕ → U} {s₀ : S} {T : ℕ}
    (hdisj : Disjoint B.inBasin Healthy)
    (hs₀ : s₀ ∈ B.inBasin)
    (hreach : B.traj u s₀ T ∈ Healthy)
    (hpersist : ∀ s ∈ Healthy, ∀ v ∈ Persist, B.step v s ∈ Healthy)
    (hwithdraw : ∀ t, T ≤ t → u t ∈ Persist) :
    (∃ t < T, u t ∉ B.internal) ∧
    (∀ t, T ≤ t → B.traj u s₀ t ∈ Healthy ∧ B.traj u s₀ t ∉ B.inBasin) := by
  refine ⟨B.exists_exogenous_step_of_reach_disjoint hdisj hs₀ hreach, ?_⟩
  have hstay : ∀ m : ℕ, B.traj u s₀ (T + m) ∈ Healthy := by
    intro m
    induction m with
    | zero => exact hreach
    | succ k ih =>
      rw [← Nat.add_assoc, traj_succ]
      exact hpersist _ ih (u (T + k)) (hwithdraw (T + k) (Nat.le_add_right T k))
  intro t ht
  have hmem : B.traj u s₀ t ∈ Healthy := by
    have heq : T + (t - T) = t := Nat.add_sub_of_le ht
    rw [← heq]
    exact hstay (t - T)
  exact ⟨hmem, fun htrap => Set.disjoint_left.mp hdisj htrap hmem⟩

/-- **Exogenous Escape, Entry, and Autonomous Post-Withdrawal Persistence.**
Specialization of `exogenous_escape_enters_and_persists_under` where the restored basin `Healthy`
is positively invariant under all internal controls `B.internal` and the schedule withdraws to
`B.internal` from time `T` onward. -/
theorem exogenous_escape_enters_and_persists
    {Healthy : Set S} {u : ℕ → U} {s₀ : S} {T : ℕ}
    (hdisj : Disjoint B.inBasin Healthy)
    (hs₀ : s₀ ∈ B.inBasin)
    (hreach : B.traj u s₀ T ∈ Healthy)
    (hhealthy_closed : ∀ s ∈ Healthy, ∀ v ∈ B.internal, B.step v s ∈ Healthy)
    (hwithdraw : ∀ t, T ≤ t → u t ∈ B.internal) :
    (∃ t < T, u t ∉ B.internal) ∧
    (∀ t, T ≤ t → B.traj u s₀ t ∈ Healthy ∧ B.traj u s₀ t ∉ B.inBasin) :=
  B.exogenous_escape_enters_and_persists_under hdisj hs₀ hreach hhealthy_closed hwithdraw

/-- **Spliced Exogenous-Intervention-Then-Withdrawal Construction.**
Given an intervention schedule `uExog` driving `s₀ ∈ B.inBasin` into a disjoint positively
invariant basin `Healthy` by time `T`, and any post-withdrawal schedule `uPost` staying in
`Persist`, `spliceSchedule T uExog uPost` matches `uExog` through time `T`, applies at least one
exogenous control before `T`, enters `Healthy` at `T`, and persists in `Healthy` outside
`B.inBasin` for all `t ≥ T`. -/
theorem spliced_exogenous_escape_enters_and_persists
    {Healthy : Set S} {Persist : Set U} {uExog uPost : ℕ → U} {s₀ : S} {T : ℕ}
    (hdisj : Disjoint B.inBasin Healthy)
    (hs₀ : s₀ ∈ B.inBasin)
    (hreach : B.traj uExog s₀ T ∈ Healthy)
    (hpersist : ∀ s ∈ Healthy, ∀ v ∈ Persist, B.step v s ∈ Healthy)
    (hpost : ∀ n, uPost n ∈ Persist) :
    let u := spliceSchedule T uExog uPost
    (∃ t < T, u t ∉ B.internal) ∧
    (∀ t, T ≤ t → B.traj u s₀ t ∈ Healthy ∧ B.traj u s₀ t ∉ B.inBasin) := by
  dsimp only
  have hreach' : B.traj (spliceSchedule T uExog uPost) s₀ T ∈ Healthy := by
    rw [B.traj_spliceSchedule_le T uExog uPost s₀ le_rfl]
    exact hreach
  have hwithdraw : ∀ t, T ≤ t → spliceSchedule T uExog uPost t ∈ Persist := by
    intro t ht
    dsimp only [spliceSchedule]
    rw [ite_eq_right (Nat.not_lt.mpr ht)]
    exact hpost (t - T)
  exact B.exogenous_escape_enters_and_persists_under hdisj hs₀ hreach' hpersist hwithdraw

end TrapBasin

end DDF.Foundations.CoalitionRigidity
