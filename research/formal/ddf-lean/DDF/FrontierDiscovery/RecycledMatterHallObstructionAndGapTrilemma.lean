import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Reality.TimeCausationAndPersistence
import DDF.Theology.NewCreationResurrectionAndContinuity
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Fintype.Card

/-!
# Recycled-matter Hall obstruction and the embodied-gap trilemma

Given a mortal population `A`, a conserved matter pool `M`, and each person's finite
historical token inventory `lifeTokens : A → Finset M`, preserving even one distinct
original physical token per person (`RetainsDisjointCore`) is equivalent to Hall's
combinatorial matching condition `∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card`.
Any global pool cardinality deficit (`Fintype.card M < Fintype.card A`) or cohort deficit
(`(S.biUnion lifeTokens).card < S.card`) rules out both a disjoint physical core and every
pairwise-disjoint sub-inventory of departing tokens. Whenever every member of a
Hall-deficient cohort was materially embodied, biological recycling forces at least one
shared historical token across distinct mortals in that cohort, directly contradicting
`Passage.separateDepartures` and blocking every `Passage` map carrying full historical
inventories into `p.departing`.

Across a temporal or bodily gap between a nonempty mortal population `A` and renewed bodies
`B` carrying classical/qualitative informational profiles `profileB : B → Q` (such as
connectome, memory, genome, and behavioral dispositions), purely qualitative return
(`QualitativeReturn`), qualitative-profile multi-instantiability
(`FreshMatterMultiInstantiable`), and universal numerical return
(`UniversalNumericalReturn`) are jointly inconsistent.

Consequently, under physical non-colocation of renewed matter (`DisjointRenewedMatter`),
any coherent model realizing universal numerical return alongside a mortal matter history
`lifeTokens` must satisfy at least one of three non-vacuous structural commitments:
1. fresh-matter extrinsic / non-qualitative indexical provenance selecting a fresh-matter
   returning body over a qualitative duplicate,
2. qualitative-profile uniqueness of a fresh-matter returning body (blocking co-existing
   duplication of that body's profile, as modeled by a non-broadcastable carrier or
   intermediate uniqueness), or
3. matter-anchored return backed by a pairwise-disjoint conserved material core and Hall's
   condition on `lifeTokens`, rejecting total dispersal and cardinality-deficit recycling.

In this matter-coupled classification, escape (3) is strictly mutually exclusive of
escapes (1) and (2), and all three escapes are pairwise independent, witnessed
constructively by three explicit finite models. Pure logic establishes this exhaustive
three-way menu without deciding which escape obtains in reality, exposing equally the
formal obstruction for secular computational patternism (if committed to qualitative return
and multi-instantiable informational profiles) and for naive embodied monism (if rejecting
both fresh-matter extrinsic provenance and returning-body profile uniqueness under
cardinality-deficit biological recycling).
-/

namespace DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma

open DDF.Foundations.NonFungibleMatchingAndPhase
  (hallFeasible_iff_hall hall_witness_failure_of_subset single_slot_pigeonhole)
open DDF.Reality.TimeCausationAndPersistence (PartialMatching realizable_return_iff_partial_matching)
open DDF.Theology.NewCreationResurrectionAndContinuity (Passage)

/-! ## 1. Recycled-matter Hall obstruction -/

/-- Simultaneous preservation of at least one original historical physical token per
mortal person, with distinct people assigned distinct tokens. -/
def RetainsDisjointCore {A M : Type*} (lifeTokens : A → Finset M) : Prop :=
  ∃ core : A → M, Function.Injective core ∧ ∀ a, core a ∈ lifeTokens a

/-- Retaining a pairwise-disjoint original material core across the mortal population
is equivalent to Hall's condition on historical embodiment sets. -/
theorem retains_disjoint_core_iff_hall {A M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) :
    RetainsDisjointCore lifeTokens ↔ ∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card :=
  hallFeasible_iff_hall lifeTokens

/-- Any recycled cohort whose combined historical token union has strictly fewer tokens
than members blocks a pairwise-disjoint original physical core. -/
theorem cohort_deficit_blocks_disjoint_core {A M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) {S : Finset A}
    (deficit : (S.biUnion lifeTokens).card < S.card) :
    ¬ RetainsDisjointCore lifeTokens :=
  hall_witness_failure_of_subset deficit

/-- A conserved matter pool strictly smaller than the finite mortal population violates
Hall's condition on the full population cohort. -/
theorem pool_deficit_violates_hall {A M : Type*} [Fintype A] [Fintype M] [DecidableEq M]
    (lifeTokens : A → Finset M) (poolDeficit : Fintype.card M < Fintype.card A) :
    ((Finset.univ : Finset A).biUnion lifeTokens).card < (Finset.univ : Finset A).card := by
  have hsub : ((Finset.univ : Finset A).biUnion lifeTokens).card ≤ Fintype.card M :=
    Finset.card_le_univ ((Finset.univ : Finset A).biUnion lifeTokens)
  have huniv : (Finset.univ : Finset A).card = Fintype.card A := Finset.card_univ
  omega

/-- If the conserved matter pool has fewer physical tokens than the mortal population,
no simultaneous resurrection can preserve even one original physical token per person. -/
theorem pool_deficit_blocks_disjoint_core {A M : Type*} [Fintype A] [Fintype M]
    (lifeTokens : A → Finset M) (poolDeficit : Fintype.card M < Fintype.card A) :
    ¬ RetainsDisjointCore lifeTokens := by
  rintro ⟨core, inj, _⟩
  have hcard : Fintype.card A ≤ Fintype.card M := Fintype.card_le_of_injective core inj
  omega

/-- Any shared departing token between two distinct mortals directly refutes the
`Passage.separateDepartures` uniqueness axiom. -/
theorem shared_departing_token_blocks_separateDepartures {A M : Type*}
    (departing : A → Set M) {a c : A} {t : M}
    (distinct : a ≠ c) (shared : t ∈ departing a ∩ departing c) :
    ¬ (∀ ⦃x : M⦄ ⦃u v : A⦄, x ∈ departing u → x ∈ departing v → u = v) := by
  intro sep
  exact distinct (sep shared.1 shared.2)

/-- No `Passage` admits any map `embed : M → p.Trace` (even non-injective) sending every
mortal's departing tokens into `p.departing` whenever two distinct mortals share a
departing token. -/
theorem shared_departing_token_blocks_passage {A B M : Type*}
    (departing : A → Set M) {a c : A} {t : M}
    (distinct : a ≠ c) (shared : t ∈ departing a ∩ departing c) :
    ¬ ∃ (p : Passage A B) (embed : M → p.Trace),
      ∀ u m, m ∈ departing u → embed m ∈ p.departing u := by
  rintro ⟨p, _, covers⟩
  exact distinct (p.separateDepartures (covers a t shared.1) (covers c t shared.2))

/-- When a materially embodied cohort `S` suffers a Hall deficit
`(S.biUnion lifeTokens).card < S.card`, biological recycling triggers both obstructions
simultaneously: no pairwise-disjoint original material core exists, some pair of distinct
mortals in `S` necessarily shares a historical token, `separateDepartures` fails on the
historical inventories, and no `Passage` admits a map sending those historical inventories
into `p.departing`. -/
theorem recycling_blocks_disjoint_core_and_passage {A B M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) {S : Finset A}
    (deficit : (S.biUnion lifeTokens).card < S.card)
    (embodied : ∀ a ∈ S, (lifeTokens a).Nonempty) :
    ¬ RetainsDisjointCore lifeTokens ∧
    (∃ a ∈ S, ∃ c ∈ S, a ≠ c ∧
      ∃ t : M, t ∈ (lifeTokens a : Set M) ∩ (lifeTokens c : Set M)) ∧
    ¬ (∀ ⦃t : M⦄ ⦃a c : A⦄,
      t ∈ (lifeTokens a : Set M) → t ∈ (lifeTokens c : Set M) → a = c) ∧
    ¬ ∃ (p : Passage A B) (embed : M → p.Trace),
      ∀ u m, m ∈ (lifeTokens u : Set M) → embed m ∈ p.departing u := by
  have hnoCore : ¬ RetainsDisjointCore lifeTokens :=
    cohort_deficit_blocks_disjoint_core lifeTokens deficit
  have hSpos : 0 < S.card := by omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hSpos
  obtain ⟨m₀, _⟩ := embodied a₀ ha₀
  have hex : ∀ a : A, ∃ m : M, a ∈ S → m ∈ lifeTokens a := by
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨m, hm⟩ := embodied a ha
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m₀, fun h => False.elim (ha h)⟩
  let pick : A → M := fun a => Classical.choose (hex a)
  have hpick : ∀ a ∈ S, pick a ∈ lifeTokens a := fun a ha => Classical.choose_spec (hex a) ha
  have hmaps : Set.MapsTo pick S (S.biUnion lifeTokens) := by
    intro a ha
    have ha' : a ∈ S := Finset.mem_coe.mp ha
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, ha', hpick a ha'⟩)
  obtain ⟨a, ha, c, hc, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to deficit hmaps
  have hta : pick a ∈ lifeTokens a := hpick a ha
  have htc : pick a ∈ lifeTokens c := by
    rw [heq]
    exact hpick c hc
  have hshared : pick a ∈ (lifeTokens a : Set M) ∩ (lifeTokens c : Set M) :=
    ⟨Finset.mem_coe.mpr hta, Finset.mem_coe.mpr htc⟩
  exact ⟨hnoCore,
    ⟨a, ha, c, hc, hne, pick a, hshared⟩,
    shared_departing_token_blocks_separateDepartures (fun u => (lifeTokens u : Set M)) hne hshared,
    shared_departing_token_blocks_passage (B := B) (fun u => (lifeTokens u : Set M)) hne hshared⟩

/-- Specialization of `recycling_blocks_disjoint_core_and_passage` to a global matter-pool
cardinality deficit `Fintype.card M < Fintype.card A`. -/
theorem pool_deficit_blocks_disjoint_core_and_passage {A B M : Type*}
    [Fintype A] [Fintype M]
    (lifeTokens : A → Finset M)
    (poolDeficit : Fintype.card M < Fintype.card A)
    (embodied : ∀ a : A, (lifeTokens a).Nonempty) :
    ¬ RetainsDisjointCore lifeTokens ∧
    (∃ a c : A, a ≠ c ∧
      ∃ t : M, t ∈ (lifeTokens a : Set M) ∩ (lifeTokens c : Set M)) ∧
    ¬ (∀ ⦃t : M⦄ ⦃a c : A⦄,
      t ∈ (lifeTokens a : Set M) → t ∈ (lifeTokens c : Set M) → a = c) ∧
    ¬ ∃ (p : Passage A B) (embed : M → p.Trace),
      ∀ u m, m ∈ (lifeTokens u : Set M) → embed m ∈ p.departing u := by
  classical
  have hallFail := pool_deficit_violates_hall lifeTokens poolDeficit
  obtain ⟨hnoCore, ⟨a, _, c, _, hne, t, ht⟩, hnoSep, hnoPass⟩ :=
    recycling_blocks_disjoint_core_and_passage (B := B) lifeTokens hallFail
      (fun a _ => embodied a)
  exact ⟨hnoCore, ⟨a, c, hne, t, ht⟩, hnoSep, hnoPass⟩

/-- Even passing to arbitrary nonempty sub-inventories of each mortal's historical matter
satisfies `Passage.separateDepartures` if and only if Hall's condition holds on `lifeTokens`. -/
theorem disjoint_subinventory_iff_hall {A M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) :
    (∃ sub : A → Set M,
      (∀ a, (sub a).Nonempty) ∧
      (∀ a m, m ∈ sub a → m ∈ lifeTokens a) ∧
      (∀ ⦃m : M⦄ ⦃a c : A⦄, m ∈ sub a → m ∈ sub c → a = c)) ↔
    (∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card) := by
  rw [← retains_disjoint_core_iff_hall]
  constructor
  · rintro ⟨sub, nonempty, subset, separate⟩
    refine ⟨fun a => Classical.choose (nonempty a), ?_,
      fun a => subset a _ (Classical.choose_spec (nonempty a))⟩
    intro a c eq
    dsimp only at eq
    have ha : Classical.choose (nonempty a) ∈ sub a := Classical.choose_spec (nonempty a)
    have hc : Classical.choose (nonempty a) ∈ sub c := by
      rw [eq]
      exact Classical.choose_spec (nonempty c)
    exact separate ha hc
  · rintro ⟨core, inj, mem⟩
    refine ⟨fun a => {core a}, fun a => ⟨core a, Set.mem_singleton_iff.mpr rfl⟩, ?_, ?_⟩
    · intro a m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact mem a
    · intro m a c ha hc
      exact inj ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hc))

/-- Even when a `Passage` achieves pairwise-disjoint departing inventories, splitting one
mortal's trace inventory across two renewed bodies blocks warranted return for that mortal
and prevents totality, and fusing traces from two distinct mortals into one renewed body
blocks warranted return into that body, blocks warranted return for either source, and
prevents totality. -/
theorem passage_split_or_fusion_blocks_return {A B : Type*} (p : Passage A B) :
    (∀ {a : A} {b d : B} {s t : p.Trace},
      b ≠ d → s ∈ p.departing a → t ∈ p.departing a →
      s ∈ p.arriving b → t ∈ p.arriving d → ¬ ∃ x, p.Warranted a x) ∧
    (∀ {a c : A} {b : B} {s t : p.Trace},
      a ≠ c → s ∈ p.departing a → t ∈ p.departing c →
      s ∈ p.arriving b → t ∈ p.arriving b → ¬ ∃ x, p.Warranted x b) ∧
    (∀ {a : A} {b d : B} {s t : p.Trace},
      b ≠ d → s ∈ p.departing a → t ∈ p.departing a →
      s ∈ p.arriving b → t ∈ p.arriving d → ¬ p.Total) ∧
    (∀ {a c : A} {b : B} {s t : p.Trace},
      a ≠ c → s ∈ p.departing a → t ∈ p.departing c →
      s ∈ p.arriving b → t ∈ p.arriving b →
      (¬ ∃ x, p.Warranted a x) ∧ (¬ ∃ x, p.Warranted c x) ∧ ¬ p.Total) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ hbd hs ht hb hd
    exact p.split_prevents_return hbd hs ht hb hd
  · intro _ _ _ _ _ hac ha hc hs ht
    exact p.fusion_prevents_return hac ha hc hs ht
  · intro a _ _ _ _ hbd hs ht hb hd htot
    exact p.split_prevents_return hbd hs ht hb hd (htot a)
  · intro a c b s t hac ha hc hs ht
    have hnoA : ¬ ∃ x, p.Warranted a x := by
      rintro ⟨x, hx⟩
      have hxArr : s ∈ p.arriving x := by
        rw [← hx.2.1]
        exact ha
      obtain rfl : x = b := p.separateArrivals hxArr hs
      exact p.fusion_prevents_return hac ha hc hs ht ⟨a, hx⟩
    have hnoC : ¬ ∃ x, p.Warranted c x := by
      rintro ⟨x, hx⟩
      have hxArr : t ∈ p.arriving x := by
        rw [← hx.2.1]
        exact hc
      obtain rfl : x = b := p.separateArrivals hxArr ht
      exact p.fusion_prevents_return hac ha hc hs ht ⟨c, hx⟩
    exact ⟨hnoA, hnoC, fun htot => hnoA (htot a)⟩

/-- Conversely, whenever Hall's condition holds on a `Type`-valued matter pool, there exists
a total `Passage` whose trace type embeds the matter pool injectively and whose departing
and arriving inventories each consist of one conserved original physical token per person. -/
theorem passage_of_hall_core {A : Type*} {M : Type} [DecidableEq M]
    (lifeTokens : A → Finset M)
    (hall : ∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card) :
    ∃ p : Passage A A, p.Total ∧
      ∃ embed : M → p.Trace, Function.Injective embed ∧
        ∀ a, ∃ m ∈ lifeTokens a,
          p.departing a = {embed m} ∧ p.arriving a = {embed m} ∧ p.Warranted a a := by
  obtain ⟨core, inj, hmem⟩ := (retains_disjoint_core_iff_hall lifeTokens).mpr hall
  let p : Passage A A := {
    Trace := M
    departing := fun a => {core a}
    arriving := fun b => {core b}
    transmitted := fun a b t => t = core a ∧ t = core b
    separateDepartures := by
      intro _ _ _ ha hc
      exact inj ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hc))
    separateArrivals := by
      intro _ _ _ hb hd
      exact inj ((Set.mem_singleton_iff.mp hb).symm.trans (Set.mem_singleton_iff.mp hd))
    lastDay := 0
    extraVacant := 0
  }
  have hwarr : ∀ a : A, p.Warranted a a := by
    intro a
    refine ⟨⟨core a, Set.mem_singleton_iff.mpr rfl⟩, rfl, ?_⟩
    intro t ht
    have hEq : t = core a := Set.mem_singleton_iff.mp ht
    exact ⟨hEq, hEq⟩
  exact ⟨p, fun a => ⟨a, hwarr a⟩, id, Function.injective_id,
    fun a => ⟨core a, hmem a, rfl, rfl, hwarr a⟩⟩

/-! ## 2. The embodied-gap trilemma -/

/-- A return relation is purely qualitative relative to `profileB` when qualitatively
identical renewed bodies receive the same return verdict for every mortal. -/
def QualitativeReturn {A B Q : Type*} (returns : A → B → Prop) (profileB : B → Q) : Prop :=
  ∀ a b1 b2, profileB b1 = profileB b2 → (returns a b1 ↔ returns a b2)

/-- Every renewed body admits a distinct co-existing renewed body with the exact same
qualitative profile. In an embodied-gap model where qualitative profiles can be instantiated
in fresh matter without scarcity, this condition holds. -/
def FreshMatterMultiInstantiable {B Q : Type*} (profileB : B → Q) : Prop :=
  ∀ b1 : B, ∃ b2 : B, b2 ≠ b1 ∧ profileB b2 = profileB b1

/-- Every mortal returns to some renewed body, and the return relation is a partial
matching (forbidding both splitting and fusion). -/
def UniversalNumericalReturn {A B : Type*} (returns : A → B → Prop) : Prop :=
  (∀ a, ∃ b, returns a b) ∧ PartialMatching returns

/-- Local form of the embodied-gap trilemma: even a single returning mortal cannot have a
purely qualitative partial-matching return relation if their renewed body admits a distinct
qualitative twin. -/
theorem single_twin_blocks_qualitative_return {A B Q : Type*}
    (returns : A → B → Prop) (profileB : B → Q)
    (qual : QualitativeReturn returns profileB)
    (matching : PartialMatching returns)
    {a : A} {b1 b2 : B} (returned : returns a b1)
    (distinct : b2 ≠ b1) (sameProfile : profileB b2 = profileB b1) : False := by
  have hb2 : returns a b2 := (qual a b1 b2 sameProfile.symm).mp returned
  exact distinct (matching.noSplit hb2 returned)

/-- The Embodied-Gap Trilemma: on any nonempty mortal population, purely qualitative return,
qualitative-profile multi-instantiability (`FreshMatterMultiInstantiable`), and universal
numerical return are jointly inconsistent. -/
theorem embodied_gap_trilemma_impossibility {A B Q : Type*} [Nonempty A]
    (returns : A → B → Prop) (profileB : B → Q) :
    ¬ (QualitativeReturn returns profileB ∧
       FreshMatterMultiInstantiable profileB ∧
       UniversalNumericalReturn returns) := by
  rintro ⟨qual, multi, ⟨total, matching⟩⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b1, hb1⟩ := total a
  obtain ⟨b2, hne, hprof⟩ := multi b1
  exact single_twin_blocks_qualitative_return returns profileB qual matching hb1 hne hprof

/-- Universal numerical return guarantees a unique renewed body for each mortal, induces
an injection from mortals to renewed bodies, and realizes a two-slice stage-identity
equivalence relation on `A ⊕ B`. -/
theorem universal_return_unique_and_injective {A B : Type*} {returns : A → B → Prop}
    (univRet : UniversalNumericalReturn returns) :
    (∀ a, ∃! b, returns a b) ∧
    (∃ f : A → B, Function.Injective f ∧ ∀ a, returns a (f a)) ∧
    (∃ I : Setoid (A ⊕ B),
      (∀ a c, I.r (.inl a) (.inl c) → a = c) ∧
      (∀ x y, I.r (.inr x) (.inr y) → x = y) ∧
      (∀ a y, I.r (.inl a) (.inr y) ↔ returns a y)) := by
  obtain ⟨total, matching⟩ := univRet
  refine ⟨?_, ?_, (realizable_return_iff_partial_matching returns).mpr matching⟩
  · intro a
    obtain ⟨b, hb⟩ := total a
    exact ⟨b, hb, fun b' hb' => matching.noSplit hb' hb⟩
  · refine ⟨fun a => Classical.choose (total a), ?_, fun a => Classical.choose_spec (total a)⟩
    intro a c eq
    dsimp only at eq
    have ha : returns a (Classical.choose (total a)) := Classical.choose_spec (total a)
    have hc : returns c (Classical.choose (total a)) := by
      rw [eq]
      exact Classical.choose_spec (total c)
    exact matching.noFusion ha hc

/-! ## 3. Exhaustive three-way escape classification -/

/-- Physical non-colocation of renewed matter: no physical token simultaneously occupies
two distinct renewed bodies. -/
def DisjointRenewedMatter {B M : Type*} (renewedTokens : B → Finset M) : Prop :=
  ∀ ⦃m : M⦄ ⦃b1 b2 : B⦄, m ∈ renewedTokens b1 → m ∈ renewedTokens b2 → b1 = b2

/-- Every returning renewed body carries at least one original historical physical token
from the mortal it continues. -/
def MatterAnchoredReturn {A B M : Type*} (lifeTokens : A → Finset M)
    (renewedTokens : B → Finset M) (returns : A → B → Prop) : Prop :=
  ∀ a b, returns a b → ∃ m, m ∈ lifeTokens a ∧ m ∈ renewedTokens b

/-- Absence of fresh-matter extrinsic provenance: a renewed body holding zero original
historical tokens of mortal `a` cannot be singled out as `a`'s return over a qualitatively
identical renewed body. -/
def FreshMatterReturnIsQualitative {A B Q M : Type*} (lifeTokens : A → Finset M)
    (renewedTokens : B → Finset M) (returns : A → B → Prop) (profileB : B → Q) : Prop :=
  ∀ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) →
    profileB b1 = profileB b2 → returns a b1 → returns a b2

/-- If universal numerical return is anchored in conserved original matter under physical
non-colocation, then the mortal history must satisfy `RetainsDisjointCore` and Hall's
condition. -/
theorem matter_anchored_return_forces_hall {A B M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) (renewedTokens : B → Finset M) (returns : A → B → Prop)
    (univRet : UniversalNumericalReturn returns)
    (anchored : MatterAnchoredReturn lifeTokens renewedTokens returns)
    (disjointRenewed : DisjointRenewedMatter renewedTokens) :
    RetainsDisjointCore lifeTokens ∧
      ∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card := by
  obtain ⟨total, matching⟩ := univRet
  have hex : ∀ a : A,
      ∃ m : M, m ∈ lifeTokens a ∧ m ∈ renewedTokens (Classical.choose (total a)) :=
    fun a => anchored a (Classical.choose (total a)) (Classical.choose_spec (total a))
  have hcore : RetainsDisjointCore lifeTokens := by
    refine ⟨fun a => Classical.choose (hex a), ?_, fun a => (Classical.choose_spec (hex a)).1⟩
    intro a c eq
    dsimp only at eq
    have ha : Classical.choose (hex a) ∈ renewedTokens (Classical.choose (total a)) :=
      (Classical.choose_spec (hex a)).2
    have hc : Classical.choose (hex a) ∈ renewedTokens (Classical.choose (total c)) := by
      rw [eq]
      exact (Classical.choose_spec (hex c)).2
    have hbody : Classical.choose (total a) = Classical.choose (total c) := disjointRenewed ha hc
    have hretA : returns a (Classical.choose (total a)) := Classical.choose_spec (total a)
    have hretC : returns c (Classical.choose (total a)) := by
      rw [hbody]
      exact Classical.choose_spec (total c)
    exact matching.noFusion hretA hretC
  exact ⟨hcore, (retains_disjoint_core_iff_hall lifeTokens).mp hcore⟩

/-- Coupled obstruction combining the embodied-gap trilemma with the Hall recycling barrier:
under physical non-colocation of renewed matter, no model can simultaneously achieve
universal numerical return, avoid fresh-matter extrinsic provenance, allow co-existing
duplication of every qualitative profile (`FreshMatterMultiInstantiable`), and suffer a Hall
recycling deficit. -/
theorem embodied_gap_coupled_trilemma_impossibility {A B Q M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) (renewedTokens : B → Finset M)
    (returns : A → B → Prop) (profileB : B → Q)
    (disjointRenewed : DisjointRenewedMatter renewedTokens) :
    ¬ (FreshMatterReturnIsQualitative lifeTokens renewedTokens returns profileB ∧
       FreshMatterMultiInstantiable profileB ∧
       ¬ (∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card) ∧
       UniversalNumericalReturn returns) := by
  rintro ⟨freshQual, multi, hallFail, univRet⟩
  have anchored : MatterAnchoredReturn lifeTokens renewedTokens returns := by
    intro a b1 hb1
    obtain ⟨b2, hne, hprof⟩ := multi b1
    have hnotDisj : ¬ Disjoint (lifeTokens a) (renewedTokens b1) := by
      intro hdisj
      have hb2 : returns a b2 := freshQual a b1 b2 hdisj hprof.symm hb1
      exact hne (univRet.2.noSplit hb2 hb1)
    exact Finset.not_disjoint_iff.mp hnotDisj
  exact hallFail (matter_anchored_return_forces_hall
    lifeTokens renewedTokens returns univRet anchored disjointRenewed).2

/-- For every mortal `a` under universal numerical return, `a`'s returning body either
breaks qualitative twin symmetry against some qualitative duplicate or has a unique
qualitative profile in `B`. -/
theorem universal_return_per_mortal_dichotomy {A B Q : Type*}
    (returns : A → B → Prop) (profileB : B → Q)
    (univRet : UniversalNumericalReturn returns) (a : A) :
    (∃ b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
    (∃ b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) := by
  obtain ⟨b1, hb1⟩ := univRet.1 a
  by_cases hTwin : ∃ b2 : B, b2 ≠ b1 ∧ profileB b2 = profileB b1
  · obtain ⟨b2, hne, hprof⟩ := hTwin
    left
    exact ⟨b1, b2, hprof.symm, hb1, fun hb2 => hne (univRet.2.noSplit hb2 hb1)⟩
  · right
    refine ⟨b1, hb1, fun b2 hprof => ?_⟩
    by_contra hne
    exact hTwin ⟨b2, hne, hprof⟩

/-- On any nonempty mortal population, universal numerical return already forces either
breaking qualitative twin symmetry or qualitative-profile uniqueness of an actual returning
body. -/
theorem universal_return_forces_extrinsic_or_unique {A B Q : Type*} [Nonempty A]
    (returns : A → B → Prop) (profileB : B → Q)
    (univRet : UniversalNumericalReturn returns) :
    (∃ a b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
    (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  rcases universal_return_per_mortal_dichotomy returns profileB univRet a with
    ⟨b1, b2, h⟩ | ⟨b1, h⟩
  · exact Or.inl ⟨a, b1, b2, h⟩
  · exact Or.inr ⟨a, b1, h⟩

/-- Sharp exhaustive three-way escape classification under physical non-colocation of
renewed matter: any model achieving universal numerical return must satisfy at least one of
three pairwise independent structural commitments, with escape (iii) strictly mutually
exclusive of escapes (i) and (ii):
(i) fresh-matter extrinsic indexical provenance (a fresh-matter returning body carrying zero
    original historical tokens of `a` is selected over a qualitative duplicate),
(ii) qualitative-profile uniqueness of a fresh-matter returning body (blocking co-existing
     duplication of that returning body's profile, as modeled by a non-broadcastable carrier
     or intermediate uniqueness), or
(iii) matter-anchored return backed by a pairwise-disjoint conserved material core and
      Hall's matching condition on `lifeTokens`.

Pure logic establishes this exhaustive three-way menu without deciding which escape obtains
in reality. Any framework affirming qualitative return and multi-instantiable qualitative
profiles (such as secular computational patternism) is blocked by escapes (i) and (ii),
while any framework rejecting both fresh-matter extrinsic provenance and returning-body
profile uniqueness under cardinality-deficit biological recycling (such as naive embodied
monism) is blocked by escape (iii). -/
theorem embodied_gap_exhaustive_escape_classification {A B Q M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) (renewedTokens : B → Finset M)
    (returns : A → B → Prop) (profileB : B → Q)
    (disjointRenewed : DisjointRenewedMatter renewedTokens)
    (univRet : UniversalNumericalReturn returns) :
    (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
      profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
    (∃ a b1, returns a b1 ∧ Disjoint (lifeTokens a) (renewedTokens b1) ∧
      ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∨
    (MatterAnchoredReturn lifeTokens renewedTokens returns ∧
      RetainsDisjointCore lifeTokens ∧
      ∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card) := by
  by_cases hAnchor : MatterAnchoredReturn lifeTokens renewedTokens returns
  · obtain ⟨hcore, hHall⟩ :=
      matter_anchored_return_forces_hall lifeTokens renewedTokens returns univRet hAnchor
        disjointRenewed
    exact Or.inr (Or.inr ⟨hAnchor, hcore, hHall⟩)
  · have hex : ∃ a b1, returns a b1 ∧ Disjoint (lifeTokens a) (renewedTokens b1) := by
      by_contra hNone
      apply hAnchor
      intro a b1 hb1
      have hnotDisj : ¬ Disjoint (lifeTokens a) (renewedTokens b1) :=
        fun hdisj => hNone ⟨a, b1, hb1, hdisj⟩
      exact Finset.not_disjoint_iff.mp hnotDisj
    obtain ⟨a, b1, hb1, hdisj⟩ := hex
    by_cases hTwin : ∃ b2 : B, b2 ≠ b1 ∧ profileB b2 = profileB b1
    · obtain ⟨b2, hne, hprof⟩ := hTwin
      exact Or.inl ⟨a, b1, b2, hdisj, hprof.symm, hb1,
        fun hb2 => hne (univRet.2.noSplit hb2 hb1)⟩
    · refine Or.inr (Or.inl ⟨a, b1, hb1, hdisj, fun b2 hprof => ?_⟩)
      by_contra hne
      exact hTwin ⟨b2, hne, hprof⟩

/-- Compact projection of `embodied_gap_exhaustive_escape_classification`: under physical
non-colocation of renewed matter, universal numerical return forces fresh-matter extrinsic
twin symmetry breaking, returning-body profile uniqueness, or Hall's matching condition on
`lifeTokens`. -/
theorem embodied_gap_matter_coupled_escape_classification {A B Q M : Type*} [DecidableEq M]
    (lifeTokens : A → Finset M) (renewedTokens : B → Finset M)
    (returns : A → B → Prop) (profileB : B → Q)
    (disjointRenewed : DisjointRenewedMatter renewedTokens)
    (univRet : UniversalNumericalReturn returns) :
    (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
      profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
    (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∨
    (∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card) := by
  rcases embodied_gap_exhaustive_escape_classification
      lifeTokens renewedTokens returns profileB disjointRenewed univRet with
    hExt | ⟨a, b1, hb1, _, huniq⟩ | ⟨_, _, hHall⟩
  · exact Or.inl hExt
  · exact Or.inr (Or.inl ⟨a, b1, hb1, huniq⟩)
  · exact Or.inr (Or.inr hHall)

/-- Under a Hall-deficient recycling pool (for example `Fintype.card M < Fintype.card A`),
conserved-matter anchoring under physical non-colocation is impossible, closing off escape
(iii). Every coherent model of universal numerical return must therefore accept either
non-qualitative twin symmetry breaking or returning-body profile uniqueness, and under
`DisjointRenewedMatter` it must accept one of the two strictly fresh-matter escapes. -/
theorem hall_obstruction_forces_nonmaterial_escape {A B Q M : Type*}
    [DecidableEq M] (lifeTokens : A → Finset M) (renewedTokens : B → Finset M)
    (returns : A → B → Prop) (profileB : B → Q)
    (hallFail : ¬ (∀ S : Finset A, S.card ≤ (S.biUnion lifeTokens).card))
    (univRet : UniversalNumericalReturn returns) :
    ¬ RetainsDisjointCore lifeTokens ∧
    ¬ (MatterAnchoredReturn lifeTokens renewedTokens returns ∧
       DisjointRenewedMatter renewedTokens) ∧
    ((∃ a b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
     (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1)) ∧
    (DisjointRenewedMatter renewedTokens →
      (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
        profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
      (∃ a b1, returns a b1 ∧ Disjoint (lifeTokens a) (renewedTokens b1) ∧
        ∀ b2, profileB b2 = profileB b1 → b2 = b1)) := by
  have hNonempty : Nonempty A := by
    by_contra hEmpty
    apply hallFail
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, _⟩
    · rw [Finset.card_empty]
      exact Nat.zero_le _
    · exact False.elim (hEmpty ⟨a⟩)
  obtain ⟨a₀⟩ := hNonempty
  have hDichot :
      (∃ a b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∨
      (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) := by
    rcases universal_return_per_mortal_dichotomy returns profileB univRet a₀ with
      ⟨b1, b2, h⟩ | ⟨b1, h⟩
    · exact Or.inl ⟨a₀, b1, b2, h⟩
    · exact Or.inr ⟨a₀, b1, h⟩
  refine ⟨fun hcore => hallFail ((retains_disjoint_core_iff_hall lifeTokens).mp hcore), ?_,
    hDichot, ?_⟩
  · rintro ⟨anchored, disjointRenewed⟩
    exact hallFail (matter_anchored_return_forces_hall
      lifeTokens renewedTokens returns univRet anchored disjointRenewed).2
  · intro disjointRenewed
    rcases embodied_gap_exhaustive_escape_classification
        lifeTokens renewedTokens returns profileB disjointRenewed univRet with
      hExt | hUniq | ⟨_, _, hHall⟩
    · exact Or.inl hExt
    · exact Or.inr hUniq
    · exact False.elim (hallFail hHall)

/-! ## 4. Constructive consistency witnesses for all three escapes -/

namespace EscapeWitnesses

/-- Recycled two-mortal history sharing a single conserved physical token. -/
def recycledLife : Bool → Finset Unit := fun _ => {()}

/-- Conserved two-mortal history with one distinct original physical token per mortal. -/
def conservedLife : Bool → Finset Bool := fun a => {a}

theorem recycledLife_no_core : ¬ RetainsDisjointCore recycledLife :=
  single_slot_pigeonhole (eligible := recycledLife) (d₁ := false) (d₂ := true)
    (fun h => Bool.noConfusion h)

theorem recycledLife_hall_fails :
    ¬ (∀ S : Finset Bool, S.card ≤ (S.biUnion recycledLife).card) :=
  fun hall => recycledLife_no_core ((retains_disjoint_core_iff_hall recycledLife).mpr hall)

theorem conservedLife_hall_holds :
    ∀ S : Finset Bool, S.card ≤ (S.biUnion conservedLife).card :=
  (retains_disjoint_core_iff_hall conservedLife).mp
    ⟨id, Function.injective_id, fun a => Finset.mem_singleton_self a⟩

private theorem prod_fst_multiInstantiable :
    FreshMatterMultiInstantiable (Prod.fst : Bool × Bool → Bool) := by
  intro b1
  rcases b1 with ⟨a, tag⟩
  refine ⟨(a, !tag), ?_, rfl⟩
  intro h
  cases tag <;> cases h

/-- Witness 1 data: fresh-matter renewed bodies with duplicate qualitative twins and
extrinsic indexical selection of the `false` branch. -/
def extrinsicRenewedTokens : Bool × Bool → Finset Unit := fun _ => ∅
def extrinsicProfile : Bool × Bool → Bool := Prod.fst
def extrinsicReturns : Bool → Bool × Bool → Prop := fun a b => b = (a, false)

/-- Witness 1 realizes escape (i) alone: fresh-matter extrinsic indexical provenance holds,
while returning-body (and global) profile uniqueness (ii) and matter-anchored / Hall-feasible
conserved material core (iii) all fail. -/
theorem witness_extrinsic_only :
    UniversalNumericalReturn extrinsicReturns ∧
    DisjointRenewedMatter extrinsicRenewedTokens ∧
    (∃ a b1 b2, Disjoint (recycledLife a) (extrinsicRenewedTokens b1) ∧
      extrinsicProfile b1 = extrinsicProfile b2 ∧
      extrinsicReturns a b1 ∧ ¬ extrinsicReturns a b2) ∧
    (∃ a b1 b2, extrinsicProfile b1 = extrinsicProfile b2 ∧
      extrinsicReturns a b1 ∧ ¬ extrinsicReturns a b2) ∧
    ¬ (∃ b1, ∀ b2, extrinsicProfile b2 = extrinsicProfile b1 → b2 = b1) ∧
    ¬ (∃ a b1, extrinsicReturns a b1 ∧
      ∀ b2, extrinsicProfile b2 = extrinsicProfile b1 → b2 = b1) ∧
    ¬ MatterAnchoredReturn recycledLife extrinsicRenewedTokens extrinsicReturns ∧
    ¬ RetainsDisjointCore recycledLife ∧
    ¬ (∀ S : Finset Bool, S.card ≤ (S.biUnion recycledLife).card) := by
  have huniv : UniversalNumericalReturn extrinsicReturns := by
    refine ⟨fun a => ⟨(a, false), rfl⟩, ⟨?_, ?_⟩⟩
    · intro _ _ _ hx hy
      exact Eq.trans hx (Eq.symm hy)
    · intro _ _ _ ha hc
      exact congrArg Prod.fst (Eq.trans (Eq.symm ha) hc)
  have hdisjRen : DisjointRenewedMatter extrinsicRenewedTokens := by
    intro m _ _ hm _
    exact False.elim (Finset.notMem_empty m hm)
  have hne : ¬ extrinsicReturns false (false, true) := by
    intro h
    exact Bool.noConfusion (congrArg Prod.snd h)
  have hfreshExt : ∃ a b1 b2, Disjoint (recycledLife a) (extrinsicRenewedTokens b1) ∧
      extrinsicProfile b1 = extrinsicProfile b2 ∧
      extrinsicReturns a b1 ∧ ¬ extrinsicReturns a b2 :=
    ⟨false, (false, false), (false, true),
      Finset.disjoint_empty_right (recycledLife false), rfl, rfl, hne⟩
  have hExt : ∃ a b1 b2, extrinsicProfile b1 = extrinsicProfile b2 ∧
      extrinsicReturns a b1 ∧ ¬ extrinsicReturns a b2 :=
    ⟨false, (false, false), (false, true), rfl, rfl, hne⟩
  have hnoUniq : ¬ (∃ b1, ∀ b2, extrinsicProfile b2 = extrinsicProfile b1 → b2 = b1) := by
    rintro ⟨b1, huniq⟩
    obtain ⟨b2, hne2, hprof⟩ := prod_fst_multiInstantiable b1
    exact hne2 (huniq b2 hprof)
  have hnoRetUniq : ¬ (∃ a b1, extrinsicReturns a b1 ∧
      ∀ b2, extrinsicProfile b2 = extrinsicProfile b1 → b2 = b1) := by
    rintro ⟨_, b1, _, huniq⟩
    exact hnoUniq ⟨b1, huniq⟩
  have hnoAnchor : ¬ MatterAnchoredReturn recycledLife extrinsicRenewedTokens extrinsicReturns := by
    intro hAnchor
    obtain ⟨m, _, hm⟩ := hAnchor false (false, false) rfl
    exact Finset.notMem_empty m hm
  exact ⟨huniv, hdisjRen, hfreshExt, hExt, hnoUniq, hnoRetUniq, hnoAnchor,
    recycledLife_no_core, recycledLife_hall_fails⟩

/-- Witness 2 data: non-broadcastable unique carriers supporting purely qualitative return
with fresh matter under a Hall-deficient recycled pool. -/
def uniqueRenewedTokens : Bool → Finset Unit := fun _ => ∅
def uniqueProfile : Bool → Bool := id
def uniqueReturns : Bool → Bool → Prop := fun a b => a = b

/-- Witness 2 realizes escape (ii) alone: qualitative-profile uniqueness of a fresh-matter
returning body holds with purely qualitative return, while extrinsic provenance (i) and
matter-anchored / Hall-feasible core (iii) all fail. -/
theorem witness_unique_carrier_only :
    UniversalNumericalReturn uniqueReturns ∧
    DisjointRenewedMatter uniqueRenewedTokens ∧
    QualitativeReturn uniqueReturns uniqueProfile ∧
    ¬ (∃ a b1 b2, Disjoint (recycledLife a) (uniqueRenewedTokens b1) ∧
      uniqueProfile b1 = uniqueProfile b2 ∧
      uniqueReturns a b1 ∧ ¬ uniqueReturns a b2) ∧
    ¬ (∃ a b1 b2, uniqueProfile b1 = uniqueProfile b2 ∧
      uniqueReturns a b1 ∧ ¬ uniqueReturns a b2) ∧
    (∃ a b1, uniqueReturns a b1 ∧ Disjoint (recycledLife a) (uniqueRenewedTokens b1) ∧
      ∀ b2, uniqueProfile b2 = uniqueProfile b1 → b2 = b1) ∧
    (∃ b1, ∀ b2, uniqueProfile b2 = uniqueProfile b1 → b2 = b1) ∧
    ¬ MatterAnchoredReturn recycledLife uniqueRenewedTokens uniqueReturns ∧
    ¬ RetainsDisjointCore recycledLife ∧
    ¬ (∀ S : Finset Bool, S.card ≤ (S.biUnion recycledLife).card) := by
  have huniv : UniversalNumericalReturn uniqueReturns := by
    refine ⟨fun a => ⟨a, rfl⟩, ⟨?_, ?_⟩⟩
    · intro _ _ _ hx hy
      exact Eq.trans (Eq.symm hx) hy
    · intro _ _ _ ha hc
      exact Eq.trans ha (Eq.symm hc)
  have hdisjRen : DisjointRenewedMatter uniqueRenewedTokens := by
    intro m _ _ hm _
    exact False.elim (Finset.notMem_empty m hm)
  have hqual : QualitativeReturn uniqueReturns uniqueProfile := by
    intro _ b1 b2 hprof
    change b1 = b2 at hprof
    cases hprof
    exact Iff.rfl
  have hnoExt : ¬ (∃ a b1 b2, uniqueProfile b1 = uniqueProfile b2 ∧
      uniqueReturns a b1 ∧ ¬ uniqueReturns a b2) := by
    rintro ⟨a, b1, b2, hprof, hb1, hnb2⟩
    exact hnb2 ((hqual a b1 b2 hprof).mp hb1)
  have hnoFreshExt : ¬ (∃ a b1 b2, Disjoint (recycledLife a) (uniqueRenewedTokens b1) ∧
      uniqueProfile b1 = uniqueProfile b2 ∧
      uniqueReturns a b1 ∧ ¬ uniqueReturns a b2) := by
    rintro ⟨a, b1, b2, _, hprof, hb1, hnb2⟩
    exact hnoExt ⟨a, b1, b2, hprof, hb1, hnb2⟩
  have hretUniq : ∃ a b1, uniqueReturns a b1 ∧
      Disjoint (recycledLife a) (uniqueRenewedTokens b1) ∧
      ∀ b2, uniqueProfile b2 = uniqueProfile b1 → b2 = b1 :=
    ⟨false, false, rfl, Finset.disjoint_empty_right (recycledLife false), fun _ h => h⟩
  have huniq : ∃ b1, ∀ b2, uniqueProfile b2 = uniqueProfile b1 → b2 = b1 :=
    ⟨false, fun _ h => h⟩
  have hnoAnchor : ¬ MatterAnchoredReturn recycledLife uniqueRenewedTokens uniqueReturns := by
    intro hAnchor
    obtain ⟨m, _, hm⟩ := hAnchor false false rfl
    exact Finset.notMem_empty m hm
  exact ⟨huniv, hdisjRen, hqual, hnoFreshExt, hnoExt, hretUniq, huniq, hnoAnchor,
    recycledLife_no_core, recycledLife_hall_fails⟩

/-- Witness 3 data: Hall-feasible conserved material core paired with fresh-matter
qualitative duplicates. Only the body bearing the original physical atom continues the
mortal, with zero fresh-matter extrinsic selection. -/
def coreRenewedTokens : Bool × Bool → Finset Bool
  | (a, false) => {a}
  | (_, true) => ∅

def coreProfile : Bool × Bool → Bool := Prod.fst

def coreReturns : Bool → Bool × Bool → Prop :=
  fun a b => coreProfile b = a ∧ ¬ Disjoint (conservedLife a) (coreRenewedTokens b)

private theorem coreReturns_iff (a : Bool) (b : Bool × Bool) :
    coreReturns a b ↔ b = (a, false) := by
  rcases b with ⟨c, tag⟩
  cases tag with
  | false =>
    constructor
    · rintro ⟨hc, _⟩
      exact congrArg (fun x => (x, false)) hc
    · intro h
      have hc : c = a := congrArg Prod.fst h
      refine ⟨hc, ?_⟩
      intro hdisj
      have hself : a ∈ conservedLife a := Finset.mem_singleton_self a
      have hren : a ∈ coreRenewedTokens (c, false) := Finset.mem_singleton.mpr hc.symm
      exact Finset.disjoint_left.mp hdisj hself hren
  | true =>
    constructor
    · rintro ⟨_, hndisj⟩
      exact False.elim (hndisj (Finset.disjoint_empty_right (conservedLife a)))
    · intro h
      exact Bool.noConfusion (congrArg Prod.snd h)

/-- Witness 3 realizes escape (iii) alone in the matter-coupled classification: a
Hall-feasible conserved material core anchors universal numerical return, while fresh-matter
extrinsic provenance (i) and returning-body (and global) profile uniqueness (ii) both fail.
Notice that the conserved original token itself separates `(a, false)` from its fresh-matter
qualitative duplicate `(a, true)`, while fresh-matter return remains purely qualitative. -/
theorem witness_hall_core_only :
    UniversalNumericalReturn coreReturns ∧
    DisjointRenewedMatter coreRenewedTokens ∧
    MatterAnchoredReturn conservedLife coreRenewedTokens coreReturns ∧
    FreshMatterReturnIsQualitative conservedLife coreRenewedTokens coreReturns coreProfile ∧
    ¬ (∃ a b1 b2, Disjoint (conservedLife a) (coreRenewedTokens b1) ∧
      coreProfile b1 = coreProfile b2 ∧ coreReturns a b1 ∧ ¬ coreReturns a b2) ∧
    ¬ (∃ b1, ∀ b2, coreProfile b2 = coreProfile b1 → b2 = b1) ∧
    ¬ (∃ a b1, coreReturns a b1 ∧
      ∀ b2, coreProfile b2 = coreProfile b1 → b2 = b1) ∧
    RetainsDisjointCore conservedLife ∧
    (∀ S : Finset Bool, S.card ≤ (S.biUnion conservedLife).card) := by
  have huniv : UniversalNumericalReturn coreReturns := by
    refine ⟨fun a => ⟨(a, false), (coreReturns_iff a (a, false)).mpr rfl⟩, ⟨?_, ?_⟩⟩
    · intro a x y hx hy
      exact ((coreReturns_iff a x).mp hx).trans ((coreReturns_iff a y).mp hy).symm
    · intro a c x ha hc
      exact congrArg Prod.fst
        (((coreReturns_iff a x).mp ha).symm.trans ((coreReturns_iff c x).mp hc))
  have hdisjRen : DisjointRenewedMatter coreRenewedTokens := by
    intro m b1 b2 h1 h2
    rcases b1 with ⟨c1, tag1⟩
    rcases b2 with ⟨c2, tag2⟩
    cases tag1 with
    | false =>
      cases tag2 with
      | false =>
        have hc1 : m = c1 := Finset.mem_singleton.mp h1
        have hc2 : m = c2 := Finset.mem_singleton.mp h2
        exact congrArg (fun x => (x, false)) (hc1.symm.trans hc2)
      | true => exact False.elim (Finset.notMem_empty m h2)
    | true => exact False.elim (Finset.notMem_empty m h1)
  have hanchored : MatterAnchoredReturn conservedLife coreRenewedTokens coreReturns :=
    fun _ _ hb => Finset.not_disjoint_iff.mp hb.2
  have hfreshQual :
      FreshMatterReturnIsQualitative conservedLife coreRenewedTokens coreReturns coreProfile :=
    fun _ _ _ hdisj _ hb1 => False.elim (hb1.2 hdisj)
  have hnoFreshExt :
      ¬ (∃ a b1 b2, Disjoint (conservedLife a) (coreRenewedTokens b1) ∧
        coreProfile b1 = coreProfile b2 ∧ coreReturns a b1 ∧ ¬ coreReturns a b2) := by
    rintro ⟨_, _, _, hdisj, _, hb1, _⟩
    exact hb1.2 hdisj
  have hnoUniq : ¬ (∃ b1, ∀ b2, coreProfile b2 = coreProfile b1 → b2 = b1) := by
    rintro ⟨b1, huniq⟩
    obtain ⟨b2, hne2, hprof⟩ := prod_fst_multiInstantiable b1
    exact hne2 (huniq b2 hprof)
  have hnoRetUniq : ¬ (∃ a b1, coreReturns a b1 ∧
      ∀ b2, coreProfile b2 = coreProfile b1 → b2 = b1) := by
    rintro ⟨_, b1, _, huniq⟩
    exact hnoUniq ⟨b1, huniq⟩
  have hcore : RetainsDisjointCore conservedLife :=
    ⟨id, Function.injective_id, fun a => Finset.mem_singleton_self a⟩
  exact ⟨huniv, hdisjRen, hanchored, hfreshQual, hnoFreshExt, hnoUniq, hnoRetUniq, hcore,
    conservedLife_hall_holds⟩

end EscapeWitnesses

/-- Constructive consistency and mutual independence of all three escapes in
`embodied_gap_exhaustive_escape_classification`:
(1) Escape (i) alone (fresh-matter extrinsic provenance, with multi-instantiable profiles,
    no matter anchoring, and a Hall deficit),
(2) Escape (ii) alone (fresh-matter returning-body profile uniqueness, with purely
    qualitative return, no matter anchoring, and a Hall deficit), and
(3) Escape (iii) alone (matter-anchored return with a Hall-feasible conserved material core,
    with fresh-matter qualitative symmetry and multi-instantiable qualitative profiles). -/
theorem escape_witnesses_consistent :
    (∃ (lifeTokens : Bool → Finset Unit) (renewedTokens : Bool × Bool → Finset Unit)
        (returns : Bool → Bool × Bool → Prop) (profileB : Bool × Bool → Bool),
      UniversalNumericalReturn returns ∧
      DisjointRenewedMatter renewedTokens ∧
      (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
        profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∧
      (∃ a b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∧
      ¬ (∃ b1, ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      ¬ (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      ¬ MatterAnchoredReturn lifeTokens renewedTokens returns ∧
      ¬ RetainsDisjointCore lifeTokens ∧
      ¬ (∀ S : Finset Bool, S.card ≤ (S.biUnion lifeTokens).card)) ∧
    (∃ (lifeTokens : Bool → Finset Unit) (renewedTokens : Bool → Finset Unit)
        (returns : Bool → Bool → Prop) (profileB : Bool → Bool),
      UniversalNumericalReturn returns ∧
      DisjointRenewedMatter renewedTokens ∧
      QualitativeReturn returns profileB ∧
      ¬ (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
        profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∧
      ¬ (∃ a b1 b2, profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∧
      (∃ a b1, returns a b1 ∧ Disjoint (lifeTokens a) (renewedTokens b1) ∧
        ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      (∃ b1, ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      ¬ MatterAnchoredReturn lifeTokens renewedTokens returns ∧
      ¬ RetainsDisjointCore lifeTokens ∧
      ¬ (∀ S : Finset Bool, S.card ≤ (S.biUnion lifeTokens).card)) ∧
    (∃ (lifeTokens : Bool → Finset Bool) (renewedTokens : Bool × Bool → Finset Bool)
        (returns : Bool → Bool × Bool → Prop) (profileB : Bool × Bool → Bool),
      UniversalNumericalReturn returns ∧
      DisjointRenewedMatter renewedTokens ∧
      MatterAnchoredReturn lifeTokens renewedTokens returns ∧
      FreshMatterReturnIsQualitative lifeTokens renewedTokens returns profileB ∧
      ¬ (∃ a b1 b2, Disjoint (lifeTokens a) (renewedTokens b1) ∧
        profileB b1 = profileB b2 ∧ returns a b1 ∧ ¬ returns a b2) ∧
      ¬ (∃ b1, ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      ¬ (∃ a b1, returns a b1 ∧ ∀ b2, profileB b2 = profileB b1 → b2 = b1) ∧
      RetainsDisjointCore lifeTokens ∧
      (∀ S : Finset Bool, S.card ≤ (S.biUnion lifeTokens).card)) :=
  ⟨⟨EscapeWitnesses.recycledLife, EscapeWitnesses.extrinsicRenewedTokens,
      EscapeWitnesses.extrinsicReturns, EscapeWitnesses.extrinsicProfile,
      EscapeWitnesses.witness_extrinsic_only⟩,
   ⟨EscapeWitnesses.recycledLife, EscapeWitnesses.uniqueRenewedTokens,
      EscapeWitnesses.uniqueReturns, EscapeWitnesses.uniqueProfile,
      EscapeWitnesses.witness_unique_carrier_only⟩,
   ⟨EscapeWitnesses.conservedLife, EscapeWitnesses.coreRenewedTokens,
      EscapeWitnesses.coreReturns, EscapeWitnesses.coreProfile,
      EscapeWitnesses.witness_hall_core_only⟩⟩

end DDF.FrontierDiscovery.RecycledMatterHallObstructionAndGapTrilemma
