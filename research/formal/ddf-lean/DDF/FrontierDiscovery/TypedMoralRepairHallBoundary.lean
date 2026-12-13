import Mathlib.Tactic
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Kernel.BlindDiscoveryMathBridges
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
import DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress

/-!
# Typed Fungible vs. Non-Fungible Moral-Repair Split & Hall Deficiency Lower Bound

This module separates scalar fungible debt clearance from single-use non-fungible wound
repair under disjoint self-generated and external restorative stock, and proves an explicit
logical independence boundary between physical stock feasibility and victim-authorized release.

## Main Results

1. **Combined Self + External Hall Feasibility Criterion
   (`combined_repair_feasible_iff_hall_sum`) & Hall Deficiency Lower Bound
   (`external_stock_at_least_hall_deficiency`, `exists_external_stock_of_card_iff_hall_deficiency`)**:
   For wounds `W`, disjoint self-generated stock `U_self` and external restorative stock `U_ext`,
   and eligibility maps `elig_self : W → Finset U_self` and `elig_ext : W → Finset U_ext`,
   combined repair over `U_self ⊕ U_ext` is feasible if and only if every finite subset
   `S : Finset W` satisfies
   `S.card ≤ (S.biUnion elig_self).card + (S.biUnion elig_ext).card`.
   Consequently, every feasible combined repair satisfies the exact Hall deficiency lower bound
   `S.card - (S.biUnion elig_self).card ≤ (S.biUnion elig_ext).card`, and this lower bound is
   tight: an external stock of cardinality `k` admitting a feasible combined repair exists if
   and only if every finite wound subset `S` has self-repair Hall deficiency at most `k`.
   Moreover, `Feasible elig_self ∨ Feasible elig_ext` implies
   `Feasible (combinedElig elig_self elig_ext)`, while the converse fails: combined repair
   covers strictly more wound portfolios than either stock alone, so as a logical predicate
   combined feasibility is strictly weaker (more permissive) than the disjunction
   (`combined_repair_strictly_stronger_than_either_alone`).

2. **Typed Fungible / Non-Fungible Moral-Repair Split
   (`typed_moral_repair_split_and_hall_deficiency`)**:
   Even when an agent rejects the zero-surplus full-duty boundary and produces a uniform
   strict positive per-period surplus `s > 0` (`∀ t, d t + s ≤ u t`), three structural facts
   hold simultaneously:
   - **(a) Fungible self-clearance**: any material debt `D_F > 0` clears internally in a finite
     horizon `N > 0` with zero external contribution (`D_F ≤ selfSurplus u d N`).
   - **(b) Unbounded fungible surplus still leaves non-fungible wounds internally infeasible**:
     `selfSurplus u d N` exceeds every rational bound `M : ℚ`, yet any nonempty subset
     `S_irrev : Finset W` with `∀ k ∈ S_irrev, elig_self k = ∅` forces `¬ Feasible elig_self`.
   - **(c) External stock lower bound**: every feasible combined repair requires at least
     `S_irrev.card` distinct external restorative units (`S_irrev.card ≤ (S_irrev.biUnion elig_ext).card`).
   Two concrete instantiations over dated occasions (`Occasion P G`) prove that both
   strictly past omitted occasions (`dated_occasion_temporal_irreversibility_split`) and
   wounds of deceased bearers (`deceased_bearer_irreversibility_split`) realize `elig_self k = ∅`
   canonically, while `later_flourishing_and_surplus_preserve_past_occasion_deficiency` links
   this directly to historical wound persistence under later flourishing.

3. **Explicit Non-Waiver Boundary (`external_stock_does_not_waive_victim_claim`)**:
   Modeling victim-authorized release by `ValidRelease r := r.signer = r.holder ∧ r.holderConsent = true`,
   both missing holder consent (`r.holderConsent ≠ true`) and third-party signing
   (`r.signer ≠ r.holder`) refute `ValidRelease r` regardless of whether combined restorative
   stock is feasible. All four truth-value combinations of
   `(Feasible (combinedElig e_self e_ext), ValidRelease r)` are realized on an irreversible
   wound, proving exact logical independence between restorative stock feasibility and
   claim release, with each single authorization defect also refuting `ValidRelease` under
   feasible offered stock (`single_authorization_defect_refutes_validRelease_under_feasible_stock`),
   and bridging to `ScopedVoluntaryWaiver` and ledger inertness `l.release w = l`
   (`third_party_fails_scopedVoluntaryWaiver_and_validRelease`).

## Explicit Boundaries and Open Questions

- **Classification boundary (`D_F` vs. `S_irrev`)**: The theorems take the type partition
  between fungible scalar debt `D_F : ℚ` and internally irreversible non-fungible wounds
  `S_irrev : Finset W` as explicit model inputs. Determining which real-world injuries belong
  in `D_F` (fully compensable by fungible material restitution), which belong in partially
  self-reparable non-fungible categories (`elig_self k` nonempty), and which belong in
  `S_irrev` (`elig_self k = ∅`, such as irreproducible past occasions or harms to deceased
  bearers) is an empirical and normative classification question outside pure combinatorics.
- **Role of the zero-surplus premise**: Under full-duty saturation (`∀ t, u t = d t`), even
  scalar fungible debt `D_F > 0` requires external contribution `D_F ≤ Δ`. Dropping that
  premise (`s > 0`) restores internal clearance for `D_F`, yet leaves the external stock
  requirement for `S_irrev` unchanged (`zero_surplus_vs_strict_surplus_fungible_contrast`).
- **Sharpness scope (`exists_external_stock_of_card_iff_hall_deficiency`)**: The exact
  `k`-unit sufficiency direction chooses an unrestricted external eligibility map
  `fun _ => Finset.univ` over `Fin k`; if external units are themselves restricted by type,
  bearer, or timing, strictly more than `k` total external units can be required.
- **Feasibility vs. authorization**: Physical or combinatorial feasibility of restorative
  stock (`Feasible (combinedElig elig_self elig_ext)`) does not authorize third-party
  unilateral waiver, and conversely a victim's valid release of a waivable claim does not
  manufacture restorative stock.
- **Open mathematical extensions**: Generalizing single-use bipartite Hall deficiency to
  multi-unit weighted fractional redress schedules, incorporating stochastic future supply,
  and characterizing coercion-free consent verification under partial observability remain
  open extensions beyond the exact finite boundary proved here.
-/

namespace DDF.FrontierDiscovery.TypedMoralRepairHallBoundary

open DDF.Foundations.NonFungibleMatchingAndPhase
  (hallFeasible_iff_hall disjointUnionEligible disjointUnionEligible_eq_union
   biUnion_disjointUnionEligible card_biUnion_disjointUnionEligible
   disjoint_union_eligible hallFeasible_disjointUnion_of_left
   hallFeasible_disjointUnion_of_right subsetDeficiency_le_external_biUnion_card
   subsetDeficiency_le_external_card exists_external_pool_iff_subsetDeficiency_le
   not_hallFeasible_of_empty_subset)
open DDF.Kernel.BlindDiscoveryMathBridges
  (selfSurplus repair_needs_outside_iff surplus_clears_debt_if_capacity_exceeds_duty)
open DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary (Feasible)
open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
  (Occasion Life wound continueLife later_flourishing_preserves_wound)

section CombinedHallFeasibility

/-- Combined eligibility map over disjoint self-generated future stock `U_self` and external
restorative stock `U_ext`, embedded cleanly into the tagged disjoint union `U_self ⊕ U_ext`. -/
def combinedElig {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (w : W) : Finset (U_self ⊕ U_ext) :=
  (elig_self w).map Function.Embedding.inl ∪ (elig_ext w).map Function.Embedding.inr

/-- The Hall deficiency of a finite wound subset `S` relative to an eligibility map `elig`:
the truncated excess `S.card - (S.biUnion elig).card` of wound demands over eligible units. -/
def hallDeficiency {W U : Type*} [DecidableEq U]
    (elig : W → Finset U) (S : Finset W) : ℕ :=
  S.card - (S.biUnion elig).card

private theorem combinedElig_eq_disjointUnionEligible
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext) :
    combinedElig elig_self elig_ext = disjointUnionEligible elig_self elig_ext :=
  funext fun w => (disjointUnionEligible_eq_union elig_self elig_ext w).symm

/-- Neighborhood decomposition for `combinedElig`: the combined neighborhood of any finite
wound subset `S` is the union of the tagged self-generated neighborhood and the tagged
external neighborhood. -/
theorem biUnion_combinedElig {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext) (S : Finset W) :
    S.biUnion (combinedElig elig_self elig_ext) =
      (S.biUnion elig_self).map Function.Embedding.inl ∪
      (S.biUnion elig_ext).map Function.Embedding.inr := by
  rw [combinedElig_eq_disjointUnionEligible, biUnion_disjointUnionEligible]
  exact disjointUnionEligible_eq_union (fun _ : Unit => S.biUnion elig_self)
    (fun _ : Unit => S.biUnion elig_ext) ()

/-- Exact cardinality additivity of the combined neighborhood across disjoint self-generated
and external stock types. -/
theorem card_biUnion_combinedElig {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext) (S : Finset W) :
    (S.biUnion (combinedElig elig_self elig_ext)).card =
      (S.biUnion elig_self).card + (S.biUnion elig_ext).card := by
  rw [combinedElig_eq_disjointUnionEligible]
  exact card_biUnion_disjointUnionEligible elig_self elig_ext S

/-- Combined Self + External Hall Feasibility Criterion:
repair of wounds `W` using disjoint self-generated stock `U_self` and external restorative
stock `U_ext` is feasible if and only if for every finite subset `S : Finset W`, the sum of
the self-eligible and external-eligible neighborhood cardinalities covers `S.card`. -/
theorem combined_repair_feasible_iff_hall_sum
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext) :
    Feasible (combinedElig elig_self elig_ext) ↔
      ∀ S : Finset W, S.card ≤ (S.biUnion elig_self).card + (S.biUnion elig_ext).card := by
  rw [combinedElig_eq_disjointUnionEligible]
  exact disjoint_union_eligible elig_self elig_ext

/-- Exact Hall Deficiency Lower Bound:
for every finite subset `S : Finset W`, if combined self + external repair is feasible, then
the external neighborhood `(S.biUnion elig_ext).card` is at least the self-repair Hall
deficiency `S.card - (S.biUnion elig_self).card`. -/
theorem external_stock_at_least_hall_deficiency
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (S : Finset W) (hFeas : Feasible (combinedElig elig_self elig_ext)) :
    S.card - (S.biUnion elig_self).card ≤ (S.biUnion elig_ext).card := by
  rw [combinedElig_eq_disjointUnionEligible] at hFeas
  exact subsetDeficiency_le_external_biUnion_card elig_self elig_ext S hFeas

/-- For any finite external stock type `U_ext`, feasibility of combined repair forces the
total external stock cardinality `Fintype.card U_ext` to be at least the self-repair Hall
deficiency of every finite wound subset `S : Finset W`. -/
theorem external_stock_card_at_least_hall_deficiency
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext] [Fintype U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (S : Finset W) (hFeas : Feasible (combinedElig elig_self elig_ext)) :
    S.card - (S.biUnion elig_self).card ≤ Fintype.card U_ext := by
  rw [combinedElig_eq_disjointUnionEligible] at hFeas
  exact subsetDeficiency_le_external_card elig_self elig_ext S hFeas

/-- Sharpness of the Hall Deficiency Lower Bound:
there exists an external eligibility map into an external stock of cardinality `k` making
combined repair feasible if and only if every finite subset `S : Finset W` has self-repair
Hall deficiency at most `k`. -/
theorem exists_external_stock_of_card_iff_hall_deficiency
    {W U_self : Type*} [DecidableEq U_self]
    (elig_self : W → Finset U_self) (k : ℕ) :
    (∃ elig_ext : W → Finset (Fin k), Feasible (combinedElig elig_self elig_ext)) ↔
      ∀ S : Finset W, S.card - (S.biUnion elig_self).card ≤ k := by
  simp_rw [combinedElig_eq_disjointUnionEligible]
  exact exists_external_pool_iff_subsetDeficiency_le elig_self k

/-- Self-repair alone is feasible if and only if every finite wound subset has zero Hall
deficiency relative to `elig_self`. -/
theorem self_feasible_iff_zero_hall_deficiency
    {W U_self : Type*} [DecidableEq U_self]
    (elig_self : W → Finset U_self) :
    Feasible elig_self ↔ ∀ S : Finset W, hallDeficiency elig_self S = 0 :=
  (hallFeasible_iff_hall elig_self).trans
    (forall_congr' fun _ => Nat.sub_eq_zero_iff_le.symm)

/-- Any feasible self-repair embeds into a feasible combined repair for arbitrary external
stock via disjoint-pool weakening. -/
theorem feasible_combined_of_self
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (hSelf : Feasible elig_self) :
    Feasible (combinedElig elig_self elig_ext) := by
  rw [combinedElig_eq_disjointUnionEligible]
  exact hallFeasible_disjointUnion_of_left elig_self elig_ext hSelf

/-- Symmetrically, any feasible external repair embeds into a feasible combined repair. -/
theorem feasible_combined_of_ext
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (hExt : Feasible elig_ext) :
    Feasible (combinedElig elig_self elig_ext) := by
  rw [combinedElig_eq_disjointUnionEligible]
  exact hallFeasible_disjointUnion_of_right elig_self elig_ext hExt

/-- Every subset whose elements have empty eligibility produces an empty neighborhood. -/
theorem biUnion_eq_empty_of_forall_empty {W U : Type*} [DecidableEq U]
    (elig : W → Finset U) {S : Finset W} (hEmpty : ∀ k ∈ S, elig k = ∅) :
    S.biUnion elig = ∅ := by
  ext u
  constructor
  · intro hu
    obtain ⟨k, hk, huk⟩ := Finset.mem_biUnion.mp hu
    rw [hEmpty k hk] at huk
    exact huk
  · intro hu
    exact False.elim (Finset.notMem_empty u hu)

/-- For any finite wound subset `S` whose elements all have empty eligibility, the Hall
deficiency equals the full cardinality `S.card`. -/
theorem hallDeficiency_eq_card_of_forall_empty {W U : Type*} [DecidableEq U]
    (elig : W → Finset U) {S : Finset W} (hEmpty : ∀ k ∈ S, elig k = ∅) :
    hallDeficiency elig S = S.card := by
  unfold hallDeficiency
  rw [biUnion_eq_empty_of_forall_empty elig hEmpty, Finset.card_empty, Nat.sub_zero]

/-- A nonempty subset with uniformly empty eligibility refutes feasibility directly. -/
theorem not_feasible_of_empty_subset {W U : Type*}
    (elig : W → Finset U) {S : Finset W}
    (hNe : S.Nonempty) (hEmpty : ∀ k ∈ S, elig k = ∅) :
    ¬ Feasible elig :=
  not_hallFeasible_of_empty_subset hNe hEmpty

/-- When external eligibility is uniformly empty, combined feasibility reduces identically
to internal self-repair feasibility. -/
theorem feasible_combined_iff_self_of_ext_empty
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext)
    (hExtEmpty : ∀ w, elig_ext w = ∅) :
    Feasible (combinedElig elig_self elig_ext) ↔ Feasible elig_self := by
  rw [combined_repair_feasible_iff_hall_sum]
  refine Iff.trans ?_ (hallFeasible_iff_hall elig_self).symm
  exact forall_congr' fun S => by
    rw [biUnion_eq_empty_of_forall_empty elig_ext (fun k _ => hExtEmpty k),
      Finset.card_empty, Nat.add_zero]

/-- Synergy of Combined Repair:
combined repair strictly extends what either stock can repair alone (`Feasible elig_self ∨ Feasible elig_ext`
implies `Feasible (combinedElig elig_self elig_ext)`, making combined feasibility logically strictly
weaker than the disjunction). In a two-wound portfolio where one wound is repairable only internally
and the other only externally, neither stock suffices alone, yet their disjoint union is feasible. -/
theorem combined_repair_strictly_stronger_than_either_alone :
    ∃ (elig_self : Bool → Finset (Fin 1)) (elig_ext : Bool → Finset (Fin 1)),
      ¬ Feasible elig_self ∧
      ¬ Feasible elig_ext ∧
      Feasible (combinedElig elig_self elig_ext) := by
  let e_self : Bool → Finset (Fin 1) := fun w => match w with
    | false => Finset.univ
    | true => ∅
  let e_ext : Bool → Finset (Fin 1) := fun w => match w with
    | false => ∅
    | true => Finset.univ
  let alloc : Bool → Fin 1 ⊕ Fin 1 := fun w => match w with
    | false => Sum.inl ⟨0, Nat.zero_lt_one⟩
    | true => Sum.inr ⟨0, Nat.zero_lt_one⟩
  refine ⟨e_self, e_ext, ?_, ?_, ⟨alloc, ?_, ?_⟩⟩
  · exact not_feasible_of_empty_subset e_self (S := {true}) (Finset.singleton_nonempty true)
      (fun k hk => by have h := Finset.mem_singleton.mp hk; subst h; rfl)
  · exact not_feasible_of_empty_subset e_ext (S := {false}) (Finset.singleton_nonempty false)
      (fun k hk => by have h := Finset.mem_singleton.mp hk; subst h; rfl)
  · intro a b hab
    cases a <;> cases b <;> dsimp only [alloc] at hab
    · rfl
    · cases hab
    · cases hab
    · rfl
  · intro w
    cases w with
    | false =>
      dsimp only [alloc, combinedElig, e_self, e_ext]
      exact Finset.mem_union_left _
        (Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ (⟨0, Nat.zero_lt_one⟩ : Fin 1)))
    | true =>
      dsimp only [alloc, combinedElig, e_self, e_ext]
      exact Finset.mem_union_right _
        (Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ (⟨0, Nat.zero_lt_one⟩ : Fin 1)))

end CombinedHallFeasibility

section TypedMoralRepairSplit

/-- Under uniform strict per-period surplus `s > 0` (`∀ t, d t + s ≤ u t`), cumulative
fungible self-surplus grows without bound above every rational threshold `M : ℚ`. -/
theorem selfSurplus_unbounded_of_strict_surplus (u d : ℕ → ℚ) {s : ℚ}
    (hs : 0 < s) (hSurplus : ∀ t, d t + s ≤ u t) :
    ∀ M : ℚ, ∃ N : ℕ, M ≤ selfSurplus u d N := by
  intro M
  have hPos : (0 : ℚ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  obtain ⟨N, _, hN⟩ := surplus_clears_debt_if_capacity_exceeds_duty u d hs hPos hSurplus
  exact ⟨N, le_trans (le_max_left M 1) hN⟩

/-- Typed Fungible / Non-Fungible Moral-Repair Split & Hall Deficiency Bound:
given fungible material debt `D_F > 0`, per-period duty/output sequences `d u : ℕ → ℚ`
satisfying uniform strict surplus `s > 0` (`∀ t, d t + s ≤ u t`), and a nonempty internally
irreversible wound subset `S_irrev : Finset W` with `∀ k ∈ S_irrev, elig_self k = ∅`:
1. **(a) Fungible self-clearance**: there exists a finite horizon `N > 0` such that
   `D_F ≤ selfSurplus u d N` (internal clearance at external contribution `Δ = 0`).
2. **(b) Unbounded fungible surplus still leaves non-fungible wounds infeasible internally**:
   `selfSurplus u d N` surpasses every rational bound `M : ℚ`, yet `¬ Feasible elig_self`.
3. **(c) External stock lower bound**: for every external eligibility map `elig_ext`,
   feasibility of `combinedElig elig_self elig_ext` forces
   `S_irrev.card ≤ (S_irrev.biUnion elig_ext).card`. -/
theorem typed_moral_repair_split_and_hall_deficiency
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (u d : ℕ → ℚ) {s D_F : ℚ} (hs : 0 < s) (hDF : 0 < D_F)
    (hSurplus : ∀ t, d t + s ≤ u t)
    (elig_self : W → Finset U_self) (S_irrev : Finset W)
    (hNe : S_irrev.Nonempty) (hIrrev : ∀ k ∈ S_irrev, elig_self k = ∅) :
    (∃ N : ℕ, 0 < N ∧ D_F ≤ selfSurplus u d N) ∧
    ((∀ M : ℚ, ∃ N : ℕ, M ≤ selfSurplus u d N) ∧ ¬ Feasible elig_self) ∧
    (∀ elig_ext : W → Finset U_ext,
      Feasible (combinedElig elig_self elig_ext) →
        S_irrev.card ≤ (S_irrev.biUnion elig_ext).card) := by
  refine ⟨surplus_clears_debt_if_capacity_exceeds_duty u d hs hDF hSurplus,
    ⟨selfSurplus_unbounded_of_strict_surplus u d hs hSurplus,
      not_feasible_of_empty_subset elig_self hNe hIrrev⟩,
    ?_⟩
  intro elig_ext hFeas
  have hDef := external_stock_at_least_hall_deficiency elig_self elig_ext S_irrev hFeas
  have hSelfEmpty : S_irrev.biUnion elig_self = ∅ :=
    biUnion_eq_empty_of_forall_empty elig_self hIrrev
  rw [hSelfEmpty, Finset.card_empty, Nat.sub_zero] at hDef
  exact hDef

/-- Diagnostic 2x2 Contrast (Zero-Surplus Boundary vs. Strict-Surplus Split):
1. Under full-duty saturation (`∀ t, u_zero t = d t`), clearing fungible debt `D_F` with
   external contribution `Δ` over horizon `N` requires `D_F ≤ Δ`.
2. Under uniform strict surplus (`∀ t, d t + s ≤ u_pos t`, `s > 0`), fungible debt `D_F`
   clears internally in finite time `N > 0` at `Δ = 0`, yet non-fungible irreversible wounds
   `S_irrev` remain internally infeasible and still require at least `S_irrev.card` distinct
   external restorative units. -/
theorem zero_surplus_vs_strict_surplus_fungible_contrast
    {W U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (u_zero u_pos d : ℕ → ℚ) {s D_F : ℚ}
    (hZero : ∀ t, u_zero t = d t)
    (hs : 0 < s) (hDF : 0 < D_F) (hPos : ∀ t, d t + s ≤ u_pos t)
    (elig_self : W → Finset U_self) (S_irrev : Finset W)
    (hNe : S_irrev.Nonempty) (hIrrev : ∀ k ∈ S_irrev, elig_self k = ∅) :
    (∀ (Δ : ℚ) (N : ℕ), D_F - (selfSurplus u_zero d N + Δ) ≤ 0 ↔ D_F ≤ Δ) ∧
    (∃ N : ℕ, 0 < N ∧ D_F - (selfSurplus u_pos d N + 0) ≤ 0) ∧
    ¬ Feasible elig_self ∧
    (∀ elig_ext : W → Finset U_ext,
      Feasible (combinedElig elig_self elig_ext) →
        S_irrev.card ≤ (S_irrev.biUnion elig_ext).card) := by
  obtain ⟨⟨N, hNPos, hClear⟩, ⟨_, hNotSelf⟩, hExtBound⟩ :=
    typed_moral_repair_split_and_hall_deficiency (U_ext := U_ext)
      u_pos d hs hDF hPos elig_self S_irrev hNe hIrrev
  refine ⟨fun Δ N' => repair_needs_outside_iff u_zero d hZero D_F Δ N', ?_, hNotSelf, hExtBound⟩
  exact ⟨N, hNPos, by linarith⟩

/-- Date-matched self-generated eligibility for occasion-indexed wounds `Occasion P G`:
a self-generated action `a ∈ pool_self` can execute occasion `k` only if `actTime a = k.event`. -/
def occasionTimeElig {P G U_self : Type*}
    (pool_self : Finset U_self) (actTime : U_self → ℕ)
    (k : Occasion P G) : Finset U_self :=
  pool_self.filter fun a => actTime a = k.event

/-- Strictly future self-generated actions (`cutoff < actTime a`) cannot execute an omitted
past occasion (`k.event ≤ cutoff`), yielding empty internal eligibility. -/
theorem occasionTimeElig_eq_empty_of_past {P G U_self : Type*}
    (pool_self : Finset U_self) (actTime : U_self → ℕ) (cutoff : ℕ)
    (hFuture : ∀ a ∈ pool_self, cutoff < actTime a)
    {k : Occasion P G} (hPast : k.event ≤ cutoff) :
    occasionTimeElig pool_self actTime k = ∅ := by
  ext a
  constructor
  · intro ha
    obtain ⟨haPool, haEq⟩ := Finset.mem_filter.mp ha
    have hGt : cutoff < actTime a := hFuture a haPool
    exact False.elim (by omega)
  · intro ha
    exact False.elim (Finset.notMem_empty a ha)

/-- Concrete Temporal-Irreversibility Instantiation over `Occasion P G`:
when all self-generated actions occur strictly after `cutoff` (`∀ a ∈ pool_self, cutoff < actTime a`)
and `S_past` is a nonempty finite set of past occasions (`∀ k ∈ S_past, k.event ≤ cutoff`),
uniform strict fungible surplus clears `D_F > 0` and grows without bound, yet date-matched
internal repair is infeasible and any feasible combined repair requires at least `S_past.card`
distinct external restorative units. -/
theorem dated_occasion_temporal_irreversibility_split
    {P G U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (u d : ℕ → ℚ) {s D_F : ℚ} (hs : 0 < s) (hDF : 0 < D_F)
    (hSurplus : ∀ t, d t + s ≤ u t)
    (pool_self : Finset U_self) (actTime : U_self → ℕ) (cutoff : ℕ)
    (hFuture : ∀ a ∈ pool_self, cutoff < actTime a)
    (S_past : Finset (Occasion P G)) (hNe : S_past.Nonempty)
    (hPast : ∀ k ∈ S_past, k.event ≤ cutoff) :
    (∃ N : ℕ, 0 < N ∧ D_F ≤ selfSurplus u d N) ∧
    ((∀ M : ℚ, ∃ N : ℕ, M ≤ selfSurplus u d N) ∧
      ¬ Feasible (occasionTimeElig (P := P) (G := G) pool_self actTime)) ∧
    (∀ elig_ext : Occasion P G → Finset U_ext,
      Feasible (combinedElig (occasionTimeElig pool_self actTime) elig_ext) →
        S_past.card ≤ (S_past.biUnion elig_ext).card) :=
  typed_moral_repair_split_and_hall_deficiency u d hs hDF hSurplus
    (occasionTimeElig pool_self actTime) S_past hNe
    (fun k hk => occasionTimeElig_eq_empty_of_past pool_self actTime cutoff hFuture (hPast k hk))

/-- Bridge to Historical Wound Persistence under Later Flourishing:
even when a life flourishes strictly above due at a later review date (`k.event < review`,
yielding zero review-time wound `wound life ⟨review, k.bearer, k.good⟩ = 0`) and fungible
surplus clears `D_F > 0`, the original historical wound at `k` remains strictly positive,
strictly future self-actions cannot execute `k`, and any feasible combined repair requires
at least one external unit eligible for `k`. -/
theorem later_flourishing_and_surplus_preserve_past_occasion_deficiency
    {P G U_self U_ext : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (past future : Life P G) (k : Occasion P G) {review : ℕ}
    (later : k.event < review)
    (hurt : DDF.Reality.GoodPrivationAndSuffering.Privation (past k.event) k.bearer k.good)
    (flourishes : (future review).due k.bearer k.good < (future review).realized k.bearer k.good)
    (u d : ℕ → ℚ) {s D_F : ℚ} (hs : 0 < s) (hDF : 0 < D_F)
    (hSurplus : ∀ t, d t + s ≤ u t)
    (pool_self : Finset U_self) (actTime : U_self → ℕ)
    (hFuture : ∀ a ∈ pool_self, k.event < actTime a) :
    let life := continueLife past future k.event
    wound life k = wound past k ∧
    0 < wound life k ∧
    wound life ⟨review, k.bearer, k.good⟩ = 0 ∧
    (∃ N : ℕ, 0 < N ∧ D_F ≤ selfSurplus u d N) ∧
    ¬ Feasible (occasionTimeElig (P := P) (G := G) pool_self actTime) ∧
    (∀ elig_ext : Occasion P G → Finset U_ext,
      Feasible (combinedElig (occasionTimeElig pool_self actTime) elig_ext) →
        1 ≤ (elig_ext k).card) := by
  dsimp only
  obtain ⟨hWoundEq, hWoundPos, hReviewZero, _⟩ :=
    later_flourishing_preserves_wound past future k later hurt flourishes
      (dates := {k.event}) (Finset.mem_singleton_self k.event)
  obtain ⟨hClear, ⟨_, hNotSelf⟩, hExt⟩ :=
    dated_occasion_temporal_irreversibility_split (U_ext := U_ext)
      u d hs hDF hSurplus pool_self actTime k.event hFuture {k}
      (Finset.singleton_nonempty k)
      (fun j hj => by have h := Finset.mem_singleton.mp hj; subst h; exact le_rfl)
  refine ⟨hWoundEq, hWoundPos, hReviewZero, hClear, hNotSelf, ?_⟩
  intro elig_ext hFeas
  have hCard := hExt elig_ext hFeas
  rw [Finset.card_singleton, Finset.singleton_biUnion] at hCard
  exact hCard

/-- Bearer-matched self-generated eligibility for occasion-indexed wounds `Occasion P G`:
a self-generated action `a ∈ pool_self` is eligible for occasion `k` only if it reaches the
injured bearer `actBearer a = k.bearer`. -/
def occasionBearerElig {P G U_self : Type*} [DecidableEq P]
    (pool_self : Finset U_self) (actBearer : U_self → P)
    (k : Occasion P G) : Finset U_self :=
  pool_self.filter fun a => actBearer a = k.bearer

/-- When all self-generated actions reach only living bearers (`alive (actBearer a) = true`),
any wound whose bearer is deceased (`alive k.bearer = false`) has empty internal eligibility. -/
theorem occasionBearerElig_eq_empty_of_deceased {P G U_self : Type*} [DecidableEq P]
    (pool_self : Finset U_self) (actBearer : U_self → P) (alive : P → Bool)
    (hSelfLiving : ∀ a ∈ pool_self, alive (actBearer a) = true)
    {k : Occasion P G} (hDeceased : alive k.bearer = false) :
    occasionBearerElig pool_self actBearer k = ∅ := by
  ext a
  constructor
  · intro ha
    obtain ⟨haPool, haEq⟩ := Finset.mem_filter.mp ha
    have hAlive : alive (actBearer a) = true := hSelfLiving a haPool
    rw [haEq, hDeceased] at hAlive
    exact Bool.noConfusion hAlive
  · intro ha
    exact False.elim (Finset.notMem_empty a ha)

/-- Concrete Deceased-Bearer Irreversibility Instantiation over `Occasion P G`:
when self-generated actions reach only living bearers and `S_dead` is a nonempty finite set
of wounds suffered by deceased bearers (`∀ k ∈ S_dead, alive k.bearer = false`), strict
fungible surplus clears `D_F > 0` and grows without bound, yet internal bearer-matched repair
is infeasible and any feasible combined repair requires at least `S_dead.card` distinct
external restorative units. -/
theorem deceased_bearer_irreversibility_split
    {P G U_self U_ext : Type*} [DecidableEq P] [DecidableEq U_self] [DecidableEq U_ext]
    (u d : ℕ → ℚ) {s D_F : ℚ} (hs : 0 < s) (hDF : 0 < D_F)
    (hSurplus : ∀ t, d t + s ≤ u t)
    (pool_self : Finset U_self) (actBearer : U_self → P) (alive : P → Bool)
    (hSelfLiving : ∀ a ∈ pool_self, alive (actBearer a) = true)
    (S_dead : Finset (Occasion P G)) (hNe : S_dead.Nonempty)
    (hDead : ∀ k ∈ S_dead, alive k.bearer = false) :
    (∃ N : ℕ, 0 < N ∧ D_F ≤ selfSurplus u d N) ∧
    ((∀ M : ℚ, ∃ N : ℕ, M ≤ selfSurplus u d N) ∧
      ¬ Feasible (occasionBearerElig (P := P) (G := G) pool_self actBearer)) ∧
    (∀ elig_ext : Occasion P G → Finset U_ext,
      Feasible (combinedElig (occasionBearerElig pool_self actBearer) elig_ext) →
        S_dead.card ≤ (S_dead.biUnion elig_ext).card) :=
  typed_moral_repair_split_and_hall_deficiency u d hs hDF hSurplus
    (occasionBearerElig pool_self actBearer) S_dead hNe
    (fun k hk => occasionBearerElig_eq_empty_of_deceased pool_self actBearer alive hSelfLiving
      (hDead k hk))

end TypedMoralRepairSplit

section ExplicitNonWaiverBoundary

/-- Record of an attempted release or waiver of a victim's claim:
records the claim holder (`holder`), the party attempting to sign the release (`signer`),
whether the claim holder consents (`holderConsent`), and whether external restorative stock
has been offered (`externalStockOffered`). -/
structure ReleaseRecord (P : Type*) where
  holder : P
  signer : P
  holderConsent : Bool
  externalStockOffered : Bool
  deriving DecidableEq

/-- Victim-authorized release predicate:
a valid release requires that the signer is the claim holder (`r.signer = r.holder`) and
that the claim holder explicitly consents (`r.holderConsent = true`). -/
def ValidRelease {P : Type*} (r : ReleaseRecord P) : Prop :=
  r.signer = r.holder ∧ r.holderConsent = true

/-- Without explicit holder consent (`r.holderConsent ≠ true`), no release is valid. -/
theorem not_validRelease_of_no_consent {P : Type*} {r : ReleaseRecord P}
    (hNoConsent : r.holderConsent ≠ true) : ¬ ValidRelease r :=
  fun hValid => hNoConsent hValid.2

/-- A third party distinct from the claim holder (`r.signer ≠ r.holder`) cannot execute a
valid release. -/
theorem not_validRelease_of_third_party {P : Type*} {r : ReleaseRecord P}
    (hThirdParty : r.signer ≠ r.holder) : ¬ ValidRelease r :=
  fun hValid => hThirdParty hValid.1

/-- Canonical single-wound external eligibility parameterized by `feasibleTarget : Bool`. -/
def independenceExtElig (feasibleTarget : Bool) : Unit → Finset (Fin 1) :=
  match feasibleTarget with
  | true => fun _ => Finset.univ
  | false => fun _ => ∅

/-- Canonical release record parameterized by `(feasibleTarget, releaseTarget) : Bool × Bool`:
holder is `false`, signer is `!releaseTarget` (so `false` iff `releaseTarget = true`),
consent is `releaseTarget`, and offered external stock is `feasibleTarget`. -/
def independenceReleaseRecord (feasibleTarget releaseTarget : Bool) : ReleaseRecord Bool :=
  ⟨false, !releaseTarget, releaseTarget, feasibleTarget⟩

theorem independenceExtElig_feasible_iff (feasibleTarget : Bool) :
    Feasible (combinedElig (fun _ : Unit => (∅ : Finset (Fin 0)))
      (independenceExtElig feasibleTarget)) ↔ feasibleTarget = true := by
  cases feasibleTarget with
  | false =>
    constructor
    · rintro ⟨alloc, _, hAllowed⟩
      have hMem := hAllowed ()
      dsimp only [combinedElig, independenceExtElig] at hMem
      rcases Finset.mem_union.mp hMem with hL | hR
      · rw [Finset.map_empty] at hL
        exact False.elim (Finset.notMem_empty _ hL)
      · rw [Finset.map_empty] at hR
        exact False.elim (Finset.notMem_empty _ hR)
    · intro h
      exact Bool.noConfusion h
  | true =>
    constructor
    · intro _
      rfl
    · intro _
      refine ⟨fun _ => Sum.inr (⟨0, Nat.zero_lt_one⟩ : Fin 1),
        fun a b _ => Subsingleton.elim a b, fun _ => ?_⟩
      dsimp only [combinedElig, independenceExtElig]
      exact Finset.mem_union_right _
        (Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ (⟨0, Nat.zero_lt_one⟩ : Fin 1)))

theorem independenceReleaseRecord_valid_iff (feasibleTarget releaseTarget : Bool) :
    ValidRelease (independenceReleaseRecord feasibleTarget releaseTarget) ↔
      releaseTarget = true := by
  cases releaseTarget with
  | false =>
    unfold ValidRelease independenceReleaseRecord
    exact ⟨fun h => h.2, fun h => Bool.noConfusion h⟩
  | true =>
    unfold ValidRelease independenceReleaseRecord
    exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Explicit Non-Waiver Boundary:
supplying sufficient external restorative stock (`Feasible (combinedElig elig_self elig_ext)`)
never waives a victim's claim without holder consent, and combined feasibility is logically
independent of `ValidRelease`:
1. Missing holder consent (`r.holderConsent ≠ true`) refutes `ValidRelease r` even when
   combined restorative stock is feasible.
2. Third-party unilateral signing (`r.signer ≠ r.holder`) refutes `ValidRelease r` even when
   combined restorative stock is feasible.
3. Every truth-value pair `(feasibleTarget, releaseTarget) : Bool × Bool` is realized on an
   internally irreversible wound (`∀ w, e_self w = ∅`), proving full four-quadrant logical
   independence between `Feasible (combinedElig e_self e_ext)` and `ValidRelease r`. -/
theorem external_stock_does_not_waive_victim_claim
    {W U_self U_ext P : Type*} [DecidableEq U_self] [DecidableEq U_ext]
    (elig_self : W → Finset U_self) (elig_ext : W → Finset U_ext) :
    (∀ r : ReleaseRecord P,
      Feasible (combinedElig elig_self elig_ext) →
        r.holderConsent ≠ true → ¬ ValidRelease r) ∧
    (∀ r : ReleaseRecord P,
      Feasible (combinedElig elig_self elig_ext) →
        r.signer ≠ r.holder → ¬ ValidRelease r) ∧
    (∀ (feasibleTarget releaseTarget : Bool),
      ∃ (e_self : Unit → Finset (Fin 0)) (e_ext : Unit → Finset (Fin 1))
        (r : ReleaseRecord Bool),
        (∀ w, e_self w = ∅) ∧
        r.holderConsent = releaseTarget ∧
        r.externalStockOffered = feasibleTarget ∧
        (Feasible (combinedElig e_self e_ext) ↔ feasibleTarget = true) ∧
        (ValidRelease r ↔ releaseTarget = true)) := by
  refine ⟨fun r _ hNoConsent => not_validRelease_of_no_consent hNoConsent,
    fun r _ hThirdParty => not_validRelease_of_third_party hThirdParty,
    fun feasibleTarget releaseTarget => ?_⟩
  exact ⟨fun _ => ∅, independenceExtElig feasibleTarget,
    independenceReleaseRecord feasibleTarget releaseTarget,
    fun _ => rfl, rfl, rfl,
    independenceExtElig_feasible_iff feasibleTarget,
    independenceReleaseRecord_valid_iff feasibleTarget releaseTarget⟩

/-- Concrete `(true, false)` witness: full external restorative stock is feasible for an
internally irreversible wound, yet a third-party unilateral waiver without holder consent
fails `ValidRelease`. -/
theorem feasible_external_stock_with_unilateral_third_party_waiver :
    ∃ (e_self : Unit → Finset (Fin 0)) (e_ext : Unit → Finset (Fin 1)) (r : ReleaseRecord Bool),
      (∀ w, e_self w = ∅) ∧
      Feasible (combinedElig e_self e_ext) ∧
      r.externalStockOffered = true ∧
      r.signer ≠ r.holder ∧
      r.holderConsent = false ∧
      ¬ ValidRelease r := by
  refine ⟨fun _ => ∅, independenceExtElig true, independenceReleaseRecord true false,
    fun _ => rfl, (independenceExtElig_feasible_iff true).mpr rfl, rfl,
    fun h => Bool.noConfusion h, rfl, ?_⟩
  intro hValid
  exact Bool.noConfusion ((independenceReleaseRecord_valid_iff true false).mp hValid)

/-- Even when external restorative stock is feasible and offered (`externalStockOffered = true`)
for an internally irreversible wound, each authorization requirement in `ValidRelease` is
independently necessary:
1. Holder-signed without consent (`signer = holder`, `holderConsent = false`) fails `ValidRelease`.
2. Third-party signed even with `holderConsent = true` (`signer ≠ holder`) fails `ValidRelease`. -/
theorem single_authorization_defect_refutes_validRelease_under_feasible_stock :
    ∃ (e_self : Unit → Finset (Fin 0)) (e_ext : Unit → Finset (Fin 1))
      (r_noConsent r_thirdParty : ReleaseRecord Bool),
      (∀ w, e_self w = ∅) ∧
      Feasible (combinedElig e_self e_ext) ∧
      (r_noConsent.externalStockOffered = true ∧ r_noConsent.signer = r_noConsent.holder ∧
        r_noConsent.holderConsent = false ∧ ¬ ValidRelease r_noConsent) ∧
      (r_thirdParty.externalStockOffered = true ∧ r_thirdParty.signer ≠ r_thirdParty.holder ∧
        r_thirdParty.holderConsent = true ∧ ¬ ValidRelease r_thirdParty) := by
  refine ⟨fun _ => ∅, independenceExtElig true,
    ⟨false, false, false, true⟩, ⟨false, true, true, true⟩,
    fun _ => rfl, (independenceExtElig_feasible_iff true).mpr rfl,
    ⟨rfl, rfl, rfl, fun h => Bool.noConfusion h.2⟩,
    ⟨rfl, fun h => Bool.noConfusion h, rfl, fun h => Bool.noConfusion h.1⟩⟩

/-- Concrete `(false, true)` witness: a victim-authorized valid release can occur even when
neither internal nor external restorative stock makes physical repair feasible. -/
theorem validRelease_with_infeasible_stock :
    ∃ (e_self : Unit → Finset (Fin 0)) (e_ext : Unit → Finset (Fin 1)) (r : ReleaseRecord Bool),
      (∀ w, e_self w = ∅) ∧
      ¬ Feasible (combinedElig e_self e_ext) ∧
      ValidRelease r := by
  refine ⟨fun _ => ∅, independenceExtElig false, independenceReleaseRecord false true,
    fun _ => rfl, ?_, (independenceReleaseRecord_valid_iff false true).mpr rfl⟩
  intro hFeas
  exact Bool.noConfusion ((independenceExtElig_feasible_iff false).mp hFeas)

/-- Bridge to the accountability-ledger waiver calculus:
a third-party signer distinct from the victim (`w.signer ≠ w.claim.wrong.wrong.victim`) fails
both `ScopedVoluntaryWaiver` and `ValidRelease` for any consent or external-stock flags, and
leaves the accountability ledger strictly inert (`l.release w = l`). -/
theorem third_party_fails_scopedVoluntaryWaiver_and_validRelease
    {Person Event Good Choice Remedy : Type*}
    (l : DDF.Reality.JusticeRedressAndFinality.AccountabilityLedger Person Event Good Choice Remedy)
    (w : DDF.Reality.JusticeRedressAndFinality.WaiverRequest Person Event Good Choice Remedy)
    (consent stockOffered : Bool)
    (hThirdParty : w.signer ≠ w.claim.wrong.wrong.victim) :
    ¬ DDF.Reality.JusticeRedressAndFinality.ScopedVoluntaryWaiver l w ∧
    l.release w = l ∧
    ¬ ValidRelease (ReleaseRecord.mk w.claim.wrong.wrong.victim w.signer consent stockOffered) := by
  have hNotScoped : ¬ DDF.Reality.JusticeRedressAndFinality.ScopedVoluntaryWaiver l w :=
    fun h => hThirdParty h.victim
  exact ⟨hNotScoped,
    DDF.Reality.JusticeRedressAndFinality.invalid_release_inert l w hNotScoped,
    fun h => hThirdParty h.1⟩

end ExplicitNonWaiverBoundary

end DDF.FrontierDiscovery.TypedMoralRepairHallBoundary
