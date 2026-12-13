import Mathlib.Combinatorics.Hall.Basic
import DDF.Foundations.NonFungibleMatchingAndPhase
import DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge

/-!
# Single-use allocations and directed redress

Demand and stock indices distinguish physical occurrences, even when two indices
carry the same bearer. A matching covers every demand. Exhaustion separately
requires that every stock unit be used. The grant results concern posted credit.
-/

namespace DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

open Function Finset
open scoped NNReal

variable {D U B : Type*}

/-- Each demand receives one eligible unit, and distinct demands consume distinct units. -/
def Feasible (eligible : D → Finset U) : Prop :=
  ∃ alloc : D → U, Injective alloc ∧ ∀ d, alloc d ∈ eligible d

/-- Every eligible allocation counted here also uses the entire stock. -/
def Exhaustive (eligible : D → Finset U) : Prop :=
  ∃ alloc : D → U, Bijective alloc ∧ ∀ d, alloc d ∈ eligible d

/-- On finite demand types the test ranges over all subsets. The same formula
also covers arbitrary demand types with finite eligibility neighborhoods. -/
theorem feasible_iff_hall [DecidableEq U] (eligible : D → Finset U) :
    Feasible eligible ↔ ∀ s : Finset D, s.card ≤ (s.biUnion eligible).card :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective eligible).symm

theorem exhaustive_iff_feasible_and_card [Fintype D] [Fintype U] (eligible : D → Finset U) :
    Exhaustive eligible ↔ Feasible eligible ∧ Fintype.card D = Fintype.card U := by
  constructor
  · rintro ⟨alloc, bij, allowed⟩
    exact ⟨⟨alloc, bij.1, allowed⟩, Fintype.card_of_bijective bij⟩
  · rintro ⟨⟨alloc, inj, allowed⟩, sizes⟩
    exact ⟨alloc, (Fintype.bijective_iff_injective_and_card alloc).2 ⟨inj, sizes⟩, allowed⟩

section Bearers

variable [Fintype D] [Fintype U] [DecidableEq B]

/-- The multiset of bearer labels records every occurrence in the finite population. -/
def bearerNames {I : Type*} [Fintype I] (label : I → B) : Multiset B :=
  (univ : Finset I).val.map label

/-- Which units may carry a claim across two populations is explicit data. -/
def relatedEligible {Past Later : Type*} (related : Past → Later → Prop)
    [DecidableRel related] (claim : D → Past) (stock : U → Later) (d : D) : Finset U :=
  univ.filter fun u => related (claim d) (stock u)

def bearerEligible (claim : D → B) (stock : U → B) (d : D) : Finset U :=
  relatedEligible (fun past later => later = past) claim stock d

/-- Testing the demands of each bearer gives necessity. Conversely the fibers
over labels represented in an arbitrary test set partition its Hall neighborhood. -/
theorem disposable_iff_multiset_le (claim : D → B) (stock : U → B) :
    Feasible (bearerEligible claim stock) ↔ bearerNames claim ≤ bearerNames stock := by
  have hEq : bearerEligible claim stock =
      DDF.Foundations.NonFungibleMatchingAndPhase.fiberEligible claim stock := by
    funext d
    ext u
    simp [bearerEligible, relatedEligible,
      DDF.Foundations.NonFungibleMatchingAndPhase.fiberEligible]
  rw [hEq]
  exact DDF.Foundations.NonFungibleMatchingAndPhase.hallFeasible_fiberEligible_iff claim stock

/-- Exhaustion upgrades inclusion to exact equality, even for repeated bearer labels. -/
theorem exhaustive_iff_multiset_eq (claim : D → B) (stock : U → B) :
    Exhaustive (bearerEligible claim stock) ↔ bearerNames claim = bearerNames stock := by
  have hEq : bearerEligible claim stock =
      DDF.Foundations.NonFungibleMatchingAndPhase.fiberEligible claim stock := by
    funext d
    ext u
    simp [bearerEligible, relatedEligible,
      DDF.Foundations.NonFungibleMatchingAndPhase.fiberEligible]
  rw [hEq]
  exact DDF.Foundations.NonFungibleMatchingAndPhase.hallExhaustive_fiberEligible_iff claim stock

/-- Adding one demand consumes one more unit of precisely its bearer's stock.
Surplus available only to other bearers cannot fund the copy. -/
theorem extra_claim_iff_spare (claim : D → B) (stock : U → B) (b : B)
    (covered : Feasible (bearerEligible claim stock)) :
    Feasible (bearerEligible (Option.elim' b claim) stock) ↔
      (bearerNames claim).count b < (bearerNames stock).count b := by
  have names : bearerNames (Option.elim' b claim) = b ::ₘ bearerNames claim := by
    change Multiset.map _ (none ::ₘ (univ : Finset D).val.map some) = _
    simp [bearerNames, Multiset.map_map, Function.comp_def]
  rw [disposable_iff_multiset_le, names, Multiset.le_iff_count]
  constructor
  · intro h
    exact Nat.lt_iff_add_one_le.mpr (by simpa only [Multiset.count_cons_self] using h b)
  · intro spare k
    by_cases same : k = b
    · subst k
      simpa only [Multiset.count_cons_self] using Nat.lt_iff_add_one_le.mp spare
    · have original := Multiset.le_iff_count.mp ((disposable_iff_multiset_le ..).mp covered) k
      simpa only [Multiset.count_cons_of_ne same] using original

/-- On bearer invoices, physical exhaustion agrees with the existing linear
settlement calculus. The matching and counting results above supply the physical side. -/
theorem exhaustive_iff_invoice_settles (claim : D → B) (stock : U → B) :
    Exhaustive (bearerEligible claim stock) ↔
      DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge.Settles
        (bearerNames stock) (bearerNames claim).toList := by
  rw [exhaustive_iff_multiset_eq, DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge.settles_iff,
    Multiset.coe_toList]
  exact eq_comm

end Bearers

/-- Embedding the old stock in a larger stock preserves any disposable allocation
provided every previously eligible use is still eligible. -/
theorem disposable_weakening {V : Type*} {old : D → Finset U} {new : D → Finset V}
    (keep : U ↪ V) (preserved : ∀ d u, u ∈ old d → keep u ∈ new d)
    (cover : Feasible old) : Feasible new := by
  obtain ⟨alloc, inj, allowed⟩ := cover
  exact ⟨keep ∘ alloc, keep.injective.comp inj, fun d => preserved d _ (allowed d)⟩

/-- An extra physical unit precludes exhaustion of previously balanced stock,
whatever the eligibility policy for the enlarged inventory. -/
theorem exhaustive_weakening_fails [Fintype D] [Fintype U] {old : D → Finset U}
    (balanced : Exhaustive old) (new : D → Finset (Option U)) : ¬ Exhaustive new := by
  intro extra
  have before := ((exhaustive_iff_feasible_and_card _).1 balanced).2
  have after := ((exhaustive_iff_feasible_and_card _).1 extra).2
  simp only [Fintype.card_option] at after
  omega

/-- Even with disposal, two distinct demands forced onto the same physical
unit violate Hall on their pair, independently of all other stock. -/
theorem no_cloning [DecidableEq U] {eligible : D → Finset U} {a b : D} (distinct : a ≠ b)
    (u : U) (ha : eligible a ⊆ {u}) (hb : eligible b ⊆ {u}) : ¬ Feasible eligible := by
  classical
  intro cover
  have test := (feasible_iff_hall _).1 cover {a, b}
  have bound : ({a, b} : Finset D).biUnion eligible ⊆ {u} := by
    intro v hv
    obtain ⟨d, hd, hdu⟩ := mem_biUnion.mp hv
    rcases mem_insert.mp hd with h | h
    · exact ha (h ▸ hdu)
    · exact hb ((mem_singleton.mp h) ▸ hdu)
  have impossible := test.trans (card_le_card bound)
  simp [distinct] at impossible

section Batches

open DDF.CorruptionAndFormation.SufferingWoundAndNonFungibleRedress
open DDF.Groundings.CslibLinearLogicNonFungibleResourcesBridge (amountAt post post_eq)

variable {P G : Type*} [DecidableEq P] [DecidableEq G]

/-- The zero ledger separates distinct totals. Translation by an arbitrary
opening balance then gives sufficiency for all ledgers. -/
theorem batches_same_effect_iff (xs ys : List (Grant P G)) :
    (∀ initial, post initial xs = post initial ys) ↔
      amountAt (xs : Multiset (Grant P G)) = amountAt (ys : Multiset (Grant P G)) := by
  constructor
  · intro same
    funext k
    simpa only [post_eq, zero_add] using congrFun (same (fun _ => 0)) k
  · intro totals initial
    funext k
    rw [post_eq, post_eq, totals]

/-- Elementary changes of presentation, closed under list context, reversal
and composition. The merge rule always keeps the same occasion. -/
inductive GrantEdit {P G : Type*} : List (Grant P G) → List (Grant P G) → Prop where
  | perm {xs ys} (h : xs.Perm ys) : GrantEdit xs ys
  | merge (k : Occasion P G) (a b : ℝ≥0) (xs) :
      GrantEdit (⟨k, a⟩ :: ⟨k, b⟩ :: xs) (⟨k, a + b⟩ :: xs)
  | dropZero (k : Occasion P G) (xs) : GrantEdit (⟨k, 0⟩ :: xs) xs
  | cons (g : Grant P G) {xs ys} (h : GrantEdit xs ys) : GrantEdit (g :: xs) (g :: ys)
  | symm {xs ys} (h : GrantEdit xs ys) : GrantEdit ys xs
  | trans {xs ys zs} (h : GrantEdit xs ys) (h' : GrantEdit ys zs) : GrantEdit xs zs

private noncomputable abbrev batchTotal (xs : List (Grant P G)) : Occasion P G → ℝ≥0 :=
  amountAt (xs : Multiset (Grant P G))

private theorem amountAt_cons (g : Grant P G) (xs : List (Grant P G)) (k : Occasion P G) :
    batchTotal (g :: xs) k =
      (if k = g.purpose then g.amount else 0) + batchTotal xs k := by
  simp [batchTotal, amountAt, ← Multiset.cons_coe]

private theorem GrantEdit.preserves {xs ys : List (Grant P G)} (h : GrantEdit xs ys) :
    ∀ k, batchTotal xs k = batchTotal ys k := by
  induction h with
  | perm perm => exact fun k => congrArg (fun m => amountAt m k) (Multiset.coe_eq_coe.mpr perm)
  | merge j a b xs =>
    intro k
    by_cases same : k = j <;> simp [amountAt_cons, same, add_assoc]
  | dropZero j xs => intro k; simp [amountAt_cons]
  | cons g _ ih => intro k; simp only [amountAt_cons, ih]
  | symm _ ih => exact fun k => (ih k).symm
  | trans _ _ ih ih' => exact fun k => (ih k).trans (ih' k)

private def elsewhere (k : Occasion P G) (xs : List (Grant P G)) : List (Grant P G) :=
  xs.filter fun g => g.purpose ≠ k

/-- Move the entire credit at one occasion to a single entry at the front. -/
private theorem gather (k : Occasion P G) (xs : List (Grant P G)) :
    GrantEdit xs (⟨k, batchTotal xs k⟩ :: elsewhere k xs) := by
  induction xs with
  | nil => simpa [elsewhere, batchTotal, amountAt] using (GrantEdit.dropZero k []).symm
  | cons g xs ih =>
    obtain ⟨j, a⟩ := g
    by_cases same : j = k
    · subst j
      simpa [elsewhere, amountAt_cons] using
        (GrantEdit.cons ⟨k, a⟩ ih).trans (GrantEdit.merge k a _ _)
    · simpa [elsewhere, amountAt_cons, same, Ne.symm same] using
        (GrantEdit.cons ⟨j, a⟩ ih).trans (.perm (List.Perm.swap _ _ _))

private theorem edits_of_cover (keys : List (Occasion P G)) (xs ys : List (Grant P G))
    (left : ∀ g ∈ xs, g.purpose ∈ keys) (right : ∀ g ∈ ys, g.purpose ∈ keys)
    (totals : ∀ k, batchTotal xs k = batchTotal ys k) : GrantEdit xs ys := by
  induction keys generalizing xs ys with
  | nil =>
    have empty {zs : List (Grant P G)} (covered : ∀ g ∈ zs, g.purpose ∈ ([] : List _)) :
        zs = [] := by
      cases zs with
      | nil => rfl
      | cons g gs => exact False.elim (by simpa using covered g (by simp))
    rw [empty left, empty right]
    exact .perm (.refl _)
  | cons k ks ih =>
    have covers {zs : List (Grant P G)} (hz : ∀ g ∈ zs, g.purpose ∈ k :: ks) :
        ∀ g ∈ elsewhere k zs, g.purpose ∈ ks := by
      intro g hg
      have ⟨member, other⟩ := List.mem_filter.mp hg
      exact (List.mem_cons.mp (hz g member)).resolve_left (of_decide_eq_true other)
    have tails : GrantEdit (elsewhere k xs) (elsewhere k ys) := by
      apply ih _ _ (covers left) (covers right)
      intro j
      have hx := (gather k xs).preserves j
      have hy := (gather k ys).preserves j
      simp only [amountAt_cons] at hx hy
      rw [totals k] at hx
      exact add_left_cancel (hx.symm.trans ((totals j).trans hy))
    apply (gather k xs).trans
    rw [totals k]
    exact (GrantEdit.cons _ tails).trans (gather k ys).symm

/-- Permutation, same-occasion splitting or merging, and zero entries generate
every observational equivalence. The common list of keys may contain repeats. -/
theorem batches_same_effect_iff_edits (xs ys : List (Grant P G)) :
    (∀ initial, post initial xs = post initial ys) ↔ GrantEdit xs ys := by
  rw [batches_same_effect_iff]
  constructor
  · intro h
    apply edits_of_cover ((xs ++ ys).map Grant.purpose) xs ys
    · exact fun g hg => List.mem_map_of_mem (List.mem_append_left _ hg)
    · exact fun g hg => List.mem_map_of_mem (List.mem_append_right _ hg)
    · exact congrFun h
  · exact fun edits => funext edits.preserves

end Batches

section Welfare

variable {A P : Type*}

/-- The claimant exists in the first population. The stock labels identify
actual recipients in the second population. -/
theorem single_claim_counterpart_iff {Past Later : Type*} [Fintype U]
    (related : Past → Later → Prop) [DecidableRel related] (victim : Past) (stock : U → Later) :
    Feasible (relatedEligible related (fun _ : Unit => victim) stock) ↔
      ∃ u, related victim (stock u) := by
  constructor
  · rintro ⟨alloc, _, allowed⟩
    exact ⟨alloc (), (mem_filter.mp (allowed ())).2⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun _ => u, fun _ _ _ => Subsingleton.elim _ _, fun _ => mem_filter.mpr ⟨mem_univ _, hu⟩⟩

/-- Repair of a single unit claim with a single delivered unit in a fixed population. -/
def UnitRedress [DecidableEq P] (victim recipient : P) : Prop :=
  Feasible (bearerEligible (fun _ : Unit => victim) (fun _ : Unit => recipient))

theorem unit_redress_iff [DecidableEq P] (victim recipient : P) :
    UnitRedress victim recipient ↔ recipient = victim := by
  unfold UnitRedress bearerEligible
  rw [single_claim_counterpart_iff]
  simp

/-- Everyone starts at the same level and one actual recipient gains one unit. -/
noncomputable def unitOutcome [DecidableEq P] (baseline : ℝ) (recipient p : P) : ℝ :=
  baseline + if p = recipient then 1 else 0

theorem unitOutcome_total [Fintype P] [DecidableEq P] (baseline : ℝ) (recipient : P) :
    ∑ p, unitOutcome baseline recipient p = (∑ _ : P, baseline) + 1 := by
  simp [unitOutcome, Finset.sum_add_distrib]

def Maximizes (menu : Finset A) (score : A → ℝ) (a : A) : Prop :=
  a ∈ menu ∧ ∀ b ∈ menu, score b ≤ score a

/-- Sending the unit to the bystander is a global welfare maximum on the
two available transfers, yet leaves the victim's unit claim uncovered. -/
theorem bystander_is_unrepaired_maximum (baseline : ℝ) :
    Maximizes univ (fun r : Bool => ∑ p, unitOutcome baseline r p) true ∧
      ¬ UnitRedress false true := by
  refine ⟨⟨mem_univ _, fun r _ => ?_⟩, ?_⟩
  · simp only [unitOutcome_total, le_refl]
  · simp [unit_redress_iff]

/-- Even an arbitrary decision rule on the anonymous sum cannot distinguish
the two transfers. This allows any tie-breaking rule that sees only the sum. -/
theorem total_cannot_recognize_redress (baseline : ℝ) :
    ¬ ∃ judge : ℝ → Prop, ∀ r : Bool,
      judge (∑ p, unitOutcome baseline r p) ↔ UnitRedress false r := by
  rintro ⟨judge, test⟩
  have accepted := (test false).mpr ((unit_redress_iff ..).mpr rfl)
  have forced := (test true).mp (by simpa only [unitOutcome_total] using accepted)
  exact (by decide : true ≠ false) ((unit_redress_iff ..).mp forced)

/-- A finite menu can impose the observable bearer budgets and still optimize
arbitrary total welfare among all physically redressing alternatives. -/
theorem constrained_welfare_attained [Fintype D] [Fintype U] [DecidableEq B] [Fintype P]
    (menu : Finset A) (claim : D → B) (stock : A → U → B) (utility : A → P → ℝ)
    (funded : ∃ a ∈ menu, bearerNames claim ≤ bearerNames (stock a)) :
    ∃ a ∈ menu, Feasible (bearerEligible claim (stock a)) ∧
      ∀ b ∈ menu, Feasible (bearerEligible claim (stock b)) →
        (∑ p, utility b p) ≤ ∑ p, utility a p := by
  classical
  let choices := menu.filter fun a => bearerNames claim ≤ bearerNames (stock a)
  obtain ⟨x, hx, budget⟩ := funded
  obtain ⟨a, ha, best⟩ := choices.exists_max_image (fun a => ∑ p, utility a p)
    ⟨x, mem_filter.mpr ⟨hx, budget⟩⟩
  obtain ⟨member, enough⟩ := mem_filter.mp ha
  refine ⟨a, member, (disposable_iff_multiset_le ..).2 enough, fun b hb possible => ?_⟩
  exact best b (mem_filter.mpr ⟨hb, (disposable_iff_multiset_le ..).1 possible⟩)

/-- In the swap experiment, a welfare floor of one unit above the victim's
baseline selects precisely the transfer that physically settles the claim. -/
theorem constrained_swap_iff_redress (baseline : ℝ) (r : Bool) :
    Maximizes (univ.filter fun target : Bool => baseline + 1 ≤ unitOutcome baseline target false)
      (fun target => ∑ p, unitOutcome baseline target p) r ↔ UnitRedress false r := by
  rw [unit_redress_iff]
  cases r <;> simp [Maximizes, unitOutcome]

/-- A growing population starts with one claimant. Even full knowledge of the
later population, the named recipient and each person's welfare cannot recover
the verdict uniformly over injective identifications of the earlier person. -/
theorem no_counterpart_blind_verdict (baseline : ℝ) :
    ¬ ∃ judge : (n : ℕ) → (Fin n → ℝ) → Fin n → Prop,
      ∀ (n : ℕ) (successor : Unit ↪ Fin n) (r : Fin n),
        judge n (unitOutcome baseline r) r ↔
          Feasible (relatedEligible (fun v p => successor v = p)
            (fun _ : Unit => ()) (fun _ : Unit => r)) := by
  rintro ⟨judge, rule⟩
  let heir (i : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have yes := rule 2 (heir 0) 0
  have no := rule 2 (heir 1) 0
  simp only [single_claim_counterpart_iff] at yes no
  obtain ⟨_, impossible⟩ := no.mp (yes.mpr ⟨(), rfl⟩)
  exact (by decide : (1 : Fin 2) ≠ 0) impossible

end Welfare

end DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary
