/-
  DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
  Discipline: Systems Theology | Elijah Faviel

  Four cross-layer collisions connecting causal-set combinatorics, order
  dimension, poset homology, metaphysical grounding, provability modal logic,
  pointed bisimulation, and bounded-morphism undefinability.

  Portions of this module (generalized crown order-dimension lower bounds,
  two-dimensional product-embedding realizers, Godel-Lob frame correspondence,
  Sambin explicit modalized fixed-point synthesis, Kripke bisimulation
  invariance, and surjective bounded-morphism frame-validity preservation) are
  adapted from Google DeepMind's Apache-2.0 `formal-papers` (`PaperLib`):
    - `PaperLib.Order.Dimension.GeneralizedCrownDim`
    - `PaperLib.Order.PartialOrder.HiraguchiTrotterDimension.TrotterMooreDimension`
    - `PaperLib.Logic.Godel.ProvabilityModalGLTree.TreeFixedPoint`
    - `PaperLib.Logic.Modal.Bisimulation`
    - `PaperLib.Logic.Modal.KripkeGoldblattThomason`
  Copyright (c) 2026 The PaperLib contributors / Google LLC.
  Released under Apache License 2.0.
-/

import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.UnifiedReality.CrossLayerSpine.CrossLayerConstraintDiscovery
import DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
import DDF.Rivals.ClassicalThomisticSimplicity
import DDF.Meta.ModalCollapseMasterTaxonomy
import DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse
import DDF.Reality.GroundAndContingency

/-!
# Causal-Set Dimension, Open-Middle Homology, Grounding-as-GL, and Modal Curtains

This module establishes four structural collisions across DDF layers:

1. **Tri-Invariant Causal-Set Blindness (`Wiring.squares` vs. `Wiring.cycle`):**
   On the exact 10-event causal-set pair that shares every chain histogram and
   every interval abundance:
   - Exact order-dimension split: `WiringPoset .squares` has exact order
     dimension `2` and admits an explicit order-embedding into 1+1D Minkowski
     spacetime (`Minkowski11Poset`), whereas `WiringPoset .cycle` embeds
     Trotter's generalized crown `GeneralizedCrown 3 1`, has exact order
     dimension `3`, and admits no order-embedding into `Minkowski11Poset` (and
     no `CausalFuture`-preserving/reflecting map into `Minkowski11`).
   - Open-middle connectivity, graph cycle rank, and Mobius blindness: excising
     bottom `0` and top `9`, the open middle `{1..8}` has `β₀ = 2` connected
     components and graph cycle rank `E + β₀ - V = 2` for `Wiring.squares` vs.
     `β₀ = 1` and graph cycle rank `E + β₀ - V = 1` for `Wiring.cycle`, while
     both share the exact global Mobius invariant `μ(0, 9) = -1` and identical
     interval Mobius abundances across all `m : ℤ`.

2. **Metaphysical Grounding as a Godel-Lob (`GL`) Provability Frame:**
   On the reversed transitive grounding accessibility
   `groundAccess G x y ↔ Relation.TransGen G.prior y x` of any Stratum-1
   `GroundOrder`:
   - `WellFounded G.prior ↔ FrameValid (groundAccess G) (loebFormula p)`.
   - Ungroundedness (`∀ y, ¬ G.prior y x`) holds iff `x` forces `□ ⊥`, so
     `Aseity G x ↔ G.present x ∧ satisfies (groundAccess G) V x (.box .bot)`.
   - If `G.prior` is well-founded, then for each valuation `V`, every modalized
     grounding law `φ(p)` (`IsModalizedIn p φ`) admits a unique fixed-point
     proposition computed explicitly both by Sambin's syntactic
     `fixedPointFormula p φ` and by bottom-up well-founded recursion from the
     `□ ⊥` ungrounded layer upward.

3. **Pointed Bisimulation Curtain Separating `L0`..`L3` from `L4`:**
   Pointed Kripke bisimulation preserving creature-presence atomic propositions
   preserves `L0`, `L1`, `L2`, and `L3` (and every propositional modal formula),
   yet breaks strictly at `L4` between the universal 2-world frame `Fin 2` and
   the 1-world frame `Unit` with constant full rosters.

4. **Goldblatt-Thomason Modal Undefinability of `OrderedAccess` Antisymmetry:**
   The parity map `n ↦ n % 2` is a surjective bounded morphism from the
   antisymmetric ordered frame `(ℕ, ≤)` onto the non-antisymmetric 2-world
   universal cluster `Fin 2`. Because surjective bounded morphisms preserve
   validity of every propositional modal formula, `OrderedAccess` antisymmetry
   is undefinable by any set of propositional modal formulas (even within
   reflexive transitive frames).

## For Mathematical & Formal-Methods Researchers
**Standalone Pure-Mathematics Results First:** This module establishes four
rigorous theorems in order theory, algebraic combinatorics, and modal logic:
(1) on the 10-event causal-set pair `Wiring.squares` vs. `Wiring.cycle` sharing
identical chain histograms, interval abundances, and Mobius invariants
(`μ(0, 9) = -1`), exact order dimension splits cleanly (`2` with an explicit
1+1D Minkowski embedding vs. `3` via embedding Trotter's `GeneralizedCrown 3 1`
with no 1+1D Minkowski embedding), alongside open-middle Betti and cycle-rank
separation (`β₀ = 2`, rank `2` vs. `β₀ = 1`, rank `1`);
(2) exact Godel-Lob frame correspondence on reversed transitive grounding orders
(`WellFounded G.prior ↔ FrameValid (groundAccess G) (loebFormula p)`),
characterizing ungroundedness by `□ ⊥` and proving unique explicit fixed points
for modalized grounding laws via Sambin's syntactic synthesis;
(3) a pointed Kripke bisimulation curtain preserving `L0..L3` and all
propositional modal formulas while separating `L4` between `Fin 2` and `Unit`;
and (4) Goldblatt-Thomason modal undefinability of `OrderedAccess` antisymmetry
via the surjective bounded morphism `n ↦ n % 2 : (ℕ, ≤) → Fin 2`.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
supplies the mathematical core of Pillars 1 and 3 of the Four Pillars of the
Metaphysical Silhouette and Finality Stack. First, it reveals that classical
well-founded metaphysical grounding is mathematically equivalent to Godel-Lob
provability logic (`GL`), making divine aseity (`present ∧ □ ⊥`) an exact modal
invariant rather than a vague metaphor. Second, both the tri-invariant
causal-set collision and the pointed bisimulation / Goldblatt-Thomason curtains
prove that finite local or purely modal observations necessarily leave deeper
structural layers (spacetime embeddability, `L4` global rigidity, and frame
antisymmetry) genuinely underdetermined.

### Scriptural Resonances
> Note: This module proves standalone theorems in order dimension, poset
> homology, provability logic (`GL`), and modal frame theory. Scriptural
> references below identify structural and theological resonances with their
> systems-theology interpretation; Lean verifies mathematical consequences of
> explicit axioms and does not derive biblical exegesis from ZFC.

- **1 Corinthians 13:9-12** (*"For we know in part... now we see in a mirror
  dimly"*): Resonates with tri-invariant causal-set blindness (`Wiring.squares`
  vs. `Wiring.cycle`), the `L0..L3` vs. `L4` bisimulation curtain, and
  Goldblatt-Thomason undefinability of `OrderedAccess`, marking exact limits of
  partial and purely modal observation.
- **Exodus 3:14 & Deuteronomy 29:29** (*"I AM WHO I AM"* and *"The secret things
  belong to the LORD our God"*): Resonates with the `GL` characterization of
  ungrounded aseity (`Aseity G x ↔ G.present x ∧ satisfies ... (□ ⊥)`) paired
  with the formal bisimulation curtain protecting finite epistemic boundaries.
- **1 Samuel 8:10-18 & Proverbs 15:22** (*"with many advisers they succeed"*):
  Resonates structurally with the order-dimension and open-middle connectivity
  splitting (`β₀ = 2` vs. `β₀ = 1`), where identical coarse aggregate counts
  conceal drastically different internal network connectivity.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL

open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.Reality.TimeCausationAndPersistence (CausalHistory)
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.Reality.GroundAndContingency (GroundingFrame SelfExistentGround)
open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Meta.ModalCollapseMasterTaxonomy (CreationModel)
open DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse (Model)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer TransferKind)

/-! ## Section 1: Order Dimension, Generalized Crowns, and Tri-Invariant Causal-Set Blindness -/

section CausalDimensionAndHomology

/-- A `d`-element realizer of a partial order `P`: a family of `d` linear orders
whose intersection is the partial order `(· ≤ ·)` on `P`. -/
def IsRealizer {P : Type*} [PartialOrder P] {d : ℕ}
    (L : Fin d → P → P → Prop) : Prop :=
  (∀ r : Fin d, IsLinearOrder P (L r)) ∧
  ∀ x y : P, x ≤ y ↔ ∀ r : Fin d, L r x y

/-- `HasRealizer P d` holds when `P` admits a `d`-element linear-extension realizer. -/
def HasRealizer (P : Type*) [PartialOrder P] (d : ℕ) : Prop :=
  ∃ L : Fin d → P → P → Prop, IsRealizer L

/-- Extended Dushnik-Miller order dimension of a partial order `P` in `ℕ∞`.
Under this empty-family convention (`d = 0` takes the empty intersection of
linear orders to be the universal relation on `P`), `HasRealizer P 0` holds iff
`∀ x y : P, x ≤ y` (equivalently `Subsingleton P`), so `orderDim (Fin 1) = 0`
and the empty poset also has `orderDim = 0`. Every poset with at least two
distinct elements satisfies `1 ≤ orderDim P`. -/
noncomputable def orderDim (P : Type*) [PartialOrder P] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasRealizer P n), (n : ℕ∞)

lemma IsRealizer.isLinearOrder {P : Type*} [PartialOrder P] {d : ℕ}
    {L : Fin d → P → P → Prop} (hL : IsRealizer L) (r : Fin d) :
    IsLinearOrder P (L r) :=
  hL.1 r

lemma IsRealizer.le_of_le {P : Type*} [PartialOrder P] {d : ℕ}
    {L : Fin d → P → P → Prop} (hL : IsRealizer L) (r : Fin d) {x y : P}
    (hxy : x ≤ y) : L r x y :=
  (hL.2 x y).mp hxy r

lemma IsRealizer.exists_swap_of_not_le {P : Type*} [PartialOrder P] {d : ℕ}
    {L : Fin d → P → P → Prop} (hL : IsRealizer L) {x y : P} (h : ¬ x ≤ y) :
    ∃ r : Fin d, L r y x ∧ ¬ L r x y := by
  have hnot : ¬ ∀ r : Fin d, L r x y := fun hall => h ((hL.2 x y).mpr hall)
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  rcases (hL.1 r).total x y with hxy | hyx
  · exact (hr hxy).elim
  · exact ⟨r, hyx, hr⟩

/-- Pulling back a `d`-realizer along an order embedding yields a `d`-realizer. -/
theorem HasRealizer.pullback {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {d : ℕ} (f : P ↪o Q) (hQ : HasRealizer Q d) : HasRealizer P d := by
  obtain ⟨L, hlin, hiff⟩ := hQ
  refine ⟨fun r x y => L r (f x) (f y), fun r => ?_, fun x y => ?_⟩
  · exact
      { refl := fun x => (hlin r).refl (f x)
        trans := fun x y z h1 h2 => (hlin r).trans _ _ _ h1 h2
        antisymm := fun x y h1 h2 => f.injective ((hlin r).antisymm _ _ h1 h2)
        total := fun x y => (hlin r).total (f x) (f y) }
  · exact f.le_iff_le.symm.trans (hiff (f x) (f y))

/-- Monotonicity of `HasRealizer P d` in the realizer size `d`. -/
theorem HasRealizer.mono {P : Type*} [PartialOrder P] {m n : ℕ}
    (hmn : m ≤ n) (hm : HasRealizer P m) : HasRealizer P n := by
  obtain ⟨L, hlin, hiff⟩ := hm
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hsub : ∀ x y : P, x = y := fun x y =>
      le_antisymm ((hiff x y).mpr fun r => r.elim0) ((hiff y x).mpr fun r => r.elim0)
    refine ⟨fun _ _ _ => True, fun _ => ?_, fun x y => ?_⟩
    · exact
        { refl := fun _ => trivial
          trans := fun _ _ _ _ _ => trivial
          antisymm := fun x y _ _ => hsub x y
          total := fun _ _ => Or.inl trivial }
    · exact ⟨fun _ _ => trivial, fun _ => le_of_eq (hsub x y)⟩
  · let L' : Fin n → P → P → Prop := fun i =>
      if h : i.val < m then L ⟨i.val, h⟩ else L ⟨0, hmpos⟩
    refine ⟨L', fun i => ?_, fun x y => ?_⟩
    · dsimp only [L']
      split_ifs
      · exact hlin _
      · exact hlin _
    · rw [hiff x y]
      constructor
      · intro hall i
        dsimp only [L']
        split_ifs
        · exact hall _
        · exact hall _
      · intro hall j
        have hj := hall ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
        simpa [L', j.isLt] using hj

/-- Finite threshold characterization of `orderDim`: `orderDim P ≤ d ↔ HasRealizer P d`. -/
theorem orderDim_le_coe_iff {P : Type*} [PartialOrder P] {d : ℕ} :
    orderDim P ≤ (d : ℕ∞) ↔ HasRealizer P d := by
  constructor
  · intro hle
    by_contra hnot
    have hbound : ((d + 1 : ℕ) : ℕ∞) ≤ orderDim P := by
      refine le_iInf₂ fun n hn => ?_
      have hgt : d < n := Nat.lt_of_not_ge fun hnd => hnot (hn.mono hnd)
      exact Nat.cast_le.mpr hgt
    have hlt : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := hbound.trans hle
    have hnat : d + 1 ≤ d := Nat.cast_le.mp hlt
    omega
  · intro hd
    exact iInf₂_le d hd

/-- Order dimension is monotone under order embeddings. -/
theorem orderDim_le_of_orderEmbedding {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) : orderDim P ≤ orderDim Q :=
  le_iInf₂ fun n hn => iInf₂_le n (hn.pullback f)

private lemma isLinearOrder_lexExtension {P γ : Type*} [LinearOrder γ]
    (M : P → P → Prop) (hMlin : IsLinearOrder P M) (g : P → γ) :
    IsLinearOrder P (fun x y => g x < g y ∨ (g x = g y ∧ M x y)) where
  refl x := Or.inr ⟨rfl, hMlin.refl x⟩
  trans x y z hxy hyz := by
    rcases hxy with hxy | ⟨heqxy, hmxy⟩ <;> rcases hyz with hyz | ⟨heqyz, hmyz⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inl (heqyz ▸ hxy)
    · exact Or.inl (heqxy.symm ▸ hyz)
    · exact Or.inr ⟨heqxy.trans heqyz, hMlin.trans x y z hmxy hmyz⟩
  antisymm x y hxy hyx := by
    rcases hxy with hxy | ⟨heqxy, hmxy⟩ <;> rcases hyx with hyx | ⟨heqyx, hmyx⟩
    · exact (lt_asymm hxy hyx).elim
    · exact (lt_irrefl _ (heqyx ▸ hxy)).elim
    · exact (lt_irrefl _ (heqxy ▸ hyx)).elim
    · exact hMlin.antisymm x y hmxy hmyx
  total x y := by
    rcases lt_trichotomy (g x) (g y) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases hMlin.total x y with hmxy | hmyx
      · exact Or.inl (Or.inr ⟨heq, hmxy⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hmyx⟩)
    · exact Or.inr (Or.inl hgt)

/-- Any partial order embedding into a product `α × β` of two linear orders admits
a 2-element realizer (adapted from `TrotterMooreDimension.lean`, Apache 2.0). -/
theorem hasRealizer_two_of_orderEmbedding_prod {P α β : Type*}
    [PartialOrder P] [LinearOrder α] [LinearOrder β]
    (f : P ↪o α × β) : HasRealizer P 2 := by
  obtain ⟨M, hMlin, hMle⟩ := extend_partialOrder ((· ≤ ·) : P → P → Prop)
  let L0 : P → P → Prop := fun x y => (f x).1 < (f y).1 ∨ ((f x).1 = (f y).1 ∧ M x y)
  let L1 : P → P → Prop := fun x y => (f x).2 < (f y).2 ∨ ((f x).2 = (f y).2 ∧ M x y)
  refine ⟨fun i => if i = 0 then L0 else L1, fun i => ?_, fun x y => ?_⟩
  · fin_cases i
    · exact isLinearOrder_lexExtension M hMlin (fun x => (f x).1)
    · exact isLinearOrder_lexExtension M hMlin (fun x => (f x).2)
  · constructor
    · intro hxy i
      have hfx : f x ≤ f y := f.map_rel_iff.mpr hxy
      rw [Prod.le_def] at hfx
      have hm : M x y := hMle x y hxy
      fin_cases i
      · rcases lt_or_eq_of_le hfx.1 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
      · rcases lt_or_eq_of_le hfx.2 with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hm⟩
    · intro hall
      have h0 : L0 x y := hall 0
      have h1 : L1 x y := hall 1
      have hfx1 : (f x).1 ≤ (f y).1 := by
        rcases h0 with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      have hfx2 : (f x).2 ≤ (f y).2 := by
        rcases h1 with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact f.map_rel_iff.mp (Prod.le_def.mpr ⟨hfx1, hfx2⟩)

/-- Helper constructing a `d`-realizer on a poset from `d` injective rank maps. -/
theorem hasRealizer_of_rankMaps {P : Type*} [PartialOrder P] {d : ℕ}
    (rk : Fin d → P → ℕ) (hinj : ∀ r, Function.Injective (rk r))
    (hiff : ∀ x y : P, x ≤ y ↔ ∀ r : Fin d, rk r x ≤ rk r y) :
    HasRealizer P d := by
  refine ⟨fun r x y => rk r x ≤ rk r y, fun r => ?_, hiff⟩
  exact
    { refl := fun x => le_rfl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      antisymm := fun _ _ h1 h2 => hinj r (le_antisymm h1 h2)
      total := fun x y => le_total (rk r x) (rk r y) }

/-! ### Trotter's Generalized Crown `S_n^k` and Order-Dimension Lower Bound -/

/-- Trotter's generalized crown `S_n^k` on `2 * (n + k)` elements, where
`atom i ≤ coatom j` iff `k < (j.val + (n + k) - i.val) % (n + k)`
(adapted from `GeneralizedCrownDim.lean`, Apache 2.0). -/
@[ext]
structure GeneralizedCrown (n k : ℕ) where
  upper : Bool
  idx : Fin (n + k)

namespace GeneralizedCrown

def atom {n k : ℕ} (i : Fin (n + k)) : GeneralizedCrown n k := ⟨false, i⟩
def coatom {n k : ℕ} (j : Fin (n + k)) : GeneralizedCrown n k := ⟨true, j⟩

@[simp] lemma atom_inj {n k : ℕ} {i j : Fin (n + k)} : atom i = atom j ↔ i = j := by
  simp [atom, GeneralizedCrown.ext_iff]

@[simp] lemma coatom_inj {n k : ℕ} {i j : Fin (n + k)} : coatom i = coatom j ↔ i = j := by
  simp [coatom, GeneralizedCrown.ext_iff]

@[simp] lemma atom_ne_coatom {n k : ℕ} (i j : Fin (n + k)) : atom i ≠ coatom j := by
  simp [atom, coatom, GeneralizedCrown.ext_iff]

def equivBoolProdFin (n k : ℕ) : GeneralizedCrown n k ≃ Bool × Fin (n + k) where
  toFun x := (x.upper, x.idx)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq (n k : ℕ) : DecidableEq (GeneralizedCrown n k) := fun x y =>
  decidable_of_iff (x.upper = y.upper ∧ x.idx = y.idx) GeneralizedCrown.ext_iff.symm

instance instFintype (n k : ℕ) : Fintype (GeneralizedCrown n k) :=
  Fintype.ofEquiv (Bool × Fin (n + k)) (equivBoolProdFin n k).symm

instance instPartialOrder (n k : ℕ) : PartialOrder (GeneralizedCrown n k) where
  le x y := x = y ∨ (x.upper = false ∧ y.upper = true ∧
    k < (y.idx.val + (n + k) - x.idx.val) % (n + k))
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hx, hy, hmod⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hy', _, _⟩
      · exact Or.inr ⟨hx, hy, hmod⟩
      · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨_, hy, _⟩
    · rfl
    · rcases hyx with rfl | ⟨hy', _, _⟩
      · rfl
      · exact (Bool.false_ne_true (hy'.symm.trans hy)).elim

instance instDecidableLE (n k : ℕ) :
    DecidableRel ((· ≤ ·) : GeneralizedCrown n k → GeneralizedCrown n k → Prop) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

@[simp] lemma atom_le_coatom_iff {n k : ℕ} {i j : Fin (n + k)} :
    atom i ≤ coatom j ↔ k < (j.val + (n + k) - i.val) % (n + k) := by
  change atom i = coatom j ∨ _ ↔ _
  simp [atom, coatom]

end GeneralizedCrown

private lemma nat_mod_sub_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + N - b) % N = if b ≤ a then a - b else a + N - b := by
  split_ifs with h
  · rw [show a + N - b = N + (a - b) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma nat_add_mod_eq_of_lt {N a b : ℕ} (ha : a < N) (hb : b < N) :
    (a + b) % N = if a + b < N then a + b else a + b - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (Nat.not_lt.mp h), Nat.mod_eq_of_lt (by omega)]

private lemma nat_add_one_mod_eq {N a : ℕ} (ha : a < N) :
    (a + 1) % N = if a + 1 < N then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a + 1 = N by omega, Nat.mod_self]

private lemma nat_add_mod_sub_self_cancel {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ((a + b) % N + N - a) % N = b := by
  rw [nat_add_mod_eq_of_lt ha hb]
  split_ifs with h
  · rw [show a + b + N - a = N + b by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  · rw [show a + b - N + N - a = b by omega, Nat.mod_eq_of_lt hb]

private lemma nat_sub_add_one_mod_eq {N a : ℕ} (hN : 1 < N) (ha : a < N) :
    (a + N - (a + 1) % N) % N = N - 1 := by
  rw [nat_add_one_mod_eq ha]
  split_ifs with h
  · rw [show a + N - (a + 1) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · have ha_eq : a = N - 1 := by omega
    rw [ha_eq, tsub_zero, show N - 1 + N = N + (N - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma cyclicArc_inj {N k s : ℕ} (hkN : k < N) :
    Function.Injective fun t : Fin (k + 1) =>
      (⟨(s + t.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) := by
  intro t₁ t₂ ht
  have hmod : (s + t₁.val) % N = (s + t₂.val) % N := congrArg Fin.val ht
  have hq1 := Nat.div_add_mod (s + t₁.val) N
  have hq2 := Nat.div_add_mod (s + t₂.val) N
  rcases lt_trichotomy ((s + t₁.val) / N) ((s + t₂.val) / N) with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_left N hlt
    rw [Nat.mul_succ] at hmul
    omega
  · rw [heq] at hq1
    exact Fin.ext (by omega)
  · have hmul := Nat.mul_le_mul_left N hgt
    rw [Nat.mul_succ] at hmul
    omega

private lemma cyclicArc_surj {N k : ℕ} (hkN : k < N) (j₀ i : Fin N)
    (hi : (j₀.val + N - i.val) % N ≤ k) :
    ∃ t : Fin (k + 1),
      (⟨(j₀.val + N - k + t.val) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = i := by
  set gap := (j₀.val + N - i.val) % N
  refine ⟨⟨k - gap, by omega⟩, Fin.ext ?_⟩
  change (j₀.val + N - k + (k - gap)) % N = i.val
  rw [show j₀.val + N - k + (k - gap) = j₀.val + N - gap by omega]
  have hsum : (i.val + gap) % N = j₀.val := by
    rw [show gap = if i.val ≤ j₀.val then j₀.val - i.val else j₀.val + N - i.val from
      nat_mod_sub_eq_of_lt j₀.isLt i.isLt]
    split_ifs
    · rw [show i.val + (j₀.val - i.val) = j₀.val by omega, Nat.mod_eq_of_lt j₀.isLt]
    · rw [show i.val + (j₀.val + N - i.val) = N + j₀.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt j₀.isLt]
  have heq1 : i.val + gap + (N - gap) = i.val + N := by omega
  have heq2 : (i.val + gap) % N + (N - gap) = j₀.val + (N - gap) := by rw [hsum]
  have hmod1 : (i.val + gap + (N - gap)) % N = ((i.val + gap) % N + (N - gap)) % N := by
    rw [Nat.add_mod (i.val + gap) (N - gap) N, Nat.add_mod ((i.val + gap) % N) (N - gap) N, Nat.mod_mod]
  rw [heq1, heq2, show j₀.val + (N - gap) = j₀.val + N - gap by omega] at hmod1
  rw [← hmod1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma not_mem_pair_cyclicArc {n k d : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {L : Fin d → GeneralizedCrown n k → GeneralizedCrown n k → Prop} (hL : IsRealizer L)
    (r : Fin d) (j₀ : Fin (n + k)) (hc_inj : Function.Injective fun t : Fin (k + 1) =>
      (⟨(j₀.val + (n + k) - k + t.val) % (n + k), Nat.mod_lt _ (by omega)⟩ : Fin (n + k)))
    (t : Fin k) :
    let N := n + k
    let c : Fin (k + 1) → Fin N := fun q =>
      ⟨(j₀.val + N - k + q.val) % N, Nat.mod_lt _ (by omega)⟩
    ¬ (L r (GeneralizedCrown.coatom (c t.castSucc)) (GeneralizedCrown.atom (c t.castSucc)) ∧
      L r (GeneralizedCrown.coatom ⟨((c t.succ).val + k) % N, Nat.mod_lt _ (by omega)⟩)
        (GeneralizedCrown.atom (c t.succ))) := by
  intro N c ⟨h1L, h3L⟩
  set u := c t.castSucc
  set v := c t.succ
  have hv_eq : v.val = (u.val + 1) % N := by
    change (j₀.val + N - k + (t.val + 1)) % N = ((j₀.val + N - k + t.val) % N + 1) % N
    rw [← add_assoc, Nat.add_mod (j₀.val + N - k + t.val) 1 N,
      Nat.mod_eq_of_lt (by omega : 1 < N)]
  have hu_le : GeneralizedCrown.atom u ≤
      GeneralizedCrown.coatom ⟨(v.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
    rw [GeneralizedCrown.atom_le_coatom_iff]
    change k < ((v.val + k) % N + N - u.val) % N
    have hvk : (v.val + k) % N = (u.val + (k + 1)) % N := by
      rw [hv_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]
    rw [hvk, nat_add_mod_sub_self_cancel u.isLt (by omega : k + 1 < N)]
    omega
  have hv_le : GeneralizedCrown.atom v ≤ GeneralizedCrown.coatom u := by
    rw [GeneralizedCrown.atom_le_coatom_iff, hv_eq, nat_sub_add_one_mod_eq (by omega) u.isLt]
    omega
  have h2L := hL.le_of_le r hu_le
  have h4L := hL.le_of_le r hv_le
  have hu_self : L r (GeneralizedCrown.atom u) (GeneralizedCrown.atom v) :=
    (hL.isLinearOrder r).trans _ _ _ h2L h3L
  have hv_self : L r (GeneralizedCrown.atom v) (GeneralizedCrown.atom u) :=
    (hL.isLinearOrder r).trans _ _ _ h4L h1L
  have heq := GeneralizedCrown.atom_inj.mp ((hL.isLinearOrder r).antisymm _ _ hu_self hv_self)
  have h01 : t.castSucc = t.succ := hc_inj heq
  have hval : t.val = t.val + 1 := congrArg Fin.val h01
  omega

private lemma card_crown_reversals_le {n k d : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    {L : Fin d → GeneralizedCrown n k → GeneralizedCrown n k → Prop} (hL : IsRealizer L)
    (r : Fin d) [DecidableRel (L r)] :
    ((Finset.univ.filter fun i : Fin (n + k) =>
        L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
      (Finset.univ.filter fun i : Fin (n + k) =>
        L r (GeneralizedCrown.coatom ⟨(i.val + k) % (n + k), Nat.mod_lt _ (by omega)⟩)
          (GeneralizedCrown.atom i)).card) ≤ k + 2 := by
  set N := n + k
  let I := Finset.univ.filter fun i : Fin N =>
    L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)
  let J := Finset.univ.filter fun i : Fin N =>
    L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
      (GeneralizedCrown.atom i)
  change I.card + J.card ≤ k + 2
  let B : Finset (Fin N) := I ∪ J.image fun i => ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩
  by_cases hB : B.Nonempty
  · obtain ⟨j₀, hj₀B, hj₀min⟩ := B.exists_min_image
      (fun j => (Finset.univ.filter fun x => L r x (GeneralizedCrown.coatom j)).card) hB
    have harc : ∀ {i j : Fin N}, j ∈ B →
        L r (GeneralizedCrown.coatom j) (GeneralizedCrown.atom i) →
        (j₀.val + N - i.val) % N ≤ k := by
      intro i j hj hji
      have hcard_le := hj₀min j hj
      have hj₀j : L r (GeneralizedCrown.coatom j₀) (GeneralizedCrown.coatom j) := by
        rcases (hL.isLinearOrder r).total (GeneralizedCrown.coatom j₀)
            (GeneralizedCrown.coatom j) with h | h
        · exact h
        · by_cases hne : j = j₀
          · subst hne; exact (hL.isLinearOrder r).refl _
          · exfalso
            have hss : (Finset.univ.filter fun x => L r x (GeneralizedCrown.coatom j)) ⊂
                (Finset.univ.filter fun x => L r x (GeneralizedCrown.coatom j₀)) := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
              · rw [Finset.mem_filter] at hx ⊢
                exact ⟨Finset.mem_univ _, (hL.isLinearOrder r).trans _ _ _ hx.2 h⟩
              · have hm : GeneralizedCrown.coatom j₀ ∈
                    Finset.univ.filter fun x => L r x (GeneralizedCrown.coatom j) := by
                  rw [heq, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, (hL.isLinearOrder r).refl _⟩
                rw [Finset.mem_filter] at hm
                exact hne (GeneralizedCrown.coatom_inj.mp
                  ((hL.isLinearOrder r).antisymm _ _ hm.2 h)).symm
            exact (Finset.card_lt_card hss).not_ge hcard_le
      have hj₀i : L r (GeneralizedCrown.coatom j₀) (GeneralizedCrown.atom i) :=
        (hL.isLinearOrder r).trans _ _ _ hj₀j hji
      by_contra hgt
      have hle : GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom j₀ :=
        GeneralizedCrown.atom_le_coatom_iff.mpr (Nat.not_le.mp hgt)
      exact GeneralizedCrown.atom_ne_coatom i j₀
        ((hL.isLinearOrder r).antisymm _ _ (hL.le_of_le r hle) hj₀i)
    let c : Fin (k + 1) → Fin N := fun t =>
      ⟨(j₀.val + N - k + t.val) % N, Nat.mod_lt _ (by omega)⟩
    have hc_inj : Function.Injective c := cyclicArc_inj (by omega)
    have hc_cov : ∀ i : Fin N, (j₀.val + N - i.val) % N ≤ k → ∃ t : Fin (k + 1), c t = i :=
      cyclicArc_surj (by omega) j₀
    have hcard_I : I.card = (Finset.univ.filter fun t : Fin (k + 1) => c t ∈ I).card := by
      rw [← Finset.card_image_of_injective _ hc_inj]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => let ⟨t, ht⟩ := hc_cov i (harc (Finset.mem_union_left _ h)
        (Finset.mem_filter.mp h).2); ⟨t, ht ▸ h, ht⟩, fun ⟨t, ht, heq⟩ => heq ▸ ht⟩
    have hcard_J : J.card = (Finset.univ.filter fun t : Fin (k + 1) => c t ∈ J).card := by
      rw [← Finset.card_image_of_injective _ hc_inj]
      congr 1; ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => let ⟨t, ht⟩ := hc_cov i (harc
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, h, rfl⟩))
        (Finset.mem_filter.mp h).2); ⟨t, ht ▸ h, ht⟩, fun ⟨t, ht, heq⟩ => heq ▸ ht⟩
    have hno : ∀ t : Fin k, ¬ (c t.castSucc ∈ I ∧ c t.succ ∈ J) := fun t ⟨htI, htJ⟩ =>
      not_mem_pair_cyclicArc hn hk hL r j₀ hc_inj t
        ⟨(Finset.mem_filter.mp htI).2, (Finset.mem_filter.mp htJ).2⟩
    have hsumI : I.card =
        (∑ t : Fin k, if c t.castSucc ∈ I then 1 else 0) +
          (if c (Fin.last k) ∈ I then 1 else 0) := by
      rw [hcard_I, Finset.card_filter, Fin.sum_univ_castSucc]
    have hsumJ : J.card =
        (if c 0 ∈ J then 1 else 0) + ∑ t : Fin k, if c t.succ ∈ J then 1 else 0 := by
      rw [hcard_J, Finset.card_filter, Fin.sum_univ_succ]
    have hpair : ∑ t : Fin k,
        ((if c t.castSucc ∈ I then 1 else 0) + (if c t.succ ∈ J then 1 else 0)) ≤ k := by
      calc ∑ t : Fin k,
            ((if c t.castSucc ∈ I then 1 else 0) + (if c t.succ ∈ J then 1 else 0))
        _ ≤ ∑ _t : Fin k, 1 := Finset.sum_le_sum fun t _ => by
            by_cases hi : c t.castSucc ∈ I <;> by_cases hj : c t.succ ∈ J
            · exact (hno t ⟨hi, hj⟩).elim
            · simp [hi, hj]
            · simp [hi, hj]
            · simp [hi, hj]
        _ = k := by simp
    have hsum_add : (∑ t : Fin k, if c t.castSucc ∈ I then 1 else 0) +
        (∑ t : Fin k, if c t.succ ∈ J then 1 else 0) =
        ∑ t : Fin k, ((if c t.castSucc ∈ I then 1 else 0) +
          (if c t.succ ∈ J then 1 else 0)) := Finset.sum_add_distrib.symm
    have he : (if c (Fin.last k) ∈ I then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hf : (if c 0 ∈ J then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  · have hI_e : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hB ⟨i, Finset.mem_union_left _ hi⟩
    have hJ_e : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
      hB ⟨⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    rw [hI_e, hJ_e]
    simp

/-- **Trotter's Generalized Crown Lower Bound**: for all `3 ≤ n` and `1 ≤ k`,
`⌈2(n + k) / (k + 2)⌉ ≤ orderDim (GeneralizedCrown n k)`
(adapted from `GeneralizedCrownDim.lean`, Apache 2.0). -/
theorem trotterGeneralizedCrown_orderDim_lower_bound {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    (((2 * (n + k) + k + 1) / (k + 2) : ℕ) : ℕ∞) ≤ orderDim (GeneralizedCrown n k) := by
  classical
  refine le_iInf₂ fun d hReal => ?_
  obtain ⟨L, hL⟩ := hReal
  set N := n + k
  have hcovI : N ≤ ∑ r : Fin d, (Finset.univ.filter fun i : Fin N =>
      L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ ≤ (Finset.univ.biUnion fun r : Fin d => Finset.univ.filter fun i : Fin N =>
            L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card := by
          refine Finset.card_le_card fun i _ => ?_
          have hnot : ¬ GeneralizedCrown.atom i ≤ GeneralizedCrown.coatom i := by
            rw [GeneralizedCrown.atom_le_coatom_iff,
              show i.val + N - i.val = N by omega, Nat.mod_self]
            omega
          obtain ⟨r, hr, _⟩ := hL.exists_swap_of_not_le hnot
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hcovJ : N ≤ ∑ r : Fin d, (Finset.univ.filter fun i : Fin N =>
      L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
        (GeneralizedCrown.atom i)).card := by
    calc N = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
      _ ≤ (Finset.univ.biUnion fun r : Fin d => Finset.univ.filter fun i : Fin N =>
            L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
              (GeneralizedCrown.atom i)).card := by
          refine Finset.card_le_card fun i _ => ?_
          have hnot : ¬ GeneralizedCrown.atom i ≤
              GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩ := by
            rw [GeneralizedCrown.atom_le_coatom_iff]
            change ¬ k < ((i.val + k) % N + N - i.val) % N
            rw [nat_add_mod_sub_self_cancel i.isLt (by omega : k < N)]
            omega
          obtain ⟨r, hr, _⟩ := hL.exists_swap_of_not_le hnot
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hr⟩⟩
      _ ≤ _ := Finset.card_biUnion_le
  have hcov_all : 2 * N ≤ ∑ r : Fin d,
      ((Finset.univ.filter fun i : Fin N =>
          L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
        (Finset.univ.filter fun i : Fin N =>
          L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
            (GeneralizedCrown.atom i)).card) := by
    rw [Finset.sum_add_distrib]
    linarith [hcovI, hcovJ]
  have hsum_le : ∑ r : Fin d,
      ((Finset.univ.filter fun i : Fin N =>
          L r (GeneralizedCrown.coatom i) (GeneralizedCrown.atom i)).card +
        (Finset.univ.filter fun i : Fin N =>
          L r (GeneralizedCrown.coatom ⟨(i.val + k) % N, Nat.mod_lt _ (by omega)⟩)
            (GeneralizedCrown.atom i)).card) ≤ d * (k + 2) := by
    calc _ ≤ ∑ _r : Fin d, (k + 2) :=
          Finset.sum_le_sum fun r _ => card_crown_reversals_le hn hk hL r
      _ = d * (k + 2) := by simp
  have hmul : 2 * N ≤ d * (k + 2) := hcov_all.trans hsum_le
  exact Nat.cast_le.mpr ((Nat.div_le_iff_le_mul (by omega)).mpr (by omega))

/-! ### Collision 1(a): Exact Order Dimension and 1+1D Minkowski Embeddability Split -/

/-- Bundled partial order on `Fin 10` induced by DDF's `Wiring` causal sets. -/
@[ext]
structure WiringPoset (s : Wiring) where
  event : Fin 10
  deriving DecidableEq

instance WiringPoset.instFintype (s : Wiring) : Fintype (WiringPoset s) :=
  Fintype.ofEquiv (Fin 10) ⟨WiringPoset.mk, WiringPoset.event, fun _ => rfl, fun _ => rfl⟩

instance WiringPoset.instPartialOrder (s : Wiring) : PartialOrder (WiringPoset s) where
  le a b := a.event = b.event ∨ s.precedes a.event b.event
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with h1 | h1
    · rcases hbc with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1 ▸ h2)
    · rcases hbc with h2 | h2
      · exact Or.inr (h2 ▸ h1)
      · exact Or.inr (s.causet.trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with h1 | h1
    · exact WiringPoset.ext h1
    · rcases hba with h2 | h2
      · exact WiringPoset.ext h2.symm
      · exact (s.causet.asymm h1 h2).elim

instance WiringPoset.instDecidableLE (s : Wiring) :
    DecidableRel ((· ≤ ·) : WiringPoset s → WiringPoset s → Prop) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

lemma WiringPoset.le_iff {s : Wiring} (a b : WiringPoset s) :
    a ≤ b ↔ a.event = b.event ∨ s.precedes a.event b.event := Iff.rfl

/-- DDF's bundled partial order on 1+1D Minkowski spacetime (`CausalLE`). -/
abbrev Minkowski11Poset := (causalHistory ℝ).Occurrence

/-- Exact order isomorphism between 1+1D Minkowski spacetime under `CausalLE`
and the real null-coordinate grid `ℝ × ℝ`. -/
noncomputable def minkowski11PosetIsoGrid : Minkowski11Poset ≃o ℝ × ℝ where
  toFun o := nullChart o.stage
  invFun p := ⟨nullChart.symm p⟩
  left_inv o := by
    cases o
    simp
  right_inv p := by simp
  map_rel_iff' := by
    intro a b
    rw [occurrence_le_iff, nullChart_order]
    rfl

/-- Explicit two-linear-extension rank functions for `WiringPoset .squares`. -/
def squaresRank (r : Fin 2) (x : WiringPoset .squares) : ℕ :=
  match r.val, x.event.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 5 => 3 | 0, 6 => 4
  | 0, 3 => 5 | 0, 4 => 6 | 0, 7 => 7 | 0, 8 => 8 | 0, _ => 9
  | _, 0 => 0 | _, 4 => 1 | _, 3 => 2 | _, 8 => 3 | _, 7 => 4
  | _, 2 => 5 | _, 1 => 6 | _, 6 => 7 | _, 5 => 8 | _, _ => 9

private lemma squaresRank_inj (r : Fin 2) : Function.Injective (squaresRank r) := by
  intro a b h
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  have heq : a = b := by
    revert r a b h
    decide
  exact congrArg WiringPoset.mk heq

private lemma squaresRank_le_iff (a b : WiringPoset .squares) :
    a ≤ b ↔ ∀ r : Fin 2, squaresRank r a ≤ squaresRank r b := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  change (a = b ∨ Wiring.squares.precedes a b) ↔
    ∀ r : Fin 2, squaresRank r ⟨a⟩ ≤ squaresRank r ⟨b⟩
  revert a b
  decide

/-- `WiringPoset .squares` has an explicit 2-element realizer. -/
theorem squares_hasRealizer_two : HasRealizer (WiringPoset .squares) 2 :=
  hasRealizer_of_rankMaps squaresRank squaresRank_inj squaresRank_le_iff

/-- `WiringPoset .squares` is not linearly ordered (events `1` and `2` are incomparable). -/
theorem squares_not_hasRealizer_one : ¬ HasRealizer (WiringPoset .squares) 1 := by
  rintro ⟨L, hlin, hiff⟩
  have h12 : ¬ (⟨1⟩ : WiringPoset .squares) ≤ ⟨2⟩ := by decide
  have h21 : ¬ (⟨2⟩ : WiringPoset .squares) ≤ ⟨1⟩ := by decide
  rcases (hlin 0).total ⟨1⟩ ⟨2⟩ with h | h
  · exact h12 ((hiff ⟨1⟩ ⟨2⟩).mpr fun r => by fin_cases r; exact h)
  · exact h21 ((hiff ⟨2⟩ ⟨1⟩).mpr fun r => by fin_cases r; exact h)

/-- Exact order dimension of `WiringPoset .squares` is `2`. -/
theorem squares_orderDim_eq_two : orderDim (WiringPoset .squares) = 2 := by
  apply le_antisymm
  · exact orderDim_le_coe_iff.mpr squares_hasRealizer_two
  · by_contra hlt
    have hle1 : orderDim (WiringPoset .squares) ≤ (1 : ℕ) := by
      have hlt2 : orderDim (WiringPoset .squares) < (2 : ℕ∞) := lt_of_not_ge hlt
      exact Order.le_of_lt_add_one hlt2
    exact squares_not_hasRealizer_one (orderDim_le_coe_iff.mp hle1)

/-- Explicit order-embedding of `WiringPoset .squares` into 1+1D Minkowski spacetime. -/
noncomputable def squaresEmbedMinkowski11 : WiringPoset .squares ↪o Minkowski11Poset :=
  (OrderEmbedding.ofMapLEIff
    (fun x : WiringPoset .squares =>
      ((squaresRank 0 x : ℝ), (squaresRank 1 x : ℝ)))
    (fun a b => by
      rw [Prod.le_def, Nat.cast_le, Nat.cast_le, squaresRank_le_iff]
      constructor
      · rintro ⟨h0, h1⟩ r; fin_cases r <;> assumption
      · intro h; exact ⟨h 0, h 1⟩)).trans
    minkowski11PosetIsoGrid.symm.toOrderEmbedding

/-- Explicit embedding of `Wiring.squares` into `Minkowski11` preserving and
reflecting both `CausalLE` and strict `CausalFuture`. -/
theorem squares_embeds_in_minkowski11 :
    Nonempty (WiringPoset .squares ↪o Minkowski11Poset) ∧
    ∃ f : Fin 10 → Minkowski11,
      Function.Injective f ∧
      (∀ a b : Fin 10, (a = b ∨ Wiring.squares.precedes a b) ↔ CausalLE (f a) (f b)) ∧
      (∀ a b : Fin 10, Wiring.squares.precedes a b ↔ CausalFuture (f a) (f b)) := by
  refine ⟨⟨squaresEmbedMinkowski11⟩,
    fun a => (squaresEmbedMinkowski11 ⟨a⟩).stage,
    fun a b hab => ?_, fun a b => ?_, fun a b => ?_⟩
  · have hocc : squaresEmbedMinkowski11 ⟨a⟩ = squaresEmbedMinkowski11 ⟨b⟩ :=
      CausalHistory.Occurrence.ext hab
    exact congrArg WiringPoset.event (squaresEmbedMinkowski11.injective hocc)
  · rw [← occurrence_le_iff, squaresEmbedMinkowski11.le_iff_le]
    rfl
  · have hlt_iff :
        Wiring.squares.precedes a b ↔
          (⟨a⟩ : WiringPoset .squares) ≤ ⟨b⟩ ∧ a ≠ b := by
      constructor
      · intro h
        exact ⟨Or.inr h, fun heq => Wiring.squares.causet.irrefl a (heq ▸ h)⟩
      · rintro ⟨h | h, hne⟩
        · exact (hne h).elim
        · exact h
    rw [hlt_iff]
    have hcl : CausalLE (squaresEmbedMinkowski11 ⟨a⟩).stage (squaresEmbedMinkowski11 ⟨b⟩).stage ↔
        (⟨a⟩ : WiringPoset .squares) ≤ ⟨b⟩ := by
      rw [← occurrence_le_iff, squaresEmbedMinkowski11.le_iff_le]
    have hne_iff :
        (squaresEmbedMinkowski11 ⟨a⟩).stage ≠ (squaresEmbedMinkowski11 ⟨b⟩).stage ↔ a ≠ b := by
      constructor
      · intro h heq; exact h (congrArg (fun x => (squaresEmbedMinkowski11 ⟨x⟩).stage) heq)
      · intro h heq
        exact h (congrArg WiringPoset.event
          (squaresEmbedMinkowski11.injective (CausalHistory.Occurrence.ext heq)))
    rw [← hcl, ← hne_iff, causalLE_iff_eq_or_future]
    constructor
    · rintro ⟨heq | hfut, hne⟩
      · exact (hne heq).elim
      · exact hfut
    · intro hfut
      dsimp only at hfut
      exact ⟨Or.inr hfut, fun heq => causalFuture_irrefl _ (heq ▸ hfut)⟩

/-- Explicit order-embedding of Trotter's 8-element generalized crown
`GeneralizedCrown 3 1` onto the open middle `{1..8}` of `WiringPoset .cycle`. -/
def crown31EmbedCycle : GeneralizedCrown 3 1 ↪o WiringPoset .cycle :=
  OrderEmbedding.ofMapLEIff
    (fun x : GeneralizedCrown 3 1 =>
      if x.upper then
        ⟨⟨(x.idx.val + 2) % 4 + 5, by omega⟩⟩
      else
        ⟨⟨x.idx.val + 1, by omega⟩⟩)
    (fun x y => by
      rcases x with ⟨ux, ix⟩; rcases y with ⟨uy, iy⟩
      cases ux <;> cases uy <;> revert ix iy <;> decide)

/-- Explicit three-linear-extension rank functions for `WiringPoset .cycle`. -/
def cycleRank (r : Fin 3) (x : WiringPoset .cycle) : ℕ :=
  match r.val, x.event.val with
  | 0, 0 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 7 => 3 | 0, 1 => 4
  | 0, 6 => 5 | 0, 4 => 6 | 0, 8 => 7 | 0, 5 => 8 | 0, _ => 9
  | 1, 0 => 0 | 1, 3 => 1 | 1, 4 => 2 | 1, 8 => 3 | 1, 2 => 4
  | 1, 7 => 5 | 1, 1 => 6 | 1, 5 => 7 | 1, 6 => 8 | 1, _ => 9
  | _, 0 => 0 | _, 1 => 1 | _, 4 => 2 | _, 5 => 3 | _, 2 => 4
  | _, 6 => 5 | _, 3 => 6 | _, 7 => 7 | _, 8 => 8 | _, _ => 9

private lemma cycleRank_inj (r : Fin 3) : Function.Injective (cycleRank r) := by
  intro a b h
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  have heq : a = b := by
    revert r a b h
    decide
  exact congrArg WiringPoset.mk heq

private lemma cycleRank_le_iff (a b : WiringPoset .cycle) :
    a ≤ b ↔ ∀ r : Fin 3, cycleRank r a ≤ cycleRank r b := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  change (a = b ∨ Wiring.cycle.precedes a b) ↔
    ∀ r : Fin 3, cycleRank r ⟨a⟩ ≤ cycleRank r ⟨b⟩
  revert a b
  decide

/-- `WiringPoset .cycle` has an explicit 3-element realizer. -/
theorem cycle_hasRealizer_three : HasRealizer (WiringPoset .cycle) 3 :=
  hasRealizer_of_rankMaps cycleRank cycleRank_inj cycleRank_le_iff

/-- Exact order dimension of Trotter's 8-element crown `GeneralizedCrown 3 1` is `3`. -/
theorem crown31_orderDim_eq_three : orderDim (GeneralizedCrown 3 1) = 3 := by
  apply le_antisymm
  · exact (orderDim_le_of_orderEmbedding crown31EmbedCycle).trans
      (orderDim_le_coe_iff.mpr cycle_hasRealizer_three)
  · simpa using trotterGeneralizedCrown_orderDim_lower_bound (n := 3) (k := 1) (by decide) (by decide)

/-- Exact order dimension of `WiringPoset .cycle` is `3`, and no 2-element realizer exists. -/
theorem cycle_orderDim_eq_three :
    orderDim (WiringPoset .cycle) = 3 ∧ ¬ HasRealizer (WiringPoset .cycle) 2 := by
  have hge3 : (3 : ℕ∞) ≤ orderDim (WiringPoset .cycle) :=
    crown31_orderDim_eq_three ▸ orderDim_le_of_orderEmbedding crown31EmbedCycle
  have heq3 : orderDim (WiringPoset .cycle) = 3 :=
    le_antisymm (orderDim_le_coe_iff.mpr cycle_hasRealizer_three) hge3
  refine ⟨heq3, fun h2 => ?_⟩
  have hle2 : (3 : ℕ∞) ≤ 2 := hge3.trans (orderDim_le_coe_iff.mpr h2)
  have hnat : (3 : ℕ) ≤ 2 := Nat.cast_le.mp hle2
  omega

/-- Any partial order embedding `GeneralizedCrown 3 1` cannot embed in 1+1D Minkowski spacetime. -/
theorem not_embeddable_minkowski11_of_crown31_embedding {P : Type*} [PartialOrder P]
    (e : GeneralizedCrown 3 1 ↪o P) :
    ¬ Nonempty (P ↪o Minkowski11Poset) := by
  rintro ⟨m⟩
  have h2 : HasRealizer (GeneralizedCrown 3 1) 2 :=
    hasRealizer_two_of_orderEmbedding_prod ((e.trans m).trans minkowski11PosetIsoGrid.toOrderEmbedding)
  have hle : (3 : ℕ∞) ≤ 2 := crown31_orderDim_eq_three ▸ orderDim_le_coe_iff.mpr h2
  have hnat : (3 : ℕ) ≤ 2 := Nat.cast_le.mp hle
  omega

/-- `WiringPoset .cycle` admits no order-embedding into 1+1D Minkowski spacetime,
and no map `f : Fin 10 → Minkowski11` preserves and reflects `CausalFuture`. -/
theorem cycle_not_embeddable_in_minkowski11 :
    ¬ Nonempty (WiringPoset .cycle ↪o Minkowski11Poset) ∧
    ¬ ∃ f : Fin 10 → Minkowski11,
        ∀ a b : Fin 10, Wiring.cycle.precedes a b ↔ CausalFuture (f a) (f b) := by
  have hnoEmb : ¬ Nonempty (WiringPoset .cycle ↪o Minkowski11Poset) :=
    not_embeddable_minkowski11_of_crown31_embedding crown31EmbedCycle
  refine ⟨hnoEmb, ?_⟩
  rintro ⟨f, hf⟩
  have hExt : ∀ a b : Fin 10,
      (∀ x : Fin 10, (Wiring.cycle.precedes x a ↔ Wiring.cycle.precedes x b) ∧
        (Wiring.cycle.precedes a x ↔ Wiring.cycle.precedes b x)) → a = b := by
    decide
  have hInj : Function.Injective f := by
    intro a b hab
    refine hExt a b fun x => ⟨?_, ?_⟩
    · rw [hf x a, hf x b, hab]
    · rw [hf a x, hf b x, hab]
  have hEmb : WiringPoset .cycle ↪o Minkowski11Poset :=
    OrderEmbedding.ofMapLEIff (fun a => ⟨f a.event⟩) (fun a b => by
      rw [occurrence_le_iff, causalLE_iff_eq_or_future, WiringPoset.le_iff]
      exact or_congr hInj.eq_iff (hf a.event b.event).symm)
  exact hnoEmb ⟨hEmb⟩

/-! ### Collision 1(b): Open-Middle Connectivity (`β₀`) and Graph Cycle Rank (`E + β₀ - V`) Split vs. Global & Interval Mobius Invariance -/

/-- The 8-event open middle `{1..8}` obtained by excising `⊥ = 0` and `⊤ = 9`. -/
abbrev OpenMiddle := {x : Fin 10 // x ≠ 0 ∧ x ≠ 9}

/-- Undirected comparability graph (1-skeleton of the order complex) on the open middle. -/
def openMiddleGraph (s : Wiring) : SimpleGraph OpenMiddle where
  Adj x y := s.precedes x.val y.val ∨ s.precedes y.val x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => h.elim (s.causet.irrefl x.val) (s.causet.irrefl x.val)⟩

instance openMiddleGraph_decidableRel (s : Wiring) :
    DecidableRel (openMiddleGraph s).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private def squaresSide (x : OpenMiddle) : Fin 2 :=
  if x.val = 1 ∨ x.val = 2 ∨ x.val = 5 ∨ x.val = 6 then 0 else 1

private lemma squaresSide_eq_of_adj {x y : OpenMiddle}
    (h : (openMiddleGraph .squares).Adj x y) :
    squaresSide x = squaresSide y := by
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  change (Wiring.squares.precedes x y ∨ Wiring.squares.precedes y x) at h
  revert x hx y hy h
  decide

private lemma squaresSide_eq_of_walk {x y : OpenMiddle}
    (p : (openMiddleGraph .squares).Walk x y) :
    squaresSide x = squaresSide y := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (squaresSide_eq_of_adj hadj).trans ih

private def om1 : OpenMiddle := ⟨1, by decide, by decide⟩
private def om3 : OpenMiddle := ⟨3, by decide, by decide⟩

private lemma squares_reachable_rep (x : OpenMiddle) :
    (openMiddleGraph .squares).Reachable x (if squaresSide x = 0 then om1 else om3) := by
  have step {a b : OpenMiddle} (h : (openMiddleGraph .squares).Adj a b) :
      (openMiddleGraph .squares).Reachable a b := h.reachable
  have h51 : (openMiddleGraph .squares).Reachable ⟨5, by decide, by decide⟩ om1 :=
    step (Or.inr (by decide : Wiring.squares.precedes 1 5))
  have h61 : (openMiddleGraph .squares).Reachable ⟨6, by decide, by decide⟩ om1 :=
    step (Or.inr (by decide : Wiring.squares.precedes 1 6))
  have h21 : (openMiddleGraph .squares).Reachable ⟨2, by decide, by decide⟩ om1 :=
    (step (Or.inl (by decide : Wiring.squares.precedes 2 5))).trans h51
  have h73 : (openMiddleGraph .squares).Reachable ⟨7, by decide, by decide⟩ om3 :=
    step (Or.inr (by decide : Wiring.squares.precedes 3 7))
  have h83 : (openMiddleGraph .squares).Reachable ⟨8, by decide, by decide⟩ om3 :=
    step (Or.inr (by decide : Wiring.squares.precedes 3 8))
  have h43 : (openMiddleGraph .squares).Reachable ⟨4, by decide, by decide⟩ om3 :=
    (step (Or.inl (by decide : Wiring.squares.precedes 4 7))).trans h73
  rcases x with ⟨v, hv0, hv9⟩
  fin_cases v
  · exact (hv0 rfl).elim
  · exact SimpleGraph.Reachable.refl _
  · exact h21
  · exact SimpleGraph.Reachable.refl _
  · exact h43
  · exact h51
  · exact h61
  · exact h73
  · exact h83
  · exact (hv9 rfl).elim

/-- The open middle of `Wiring.squares` has exactly `2` connected components (`β₀ = 2`). -/
def squaresOpenMiddleComponentsEquiv :
    (openMiddleGraph .squares).ConnectedComponent ≃ Fin 2 where
  toFun := SimpleGraph.ConnectedComponent.lift squaresSide fun _ _ p _ => squaresSide_eq_of_walk p
  invFun i :=
    if i = 0 then (openMiddleGraph .squares).connectedComponentMk om1
    else (openMiddleGraph .squares).connectedComponentMk om3
  left_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c
    dsimp only [SimpleGraph.ConnectedComponent.lift_mk]
    have hreach := squares_reachable_rep x
    by_cases h0 : squaresSide x = 0
    · simp only [h0, ↓reduceIte] at hreach ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
    · simp only [h0, ↓reduceIte] at hreach ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
  right_inv i := by
    fin_cases i <;> rfl

private lemma cycle_reachable_om1 (x : OpenMiddle) :
    (openMiddleGraph .cycle).Reachable x om1 := by
  have step {a b : OpenMiddle} (h : (openMiddleGraph .cycle).Adj a b) :
      (openMiddleGraph .cycle).Reachable a b := h.reachable
  have h51 : (openMiddleGraph .cycle).Reachable ⟨5, by decide, by decide⟩ om1 :=
    step (Or.inr (by decide : Wiring.cycle.precedes 1 5))
  have h61 : (openMiddleGraph .cycle).Reachable ⟨6, by decide, by decide⟩ om1 :=
    step (Or.inr (by decide : Wiring.cycle.precedes 1 6))
  have h21 : (openMiddleGraph .cycle).Reachable ⟨2, by decide, by decide⟩ om1 :=
    (step (Or.inl (by decide : Wiring.cycle.precedes 2 6))).trans h61
  have h71 : (openMiddleGraph .cycle).Reachable ⟨7, by decide, by decide⟩ om1 :=
    (step (Or.inr (by decide : Wiring.cycle.precedes 2 7))).trans h21
  have h31 : (openMiddleGraph .cycle).Reachable ⟨3, by decide, by decide⟩ om1 :=
    (step (Or.inl (by decide : Wiring.cycle.precedes 3 7))).trans h71
  have h81 : (openMiddleGraph .cycle).Reachable ⟨8, by decide, by decide⟩ om1 :=
    (step (Or.inr (by decide : Wiring.cycle.precedes 3 8))).trans h31
  have h41 : (openMiddleGraph .cycle).Reachable ⟨4, by decide, by decide⟩ om1 :=
    (step (Or.inl (by decide : Wiring.cycle.precedes 4 5))).trans h51
  rcases x with ⟨v, hv0, hv9⟩
  fin_cases v
  · exact (hv0 rfl).elim
  · exact SimpleGraph.Reachable.refl _
  · exact h21
  · exact h31
  · exact h41
  · exact h51
  · exact h61
  · exact h71
  · exact h81
  · exact (hv9 rfl).elim

/-- The open middle of `Wiring.cycle` has exactly `1` connected component (`β₀ = 1`). -/
def cycleOpenMiddleComponentsEquiv :
    (openMiddleGraph .cycle).ConnectedComponent ≃ Fin 1 where
  toFun _ := 0
  invFun _ := (openMiddleGraph .cycle).connectedComponentMk om1
  left_inv c := by
    refine SimpleGraph.ConnectedComponent.ind (fun x => ?_) c
    exact (SimpleGraph.ConnectedComponent.eq.mpr (cycle_reachable_om1 x)).symm
  right_inv i := by fin_cases i; rfl

/-- Zero-th Betti number `β₀` (connected component count) of the open middle. -/
noncomputable def openMiddleBeta0 (s : Wiring) : ℕ :=
  Nat.card (openMiddleGraph s).ConnectedComponent

/-- Number of undirected edges (1-simplices) in the open-middle order complex. -/
def openMiddleEdgeCount (s : Wiring) : ℕ :=
  (Finset.univ.filter fun p : OpenMiddle × OpenMiddle => s.precedes p.1.val p.2.val).card

/-- Graph cycle rank `E + β₀ - V` of the open-middle comparability graph.
For both `Wiring.squares` and `Wiring.cycle`, `E = 8` and `V = 8`, so natural
subtraction is exact (`2` vs. `1`); formal identification with simplicial
`rank H₁` of the open-middle order complex is left open. -/
noncomputable def openMiddleBeta1 (s : Wiring) : ℕ :=
  openMiddleEdgeCount s + openMiddleBeta0 s - Fintype.card OpenMiddle

/-- Rank function on `Fin 10` for the graded height-3 wirings. -/
def wiringRank (x : Fin 10) : ℕ :=
  if x = 0 then 0 else if x.val ≤ 4 then 1 else if x.val ≤ 8 then 2 else 3

private lemma wiringRank_lt_of_precedes (s : Wiring) {a b : Fin 10}
    (h : s.precedes a b) : wiringRank a < wiringRank b := by
  cases s <;> revert a b h <;> decide

/-- Depth-bounded recursive computation of Rota's Mobius function on `Wiring s`. -/
def mobiusAux (s : Wiring) (a : Fin 10) : ℕ → Fin 10 → ℤ
  | 0, b => if a = b then 1 else 0
  | k + 1, b =>
    if a = b then 1
    else if s.precedes a b then
      -(∑ z ∈ Finset.univ.filter (fun z => (a = z ∨ s.precedes a z) ∧ s.precedes z b),
          mobiusAux s a k z)
    else 0

/-- Rota's Mobius function `μ(a, b)` on `Wiring s` (stabilized at depth 3 = max rank). -/
def mobius (s : Wiring) (a b : Fin 10) : ℤ := mobiusAux s a 3 b

/-- Defining Rota Mobius inversion identity: `∑_{a ≤ z ≤ b} μ(a, z) = δ_{a, b}`
for every ordered interval `a ≤ b` in `Wiring s`. -/
theorem mobius_interval_sum (s : Wiring) (a b : Fin 10)
    (hle : a = b ∨ s.precedes a b) :
    (∑ z ∈ Finset.univ.filter (fun z => (a = z ∨ s.precedes a z) ∧ (z = b ∨ s.precedes z b)),
      mobius s a z) = if a = b then 1 else 0 := by
  cases s <;> revert a b hle <;> decide

private lemma mobius_diag (s : Wiring) (a : Fin 10) : mobius s a a = 1 := by
  cases s <;> revert a <;> decide

/-- Uniqueness of Rota's Mobius function on `Wiring s`. -/
theorem mobius_unique (s : Wiring) (μ : Fin 10 → Fin 10 → ℤ)
    (hDiag : ∀ a, μ a a = 1)
    (hZero : ∀ a b, ¬ (a = b ∨ s.precedes a b) → μ a b = 0)
    (hSum : ∀ a b, s.precedes a b →
      (∑ z ∈ Finset.univ.filter (fun z => (a = z ∨ s.precedes a z) ∧ (z = b ∨ s.precedes z b)),
        μ a z) = 0) :
    ∀ a b, μ a b = mobius s a b := by
  intro a b
  suffices h : ∀ d (y : Fin 10), wiringRank y - wiringRank a = d → μ a y = mobius s a y from
    h (wiringRank b - wiringRank a) b rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro y hdy
    by_cases hay : a = y
    · subst hay
      rw [hDiag a, mobius_diag s a]
    · by_cases hprec : s.precedes a y
      · let S := Finset.univ.filter (fun z => (a = z ∨ s.precedes a z) ∧ (z = y ∨ s.precedes z y))
        let S' := Finset.univ.filter (fun z => (a = z ∨ s.precedes a z) ∧ s.precedes z y)
        have hS_eq : S = insert y S' := by
          ext z
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨h1, rfl | h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inr hprec, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
        have hy_notMem : y ∉ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          exact fun _ h => s.causet.irrefl y h
        have hμ_sum := hSum a y hprec
        have hmob_sum := mobius_interval_sum s a y (Or.inr hprec)
        simp only [hay, ↓reduceIte] at hmob_sum
        change (∑ z ∈ S, μ a z) = 0 at hμ_sum
        change (∑ z ∈ S, mobius s a z) = 0 at hmob_sum
        rw [hS_eq, Finset.sum_insert hy_notMem] at hμ_sum hmob_sum
        have hRest : (∑ z ∈ S', μ a z) = ∑ z ∈ S', mobius s a z := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzy := (Finset.mem_filter.mp hz).2.2
          have hlt := wiringRank_lt_of_precedes s hzy
          have hlt_ay := wiringRank_lt_of_precedes s hprec
          exact ih (wiringRank z - wiringRank a) (by omega) z rfl
        linarith
      · have hnot : ¬ (a = y ∨ s.precedes a y) := fun h => h.elim hay hprec
        rw [hZero a y hnot]
        have hm0 : mobius s a y = 0 := by
          simp [mobius, mobiusAux, hay, hprec]
        exact hm0.symm

/-- Number of strictly ordered intervals `(a, b)` in `Wiring s` having Mobius value `m`. -/
def mobiusAbundance (s : Wiring) (m : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin 10 × Fin 10 => s.precedes p.1 p.2 ∧ mobius s p.1 p.2 = m).card

/-- **Tri-Invariant Causal-Set Blindness Theorem (Collision 1):**
The 10-event causal sets `Wiring.squares` and `Wiring.cycle` agree on every
chain histogram, every interval abundance, the global Mobius invariant
`μ(0, 9) = -1`, and every interval Mobius abundance `mobiusAbundance`, yet
strictly split on:
1. Exact order dimension (`2` vs. `3`) and 1+1D Minkowski embeddability
   (`squares` embeds explicitly; `cycle` embeds Trotter's crown `S_3^1` and
   cannot embed in `Minkowski11`);
2. Open-middle connectivity and graph cycle rank (`β₀ = 2` and graph cycle
   rank `E + β₀ - V = 2` vs. `β₀ = 1` and graph cycle rank `E + β₀ - V = 1`,
   while `V - E = 0` hides the split inside `μ(0, 9) = -1`). -/
theorem tri_invariant_causal_set_blindness :
    (∀ k : ℕ, chainHistogram Wiring.squares.precedes k = chainHistogram Wiring.cycle.precedes k) ∧
    (∀ k : ℕ, intervalAbundance Wiring.squares.precedes k = intervalAbundance Wiring.cycle.precedes k) ∧
    mobius .squares 0 9 = -1 ∧ mobius .cycle 0 9 = -1 ∧
    (∀ m : ℤ, mobiusAbundance .squares m = mobiusAbundance .cycle m) ∧
    orderDim (WiringPoset .squares) = 2 ∧
    orderDim (WiringPoset .cycle) = 3 ∧
    Nonempty (WiringPoset .squares ↪o Minkowski11Poset) ∧
    ¬ Nonempty (WiringPoset .cycle ↪o Minkowski11Poset) ∧
    openMiddleBeta0 .squares = 2 ∧ openMiddleBeta0 .cycle = 1 ∧
    openMiddleBeta1 .squares = 2 ∧ openMiddleBeta1 .cycle = 1 := by
  have hMobRange : ∀ (s : Wiring) (a b : Fin 10),
      mobius s a b = -1 ∨ mobius s a b = 0 ∨ mobius s a b = 1 := by
    intro s; cases s <;> decide
  have hMobAb : ∀ m : ℤ, mobiusAbundance .squares m = mobiusAbundance .cycle m := by
    intro m
    by_cases hm1 : m = -1
    · subst hm1; decide
    · by_cases hm0 : m = 0
      · subst hm0; decide
      · by_cases hmp1 : m = 1
        · subst hmp1; decide
        · have hEmpty : ∀ s : Wiring, mobiusAbundance s m = 0 := fun s => by
            unfold mobiusAbundance
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ ⟨_, hval⟩
            rcases hMobRange s p.1 p.2 with h | h | h
            · exact hm1 (hval.symm.trans h)
            · exact hm0 (hval.symm.trans h)
            · exact hmp1 (hval.symm.trans h)
          rw [hEmpty .squares, hEmpty .cycle]
  have hBeta0Sq : openMiddleBeta0 .squares = 2 := by
    unfold openMiddleBeta0
    rw [Nat.card_congr squaresOpenMiddleComponentsEquiv]
    simp
  have hBeta0Cy : openMiddleBeta0 .cycle = 1 := by
    unfold openMiddleBeta0
    rw [Nat.card_congr cycleOpenMiddleComponentsEquiv]
    simp
  have hCardOM : Fintype.card OpenMiddle = 8 := by decide
  have hEdgeSq : openMiddleEdgeCount .squares = 8 := by decide
  have hEdgeCy : openMiddleEdgeCount .cycle = 8 := by decide
  refine ⟨fun k => (Wiring.chainHistogram_eq .squares k).trans (Wiring.chainHistogram_eq .cycle k).symm,
    fun k => (Wiring.intervalAbundance_eq .squares k).trans (Wiring.intervalAbundance_eq .cycle k).symm,
    by decide, by decide, hMobAb,
    squares_orderDim_eq_two, cycle_orderDim_eq_three.1,
    squares_embeds_in_minkowski11.1, cycle_not_embeddable_in_minkowski11.1,
    hBeta0Sq, hBeta0Cy, ?_, ?_⟩
  · unfold openMiddleBeta1; rw [hEdgeSq, hBeta0Sq, hCardOM]
  · unfold openMiddleBeta1; rw [hEdgeCy, hBeta0Cy, hCardOM]

/-- **Rota Mobius Uniqueness Blindness to Open-Middle Homology**:
Any two functions `μSq` and `μCy` satisfying Rota's defining Mobius inversion
identities on `Wiring.squares` and `Wiring.cycle` must coincide with `mobius`,
and therefore share `μ(0, 9) = -1` and identical interval Mobius abundances
across all `m : ℤ`, despite the open-middle split `β₀ = 2` vs `1` and graph
cycle rank `E + β₀ - V = 2` vs `1`. -/
theorem rota_mobius_blind_to_open_middle_homology
    (μSq μCy : Fin 10 → Fin 10 → ℤ)
    (hSqDiag : ∀ a, μSq a a = 1)
    (hSqZero : ∀ a b, ¬ (a = b ∨ Wiring.squares.precedes a b) → μSq a b = 0)
    (hSqSum : ∀ a b, Wiring.squares.precedes a b →
      (∑ z ∈ Finset.univ.filter (fun z => (a = z ∨ Wiring.squares.precedes a z) ∧
        (z = b ∨ Wiring.squares.precedes z b)), μSq a z) = 0)
    (hCyDiag : ∀ a, μCy a a = 1)
    (hCyZero : ∀ a b, ¬ (a = b ∨ Wiring.cycle.precedes a b) → μCy a b = 0)
    (hCySum : ∀ a b, Wiring.cycle.precedes a b →
      (∑ z ∈ Finset.univ.filter (fun z => (a = z ∨ Wiring.cycle.precedes a z) ∧
        (z = b ∨ Wiring.cycle.precedes z b)), μCy a z) = 0) :
    μSq 0 9 = -1 ∧ μCy 0 9 = -1 ∧
    (∀ m : ℤ,
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        Wiring.squares.precedes p.1 p.2 ∧ μSq p.1 p.2 = m).card =
      (Finset.univ.filter fun p : Fin 10 × Fin 10 =>
        Wiring.cycle.precedes p.1 p.2 ∧ μCy p.1 p.2 = m).card) ∧
    openMiddleBeta0 .squares = 2 ∧ openMiddleBeta0 .cycle = 1 ∧
    openMiddleBeta1 .squares = 2 ∧ openMiddleBeta1 .cycle = 1 := by
  have hEqSq : μSq = mobius .squares := funext₂ (mobius_unique .squares μSq hSqDiag hSqZero hSqSum)
  have hEqCy : μCy = mobius .cycle := funext₂ (mobius_unique .cycle μCy hCyDiag hCyZero hCySum)
  subst hEqSq
  subst hEqCy
  obtain ⟨_, _, hM1, hM2, hMAb, _, _, _, _, hB0Sq, hB0Cy, hB1Sq, hB1Cy⟩ :=
    tri_invariant_causal_set_blindness
  exact ⟨hM1, hM2, hMAb, hB0Sq, hB0Cy, hB1Sq, hB1Cy⟩

end CausalDimensionAndHomology

/-! ## Section 2: Shared Propositional Modal Syntax and Kripke Semantics -/

section ModalSyntaxAndSemantics

/-- Propositional unimodal formulas over atom type `P` (adapted from
`TreeFixedPoint.lean`, Apache 2.0). -/
inductive ModalFormula (P : Type*) where
  | var : P → ModalFormula P
  | bot : ModalFormula P
  | imp : ModalFormula P → ModalFormula P → ModalFormula P
  | box : ModalFormula P → ModalFormula P
  deriving DecidableEq

namespace ModalFormula

def top {P : Type*} : ModalFormula P := .imp .bot .bot
def neg {P : Type*} (φ : ModalFormula P) : ModalFormula P := .imp φ .bot
def and {P : Type*} (φ ψ : ModalFormula P) : ModalFormula P := neg (.imp φ (neg ψ))
def or {P : Type*} (φ ψ : ModalFormula P) : ModalFormula P := .imp (neg φ) ψ
def iff {P : Type*} (φ ψ : ModalFormula P) : ModalFormula P := and (.imp φ ψ) (.imp ψ φ)
def dia {P : Type*} (φ : ModalFormula P) : ModalFormula P := neg (.box (neg φ))

/-- Lob's axiom schema `□(□φ → φ) → □φ`. -/
def loebSchema {P : Type*} (φ : ModalFormula P) : ModalFormula P :=
  .imp (.box (.imp (.box φ) φ)) (.box φ)

/-- Lob's axiom on a propositional atom `p`: `□(□p → p) → □p`. -/
def loebFormula {P : Type*} (p : P) : ModalFormula P :=
  loebSchema (.var p)

/-- Kripke satisfaction of a modal formula `φ` at world `w` in `(W, R, V)`. -/
def satisfies {P W : Type*} (R : W → W → Prop) (V : P → Set W) :
    W → ModalFormula P → Prop
  | w, .var p => w ∈ V p
  | _, .bot => False
  | w, .imp α β => satisfies R V w α → satisfies R V w β
  | w, .box α => ∀ u, R w u → satisfies R V u α

/-- Kripke frame validity: `φ` holds at every world under every valuation on `(W, R)`. -/
def FrameValid {P W : Type*} (R : W → W → Prop) (φ : ModalFormula P) : Prop :=
  ∀ (V : P → Set W) (w : W), satisfies R V w φ

@[simp] lemma satisfies_var {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W) (p : P) :
    satisfies R V w (.var p) ↔ w ∈ V p := Iff.rfl

@[simp] lemma satisfies_bot {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W) :
    satisfies R V w .bot ↔ False := Iff.rfl

@[simp] lemma satisfies_imp {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α β : ModalFormula P) :
    satisfies R V w (.imp α β) ↔ (satisfies R V w α → satisfies R V w β) := Iff.rfl

@[simp] lemma satisfies_box {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α : ModalFormula P) :
    satisfies R V w (.box α) ↔ ∀ u, R w u → satisfies R V u α := Iff.rfl

@[simp] lemma satisfies_top {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W) :
    satisfies R V w top ↔ True := by simp [top]

@[simp] lemma satisfies_neg {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α : ModalFormula P) :
    satisfies R V w (neg α) ↔ ¬ satisfies R V w α := by simp [neg]

@[simp] lemma satisfies_and {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α β : ModalFormula P) :
    satisfies R V w (and α β) ↔ satisfies R V w α ∧ satisfies R V w β := by
  simp only [and, satisfies_neg, satisfies_imp]
  tauto

@[simp] lemma satisfies_iff {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α β : ModalFormula P) :
    satisfies R V w (iff α β) ↔ (satisfies R V w α ↔ satisfies R V w β) := by
  simp only [iff, satisfies_and, satisfies_imp, iff_iff_implies_and_implies]

@[simp] lemma satisfies_dia {P W : Type*} (R : W → W → Prop) (V : P → Set W) (w : W)
    (α : ModalFormula P) :
    satisfies R V w (dia α) ↔ ∃ u, R w u ∧ satisfies R V u α := by
  simp only [dia, satisfies_neg, satisfies_box, not_forall, exists_prop, Classical.not_not]

/-- All propositional variables occurring in a formula. -/
def vars {P : Type*} [DecidableEq P] : ModalFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .imp α β => vars α ∪ vars β
  | .box α => vars α

/-- Variables occurring outside the scope of every `□` operator. -/
def unboxedVars {P : Type*} [DecidableEq P] : ModalFormula P → Finset P
  | .var p => {p}
  | .bot => ∅
  | .imp α β => unboxedVars α ∪ unboxedVars β
  | .box _ => ∅

/-- A formula `A` is modalized in `p` iff every occurrence of `p` lies under `□`. -/
def IsModalizedIn {P : Type*} [DecidableEq P] (p : P) (A : ModalFormula P) : Prop :=
  p ∉ unboxedVars A

@[simp] lemma vars_var {P : Type*} [DecidableEq P] (p : P) : vars (.var p) = {p} := rfl
@[simp] lemma vars_bot {P : Type*} [DecidableEq P] : vars (.bot : ModalFormula P) = ∅ := rfl
@[simp] lemma vars_imp {P : Type*} [DecidableEq P] (α β : ModalFormula P) :
    vars (.imp α β) = vars α ∪ vars β := rfl
@[simp] lemma vars_box {P : Type*} [DecidableEq P] (α : ModalFormula P) :
    vars (.box α) = vars α := rfl
@[simp] lemma vars_top {P : Type*} [DecidableEq P] : vars (top : ModalFormula P) = ∅ := by
  simp [top]
@[simp] lemma vars_neg {P : Type*} [DecidableEq P] (α : ModalFormula P) :
    vars (neg α) = vars α := by simp [neg]
@[simp] lemma vars_and {P : Type*} [DecidableEq P] (α β : ModalFormula P) :
    vars (and α β) = vars α ∪ vars β := by simp [and, neg]

@[simp] lemma isModalizedIn_var {P : Type*} [DecidableEq P] (p q : P) :
    IsModalizedIn p (.var q) ↔ p ≠ q := by simp [IsModalizedIn, unboxedVars]

@[simp] lemma isModalizedIn_bot {P : Type*} [DecidableEq P] (p : P) :
    IsModalizedIn p (.bot : ModalFormula P) := by simp [IsModalizedIn, unboxedVars]

@[simp] lemma isModalizedIn_imp {P : Type*} [DecidableEq P] (p : P) (α β : ModalFormula P) :
    IsModalizedIn p (.imp α β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by
  simp [IsModalizedIn, unboxedVars, not_or]

@[simp] lemma isModalizedIn_box {P : Type*} [DecidableEq P] (p : P) (α : ModalFormula P) :
    IsModalizedIn p (.box α) := by simp [IsModalizedIn, unboxedVars]

@[simp] lemma isModalizedIn_neg {P : Type*} [DecidableEq P] (p : P) (α : ModalFormula P) :
    IsModalizedIn p (neg α) ↔ IsModalizedIn p α := by simp [neg]

@[simp] lemma isModalizedIn_and {P : Type*} [DecidableEq P] (p : P) (α β : ModalFormula P) :
    IsModalizedIn p (and α β) ↔ IsModalizedIn p α ∧ IsModalizedIn p β := by simp [and]

/-- Simultaneous heterogeneous variable substitution. -/
def substMixed {Q P : Type*} (σ : Q → ModalFormula P) : ModalFormula Q → ModalFormula P
  | .var q => σ q
  | .bot => .bot
  | .imp α β => .imp (substMixed σ α) (substMixed σ β)
  | .box α => .box (substMixed σ α)

@[simp] lemma substMixed_var {Q P : Type*} (σ : Q → ModalFormula P) (q : Q) :
    substMixed σ (.var q) = σ q := rfl
@[simp] lemma substMixed_bot {Q P : Type*} (σ : Q → ModalFormula P) :
    substMixed σ (.bot : ModalFormula Q) = .bot := rfl
@[simp] lemma substMixed_imp {Q P : Type*} (σ : Q → ModalFormula P) (α β : ModalFormula Q) :
    substMixed σ (.imp α β) = .imp (substMixed σ α) (substMixed σ β) := rfl
@[simp] lemma substMixed_box {Q P : Type*} (σ : Q → ModalFormula P) (α : ModalFormula Q) :
    substMixed σ (.box α) = .box (substMixed σ α) := rfl
@[simp] lemma substMixed_top {Q P : Type*} (σ : Q → ModalFormula P) :
    substMixed σ (top : ModalFormula Q) = top := rfl
@[simp] lemma substMixed_neg {Q P : Type*} (σ : Q → ModalFormula P) (α : ModalFormula Q) :
    substMixed σ (neg α) = neg (substMixed σ α) := rfl
@[simp] lemma substMixed_and {Q P : Type*} (σ : Q → ModalFormula P) (α β : ModalFormula Q) :
    substMixed σ (and α β) = and (substMixed σ α) (substMixed σ β) := rfl

lemma satisfies_substMixed {Q P W : Type*} (R : W → W → Prop) (V : P → Set W)
    (σ : Q → ModalFormula P) (w : W) (φ : ModalFormula Q) :
    satisfies R V w (substMixed σ φ) ↔
      satisfies R (fun q => {u | satisfies R V u (σ q)}) w φ := by
  induction φ generalizing w with
  | var q => rfl
  | bot => rfl
  | imp α β ihα ihβ => simp only [substMixed_imp, satisfies_imp, ihα w, ihβ w]
  | box α ih =>
    simp only [substMixed_box, satisfies_box]
    exact forall₂_congr fun u _ => ih u

lemma satisfies_congr_future {P W : Type*} {R : W → W → Prop}
    (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    {V₁ V₂ : P → Set W} (w : W) (φ : ModalFormula P)
    (hAgree : ∀ q u, (u = w ∨ R w u) → (u ∈ V₁ q ↔ u ∈ V₂ q)) :
    satisfies R V₁ w φ ↔ satisfies R V₂ w φ := by
  induction φ generalizing w with
  | var q => exact hAgree q w (Or.inl rfl)
  | bot => exact Iff.rfl
  | imp α β ihα ihβ =>
    exact imp_congr (ihα w hAgree) (ihβ w hAgree)
  | box α ih =>
    refine forall₂_congr fun u hwu => ih u fun q v hv => hAgree q v ?_
    rcases hv with rfl | huv
    · exact Or.inr hwu
    · exact Or.inr (hTrans w u v hwu huv)

lemma satisfies_congr_modalized {P W : Type*} [DecidableEq P] {R : W → W → Prop}
    (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (V : P → Set W) {p : P} {S₁ S₂ : Set W} (w : W) {φ : ModalFormula P}
    (hMod : IsModalizedIn p φ)
    (hAgree : ∀ u, R w u → (u ∈ S₁ ↔ u ∈ S₂)) :
    satisfies R (Function.update V p S₁) w φ ↔
      satisfies R (Function.update V p S₂) w φ := by
  induction φ with
  | var q =>
    have hne : q ≠ p := ((isModalizedIn_var p q).mp hMod).symm
    simp only [satisfies_var, Function.update_of_ne hne]
  | bot => exact Iff.rfl
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    exact imp_congr (ihα hα) (ihβ hβ)
  | box α _ =>
    refine forall₂_congr fun u hwu => satisfies_congr_future hTrans u α fun q v hv => ?_
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      rcases hv with rfl | huv
      · exact hAgree v hwu
      · exact hAgree v (hTrans w u v hwu huv)
    · simp only [Function.update_of_ne hqp]

end ModalFormula

end ModalSyntaxAndSemantics

/-! ## Section 3: Collision 2 (Metaphysical Grounding IS a Godel-Lob Provability Frame) -/

section GroundingAsGL

open ModalFormula

/-- Soundness of Lob's schema on every transitive converse-well-founded frame
(adapted from `TreeFixedPoint.lean`, Apache 2.0). -/
theorem frameValid_loebSchema_of_transitiveConvWF {P W : Type*} (R : W → W → Prop)
    (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W => R w u)) (φ : ModalFormula P) :
    FrameValid R (loebSchema φ) := by
  intro V w hPrem u hwu
  have hInd : ∀ x : W, R w x → satisfies R V x φ := fun x =>
    WellFounded.induction (C := fun y => R w y → satisfies R V y φ) hWf x fun y ih hwy =>
      hPrem y hwy fun z hyz => ih z hyz (hTrans w y z hwy hyz)
  exact hInd u hwu

/-- **Godel-Lob Frame Correspondence Theorem**: `(W, R)` validates Lob's axiom
`□(□p → p) → □p` if and only if `R` is transitive and conversely well-founded
(adapted from `TreeFixedPoint.lean`, Apache 2.0). -/
theorem modalGL_lobAxiom_iff_transitiveConvWF {P W : Type*}
    (R : W → W → Prop) (p : P) :
    FrameValid R (loebFormula p) ↔
      (∀ x y z : W, R x y → R y z → R x z) ∧ WellFounded (fun u w : W => R w u) := by
  refine ⟨fun hValid => ⟨fun x y z hxy hyz => ?_, ?_⟩, fun ⟨hTrans, hWf⟩ => ?_⟩
  · by_contra hnxz
    let V : P → Set W := fun _ => {w | w ≠ y ∧ w ≠ z}
    have hPrem : satisfies R V x (.box (.imp (.box (.var p)) (.var p))) := by
      intro u hxu huBox
      refine ⟨fun huy => ?_, fun huz => ?_⟩
      · subst huy
        exact (huBox z hyz).2 rfl
      · subst huz
        exact hnxz hxu
    have hyMem : y ∈ V p := hValid V x hPrem y hxy
    exact hyMem.1 rfl
  · rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨w₀, hw₀⟩
    by_contra hNoMax
    push Not at hNoMax
    let V : P → Set W := fun _ => Sᶜ
    have hPrem : satisfies R V w₀ (.box (.imp (.box (.var p)) (.var p))) := by
      intro u _ huBox huS
      obtain ⟨z, hzS, huz⟩ := hNoMax u huS
      exact huBox z huz hzS
    obtain ⟨z₀, hz₀S, hw₀z₀⟩ := hNoMax w₀ hw₀
    have hz₀V : z₀ ∈ V p := hValid V w₀ hPrem z₀ hw₀z₀
    exact hz₀V hz₀S
  · exact frameValid_loebSchema_of_transitiveConvWF R hTrans hWf (.var p)

/-- Reversed transitive grounding accessibility for a DDF `GroundOrder`:
`x` accesses `y` iff `y` is a strict transitive explanatory prior of `x`. -/
def groundAccess {Being Power : Type*} (G : GroundOrder Being Power) (x y : Being) : Prop :=
  Relation.TransGen G.prior y x

lemma groundAccess_trans {Being Power : Type*} (G : GroundOrder Being Power) :
    ∀ x y z : Being, groundAccess G x y → groundAccess G y z → groundAccess G x z :=
  fun _ _ _ hxy hyz => Relation.TransGen.trans hyz hxy

/-- **Grounding-GL Correspondence Theorem**: on any DDF `GroundOrder G`,
well-foundedness of `G.prior` is equivalent to frame validity of Lob's axiom
on the reversed transitive grounding frame `groundAccess G`. -/
theorem grounding_loeb_correspondence {P Being Power : Type*}
    (G : GroundOrder Being Power) (p : P) :
    WellFounded G.prior ↔ FrameValid (groundAccess G) (loebFormula p) := by
  rw [modalGL_lobAxiom_iff_transitiveConvWF]
  constructor
  · intro hWf
    exact ⟨groundAccess_trans G, hWf.transGen⟩
  · rintro ⟨_, hWfTrans⟩
    exact hWfTrans.mono fun _ _ h => Relation.TransGen.single h

/-- Full Lob schema validity on any well-founded DDF `GroundOrder`. -/
theorem grounding_loebSchema_valid {P Being Power : Type*}
    (G : GroundOrder Being Power) (hWf : WellFounded G.prior) (φ : ModalFormula P) :
    FrameValid (groundAccess G) (loebSchema φ) :=
  frameValid_loebSchema_of_transitiveConvWF (groundAccess G)
    (groundAccess_trans G) hWf.transGen φ

/-- **Ungroundedness iff `□⊥`**: an entity `x` has no prior ground
(`∀ y, ¬ G.prior y x`) if and only if `x` forces `□⊥` in the reversed
transitive grounding frame. (`Aseity G x` additionally requires `G.present x`;
see `aseity_iff_present_and_box_bot`.) -/
theorem ungrounded_iff_box_bot {P Being Power : Type*}
    (G : GroundOrder Being Power) (V : P → Set Being) (x : Being) :
    (∀ y, ¬ G.prior y x) ↔ satisfies (groundAccess G) V x (.box .bot) := by
  constructor
  · intro hNone y hy
    rcases Relation.TransGen.tail'_iff.mp hy with ⟨z, _, hzx⟩
    exact hNone z hzx
  · intro hBox y hyx
    exact hBox y (Relation.TransGen.single hyx)

/-- **Aseity iff present and `□⊥`**: `Aseity G x` holds if and only if `x` is
present and forces `□⊥` in the reversed transitive grounding frame. -/
theorem aseity_iff_present_and_box_bot {P Being Power : Type*}
    (G : GroundOrder Being Power) (V : P → Set Being) (x : Being) :
    Aseity G x ↔ G.present x ∧ satisfies (groundAccess G) V x (.box .bot) :=
  and_congr Iff.rfl (ungrounded_iff_box_bot G V x)

/-- Reversed transitive sustenance accessibility for a DDF `GroundingFrame`. -/
def sustainsAccess {World Entity : Type*} (F : GroundingFrame World Entity)
    (x y : Entity) : Prop :=
  Relation.TransGen F.sustains y x

/-- Exact Grounding-GL and `□⊥` correspondence for `GroundAndContingency.GroundingFrame`. -/
theorem groundingFrame_loeb_and_selfExistent {P World Entity : Type*}
    (F : GroundingFrame World Entity) (p : P) (V : P → Set Entity) (x : Entity) :
    (WellFounded F.sustains ↔ FrameValid (sustainsAccess F) (loebFormula p)) ∧
    (SelfExistentGround F x ↔
      (∀ w, F.existsAt w x) ∧ satisfies (sustainsAccess F) V x (.box .bot)) := by
  constructor
  · rw [modalGL_lobAxiom_iff_transitiveConvWF]
    exact ⟨fun hWf => ⟨fun _ _ _ h1 h2 => Relation.TransGen.trans h2 h1, hWf.transGen⟩,
      fun ⟨_, hWf⟩ => hWf.mono fun _ _ h => Relation.TransGen.single h⟩
  · unfold SelfExistentGround DDF.Reality.GroundAndContingency.DependsOn
    refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => h y (Relation.TransGen.single hy)⟩
    rcases Relation.TransGen.tail'_iff.mp hy with ⟨z, _, hzx⟩
    exact h z hzx

/-! ### Explicit de Jongh-Sambin Fixed Points on Grounding Frames -/

/-- Bottom-up well-founded computation of the unique fixed point of a modalized
grounding formula `φ(p)` starting from the `□⊥` ungrounded layer upward. -/
noncomputable def wfFixedPoint {P W : Type*} [DecidableEq P]
    (R : W → W → Prop) (hWf : WellFounded (fun u w : W => R w u))
    (V : P → Set W) (p : P) (φ : ModalFormula P) : W → Prop :=
  hWf.fix fun w rec =>
    satisfies R (Function.update V p {u | ∃ h : R w u, rec u h}) w φ

/-- Bottom-up well-founded recursion computes a fixed point of any modalized formula
on any transitive converse-well-founded frame. -/
theorem wfFixedPoint_spec {P W : Type*} [DecidableEq P]
    {R : W → W → Prop} (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W => R w u))
    (V : P → Set W) {p : P} {φ : ModalFormula P} (hMod : IsModalizedIn p φ) (w : W) :
    wfFixedPoint R hWf V p φ w ↔
      satisfies R (Function.update V p {u | wfFixedPoint R hWf V p φ u}) w φ := by
  conv_lhs => rw [wfFixedPoint, WellFounded.fix_eq]
  refine satisfies_congr_modalized hTrans V w hMod fun u hwu => ?_
  change (∃ _ : R w u, wfFixedPoint R hWf V p φ u) ↔ wfFixedPoint R hWf V p φ u
  exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hwu, hu⟩⟩

/-- At the `□⊥` ungrounded layer, `wfFixedPoint` evaluates directly without
any self-reference (every `□ψ` holds vacuously). -/
theorem wfFixedPoint_at_box_bot {P W : Type*} [DecidableEq P]
    {R : W → W → Prop} (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W => R w u))
    (V : P → Set W) {p : P} {φ : ModalFormula P} (hMod : IsModalizedIn p φ)
    {w : W} (hBoxBot : satisfies R V w (.box .bot)) :
    wfFixedPoint R hWf V p φ w ↔ satisfies R (Function.update V p ∅) w φ := by
  rw [wfFixedPoint_spec hTrans hWf V hMod w]
  exact satisfies_congr_modalized hTrans V w hMod fun u hwu => (hBoxBot u hwu).elim

/-- Semantic uniqueness of fixed points for modalized formulas on any transitive
converse-well-founded frame. -/
theorem wfFixedPoint_unique {P W : Type*} [DecidableEq P]
    {R : W → W → Prop} (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W => R w u))
    (V : P → Set W) {p : P} {φ : ModalFormula P} (hMod : IsModalizedIn p φ)
    (S : Set W) (hS : ∀ w, w ∈ S ↔ satisfies R (Function.update V p S) w φ) :
    S = {w | wfFixedPoint R hWf V p φ w} := by
  ext w
  refine WellFounded.induction
    (C := fun x => x ∈ S ↔ x ∈ {u | wfFixedPoint R hWf V p φ u}) hWf w fun x ih => ?_
  rw [hS x, Set.mem_ofPred_eq, wfFixedPoint_spec hTrans hWf V hMod x]
  exact satisfies_congr_modalized hTrans V x hMod fun u hxu => ih u hxu

/-! ### Explicit Syntactic Sambin Fixed-Point Formula (Adapted from `TreeFixedPoint.lean`, Apache 2.0) -/

private def optionSubst {P : Type*} (x : ModalFormula P) : Option P → ModalFormula P
  | none => x
  | some q => .var q

private def renameVars {Q P : Type*} (f : Q → P) : ModalFormula Q → ModalFormula P
  | .var q => .var (f q)
  | .bot => .bot
  | .imp α β => .imp (renameVars f α) (renameVars f β)
  | .box α => .box (renameVars f α)

private lemma mem_vars_renameVars {Q P : Type*} [DecidableEq Q] [DecidableEq P]
    {f : Q → P} (hf : Function.Injective f) (φ : ModalFormula Q) (q : Q) :
    f q ∈ vars (renameVars f φ) ↔ q ∈ vars φ := by
  induction φ with
  | var r => simp [renameVars, hf.eq_iff]
  | bot => simp [renameVars]
  | imp α β ihα ihβ => simp [renameVars, ihα, ihβ]
  | box α ih => simp [renameVars, ih]

private lemma mem_vars_substMixed {Q P : Type*} [DecidableEq Q] [DecidableEq P]
    (σ : Q → ModalFormula P) (φ : ModalFormula Q) (r : P) :
    r ∈ vars (substMixed σ φ) ↔ ∃ q ∈ vars φ, r ∈ vars (σ q) := by
  induction φ with
  | var q => simp
  | bot => simp
  | imp α β ihα ihβ =>
    simp only [substMixed_imp, vars_imp, Finset.mem_union, ihα, ihβ]
    constructor
    · rintro (⟨q, hq, hr⟩ | ⟨q, hq, hr⟩) <;> exact ⟨q, by simp [hq], hr⟩
    · rintro ⟨q, hq | hq, hr⟩
      · exact Or.inl ⟨q, hq, hr⟩
      · exact Or.inr ⟨q, hq, hr⟩
  | box α ih => simp [ih]

private def topBoxArgs {P : Type*} [DecidableEq P] (p : P) :
    ModalFormula P → List (ModalFormula P)
  | .var _ | .bot => []
  | .imp α β => topBoxArgs p α ++ topBoxArgs p β
  | .box θ => if p ∈ vars θ then [θ] else []

private lemma topBoxArgs_subset_vars {P : Type*} [DecidableEq P] (p : P)
    {A D : ModalFormula P} (hD : D ∈ topBoxArgs p A) : vars D ⊆ vars A := by
  induction A with
  | var _ | bot => simp [topBoxArgs] at hD
  | imp α β ihα ihβ =>
    simp only [topBoxArgs, List.mem_append] at hD
    rcases hD with h | h
    · exact (ihα h).trans Finset.subset_union_left
    · exact (ihβ h).trans Finset.subset_union_right
  | box η =>
    simp only [topBoxArgs] at hD
    split_ifs at hD with hp
    · simp only [List.mem_singleton] at hD; subst hD; simp
    · simp at hD

private lemma not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil {P : Type*} [DecidableEq P]
    {p : P} {A : ModalFormula P} (hMod : IsModalizedIn p A) (hNil : topBoxArgs p A = []) :
    p ∉ vars A := by
  induction A with
  | var q => exact fun hp => (isModalizedIn_var p q).mp hMod (by simpa using hp)
  | bot => simp
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    simp only [topBoxArgs, List.append_eq_nil_iff] at hNil
    simp [ihα hα hNil.1, ihβ hβ hNil.2]
  | box θ =>
    by_cases hp : p ∈ vars θ <;> simp [topBoxArgs, hp] at hNil ⊢

private def replaceTopBox {P : Type*} [DecidableEq P] (D : ModalFormula P) :
    ModalFormula P → ModalFormula (Option P)
  | .var q => .var (some q)
  | .bot => .bot
  | .imp α β => .imp (replaceTopBox D α) (replaceTopBox D β)
  | .box θ => if θ = D then .var none else .box (renameVars Option.some θ)

private lemma replaceTopBox_isModalizedIn {P : Type*} [DecidableEq P] {p : P}
    {A : ModalFormula P} (D : ModalFormula P) (hMod : IsModalizedIn p A) :
    IsModalizedIn (some p) (replaceTopBox D A) := by
  induction A with
  | var q =>
    have hne := (isModalizedIn_var p q).mp hMod
    simp [replaceTopBox, hne]
  | bot => simp [replaceTopBox]
  | imp α β ihα ihβ =>
    obtain ⟨hα, hβ⟩ := (isModalizedIn_imp p α β).mp hMod
    simp only [replaceTopBox, isModalizedIn_imp]
    exact ⟨ihα hα, ihβ hβ⟩
  | box θ =>
    simp only [replaceTopBox]
    split_ifs <;> simp

private lemma substMixed_optionSubst_renameVars_some {P : Type*} (x θ : ModalFormula P) :
    substMixed (optionSubst x) (renameVars Option.some θ) = θ := by
  induction θ with
  | var _ | bot => simp [renameVars, optionSubst]
  | imp _ _ ih₁ ih₂ => simp [renameVars, ih₁, ih₂]
  | box _ ih => simp [renameVars, ih]

private lemma substMixed_replaceTopBox {P : Type*} [DecidableEq P] (D A : ModalFormula P) :
    substMixed (optionSubst (.box D)) (replaceTopBox D A) = A := by
  induction A with
  | var _ | bot => simp [replaceTopBox, optionSubst]
  | imp α β ihα ihβ => simp [replaceTopBox, ihα, ihβ]
  | box θ =>
    simp only [replaceTopBox]
    split_ifs with h
    · subst h; simp [optionSubst]
    · simp [substMixed_optionSubst_renameVars_some]

private lemma mem_vars_replaceTopBox_some {P : Type*} [DecidableEq P]
    (D A : ModalFormula P) {r : P} (hr : some r ∈ vars (replaceTopBox D A)) :
    r ∈ vars A := by
  induction A with
  | var q => simp [replaceTopBox] at hr; simp [hr]
  | bot => simp [replaceTopBox] at hr
  | imp α β ihα ihβ =>
    simp only [replaceTopBox, vars_imp, Finset.mem_union] at hr ⊢
    exact hr.elim (fun h => Or.inl (ihα h)) (fun h => Or.inr (ihβ h))
  | box θ =>
    simp only [replaceTopBox] at hr
    split_ifs at hr with h
    · simp at hr
    · exact (mem_vars_renameVars (Option.some_injective P) θ r).mp (by simpa using hr)

private lemma length_topBoxArgs_replaceTopBox_le {P : Type*} [DecidableEq P] (p : P)
    (D A : ModalFormula P) :
    (topBoxArgs (some p) (replaceTopBox D A)).length ≤ (topBoxArgs p A).length := by
  induction A with
  | var _ | bot => simp [replaceTopBox, topBoxArgs]
  | imp α β ihα ihβ =>
    simp only [replaceTopBox, topBoxArgs, List.length_append]
    omega
  | box θ =>
    simp only [replaceTopBox]
    by_cases hθ : θ = D
    · simp [hθ, topBoxArgs]
    · simp only [ite_eq_right_iff.mpr (fun h => absurd h hθ), topBoxArgs,
        mem_vars_renameVars (Option.some_injective P)]
      split_ifs <;> simp

private lemma length_topBoxArgs_replaceTopBox_lt {P : Type*} [DecidableEq P] {p : P}
    {A D : ModalFormula P} (hD : D ∈ topBoxArgs p A) :
    (topBoxArgs (some p) (replaceTopBox D A)).length < (topBoxArgs p A).length := by
  induction A with
  | var _ | bot => simp [topBoxArgs] at hD
  | imp α β ihα ihβ =>
    simp only [topBoxArgs, replaceTopBox, List.length_append, List.mem_append] at hD ⊢
    rcases hD with h | h
    · have hlt := ihα h
      have hle := length_topBoxArgs_replaceTopBox_le p D β
      omega
    · have hlt := ihβ h
      have hle := length_topBoxArgs_replaceTopBox_le p D α
      omega
  | box θ =>
    simp only [topBoxArgs] at hD
    split_ifs at hD with hp
    · simp only [List.mem_singleton] at hD; subst hD
      simp [replaceTopBox, topBoxArgs, hp]
    · simp at hD

private def fixedPointAux :
    ℕ → ∀ {P : Type*} [DecidableEq P], P → ModalFormula P → ModalFormula P
  | 0, _, _, _, A => A
  | k + 1, _, _, p, A =>
    match topBoxArgs p A with
    | [] => A
    | D :: _ =>
      let A' := replaceTopBox D A
      let H' := fixedPointAux k (some p) A'
      let B_top := substMixed (optionSubst top) H'
      let G := .box (substMixed (Function.update .var p B_top) D)
      substMixed (optionSubst G) H'

/-- Explicit Sambin fixed-point formula for a modalized formula `A` with respect to `p`. -/
def fixedPointFormula {P : Type*} [DecidableEq P] (p : P) (A : ModalFormula P) :
    ModalFormula P :=
  fixedPointAux (topBoxArgs p A).length p A

private lemma vars_subst_update_subset {P : Type*} [DecidableEq P]
    (p : P) (H A : ModalFormula P) :
    vars (substMixed (Function.update .var p H) A) ⊆ (vars A).erase p ∪ vars H := by
  induction A with
  | var q =>
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq]
  | bot => simp
  | imp α β ihα ihβ =>
    intro r hr
    simp only [substMixed_imp, vars_imp, Finset.mem_union] at hr
    rcases hr with hr | hr
    · have h1 := ihα hr
      simp only [Finset.mem_union, Finset.mem_erase] at h1 ⊢
      rcases h1 with ⟨hne, hmem⟩ | hH
      · exact Or.inl ⟨hne, Finset.mem_union_left _ hmem⟩
      · exact Or.inr hH
    · have h2 := ihβ hr
      simp only [Finset.mem_union, Finset.mem_erase] at h2 ⊢
      rcases h2 with ⟨hne, hmem⟩ | hH
      · exact Or.inl ⟨hne, Finset.mem_union_right _ hmem⟩
      · exact Or.inr hH
  | box α ih => simpa using ih

private lemma vars_substMixed_optionSubst_sub {P : Type*} [DecidableEq P]
    {p : P} {D A Y : ModalFormula P} {H' : ModalFormula (Option P)}
    (hY : vars Y ⊆ (vars A).erase p)
    (hH' : vars H' ⊆ (vars (replaceTopBox D A)).erase (some p)) :
    vars (substMixed (optionSubst Y) H') ⊆ (vars A).erase p := by
  intro r hr
  obtain ⟨q, hqH', hrq⟩ := (mem_vars_substMixed (optionSubst Y) H' r).mp hr
  obtain ⟨hqne, hqMem⟩ := Finset.mem_erase.mp (hH' hqH')
  cases q with
  | none => exact hY (by simpa [optionSubst] using hrq)
  | some r' =>
    have hr'p : r' ≠ p := fun h => hqne (by simp [h])
    simp only [optionSubst, vars_var, Finset.mem_singleton] at hrq
    subst hrq
    exact Finset.mem_erase.mpr ⟨hr'p, mem_vars_replaceTopBox_some D A hqMem⟩

private lemma satisfies_congr_vars {P W : Type*} [DecidableEq P]
    (R : W → W → Prop) {V₁ V₂ : P → Set W} (w : W) (φ : ModalFormula P)
    (hEq : ∀ q ∈ vars φ, V₁ q = V₂ q) :
    satisfies R V₁ w φ ↔ satisfies R V₂ w φ := by
  induction φ generalizing w with
  | var q => simp [hEq q (by simp)]
  | bot => rfl
  | imp α β ihα ihβ =>
    exact imp_congr
      (ihα w fun q hq => hEq q (Finset.mem_union_left _ hq))
      (ihβ w fun q hq => hEq q (Finset.mem_union_right _ hq))
  | box α ih =>
    exact forall₂_congr fun u _ => ih u fun q hq => hEq q hq

private lemma one_box_close_step_semantic {P W : Type*} [DecidableEq P]
    {R : W → W → Prop} (hTrans : ∀ x y z : W, R x y → R y z → R x z)
    (hWf : WellFounded (fun u w : W => R w u))
    (p : P) (D A : ModalFormula P) (A' : ModalFormula (Option P))
    (hA : substMixed (optionSubst (.box D)) A' = A)
    (H' : ModalFormula (Option P))
    (hFP' : ∀ (V' : Option P → Set W) (w : W),
      satisfies R V' w H' ↔
        satisfies R (Function.update V' (some p) {u | satisfies R V' u H'}) w A')
    (V : P → Set W) (w : W) :
    let B : ModalFormula P → ModalFormula P := fun Y => substMixed (optionSubst Y) H'
    let G : ModalFormula P := .box (substMixed (Function.update .var p (B top)) D)
    let F : ModalFormula P := B G
    satisfies R V w F ↔
      satisfies R (Function.update V p {u | satisfies R V u F}) w A := by
  intro B G F
  let G' : ModalFormula P := .box (substMixed (Function.update .var p F) D)
  have hAgree_of_G : ∀ u : W,
      satisfies R V u G → (∀ v, R u v → satisfies R V v G) →
      (satisfies R V u (substMixed (Function.update .var p F) D) ↔
        satisfies R V u (substMixed (Function.update .var p (B top)) D)) := by
    intro u huG hallG
    have hF_eq : ∀ x, (x = u ∨ R u x) → (satisfies R V x F ↔ satisfies R V x (B top)) := by
      intro x hx
      rw [satisfies_substMixed, satisfies_substMixed]
      refine satisfies_congr_future hTrans x H' fun q y hy => ?_
      have hyu : y = u ∨ R u y := by
        rcases hx with rfl | hux
        · exact hy
        · rcases hy with rfl | hxy
          · exact Or.inr hux
          · exact Or.inr (hTrans u x y hux hxy)
      cases q with
      | none =>
        have hyG : satisfies R V y G := hyu.elim (fun h => h ▸ huG) (hallG y)
        simp [optionSubst, hyG]
      | some r => simp [optionSubst]
    rw [satisfies_substMixed, satisfies_substMixed]
    refine satisfies_congr_future hTrans u D fun q x hx => ?_
    by_cases hqp : q = p
    · subst hqp
      simpa [Function.update_self] using hF_eq x hx
    · simp [Function.update_of_ne hqp]
  have hGG' : ∀ x : W, satisfies R V x G → satisfies R V x G' := by
    intro x hxG u hxu
    have huG : satisfies R V u G := fun v huv => hxG v (hTrans x u v hxu huv)
    have hallG : ∀ v, R u v → satisfies R V v G := fun v huv z hvz =>
      hxG z (hTrans x v z (hTrans x u v hxu huv) hvz)
    exact (hAgree_of_G u huG hallG).mpr (hxG u hxu)
  have hG'G : ∀ x : W, satisfies R V x G' → satisfies R V x G := by
    intro x
    refine WellFounded.induction
      (C := fun y => satisfies R V y G' → satisfies R V y G) hWf x fun y ih hyG' u hyu => ?_
    have huG' : satisfies R V u G' := fun v huv => hyG' v (hTrans y u v hyu huv)
    have huG : satisfies R V u G := ih u hyu huG'
    have hallG : ∀ v, R u v → satisfies R V v G := fun v huv =>
      ih v (hTrans y u v hyu huv) (fun z hvz =>
        hyG' z (hTrans y v z (hTrans y u v hyu huv) hvz))
    exact (hAgree_of_G u huG hallG).mp (hyG' u hyu)
  have hG_iff : ∀ x : W, satisfies R V x G ↔ satisfies R V x G' :=
    fun x => ⟨hGG' x, hG'G x⟩
  let V' : Option P → Set W := fun q =>
    match q with
    | none => {u | satisfies R V u G'}
    | some r => V r
  have hF_iff_V' : ∀ x : W, satisfies R V x F ↔ satisfies R V' x H' := by
    intro x
    change satisfies R V x (substMixed (optionSubst G) H') ↔ _
    rw [satisfies_substMixed]
    have hVeq : (fun q => {u | satisfies R V u (optionSubst G q)}) = V' := by
      funext q; cases q with
      | none => ext u; exact hG_iff u
      | some r => rfl
    rw [hVeq]
  rw [hF_iff_V' w, hFP' V' w, ← hA, satisfies_substMixed]
  have hVupd : Function.update V' (some p) {u | satisfies R V' u H'} =
      (fun q => {u | satisfies R (Function.update V p {x | satisfies R V x F}) u
        (optionSubst (.box D) q)}) := by
    funext q
    cases q with
    | none =>
      ext u
      simp only [Function.update_of_ne (Option.some_ne_none p).symm, V',
        Set.mem_ofPred_eq, optionSubst, G', satisfies_box]
      refine forall₂_congr fun v _ => ?_
      rw [satisfies_substMixed]
      have hVsub :
          (fun r => {x | satisfies R V x (Function.update (ModalFormula.var (P := P)) p F r)}) =
          Function.update V p {x | satisfies R V x F} := by
        funext r
        by_cases hrp : r = p
        · subst hrp; simp
        · simp [Function.update_of_ne hrp]
      rw [hVsub]
    | some r =>
      by_cases hrp : r = p
      · subst hrp
        ext u
        simp only [Function.update_self, Set.mem_ofPred_eq, optionSubst, satisfies_var]
        exact (hF_iff_V' u).symm
      · have hne : (some r : Option P) ≠ some p := fun h => hrp (Option.some.inj h)
        ext u
        simp [Function.update_of_ne hne, V', optionSubst, Function.update_of_ne hrp]
  rw [hVupd]

private lemma fixedPointAux_semantic_spec :
    ∀ (k : ℕ) {P : Type*} [DecidableEq P] (p : P) (A : ModalFormula P),
      IsModalizedIn p A → (topBoxArgs p A).length ≤ k →
      p ∉ vars (fixedPointAux k p A) ∧
      vars (fixedPointAux k p A) ⊆ (vars A).erase p ∧
      ∀ {W : Type*} (R : W → W → Prop),
        (∀ x y z : W, R x y → R y z → R x z) →
        WellFounded (fun u w : W => R w u) →
        ∀ (V : P → Set W) (w : W),
          satisfies R V w (fixedPointAux k p A) ↔
            satisfies R (Function.update V p {u | satisfies R V u (fixedPointAux k p A)}) w A
  | 0, _, _, p, A, hMod, hlen => by
    have hNil : topBoxArgs p A = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    have hpNot : p ∉ vars A := not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil hMod hNil
    refine ⟨hpNot, fun r hr => Finset.mem_erase.mpr ⟨fun h => hpNot (h ▸ hr), hr⟩,
      fun R _ _ V w => ?_⟩
    exact satisfies_congr_vars R w A fun q hq => by
      have hqp : q ≠ p := fun h => hpNot (h ▸ hq)
      simp [Function.update_of_ne hqp]
  | k + 1, P, _, p, A, hMod, hlen => by
    dsimp only [fixedPointAux]
    cases hList : topBoxArgs p A with
    | nil =>
      have hpNot : p ∉ vars A := not_mem_vars_of_isModalizedIn_of_topBoxArgs_nil hMod hList
      refine ⟨hpNot, fun r hr => Finset.mem_erase.mpr ⟨fun h => hpNot (h ▸ hr), hr⟩,
        fun R _ _ V w => ?_⟩
      exact satisfies_congr_vars R w A fun q hq => by
        have hqp : q ≠ p := fun h => hpNot (h ▸ hq)
        simp [Function.update_of_ne hqp]
    | cons D Ds =>
      have hD : D ∈ topBoxArgs p A := by simp [hList]
      let A' := replaceTopBox D A
      have hMod' : IsModalizedIn (some p) A' := replaceTopBox_isModalizedIn D hMod
      have hlen' : (topBoxArgs (some p) A').length ≤ k :=
        Nat.lt_succ_iff.mp ((length_topBoxArgs_replaceTopBox_lt hD).trans_le hlen)
      obtain ⟨_, hVars', hFP'⟩ := fixedPointAux_semantic_spec k (some p) A' hMod' hlen'
      let H' := fixedPointAux k (some p) A'
      let B_top := substMixed (optionSubst top) H'
      let G : ModalFormula P := .box (substMixed (Function.update .var p B_top) D)
      let F := substMixed (optionSubst G) H'
      have hBtop_sub : vars B_top ⊆ (vars A).erase p :=
        vars_substMixed_optionSubst_sub (by simp) hVars'
      have hG_sub : vars G ⊆ (vars A).erase p := by
        have hDsub := topBoxArgs_subset_vars p hD
        intro r hr
        rcases Finset.mem_union.mp (vars_subst_update_subset p B_top D (by simpa [G] using hr))
          with hrD | hrB
        · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hrD
          exact Finset.mem_erase.mpr ⟨hne, hDsub hmem⟩
        · exact hBtop_sub hrB
      have hF_sub : vars F ⊆ (vars A).erase p := vars_substMixed_optionSubst_sub hG_sub hVars'
      refine ⟨fun hpF => (Finset.mem_erase.mp (hF_sub hpF)).1 rfl, hF_sub,
        fun R hTrans hWf V w => ?_⟩
      exact one_box_close_step_semantic hTrans hWf p D A A'
        (substMixed_replaceTopBox D A) H' (hFP' R hTrans hWf) V w

/-- **Explicit de Jongh-Sambin Fixed Point Theorem for Metaphysical Grounding (Collision 2)**:
if `G.prior` is well-founded, then for each valuation `V`, every modalized
grounding schema `φ(p)` admits a unique fixed-point proposition, explicitly
synthesized by Sambin's variable-eliminating formula `fixedPointFormula p φ`
and computed bottom-up from the `□⊥` ungrounded layer by `wfFixedPoint`. -/
theorem deJonghSambin_grounding_fixedPoint {P Being Power : Type*} [DecidableEq P]
    (G : GroundOrder Being Power) (hWf : WellFounded G.prior)
    (V : P → Set Being) {p : P} {φ : ModalFormula P} (hMod : IsModalizedIn p φ) :
    let R := groundAccess G
    let F := fixedPointFormula p φ
    p ∉ vars F ∧
    vars F ⊆ (vars φ).erase p ∧
    (∀ w : Being, satisfies R V w F ↔
      satisfies R (Function.update V p {u | satisfies R V u F}) w φ) ∧
    (∀ w : Being, satisfies R V w F ↔ wfFixedPoint R hWf.transGen V p φ w) ∧
    (∀ S : Set Being, (∀ w, w ∈ S ↔ satisfies R (Function.update V p S) w φ) →
      S = {w | satisfies R V w F}) ∧
    (∀ w : Being, (∀ y, ¬ G.prior y w) →
      (satisfies R V w F ↔ satisfies R (Function.update V p ∅) w φ)) := by
  intro R F
  obtain ⟨hNot, hSub, hSem⟩ :=
    fixedPointAux_semantic_spec (topBoxArgs p φ).length p φ hMod (le_refl _)
  have hFP : ∀ w : Being, satisfies R V w F ↔
      satisfies R (Function.update V p {u | satisfies R V u F}) w φ :=
    hSem R (groundAccess_trans G) hWf.transGen V
  have hEqWf : {w | satisfies R V w F} = {w | wfFixedPoint R hWf.transGen V p φ w} :=
    wfFixedPoint_unique (groundAccess_trans G) hWf.transGen V hMod {w | satisfies R V w F} hFP
  have hIffWf : ∀ w, satisfies R V w F ↔ wfFixedPoint R hWf.transGen V p φ w :=
    fun w => Set.ext_iff.mp hEqWf w
  refine ⟨hNot, hSub, hFP, hIffWf, fun S hS => ?_, fun w hUnground => ?_⟩
  · exact (wfFixedPoint_unique (groundAccess_trans G) hWf.transGen V hMod S hS).trans hEqWf.symm
  · rw [hIffWf w]
    exact wfFixedPoint_at_box_bot (groundAccess_trans G) hWf.transGen V hMod
      ((ungrounded_iff_box_bot G V w).mp hUnground)

/-- Concrete grounding witness on DDF's `ClassicalThomisticSimplicity.Models.order`
and `regressiveOrder`:
1. `Models.order (some c)` validates Lob's axiom, while `regressiveOrder`
   refutes Lob's axiom and has no `□⊥` state.
2. Sambin's formula for `□¬p` computes `□¬⊤`, which holds iff `∀ y, ¬ G.prior y x`
   (`□⊥`); Sambin's formula for `¬□p` computes `¬□¬⊤`, which holds iff
   `∃ y, G.prior y x`; Sambin's formula for `□p` computes `□⊤` (valid everywhere).
3. With presence atom `1`, the modalized grounding law `p ↔ present ∧ □¬p`
   has `Aseity G` (`{source}`) as its unique fixed point.
4. The non-modalized schema `¬p` admits no fixed point on `Models.order (some c)`. -/
theorem grounding_gl_concrete_witnesses (c : Bool) :
    let G := DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some c)
    let Vpres : ℕ → Set DDF.Rivals.ClassicalThomisticSimplicity.Models.BeingHere :=
      fun n => if n = 1 then {x | G.present x} else ∅
    FrameValid (groundAccess G) (loebFormula (0 : ℕ)) ∧
    ¬ FrameValid (groundAccess regressiveOrder) (loebFormula (0 : ℕ)) ∧
    (∀ n : ℕ, ¬ satisfies (groundAccess regressiveOrder) (fun _ : ℕ => ∅) n (.box .bot)) ∧
    (∀ x, satisfies (groundAccess G) Vpres x (fixedPointFormula 0 (.box (neg (.var 0)))) ↔
      ∀ y, ¬ G.prior y x) ∧
    (∀ x, satisfies (groundAccess G) Vpres x (fixedPointFormula 0 (neg (.box (.var 0)))) ↔
      ∃ y, G.prior y x) ∧
    (∀ x, satisfies (groundAccess G) Vpres x (fixedPointFormula 0 (.box (.var 0)))) ∧
    (∀ x, satisfies (groundAccess G) Vpres x
      (fixedPointFormula 0 (and (.var 1) (.box (neg (.var 0))))) ↔ Aseity G x) ∧
    (¬ ∃ S : Set DDF.Rivals.ClassicalThomisticSimplicity.Models.BeingHere,
      ∀ w, w ∈ S ↔ satisfies (groundAccess G) (Function.update Vpres 0 S) w (neg (.var 0))) := by
  intro G Vpres
  have hWf : WellFounded G.prior :=
    DDF.Rivals.ClassicalThomisticSimplicity.Models.order_wellFounded (some c)
  have hLoebG : FrameValid (groundAccess G) (loebFormula (0 : ℕ)) :=
    (grounding_loeb_correspondence G (0 : ℕ)).mp hWf
  have hNotLoebReg : ¬ FrameValid (groundAccess regressiveOrder) (loebFormula (0 : ℕ)) := by
    intro hVal
    have hWfReg : WellFounded regressiveOrder.prior :=
      (grounding_loeb_correspondence regressiveOrder (0 : ℕ)).mpr hVal
    exact endless_series_without_aseity.2.2.2 0 (hWfReg.apply 0)
  have hNoBoxBotReg : ∀ n : ℕ,
      ¬ satisfies (groundAccess regressiveOrder) (fun _ : ℕ => ∅) n (.box .bot) := by
    intro n hBox
    exact (ungrounded_iff_box_bot regressiveOrder _ n).mpr hBox (n + 1) (Nat.lt_succ_self n)
  have hCompBoxNeg :
      fixedPointFormula 0 (.box (neg (.var 0))) = .box (neg (top : ModalFormula ℕ)) := by
    simp [fixedPointFormula, topBoxArgs, fixedPointAux, replaceTopBox, substMixed, optionSubst]
  have hCompNegBox :
      fixedPointFormula 0 (neg (.box (.var 0))) = neg (.box (neg (top : ModalFormula ℕ))) := by
    simp [fixedPointFormula, neg, topBoxArgs, fixedPointAux, replaceTopBox, substMixed, optionSubst]
  have hCompBox :
      fixedPointFormula 0 (.box (.var 0)) = .box (top : ModalFormula ℕ) := by
    simp [fixedPointFormula, topBoxArgs, fixedPointAux, replaceTopBox, substMixed, optionSubst]
  have hBoxNegTop_iff : ∀ x,
      satisfies (groundAccess G) Vpres x (.box (neg top)) ↔ ∀ y, ¬ G.prior y x := by
    intro x
    rw [ungrounded_iff_box_bot G Vpres x]
    simp [satisfies_box, satisfies_neg, satisfies_top]
  have hAseityFP : ∀ x,
      satisfies (groundAccess G) Vpres x
        (fixedPointFormula 0 (and (.var 1) (.box (neg (.var 0))))) ↔ Aseity G x := by
    have hMod : IsModalizedIn (0 : ℕ) (and (.var 1) (.box (neg (.var 0)))) := by simp
    have hUniq := (deJonghSambin_grounding_fixedPoint G hWf Vpres hMod).2.2.2.2.1
    have hAseitySol : ∀ w, w ∈ {u | Aseity G u} ↔
        satisfies (groundAccess G) (Function.update Vpres 0 {u | Aseity G u}) w
          (and (.var 1) (.box (neg (.var 0)))) := by
      intro w
      simp only [Set.mem_ofPred_eq, satisfies_and, satisfies_var, satisfies_box, satisfies_neg,
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Function.update_self, Vpres, ↓reduceIte]
      constructor
      · intro hA
        refine ⟨hA.1, fun u hwu _ => ?_⟩
        exact (ungrounded_iff_box_bot G Vpres w).mp hA.2 u hwu
      · rintro ⟨hPres, hBox⟩
        refine ⟨hPres, fun y hyw => ?_⟩
        have hPresentY : G.present y :=
          (DDF.Rivals.ClassicalThomisticSimplicity.Models.order_laws (some c)).sustains hyw hPres
        obtain ⟨g, hAseityG, _, _, hPath⟩ :=
          accessible_reaches_pure_ground
            (DDF.Rivals.ClassicalThomisticSimplicity.Models.order_laws (some c))
            (hWf.apply y) hPresentY
        exact hBox g (Relation.TransGen.tail' hPath hyw) hAseityG
    have hEq := hUniq {u | Aseity G u} hAseitySol
    intro x
    exact (Set.ext_iff.mp hEq x).symm
  refine ⟨hLoebG, hNotLoebReg, hNoBoxBotReg, ?_, ?_, ?_, hAseityFP, ?_⟩
  · intro x; rw [hCompBoxNeg]; exact hBoxNegTop_iff x
  · intro x
    rw [hCompNegBox, satisfies_neg, hBoxNegTop_iff x]
    push Not; rfl
  · intro x; rw [hCompBox]; simp
  · rintro ⟨S, hS⟩
    have h0 := hS .source
    simp only [satisfies_neg, satisfies_var, Function.update_self] at h0
    exact iff_not_self h0

end GroundingAsGL

/-! ## Section 4: Collision 3 (Pointed Bisimulation Curtain Separating `L0`..`L3` from `L4`) -/

section PointedBisimulationCurtain

open ModalFormula

/-- Cross-frame Kripke bisimulation `B : W₁ → W₂ → Prop` between `(W₁, R₁, V₁)`
and `(W₂, R₂, V₂)` (adapted from `Bisimulation.lean`, Apache 2.0). -/
def IsBisimulationBetween {W₁ W₂ P : Type*}
    (R₁ : W₁ → W₁ → Prop) (V₁ : P → Set W₁)
    (R₂ : W₂ → W₂ → Prop) (V₂ : P → Set W₂)
    (B : W₁ → W₂ → Prop) : Prop :=
  ∀ (w₁ : W₁) (w₂ : W₂), B w₁ w₂ →
    (∀ p : P, w₁ ∈ V₁ p ↔ w₂ ∈ V₂ p) ∧
    (∀ w₁' : W₁, R₁ w₁ w₁' → ∃ w₂' : W₂, R₂ w₂ w₂' ∧ B w₁' w₂') ∧
    (∀ w₂' : W₂, R₂ w₂ w₂' → ∃ w₁' : W₁, R₁ w₁ w₁' ∧ B w₁' w₂')

/-- Bisimulation invariance of modal satisfaction across arbitrary Kripke structures
(adapted from `Bisimulation.lean`, Apache 2.0). -/
theorem IsBisimulationBetween.satisfies_iff {W₁ W₂ P : Type*}
    {R₁ : W₁ → W₁ → Prop} {V₁ : P → Set W₁}
    {R₂ : W₂ → W₂ → Prop} {V₂ : P → Set W₂}
    {B : W₁ → W₂ → Prop} (hB : IsBisimulationBetween R₁ V₁ R₂ V₂ B)
    {w₁ : W₁} {w₂ : W₂} (hw : B w₁ w₂) (φ : ModalFormula P) :
    satisfies R₁ V₁ w₁ φ ↔ satisfies R₂ V₂ w₂ φ := by
  induction φ generalizing w₁ w₂ with
  | var p => exact (hB w₁ w₂ hw).1 p
  | bot => exact Iff.rfl
  | imp α β ihα ihβ => exact imp_congr (ihα hw) (ihβ hw)
  | box α ih =>
    constructor
    · intro h w₂' hw₂'
      obtain ⟨w₁', hw₁', hrel⟩ := (hB w₁ w₂ hw).2.2 w₂' hw₂'
      exact (ih hrel).mp (h w₁' hw₁')
    · intro h w₁' hw₁'
      obtain ⟨w₂', hw₂', hrel⟩ := (hB w₁ w₂ hw).2.1 w₁' hw₁'
      exact (ih hrel).mpr (h w₂' hw₂')

/-- Creature-presence atomic valuation induced by a DDF `CreationModel`. -/
def creationVal {W C : Type*} (M : CreationModel W C) (c : C) : Set W :=
  {w | c ∈ M.population w}

/-- Pointed bisimilarity between two DDF `CreationModel`s over the same creature
type `C`, preserving all creature-presence atomic propositions. -/
def CreationPointedBisimilar {W₁ W₂ C : Type*}
    (M₁ : CreationModel W₁ C) (w₁ : W₁)
    (M₂ : CreationModel W₂ C) (w₂ : W₂) : Prop :=
  ∃ B : W₁ → W₂ → Prop,
    IsBisimulationBetween M₁.frame.access (creationVal M₁)
      M₂.frame.access (creationVal M₂) B ∧ B w₁ w₂

private lemma bisim_population_eq {W₁ W₂ C : Type*}
    {M₁ : CreationModel W₁ C} {M₂ : CreationModel W₂ C} {B : W₁ → W₂ → Prop}
    (hB : IsBisimulationBetween M₁.frame.access (creationVal M₁)
      M₂.frame.access (creationVal M₂) B)
    {u₁ : W₁} {u₂ : W₂} (hu : B u₁ u₂) :
    M₁.population u₁ = M₂.population u₂ :=
  Set.ext fun c => (hB u₁ u₂ hu).1 c

/-- **Pointed Bisimulation Preservation of `L0`..`L3` (Collision 3, Part 1)**:
pointed bisimilarity preserving creature-presence atoms preserves every
propositional modal formula over `C`, `NecessaryCreature`, `ContingentCreature`,
and ALL FOUR collapse/non-collapse levels `L0`, `L1`, `L2`, and `L3`. -/
theorem pointedBisimilar_preserves_l0_to_l3 {W₁ W₂ C : Type*}
    {M₁ : CreationModel W₁ C} {w₁ : W₁}
    {M₂ : CreationModel W₂ C} {w₂ : W₂}
    (hBis : CreationPointedBisimilar M₁ w₁ M₂ w₂) :
    (∀ φ : ModalFormula C,
      satisfies M₁.frame.access (creationVal M₁) w₁ φ ↔
        satisfies M₂.frame.access (creationVal M₂) w₂ φ) ∧
    (∀ c : C, M₁.NecessaryCreature w₁ c ↔ M₂.NecessaryCreature w₂ c) ∧
    (∀ c : C, M₁.ContingentCreature w₁ c ↔ M₂.ContingentCreature w₂ c) ∧
    (M₁.L0 w₁ ↔ M₂.L0 w₂) ∧
    (M₁.L1 w₁ ↔ M₂.L1 w₂) ∧
    (M₁.L2 w₁ ↔ M₂.L2 w₂) ∧
    (M₁.L3 w₁ ↔ M₂.L3 w₂) := by
  obtain ⟨B, hB, hw⟩ := hBis
  have hPopW : M₁.population w₁ = M₂.population w₂ := bisim_population_eq hB hw
  have hNec : ∀ c : C, M₁.NecessaryCreature w₁ c ↔ M₂.NecessaryCreature w₂ c := by
    intro c
    constructor
    · rintro ⟨hHere, hAll⟩
      refine ⟨hPopW ▸ hHere, fun v₂ hv₂ => ?_⟩
      obtain ⟨v₁, hv₁, hrel⟩ := (hB w₁ w₂ hw).2.2 v₂ hv₂
      change c ∈ M₂.population v₂
      rw [← bisim_population_eq hB hrel]
      exact hAll v₁ hv₁
    · rintro ⟨hHere, hAll⟩
      refine ⟨hPopW.symm ▸ hHere, fun v₁ hv₁ => ?_⟩
      obtain ⟨v₂, hv₂, hrel⟩ := (hB w₁ w₂ hw).2.1 v₁ hv₁
      change c ∈ M₁.population v₁
      rw [bisim_population_eq hB hrel]
      exact hAll v₂ hv₂
  have hCont : ∀ c : C, M₁.ContingentCreature w₁ c ↔ M₂.ContingentCreature w₂ c := by
    intro c
    constructor
    · rintro ⟨hHere, v₁, hv₁, hAbs⟩
      obtain ⟨v₂, hv₂, hrel⟩ := (hB w₁ w₂ hw).2.1 v₁ hv₁
      refine ⟨hPopW ▸ hHere, v₂, hv₂, ?_⟩
      change c ∉ M₂.population v₂
      rwa [← bisim_population_eq hB hrel]
    · rintro ⟨hHere, v₂, hv₂, hAbs⟩
      obtain ⟨v₁, hv₁, hrel⟩ := (hB w₁ w₂ hw).2.2 v₂ hv₂
      refine ⟨hPopW.symm ▸ hHere, v₁, hv₁, ?_⟩
      change c ∉ M₁.population v₁
      rwa [bisim_population_eq hB hrel]
  have hL0 : M₁.L0 w₁ ↔ M₂.L0 w₂ := by
    constructor
    · rintro ⟨⟨e₁, he₁, hEmpty⟩, u₁, v₁, hu₁, hv₁, hneU, hneV, hDiff⟩
      obtain ⟨e₂, he₂, hre⟩ := (hB w₁ w₂ hw).2.1 e₁ he₁
      obtain ⟨u₂, hu₂, hru⟩ := (hB w₁ w₂ hw).2.1 u₁ hu₁
      obtain ⟨v₂, hv₂, hrv⟩ := (hB w₁ w₂ hw).2.1 v₁ hv₁
      refine ⟨⟨e₂, he₂, (bisim_population_eq hB hre).symm.trans hEmpty⟩,
        u₂, v₂, hu₂, hv₂, (bisim_population_eq hB hru) ▸ hneU,
        (bisim_population_eq hB hrv) ▸ hneV, ?_⟩
      rwa [← bisim_population_eq hB hru, ← bisim_population_eq hB hrv]
    · rintro ⟨⟨e₂, he₂, hEmpty⟩, u₂, v₂, hu₂, hv₂, hneU, hneV, hDiff⟩
      obtain ⟨e₁, he₁, hre⟩ := (hB w₁ w₂ hw).2.2 e₂ he₂
      obtain ⟨u₁, hu₁, hru⟩ := (hB w₁ w₂ hw).2.2 u₂ hu₂
      obtain ⟨v₁, hv₁, hrv⟩ := (hB w₁ w₂ hw).2.2 v₂ hv₂
      refine ⟨⟨e₁, he₁, (bisim_population_eq hB hre).trans hEmpty⟩,
        u₁, v₁, hu₁, hv₁, (bisim_population_eq hB hru).symm ▸ hneU,
        (bisim_population_eq hB hrv).symm ▸ hneV, ?_⟩
      rwa [bisim_population_eq hB hru, bisim_population_eq hB hrv]
  have hL1 : M₁.L1 w₁ ↔ M₂.L1 w₂ :=
    and_congr (exists_congr hNec) (exists_congr hCont)
  have hL2 : M₁.L2 w₁ ↔ M₂.L2 w₂ := by
    constructor
    · intro h v₂ hv₂
      obtain ⟨v₁, hv₁, hrel⟩ := (hB w₁ w₂ hw).2.2 v₂ hv₂
      change (M₂.population v₂).Nonempty
      rw [← bisim_population_eq hB hrel]
      exact h v₁ hv₁
    · intro h v₁ hv₁
      obtain ⟨v₂, hv₂, hrel⟩ := (hB w₁ w₂ hw).2.1 v₁ hv₁
      change (M₁.population v₁).Nonempty
      rw [bisim_population_eq hB hrel]
      exact h v₂ hv₂
  have hL3 : M₁.L3 w₁ ↔ M₂.L3 w₂ := by
    constructor
    · intro h v₂ hv₂
      obtain ⟨v₁, hv₁, hrel⟩ := (hB w₁ w₂ hw).2.2 v₂ hv₂
      exact (bisim_population_eq hB hrel).symm.trans ((h v₁ hv₁).trans hPopW)
    · intro h v₁ hv₁
      obtain ⟨v₂, hv₂, hrel⟩ := (hB w₁ w₂ hw).2.1 v₁ hv₁
      exact (bisim_population_eq hB hrel).trans ((h v₂ hv₂).trans hPopW.symm)
  exact ⟨fun φ => hB.satisfies_iff hw φ, hNec, hCont, hL0, hL1, hL2, hL3⟩

/-- Universal 2-world `CreationModel` on `Fin 2` with constant full creature roster. -/
def fin2ConstModel : CreationModel (Fin 2) Unit where
  frame := KripkeFrame.universal (Fin 2)
  population _ := Set.univ

/-- Universal 1-world `CreationModel` on `Unit` with constant full creature roster. -/
def unitConstModel : CreationModel Unit Unit where
  frame := KripkeFrame.universal Unit
  population _ := Set.univ

/-- **Pointed Bisimulation Curtain Breaks at `L4` (Collision 3, Part 2)**:
the total relation between `fin2ConstModel` (at `0`) and `unitConstModel` (at `()`)
is a pointed bisimulation; both satisfy `L2`, `L3`, and all identical modal
formulas over creature-presence atoms, yet `L4` holds on `unitConstModel` and
strictly fails on `fin2ConstModel`. -/
theorem bisimulation_curtain_breaks_at_l4 :
    CreationPointedBisimilar fin2ConstModel 0 unitConstModel () ∧
    (fin2ConstModel.L3 0 ∧ unitConstModel.L3 ()) ∧
    (fin2ConstModel.L2 0 ∧ unitConstModel.L2 ()) ∧
    (¬ fin2ConstModel.L1 0 ∧ ¬ unitConstModel.L1 ()) ∧
    (¬ fin2ConstModel.L0 0 ∧ ¬ unitConstModel.L0 ()) ∧
    unitConstModel.L4 ∧
    ¬ fin2ConstModel.L4 := by
  have hBis : CreationPointedBisimilar fin2ConstModel 0 unitConstModel () :=
    ⟨fun _ _ => True, fun _ _ _ =>
      ⟨fun _ => Iff.rfl, fun _ _ => ⟨(), trivial, trivial⟩, fun _ _ => ⟨0, trivial, trivial⟩⟩,
      trivial⟩
  have hL3u : unitConstModel.L3 () := fun _ _ => rfl
  have hL2u : unitConstModel.L2 () := fun _ _ => ⟨(), trivial⟩
  have hNotL1u : ¬ unitConstModel.L1 () := unitConstModel.l3_excludes_l1 () hL3u
  have hNotL0u : ¬ unitConstModel.L0 () := fun h => unitConstModel.l0_excludes_l2 () h hL2u
  have hPres := pointedBisimilar_preserves_l0_to_l3 hBis
  have hL4u : unitConstModel.L4 := (KripkeFrame.universal Unit).collapse_of_subsingleton
  have hNotL4f : ¬ fin2ConstModel.L4 := by
    intro h4
    have hbox : (0 : Fin 2) ∈ fin2ConstModel.frame.box {(0 : Fin 2)} :=
      h4 {(0 : Fin 2)} (Set.mem_singleton 0)
    have h1 : (1 : Fin 2) ∈ ({(0 : Fin 2)} : Set (Fin 2)) := hbox 1 trivial
    exact (by decide : (1 : Fin 2) ≠ 0) (Set.mem_singleton_iff.mp h1)
  exact ⟨hBis, ⟨hPres.2.2.2.2.2.2.mpr hL3u, hL3u⟩, ⟨hPres.2.2.2.2.2.1.mpr hL2u, hL2u⟩,
    ⟨fun h => hNotL1u (hPres.2.2.2.2.1.mp h), hNotL1u⟩,
    ⟨fun h => hNotL0u (hPres.2.2.2.1.mp h), hNotL0u⟩, hL4u, hNotL4f⟩

end PointedBisimulationCurtain

/-! ## Section 5: Collision 4 (Goldblatt-Thomason Modal Undefinability of `OrderedAccess`) -/

section GoldblattThomasonOrderedAccess

open ModalFormula

/-- A Kripke bounded morphism (p-morphism) `f : W₁ → W₂` from `(W₁, R₁)` to `(W₂, R₂)`
(adapted from `KripkeGoldblattThomason.lean`, Apache 2.0). -/
def IsBoundedMorphism {W₁ W₂ : Type*}
    (R₁ : W₁ → W₁ → Prop) (R₂ : W₂ → W₂ → Prop) (f : W₁ → W₂) : Prop :=
  (∀ u v : W₁, R₁ u v → R₂ (f u) (f v)) ∧
  (∀ u : W₁, ∀ y : W₂, R₂ (f u) y → ∃ v : W₁, R₁ u v ∧ f v = y)

/-- Pullback valuation invariance along any bounded morphism. -/
theorem IsBoundedMorphism.satisfies_pullback {W₁ W₂ P : Type*}
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop} {f : W₁ → W₂}
    (hf : IsBoundedMorphism R₁ R₂ f) (V₂ : P → Set W₂) (u : W₁) (φ : ModalFormula P) :
    satisfies R₁ (fun p => f ⁻¹' V₂ p) u φ ↔ satisfies R₂ V₂ (f u) φ := by
  induction φ generalizing u with
  | var p => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp α β ihα ihβ => exact imp_congr (ihα u) (ihβ u)
  | box α ih =>
    constructor
    · intro h y hy
      obtain ⟨v, huv, rfl⟩ := hf.2 u y hy
      exact (ih v).mp (h v huv)
    · intro h v huv
      exact (ih v).mpr (h (f v) (hf.1 u v huv))

/-- **Surjective Bounded Morphism Validity Preservation**
(adapted from `KripkeGoldblattThomason.lean`, Apache 2.0): every propositional
modal formula valid on `(W₁, R₁)` remains valid on any surjective bounded-morphic
image `(W₂, R₂)`. -/
theorem surjective_boundedMorphism_preserves_frameValid {W₁ W₂ P : Type*}
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop} {f : W₁ → W₂}
    (hf : IsBoundedMorphism R₁ R₂ f) (hSurj : Function.Surjective f)
    (φ : ModalFormula P) (hValid : FrameValid R₁ φ) :
    FrameValid R₂ φ := by
  intro V₂ y
  obtain ⟨u, rfl⟩ := hSurj y
  exact (hf.satisfies_pullback V₂ u φ).mp (hValid (fun p => f ⁻¹' V₂ p) u)

/-- Frame-level `OrderedAccess` predicate matching DDF's `Model.OrderedAccess`:
reflexive, transitive, and antisymmetric accessibility. -/
def IsOrderedAccessFrame {W : Type*} (F : KripkeFrame W) : Prop :=
  (∀ w, F.access w w) ∧
  (∀ w v z, F.access w v → F.access v z → F.access w z) ∧
  (∀ w v, F.access w v → F.access v w → w = v)

lemma model_orderedAccess_iff_frame {W E : Type*} (M : Model W E) :
    M.OrderedAccess ↔ IsOrderedAccessFrame M.toKripkeFrame := Iff.rfl

/-- The antisymmetric ordered frame `(ℕ, ≤)`. -/
def natLeFrame : KripkeFrame ℕ := ⟨(· ≤ ·)⟩

/-- The non-antisymmetric 2-world universal cluster `(Fin 2, True)`. -/
def fin2UnivFrame : KripkeFrame (Fin 2) := KripkeFrame.universal (Fin 2)

/-- Explicit parity projection `n ↦ n % 2` from `ℕ` onto `Fin 2`. -/
def parityMap (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt n (by decide)⟩

/-- `parityMap : (ℕ, ≤) → (Fin 2, True)` is a surjective bounded morphism. -/
theorem parityMap_surjective_boundedMorphism :
    IsBoundedMorphism natLeFrame.access fin2UnivFrame.access parityMap ∧
    Function.Surjective parityMap := by
  refine ⟨⟨fun _ _ _ => trivial, fun u y _ => ?_⟩, fun y => ?_⟩
  · by_cases h : u % 2 = y.val
    · exact ⟨u, le_refl u, Fin.ext h⟩
    · refine ⟨u + 1, Nat.le_succ u, Fin.ext ?_⟩
      change (u + 1) % 2 = y.val
      have hy : y.val < 2 := y.isLt
      omega
  · refine ⟨y.val, Fin.ext ?_⟩
    change y.val % 2 = y.val
    exact Nat.mod_eq_of_lt y.isLt

/-- DDF `Model` on `(ℕ, ≤)` realizing `OrderedAccess`. -/
def natOrderedModel : Model ℕ Unit :=
  DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse.Witness.pointed
    ⟨natLeFrame, fun _ => Set.univ⟩ 0 () (fun _ => trivial)

/-- DDF `Model` on `(Fin 2, True)` realizing reflexive transitive (`S4`) access
while violating `OrderedAccess` antisymmetry. -/
def fin2ClusterModel : Model (Fin 2) Unit :=
  DDF.FrontierDiscovery.QuantifiedModalOntologyAndHigherOrderCollapse.Witness.pointed
    ⟨fin2UnivFrame, fun _ => Set.univ⟩ 0 () (fun _ => trivial)

/-- **Goldblatt-Thomason Modal Undefinability of `OrderedAccess` Antisymmetry (Collision 4)**:
over ANY propositional variable type `P`:
1. `natOrderedModel` satisfies `OrderedAccess` (`IsOrderedAccessFrame natLeFrame`),
   while `fin2ClusterModel` is reflexive and transitive yet fails antisymmetry.
2. Every propositional modal formula valid on `(ℕ, ≤)` is valid on `fin2UnivFrame`.
3. Neither antisymmetry nor `IsOrderedAccessFrame` (even restricted to reflexive
   transitive `S4` frames, or across DDF `Model`s) is definable by ANY set
   `Δ : Set (ModalFormula P)`. -/
theorem orderedAccess_antisymmetry_modally_undefinable (P : Type*) :
    natOrderedModel.OrderedAccess ∧
    ¬ fin2ClusterModel.OrderedAccess ∧
    (∀ φ : ModalFormula P, FrameValid natLeFrame.access φ → FrameValid fin2UnivFrame.access φ) ∧
    (¬ ∃ Δ : Set (ModalFormula P), ∀ (W : Type) (F : KripkeFrame W),
      (∀ x y, F.access x y → F.access y x → x = y) ↔ ∀ φ ∈ Δ, FrameValid F.access φ) ∧
    (¬ ∃ Δ : Set (ModalFormula P), ∀ (W : Type) (F : KripkeFrame W),
      (∀ w, F.access w w) → (∀ w v z, F.access w v → F.access v z → F.access w z) →
      (IsOrderedAccessFrame F ↔ ∀ φ ∈ Δ, FrameValid F.access φ)) ∧
    (¬ ∃ Δ : Set (ModalFormula P), ∀ (W E : Type) (M : Model W E),
      M.OrderedAccess ↔ ∀ φ ∈ Δ, FrameValid M.toKripkeFrame.access φ) := by
  have hNatOrd : IsOrderedAccessFrame natLeFrame :=
    ⟨fun _ => le_refl _, fun _ _ _ => le_trans, fun _ _ => le_antisymm⟩
  have hFin2NotAnti : ¬ ∀ x y : Fin 2, fin2UnivFrame.access x y → fin2UnivFrame.access y x → x = y :=
    fun h => (by decide : (0 : Fin 2) ≠ 1) (h 0 1 trivial trivial)
  have hFin2NotOrd : ¬ IsOrderedAccessFrame fin2UnivFrame :=
    fun h => hFin2NotAnti h.2.2
  have hPres : ∀ φ : ModalFormula P,
      FrameValid natLeFrame.access φ → FrameValid fin2UnivFrame.access φ :=
    fun φ => surjective_boundedMorphism_preserves_frameValid
      parityMap_surjective_boundedMorphism.1 parityMap_surjective_boundedMorphism.2 φ
  refine ⟨hNatOrd, hFin2NotOrd, hPres, ?_, ?_, ?_⟩
  · rintro ⟨Δ, hΔ⟩
    have hNatΔ : ∀ φ ∈ Δ, FrameValid natLeFrame.access φ :=
      (hΔ ℕ natLeFrame).mp hNatOrd.2.2
    have hFin2Anti := (hΔ (Fin 2) fin2UnivFrame).mpr fun φ hφ => hPres φ (hNatΔ φ hφ)
    exact hFin2NotAnti hFin2Anti
  · rintro ⟨Δ, hΔ⟩
    have hNatΔ : ∀ φ ∈ Δ, FrameValid natLeFrame.access φ :=
      (hΔ ℕ natLeFrame hNatOrd.1 hNatOrd.2.1).mp hNatOrd
    have hFin2Ord :=
      (hΔ (Fin 2) fin2UnivFrame (fun _ => trivial) (fun _ _ _ _ _ => trivial)).mpr
        fun φ hφ => hPres φ (hNatΔ φ hφ)
    exact hFin2NotOrd hFin2Ord
  · rintro ⟨Δ, hΔ⟩
    have hNatΔ : ∀ φ ∈ Δ, FrameValid natOrderedModel.toKripkeFrame.access φ :=
      (hΔ ℕ Unit natOrderedModel).mp hNatOrd
    have hFin2Ord :=
      (hΔ (Fin 2) Unit fin2ClusterModel).mpr fun φ hφ => hPres φ (hNatΔ φ hφ)
    exact hFin2NotOrd hFin2Ord

end GoldblattThomasonOrderedAccess

/-! ## Section 6: Constructive Witnesses, Constraint Transfers, and Master Theorem -/

#ddf_witness not_embeddable_minkowski11_of_crown31_embedding :
    ¬ Nonempty (WiringPoset .cycle ↪o Minkowski11Poset) :=
  not_embeddable_minkowski11_of_crown31_embedding crown31EmbedCycle

#ddf_witness grounding_loebSchema_valid :
    ModalFormula.FrameValid
      (groundAccess (DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some true)))
      (ModalFormula.loebSchema (ModalFormula.var (0 : ℕ))) :=
  grounding_loebSchema_valid
    (DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some true))
    (DDF.Rivals.ClassicalThomisticSimplicity.Models.order_wellFounded (some true))
    (ModalFormula.var (0 : ℕ))

#ddf_witness deJonghSambin_grounding_fixedPoint :
    ∀ w : DDF.Rivals.ClassicalThomisticSimplicity.Models.BeingHere,
      ModalFormula.satisfies
        (groundAccess (DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some true)))
        (fun _ : ℕ => ∅) w
        (fixedPointFormula 0 (.box (ModalFormula.neg (.var 0)))) ↔
      wfFixedPoint
        (groundAccess (DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some true)))
        (DDF.Rivals.ClassicalThomisticSimplicity.Models.order_wellFounded (some true)).transGen
        (fun _ : ℕ => ∅) 0 (.box (ModalFormula.neg (.var 0))) w :=
  (deJonghSambin_grounding_fixedPoint
    (DDF.Rivals.ClassicalThomisticSimplicity.Models.order (some true))
    (DDF.Rivals.ClassicalThomisticSimplicity.Models.order_wellFounded (some true))
    (fun _ : ℕ => ∅) (by simp)).2.2.2.1

#ddf_witness pointedBisimilar_preserves_l0_to_l3 :
    fin2ConstModel.L3 0 ↔ unitConstModel.L3 () :=
  (pointedBisimilar_preserves_l0_to_l3 bisimulation_curtain_breaks_at_l4.1).2.2.2.2.2.2

#ddf_witness surjective_boundedMorphism_preserves_frameValid :
    ModalFormula.FrameValid fin2UnivFrame.access
      (ModalFormula.imp (ModalFormula.box (.var (0 : ℕ))) (.var 0)) :=
  surjective_boundedMorphism_preserves_frameValid
    parityMap_surjective_boundedMorphism.1
    parityMap_surjective_boundedMorphism.2
    (ModalFormula.imp (ModalFormula.box (.var (0 : ℕ))) (.var 0))
    (fun _ w hbox => hbox w (le_refl w))

/-- Six transfer records with verified catalog metadata (unique IDs, length,
and `TransferKind` coverage) for causal dimension, open-middle
connectivity and graph cycle rank, grounding-as-GL, pointed bisimulation, and
modal undefinability of `OrderedAccess` antisymmetry. Descriptive prose fields
in `ConstraintTransfer` are catalog documentation rather than kernel-checked
propositions; the proved theorems live directly in this module and in
`Wave7CausalGroundingGLResults`. -/
def wave7CausalGroundingGLTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W7CGL.ORDERDIM"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``trotterGeneralizedCrown_orderDim_lower_bound).toString
      targetConsequenceName := (``cycle_not_embeddable_in_minkowski11).toString
      kind := .forbids
      eliminates := ["Recovering 1+1D Minkowski embeddability or order dimension 2 vs 3 from chain and interval histograms"]
      pricesOrShapes := "Embedding Trotter's 8-element crown S_3^1 blocks any order-embedding into 1+1D Minkowski spacetime. The crown forces dimension at least 3, and the explicit cycle realizer gives equality."
      leavesOpen := "Higher-dimensional Minkowski embeddability and explicit labeled cover reconstruction."
      regime := "Finite bounded 10-event causal sets matching on chainHistogram and intervalAbundance." }
  , { bridgeId := "XFER.W7CGL.HOMOLOGY"
      sourceNode := .r1_disposition
      targetNode := .r2_causalRole
      sourceLawName := (``mobius_unique).toString
      targetConsequenceName := (``rota_mobius_blind_to_open_middle_homology).toString
      kind := .shapes
      eliminates := ["Detecting open-middle connectivity beta_0 from the global Mobius invariant or interval Mobius abundances"]
      pricesOrShapes := "Both open middles have V = 8, E = 8, and global mu(0,9) = -1 while splitting connected components beta_0 = 2 vs 1 and graph cycle rank E + beta_0 - V = 2 vs 1."
      leavesOpen := "Formal identification of graph cycle rank E + beta_0 - V with simplicial rank H_1 of the excised open-middle order complex."
      regime := "Height-3 bounded finite causal sets with excised bottom and top tips." }
  , { bridgeId := "XFER.W7CGL.GROUNDGL"
      sourceNode := .layer0Ground
      targetNode := .r9_ultimateTelos
      sourceLawName := (``modalGL_lobAxiom_iff_transitiveConvWF).toString
      targetConsequenceName := (``grounding_loeb_correspondence).toString
      kind := .shapes
      eliminates := ["Non-well-founded explanatory regresses under GL-valid transitive grounding frames"]
      pricesOrShapes := "Well-founded grounding prior is equivalent to Lob's axiom on reversed transitive grounding, characterizing ungroundedness iff box-bot and Aseity iff present and box-bot."
      leavesOpen := "Whether multiple aseity roots (present beings forcing box-bot) coexist without a separate uniqueness law."
      regime := "Arbitrary Stratum-1 GroundOrder structures under reversed transitive grounding accessibility." }
  , { bridgeId := "XFER.W7CGL.FIXPOINT"
      sourceNode := .layer0Ground
      targetNode := .r9_ultimateTelos
      sourceLawName := (``deJonghSambin_grounding_fixedPoint).toString
      targetConsequenceName := (``grounding_gl_concrete_witnesses).toString
      kind := .prices
      eliminates := ["Multiple competing fixed points for any modalized self-referential grounding law"]
      pricesOrShapes := "Modalized self-reference has a unique fixed point synthesized by Sambin's explicit formula and determined bottom-up from the box-bot ungrounded layer."
      leavesOpen := "Unmodalized self-referential predicates such as direct negation, which can fail to have any fixed point."
      regime := "Well-founded transitive grounding frames with modalized propositional laws." }
  , { bridgeId := "XFER.W7CGL.BISIM"
      sourceNode := .layer0Ground
      targetNode := .r9_ultimateTelos
      sourceLawName := (``pointedBisimilar_preserves_l0_to_l3).toString
      targetConsequenceName := (``bisimulation_curtain_breaks_at_l4).toString
      kind := .leavesOpen
      eliminates := ["Distinguishing global modal collapse L4 from L3 using pointed bisimulation or propositional modal formulas over creature-presence atoms"]
      pricesOrShapes := "Pointed bisimulation preserves L0, L1, L2, and L3 across frames while leaving L4 open between Unit and Fin 2."
      leavesOpen := "Whether distinct worlds share identical creature rosters behind a constant-population bisimulation."
      regime := "CreationModel frames evaluated over creature-presence atomic propositions." }
  , { bridgeId := "XFER.W7CGL.ANTISYMM"
      sourceNode := .layer0Ground
      targetNode := .r9_ultimateTelos
      sourceLawName := (``surjective_boundedMorphism_preserves_frameValid).toString
      targetConsequenceName := (``orderedAccess_antisymmetry_modally_undefinable).toString
      kind := .forbids
      eliminates := ["Any propositional modal axiomatization of OrderedAccess antisymmetry, even over S4 frames"]
      pricesOrShapes := "The parity map n mod 2 is a surjective bounded morphism from (Nat, <=) onto the 2-world cluster Fin 2, carrying every valid modal formula across the loss of antisymmetry."
      leavesOpen := "First-order or higher-order frame conditions that explicitly name world identity."
      regime := "Propositional unimodal frame validity over arbitrary atom sets." } ]

/-- Catalog metadata verification for the six transfer records in
`wave7CausalGroundingGLTransfers`: unique IDs, `"XFER.W7CGL."` prefix, length
`6`, and `TransferKind` coverage. (Checks catalog metadata only, not descriptive
prose fields.) -/
theorem wave7CausalGroundingGLTransfers_verified :
    (wave7CausalGroundingGLTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave7CausalGroundingGLTransfers.length = 6 ∧
    wave7CausalGroundingGLTransfers.map ConstraintTransfer.bridgeId =
      ["ORDERDIM", "HOMOLOGY", "GROUNDGL", "FIXPOINT", "BISIM", "ANTISYMM"].map
        ("XFER.W7CGL." ++ ·) ∧
    ∀ k : TransferKind, (wave7CausalGroundingGLTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

/-- Bundled monomorphic (`levelParams = []`) summary of all four structural collisions
and the catalog metadata verification for the six transfer records. -/
structure Wave7CausalGroundingGLResults : Prop where
  crownLowerBound : type_of% (@trotterGeneralizedCrown_orderDim_lower_bound)
  squaresDim : type_of% (@squares_orderDim_eq_two)
  squaresMinkowski : type_of% (@squares_embeds_in_minkowski11)
  crown31Dim : type_of% (@crown31_orderDim_eq_three)
  cycleDim : type_of% (@cycle_orderDim_eq_three)
  cycleNoMinkowski : type_of% (@cycle_not_embeddable_in_minkowski11)
  mobiusSum : type_of% (@mobius_interval_sum)
  mobiusUniq : type_of% (@mobius_unique)
  triInvariantBlindness : type_of% (@tri_invariant_causal_set_blindness)
  lobCorrespondence : type_of% (@modalGL_lobAxiom_iff_transitiveConvWF.{0, 0})
  groundingGL : type_of% (@grounding_loeb_correspondence.{0, 0, 0})
  ungroundedBoxBot : type_of% (@ungrounded_iff_box_bot.{0, 0, 0})
  aseityBoxBot : type_of% (@aseity_iff_present_and_box_bot.{0, 0, 0})
  groundingFrameGL : type_of% (@groundingFrame_loeb_and_selfExistent.{0, 0, 0})
  deJonghSambinGrounding : type_of% (@deJonghSambin_grounding_fixedPoint.{0, 0, 0})
  groundingWitnesses : type_of% (@grounding_gl_concrete_witnesses)
  bisimPreservesL0L3 : type_of% (@pointedBisimilar_preserves_l0_to_l3.{0, 0, 0})
  bisimCurtainL4 : type_of% (@bisimulation_curtain_breaks_at_l4)
  boundedMorphismValid : type_of% (@surjective_boundedMorphism_preserves_frameValid.{0, 0, 0})
  parityBoundedMorphism : type_of% (@parityMap_surjective_boundedMorphism)
  orderedAccessUndef : type_of% (@orderedAccess_antisymmetry_modally_undefinable.{0})
  transfersVerified : type_of% (@wave7CausalGroundingGLTransfers_verified)

/-- Monomorphic master theorem (`levelParams = []`) uniting all four structural
collisions and the catalog metadata verification for the six transfer records. -/
theorem wave7_causal_dimension_homology_and_grounding_gl_master :
    Wave7CausalGroundingGLResults where
  crownLowerBound := @trotterGeneralizedCrown_orderDim_lower_bound
  squaresDim := @squares_orderDim_eq_two
  squaresMinkowski := @squares_embeds_in_minkowski11
  crown31Dim := @crown31_orderDim_eq_three
  cycleDim := @cycle_orderDim_eq_three
  cycleNoMinkowski := @cycle_not_embeddable_in_minkowski11
  mobiusSum := @mobius_interval_sum
  mobiusUniq := @mobius_unique
  triInvariantBlindness := @tri_invariant_causal_set_blindness
  lobCorrespondence := @modalGL_lobAxiom_iff_transitiveConvWF.{0, 0}
  groundingGL := @grounding_loeb_correspondence.{0, 0, 0}
  ungroundedBoxBot := @ungrounded_iff_box_bot.{0, 0, 0}
  aseityBoxBot := @aseity_iff_present_and_box_bot.{0, 0, 0}
  groundingFrameGL := @groundingFrame_loeb_and_selfExistent.{0, 0, 0}
  deJonghSambinGrounding := @deJonghSambin_grounding_fixedPoint.{0, 0, 0}
  groundingWitnesses := @grounding_gl_concrete_witnesses
  bisimPreservesL0L3 := @pointedBisimilar_preserves_l0_to_l3.{0, 0, 0}
  bisimCurtainL4 := @bisimulation_curtain_breaks_at_l4
  boundedMorphismValid := @surjective_boundedMorphism_preserves_frameValid.{0, 0, 0}
  parityBoundedMorphism := @parityMap_surjective_boundedMorphism
  orderedAccessUndef := @orderedAccess_antisymmetry_modally_undefinable.{0}
  transfersVerified := @wave7CausalGroundingGLTransfers_verified

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Causal Dimension Homology and Grounding GL"
  master := some ``wave7_causal_dimension_homology_and_grounding_gl_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave7CausalGroundingGLTransfers
  reachabilityMode := .transitiveDdfThmPruned
  bridgeIdPrefix := "XFER.W7CGL."
  -- Standalone pure modal-logic targets (`grounding_loeb_correspondence`, `orderedAccess_antisymmetry_modally_undefinable`) invoke zero imported DDF theorems.
  requireImportedSources := false
  requireLocalTargets := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
