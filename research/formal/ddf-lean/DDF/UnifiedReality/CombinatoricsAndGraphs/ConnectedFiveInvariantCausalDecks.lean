/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Foundations.BudgetedExclusionAndProtection
import DDF.Foundations.ModalAndOntology
import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
import DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
import DDF.Meta.KernelHygieneAndVacuityAudit
import DDF.Reality.TypedBridgeConstitution
import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Connected All-k Five-Invariant Causal-Set Higher-Deck Theorem

Part of the Divine Design Framework in systems theology.

This module establishes linear upper and lower bounds for the minimum bounded causal-set size
realizing simultaneous collisions of all five global invariants (`chainHistogram`,
`intervalAbundance`, `antichainHistogram`, `degreeProfile`, `subposet3Count`) and all directed
induced `j`-decks for `j <= k`, with both interiors connected:

`max 8 (k + 3) <= sInf (CollisionSizes k) <= sInf (ConnectedCollisionSizes k) <= max 8 (2 * k + 2)`

for every `k : ℕ`, together with:
1. The all-`k` missing-path bipartite-complement bounded causal sets `pathPoset k false` (`P_k`)
   and `pathPoset k true` (`Q_k`) on `2 * k + 2` events, with interior Hasse connectedness proved
   uniformly for all `k >= 4`.
2. An explicit first-unoccupied-level gap-swapping bijection certifying `SameDeck` for every
   `j <= k` against the full directed adjacency-matrix deck definition (`OpenCombinatoricsCausalDecksAndKemeny`).
3. Exact closed-form formulas for four global invariant families (`degreeProfile`,
   `intervalAbundance`, `chainHistogram`, `antichainHistogram`, yielding exact agreement of every
   linear Benincasa-Dowker interval action) plus exact equality of all five `subposet3Count` bins
   via the directed `3`-deck, together with the exact `(k + 1)`-card comparability generating
   polynomial separation `F_{Q_k}(X) - F_{P_k}(X) = X^((k - 1)^2 / 4) * (1 - X)^k`, proving
   exact separation `2^(k - 1)` in even-comparability `(k + 1)`-card counts along with
   `¬ SameDeck ... (k + 1)` and `¬ IsoOrDual`.
4. A connected 8-event bounded witness handling `k <= 3`, an inductive bounded-to-interior deck
   subtraction theorem proving the universal lower bound `k + 3 <= n` for every
   `n ∈ CollisionSizes k`, and a pure `Polynomial ℤ` proof that products of Lucas cycle
   independence polynomials uniquely determine the multiset of cycle lengths (explaining why pure
   crown products cannot cancel).
5. Direct-pruned cross-layer transfers (`XFER.W18CCD.*`), universe-monomorphic master theorem,
   non-vacuity witness, and `#ddf_audit_frontier_module` verification.

## For Mathematical & Formal-Methods Researchers
**Standalone Pure-Mathematics Result:** This module proves a sharp all-`k`
reconstruction-obstruction theorem in finite order theory and discrete causal-set
combinatorics: for every `k : ℕ`, the minimum cardinality of a connected-interior
bounded causal set realizing simultaneous collision of all five global invariants
(`chainHistogram`, `intervalAbundance`, `antichainHistogram`, `degreeProfile`,
`subposet3Count`, hence every linear Benincasa-Dowker action) AND all directed
induced `j`-decks for `j <= k` satisfies the exact two-sided linear window
`max 8 (k + 3) <= sInf (CollisionSizes k) <= sInf (ConnectedCollisionSizes k) <= max 8 (2 * k + 2)`.
The upper bound is proved via the missing-path bipartite-complement family
`pathPoset k false` vs. `pathPoset k true` on `2 * k + 2` events, certified by a
first-unoccupied-level gap-swapping bijection for all `j <= k` and separated at
`k + 1` by the exact generating polynomial difference
`F_{Q_k}(X) - F_{P_k}(X) = X^((k - 1)^2 / 4) * (1 - X)^k`; the universal lower
bound `k + 3 <= n` follows from inductive bounded-to-interior deck subtraction,
and a pure `Polynomial ℤ` theorem on Lucas cycle independence polynomials explains
why pure crown products cannot achieve cancellation.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this standalone
combinatorial theorem quantifies a deep epistemic humility law for partial-window
observation: even when two connected historical or causal networks agree on
every global statistical summary AND on every local induced window of size up to
`k`, they can still remain fundamentally non-isomorphic until an observer's
inquiry budget crosses the `k + 1` threshold. Finite observers inspecting only
bounded local slices of a complex order cannot legitimately claim exhaustive
global reconstruction below that threshold.

### Scriptural Resonances
> Note: This module proves a standalone theorem in pure poset combinatorics and
> causal-set reconstruction theory. Scriptural references below identify structural
> and theological resonances with its partial-window observability boundary; Lean
> verifies mathematical consequences of explicit axioms and does not derive
> biblical exegesis from ZFC.

- **1 Corinthians 13:9-12** (*"For we know in part... now we see in a mirror
  dimly"*): Resonates directly with the all-`k` directed-deck indistinguishability
  wall (`SameDeck ... j` for all `j <= k` with `¬ IsoOrDual`), formalizing why
  partial-window observation leaves global structure genuinely underdetermined
  until the full window (`k + 1`) is reached.
- **1 Samuel 8:10-18 & Proverbs 15:22** (*"with many advisers they succeed"*):
  Resonates with the strict-budget exclusion theorem (`XFER.W18CCD.STRICT_EXC`),
  where over-concentrating monitoring budget on one preferred layer starves a
  peer layer below the threshold needed to detect global structural divergence.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

open scoped BigOperators
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Foundations.BudgetedExclusionAndProtection
  (BudgetedEnvelope no_universal_escape strict_exclusion)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ## Part I. All-k Missing-Path Bipartite-Complement Bounded Causal Sets & Connectedness -/

/-- Carrier equivalence identifying `(Fin (k + 1) × Bool)` with `Fin (2 * k + 2)`. -/
def slotEquiv (k : ℕ) : (Fin (k + 1) × Bool) ≃ Fin (2 * k + 2) where
  toFun p := ⟨2 * p.1.val + (if p.2 then 1 else 0), by cases p.2 <;> simp <;> omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := fun ⟨⟨a, ha⟩, b⟩ => by
    cases b
    · apply Prod.ext (Fin.ext (by dsimp; omega)) (by simp)
    · apply Prod.ext (Fin.ext (by dsimp; omega)) (by simp)
  right_inv := fun ⟨i, hi⟩ => by
    ext
    dsimp
    by_cases h : i % 2 = 1 <;> simp [h] <;> omega

/-- Reserved global bottom slot at level `0`: `(0, true)` for `P_k` (`side = false`),
and `(0, false)` for `Q_k` (`side = true`). -/
def botSlot (k : ℕ) (side : Bool) : Fin (k + 1) × Bool :=
  (⟨0, Nat.zero_lt_succ k⟩, !side)

/-- Reserved global top slot at level `k` (`(k, false)` for `k >= 1`, and `(0, side)` for `k = 0`). -/
def topSlot (k : ℕ) (side : Bool) : Fin (k + 1) × Bool :=
  if k = 0 then (⟨0, Nat.zero_lt_succ k⟩, side) else (Fin.last k, false)

private theorem botSlot_ne_topSlot (k : ℕ) (side : Bool) :
    botSlot k side ≠ topSlot k side := by
  unfold botSlot topSlot
  split_ifs with hk
  · intro h
    have hb := congrArg Prod.snd h
    cases side <;> simp at hb
  · intro h
    have hl := congrArg (fun p => p.1.val) h
    simp [Fin.last] at hl
    exact hk hl.symm

/-- Predicate identifying interior slots (neither global bottom nor global top). -/
def IsSlotInterior (k : ℕ) (side : Bool) (v : Fin (k + 1) × Bool) : Prop :=
  v ≠ botSlot k side ∧ v ≠ topSlot k side

private instance isSlotInterior_decidable (k : ℕ) (side : Bool) (v : Fin (k + 1) × Bool) :
    Decidable (IsSlotInterior k side v) :=
  inferInstanceAs (Decidable (v ≠ botSlot k side ∧ v ≠ topSlot k side))

/-- Missing-edge relation in the two-row path forest `H`: consecutive levels in the same row. -/
def pathMissingEdge {k : ℕ} (x y : Fin (k + 1) × Bool) : Prop :=
  x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)

private instance pathMissingEdge_decidable {k : ℕ} : DecidableRel (@pathMissingEdge k) :=
  fun x y => inferInstanceAs (Decidable (x.2 = y.2 ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)))

/-- Strict order on `Fin (k + 1) × Bool` for `P_k` (`side = false`) and `Q_k` (`side = true`):
even interior levels form the lower rank `L`, odd interior levels form the upper rank `U`,
interior cross-rank comparisons hold off the missing-edge path forest `H`, plus global bounds. -/
def pathSlotRel (k : ℕ) (side : Bool) (x y : Fin (k + 1) × Bool) : Prop :=
  (x = botSlot k side ∧ y ≠ botSlot k side) ∨
  (x ≠ topSlot k side ∧ y = topSlot k side) ∨
  (IsSlotInterior k side x ∧ IsSlotInterior k side y ∧
    x.1.val % 2 = 0 ∧ y.1.val % 2 = 1 ∧ ¬ pathMissingEdge x y)

private instance pathSlotRel_decidable (k : ℕ) (side : Bool) : DecidableRel (pathSlotRel k side) :=
  fun x y => by unfold pathSlotRel; infer_instance

private theorem pathSlotRel_irrefl (k : ℕ) (side : Bool) (x : Fin (k + 1) × Bool) :
    ¬ pathSlotRel k side x x := by
  rintro (⟨rfl, hne⟩ | ⟨hne, rfl⟩ | ⟨_, _, he, ho, _⟩)
  · exact hne rfl
  · exact hne rfl
  · omega

private theorem pathSlotRel_not_bot_right (k : ℕ) (side : Bool) (x : Fin (k + 1) × Bool) :
    ¬ pathSlotRel k side x (botSlot k side) := by
  rintro (⟨_, hne⟩ | ⟨_, hbt⟩ | ⟨_, ⟨hnb, _⟩, _⟩)
  · exact hne rfl
  · exact botSlot_ne_topSlot k side hbt
  · exact hnb rfl

private theorem pathSlotRel_not_top_left (k : ℕ) (side : Bool) (y : Fin (k + 1) × Bool) :
    ¬ pathSlotRel k side (topSlot k side) y := by
  rintro (⟨htb, _⟩ | ⟨hne, _⟩ | ⟨⟨_, hnt⟩, _⟩)
  · exact botSlot_ne_topSlot k side htb.symm
  · exact hne rfl
  · exact hnt rfl

private theorem pathSlotRel_trans (k : ℕ) (side : Bool) {x y z : Fin (k + 1) × Bool}
    (hxy : pathSlotRel k side x y) (hyz : pathSlotRel k side y z) :
    pathSlotRel k side x z := by
  rcases hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨hx, _, hxe, hye, _⟩
  · exact Or.inl ⟨rfl, fun h => pathSlotRel_not_bot_right k side y (h ▸ hyz)⟩
  · exact (pathSlotRel_not_top_left k side z hyz).elim
  · rcases hyz with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hye2, _, _⟩
    · subst h1
      simp [botSlot] at hye
    · exact Or.inr (Or.inl ⟨hx.2, rfl⟩)
    · omega

/-- The bounded causal set `P_k` (`side = false`) or `Q_k` (`side = true`) on `Fin (2 * k + 2)`. -/
def pathPoset (k : ℕ) (side : Bool) : BoundedCausalSet (Fin (2 * k + 2)) where
  before i j := pathSlotRel k side ((slotEquiv k).symm i) ((slotEquiv k).symm j)
  irrefl i := pathSlotRel_irrefl k side ((slotEquiv k).symm i)
  trans h1 h2 := pathSlotRel_trans k side h1 h2
  finiteDiamond _ _ := Set.toFinite _
  bot := slotEquiv k (botSlot k side)
  top := slotEquiv k (topSlot k side)
  bot_before i hi := by
    left
    refine ⟨by simp, fun h => hi ?_⟩
    exact (slotEquiv k).symm.injective (by simpa using h)
  before_top i hi := by
    right; left
    refine ⟨fun h => hi ?_, by simp⟩
    exact (slotEquiv k).symm.injective (by simpa using h)

instance pathPoset_decidableRel (k : ℕ) (side : Bool) :
    DecidableRel (pathPoset k side).before :=
  fun i j => pathSlotRel_decidable k side ((slotEquiv k).symm i) ((slotEquiv k).symm j)

/-- Relational isomorphism between `pathSlotRel k side` on `Fin (k + 1) × Bool` and
`(pathPoset k side).before` on `Fin (2 * k + 2)`. -/
private def pathSlotIso (k : ℕ) (side : Bool) :
    pathSlotRel k side ≃r (pathPoset k side).before where
  toEquiv := slotEquiv k
  map_rel_iff' := by
    intro a b
    change pathSlotRel k side ((slotEquiv k).symm (slotEquiv k a))
      ((slotEquiv k).symm (slotEquiv k b)) ↔ pathSlotRel k side a b
    simp

/-- Predicate for interior (non-bottom, non-top) events of a bounded causal set. -/
def IsInterior {α : Type*} (P : BoundedCausalSet α) (x : α) : Prop :=
  x ≠ P.bot ∧ x ≠ P.top

private instance isInterior_decidable {α : Type*} [DecidableEq α] (P : BoundedCausalSet α)
    (x : α) : Decidable (IsInterior P x) :=
  inferInstanceAs (Decidable (x ≠ P.bot ∧ x ≠ P.top))

/-- Symmetric comparability adjacency restricted to interior events. -/
def interiorAdj {α : Type*} (P : BoundedCausalSet α) (x y : α) : Prop :=
  IsInterior P x ∧ IsInterior P y ∧ (P.before x y ∨ P.before y x)

/-- Interior undirected Hasse connectedness: the interior is nonempty, and every pair of
interior vertices is joined by a finite path of interior comparabilities (equivalently,
interior Hasse covers). -/
def InteriorConnected {α : Type*} (P : BoundedCausalSet α) : Prop :=
  (∃ u : α, IsInterior P u) ∧
  ∀ x y : α, IsInterior P x → IsInterior P y → Relation.ReflTransGen (interiorAdj P) x y

/-- Sizes `n` admitting a pair of `n`-event bounded causal sets with connected interiors
matching all five global invariants and all directed induced `<= k`-decks, yet neither
order-isomorphic nor time-dual. -/
def ConnectedCollisionSizes (k : ℕ) : Set ℕ :=
  {n | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    SameFiveInvariants A B ∧
    (∀ i : Fin (k + 1), SameDeck A.before B.before i) ∧
    ¬ IsoOrDual A.before B.before ∧
    InteriorConnected A ∧ InteriorConnected B}

private theorem interiorAdj_symm {α : Type*} (P : BoundedCausalSet α) {x y : α}
    (h : interiorAdj P x y) : interiorAdj P y x :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem reflTransGen_interiorAdj_symm {α : Type*} (P : BoundedCausalSet α) {x y : α}
    (h : Relation.ReflTransGen (interiorAdj P) x y) :
    Relation.ReflTransGen (interiorAdj P) y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact (Relation.ReflTransGen.single (interiorAdj_symm P step)).trans ih

/-- Uniform interior connectedness of `pathPoset k side` for every `k >= 4`:
every interior event reaches the level-0 anchor `(0, side)` in at most three interior edges. -/
theorem pathPoset_interior_connected (k : ℕ) (hk : 4 ≤ k) (side : Bool) :
    InteriorConnected (pathPoset k side) := by
  let e := slotEquiv k
  have hk0 : k ≠ 0 := by omega
  have hisInt : ∀ v : Fin (k + 1) × Bool,
      IsInterior (pathPoset k side) (e v) ↔ IsSlotInterior k side v := by
    intro v
    simp [IsInterior, IsSlotInterior, pathPoset, e]
  have hstep : ∀ u v : Fin (k + 1) × Bool,
      IsSlotInterior k side u → IsSlotInterior k side v →
      (pathSlotRel k side u v ∨ pathSlotRel k side v u) →
      interiorAdj (pathPoset k side) (e u) (e v) := by
    intro u v hu hv hrel
    refine ⟨(hisInt u).mpr hu, (hisInt v).mpr hv, ?_⟩
    simpa [pathPoset, e] using hrel
  let u0 : Fin (k + 1) × Bool := (⟨0, by omega⟩, side)
  let w1 : Fin (k + 1) × Bool := (⟨1, by omega⟩, !side)
  let v2 : Fin (k + 1) × Bool := (⟨2, by omega⟩, !side)
  let w3 : Bool → Fin (k + 1) × Bool := fun b => (⟨3, by omega⟩, b)
  have hu0 : IsSlotInterior k side u0 := by
    refine ⟨?_, ?_⟩
    · intro h; have := congrArg Prod.snd h; cases side <;> simp [u0, botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [u0, topSlot, hk0, Fin.last] at this; omega
  have hw1 : IsSlotInterior k side w1 := by
    refine ⟨?_, ?_⟩
    · intro h; have := congrArg (fun p => p.1.val) h; simp [w1, botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [w1, topSlot, hk0, Fin.last] at this; omega
  have hv2 : IsSlotInterior k side v2 := by
    refine ⟨?_, ?_⟩
    · intro h; have := congrArg (fun p => p.1.val) h; simp [v2, botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [v2, topSlot, hk0, Fin.last] at this; omega
  have hw3 : ∀ b, IsSlotInterior k side (w3 b) := by
    intro b
    refine ⟨?_, ?_⟩
    · intro h; have := congrArg (fun p => p.1.val) h; simp [w3, botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [w3, topSlot, hk0, Fin.last] at this; omega
  have hu0_w1 : pathSlotRel k side u0 w1 := by
    right; right
    refine ⟨hu0, hw1, rfl, rfl, fun h => ?_⟩
    have := h.1
    cases side <;> simp [u0, w1] at this
  have hu0_w3 : ∀ b, pathSlotRel k side u0 (w3 b) := by
    intro b
    right; right
    refine ⟨hu0, hw3 b, rfl, by simp [w3], fun h => ?_⟩
    have := h.2
    simp [u0, w3] at this
  have hv2_w3 : pathSlotRel k side v2 (w3 side) := by
    right; right
    refine ⟨hv2, hw3 side, by simp [v2], by simp [w3], fun h => ?_⟩
    have := h.1
    cases side <;> simp [v2, w3] at this
  have hreach : ∀ v : Fin (k + 1) × Bool, IsSlotInterior k side v →
      Relation.ReflTransGen (interiorAdj (pathPoset k side)) (e u0) (e v) := by
    intro ⟨⟨l, hl⟩, r⟩ hv
    by_cases hpar : l % 2 = 0
    · by_cases hl0 : l = 0
      · have hr : r = side := by
          by_contra hne
          apply hv.1
          apply Prod.ext
          · exact Fin.ext hl0
          · cases side <;> cases r <;> simp [botSlot] at hne ⊢
        have heq : (⟨l, hl⟩, r) = u0 := Prod.ext (Fin.ext hl0) hr
        rw [heq]
      · by_cases hl2 : l = 2
        · have hrel : pathSlotRel k side (⟨l, hl⟩, r) (w3 (!r)) := by
            right; right
            refine ⟨hv, hw3 (!r), hpar, by simp [w3], fun h => ?_⟩
            have := h.1
            cases r <;> simp [w3] at this
          exact (Relation.ReflTransGen.single (hstep u0 (w3 (!r)) hu0 (hw3 (!r)) (Or.inl (hu0_w3 (!r))))).tail
            (hstep (w3 (!r)) (⟨l, hl⟩, r) (hw3 (!r)) hv (Or.inr hrel))
        · have hge4 : 4 ≤ l := by omega
          have hrel : pathSlotRel k side (⟨l, hl⟩, r) w1 := by
            right; right
            refine ⟨hv, hw1, hpar, rfl, fun h => ?_⟩
            have := h.2
            simp [w1] at this
            omega
          exact (Relation.ReflTransGen.single (hstep u0 w1 hu0 hw1 (Or.inl hu0_w1))).tail
            (hstep w1 (⟨l, hl⟩, r) hw1 hv (Or.inr hrel))
    · have hodd : l % 2 = 1 := by omega
      by_cases hspec : l = 1 ∧ r = side
      · have hrel : pathSlotRel k side v2 (⟨l, hl⟩, r) := by
          right; right
          refine ⟨hv2, hv, by simp [v2], hodd, fun h => ?_⟩
          have := h.1
          rw [hspec.2] at this
          cases side <;> simp [v2] at this
        have p1 := Relation.ReflTransGen.single (hstep u0 (w3 side) hu0 (hw3 side) (Or.inl (hu0_w3 side)))
        have p2 := p1.tail (hstep (w3 side) v2 (hw3 side) hv2 (Or.inr hv2_w3))
        exact p2.tail (hstep v2 (⟨l, hl⟩, r) hv2 hv (Or.inl hrel))
      · have hrel : pathSlotRel k side u0 (⟨l, hl⟩, r) := by
          right; right
          refine ⟨hu0, hv, rfl, hodd, fun h => hspec ?_⟩
          have h1 := h.1
          have h2 := h.2
          simp [u0] at h1 h2
          exact ⟨by omega, h1.symm⟩
        exact Relation.ReflTransGen.single (hstep u0 (⟨l, hl⟩, r) hu0 hv (Or.inl hrel))
  refine ⟨⟨e u0, (hisInt u0).mpr hu0⟩, fun x y hx hy => ?_⟩
  obtain ⟨vx, rfl⟩ := e.surjective x
  obtain ⟨vy, rfl⟩ := e.surjective y
  exact (reflTransGen_interiorAdj_symm _ (hreach vx ((hisInt vx).mp hx))).trans
    (hreach vy ((hisInt vy).mp hy))

/-! ## Part II. Explicit Gap-Swapping Bijection for All Directed j-Decks (j <= k) -/

/-- Involutive row swap at level `0` and all levels strictly below `g`. -/
def swapBelow (k g : ℕ) (v : Fin (k + 1) × Bool) : Fin (k + 1) × Bool :=
  (v.1, if v.1.val < g ∨ v.1.val = 0 then !v.2 else v.2)

private theorem swapBelow_involutive (k g : ℕ) (v : Fin (k + 1) × Bool) :
    swapBelow k g (swapBelow k g v) = v := by
  rcases v with ⟨l, r⟩
  unfold swapBelow
  dsimp
  split_ifs <;> simp

private def swapBelowEquiv (k g : ℕ) : (Fin (k + 1) × Bool) ≃ (Fin (k + 1) × Bool) where
  toFun := swapBelow k g
  invFun := swapBelow k g
  left_inv := swapBelow_involutive k g
  right_inv := swapBelow_involutive k g

private theorem swapBelow_botSlot (k g : ℕ) (side : Bool) :
    swapBelow k g (botSlot k side) = botSlot k (!side) := by
  simp [swapBelow, botSlot]

private theorem swapBelow_topSlot (k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ k) (side : Bool) :
    swapBelow k g (topSlot k side) = topSlot k (!side) := by
  have hk0 : k ≠ 0 := by omega
  simp [swapBelow, topSlot, hk0, Fin.last, hg]

private theorem swapBelow_isSlotInterior (k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ k) (side : Bool)
    (v : Fin (k + 1) × Bool) :
    IsSlotInterior k (!side) (swapBelow k g v) ↔ IsSlotInterior k side v := by
  unfold IsSlotInterior
  rw [← swapBelow_botSlot k g side, ← swapBelow_topSlot k g hk hg side]
  exact and_congr (swapBelowEquiv k g).injective.ne_iff (swapBelowEquiv k g).injective.ne_iff

/-- Levels occupied by interior vertices of a slot subset `T`. -/
def occupiedLevels (k : ℕ) (side : Bool) (T : Finset (Fin (k + 1) × Bool)) : Finset (Fin (k + 1)) :=
  (T.filter fun v => IsSlotInterior k side v).image Prod.fst

private theorem swapBelow_occupiedLevels (k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ k) (side : Bool)
    (T : Finset (Fin (k + 1) × Bool)) :
    occupiedLevels k (!side) (T.image (swapBelow k g)) = occupiedLevels k side T := by
  ext l
  simp only [occupiedLevels, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨⟨v, hv, rfl⟩, hint⟩, rfl⟩
    exact ⟨v, ⟨hv, (swapBelow_isSlotInterior k g hk hg side v).mp hint⟩, rfl⟩
  · rintro ⟨v, ⟨hv, hint⟩, rfl⟩
    exact ⟨swapBelow k g v,
      ⟨⟨v, hv, rfl⟩, (swapBelow_isSlotInterior k g hk hg side v).mpr hint⟩, rfl⟩

/-- First unoccupied interior level of `T`, or `0` when all `k + 1` levels are occupied. -/
def firstGap (k : ℕ) (side : Bool) (T : Finset (Fin (k + 1) × Bool)) : Fin (k + 1) :=
  let miss := (Finset.univ : Finset (Fin (k + 1))) \ occupiedLevels k side T
  if h : miss.Nonempty then miss.min' h else ⟨0, Nat.zero_lt_succ k⟩

private theorem firstGap_not_mem (k : ℕ) (side : Bool) (T : Finset (Fin (k + 1) × Bool))
    (hmiss : (occupiedLevels k side T).card < k + 1) :
    firstGap k side T ∉ occupiedLevels k side T := by
  have hne : ((Finset.univ : Finset (Fin (k + 1))) \ occupiedLevels k side T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ occupiedLevels k side T :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcard := Finset.card_le_card hsub
    simp at hcard
    omega
  unfold firstGap
  simp only [hne, ↓reduceDIte]
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2

private theorem swapBelow_firstGap (k g : ℕ) (hk : 1 ≤ k) (hg : g ≤ k) (side : Bool)
    (T : Finset (Fin (k + 1) × Bool)) :
    firstGap k (!side) (T.image (swapBelow k g)) = firstGap k side T := by
  simp only [firstGap, swapBelow_occupiedLevels k g hk hg side T]

private theorem swapBelow_preserves_pathSlotRel (k : ℕ) (hk : 1 ≤ k) (side : Bool)
    (g : Fin (k + 1)) (x y : Fin (k + 1) × Bool)
    (hx : IsSlotInterior k side x → x.1 ≠ g)
    (hy : IsSlotInterior k side y → y.1 ≠ g) :
    pathSlotRel k (!side) (swapBelow k g.val x) (swapBelow k g.val y) ↔
      pathSlotRel k side x y := by
  have hg : g.val ≤ k := Nat.lt_succ_iff.mp g.isLt
  have hbot := swapBelow_botSlot k g.val side
  have htop := swapBelow_topSlot k g.val hk hg side
  have hinj := (swapBelowEquiv k g.val).injective
  have hint_x := swapBelow_isSlotInterior k g.val hk hg side x
  have hint_y := swapBelow_isSlotInterior k g.val hk hg side y
  have hmiss : IsSlotInterior k side x → IsSlotInterior k side y →
      (pathMissingEdge (swapBelow k g.val x) (swapBelow k g.val y) ↔ pathMissingEdge x y) := by
    intro hix hiy
    have hxg : x.1.val ≠ g.val := fun h => hx hix (Fin.ext h)
    have hyg : y.1.val ≠ g.val := fun h => hy hiy (Fin.ext h)
    unfold pathMissingEdge swapBelow
    dsimp
    refine ⟨fun ⟨hrow, hadj⟩ => ⟨?_, hadj⟩, fun ⟨hrow, hadj⟩ => ⟨?_, hadj⟩⟩
    · by_cases hgx : x.1.val < g.val ∨ x.1.val = 0
      · have hgy : y.1.val < g.val ∨ y.1.val = 0 := by omega
        simp only [hgx, hgy, ↓reduceIte, Bool.not_inj_iff] at hrow
        exact hrow
      · have hgy : ¬ (y.1.val < g.val ∨ y.1.val = 0) := by omega
        simp only [hgx, hgy, ↓reduceIte] at hrow
        exact hrow
    · by_cases hgx : x.1.val < g.val ∨ x.1.val = 0
      · have hgy : y.1.val < g.val ∨ y.1.val = 0 := by omega
        simp only [hgx, hgy, ↓reduceIte, hrow]
      · have hgy : ¬ (y.1.val < g.val ∨ y.1.val = 0) := by omega
        simp only [hgx, hgy, ↓reduceIte, hrow]
  unfold pathSlotRel
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [← hbot]; exact and_congr hinj.eq_iff hinj.ne_iff
  · rw [← htop]; exact and_congr hinj.ne_iff hinj.eq_iff
  · constructor
    · rintro ⟨hix', hiy', hxe, hye, hnm⟩
      have hix := hint_x.mp hix'
      have hiy := hint_y.mp hiy'
      exact ⟨hix, hiy, hxe, hye, fun hm => hnm ((hmiss hix hiy).mpr hm)⟩
    · rintro ⟨hix, hiy, hxe, hye, hnm⟩
      exact ⟨hint_x.mpr hix, hint_y.mpr hiy, hxe, hye, fun hm => hnm ((hmiss hix hiy).mp hm)⟩

/-! ### General card-bijection to `SameDeck` bridge -/

private theorem pairwise_lt_sublist {α : Type*} [LinearOrder α] :
    ∀ {L l : List α}, L.Pairwise (· < ·) → l.Pairwise (· < ·) →
      (∀ x ∈ l, x ∈ L) → l.Sublist L
  | _, [], _, _, _ => List.nil_sublist _
  | [], _ :: _, _, _, hsub => False.elim (List.not_mem_nil (hsub _ List.mem_cons_self))
  | a :: as, b :: bs, hL, hl, hsub => by
    have hL' := List.pairwise_cons.mp hL
    have hl' := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp (hsub b List.mem_cons_self) with rfl | hbas
    · refine List.Sublist.cons_cons b (pairwise_lt_sublist hL'.2 hl'.2 ?_)
      intro x hx
      have hxb : b < x := hl'.1 x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx)) with rfl | hxas
      · exact False.elim (lt_irrefl x hxb)
      · exact hxas
    · refine List.Sublist.cons a (pairwise_lt_sublist hL'.2 hl ?_)
      intro x hx
      have hab : a < b := hL'.1 b hbas
      rcases List.mem_cons.mp (hsub x hx) with hxa | hxas
      · subst hxa
        rcases List.mem_cons.mp hx with rfl | hxbs
        · exact False.elim (lt_irrefl x hab)
        · exact False.elim (lt_asymm hab (hl'.1 x hxbs))
      · exact hxas

private theorem mem_eventCards_iff {n j : ℕ} (l : List (Fin n)) :
    l ∈ eventCards n j ↔ l.Pairwise (· < ·) ∧ l.length = j := by
  unfold eventCards
  rw [List.mem_sublistsLen]
  constructor
  · rintro ⟨hsub, hlen⟩
    exact ⟨(List.pairwise_lt_finRange n).sublist hsub, hlen⟩
  · rintro ⟨hpw, hlen⟩
    exact ⟨pairwise_lt_sublist (List.pairwise_lt_finRange n) hpw (fun x _ => List.mem_finRange x), hlen⟩

private theorem eventCards_nodup (n j : ℕ) : (eventCards n j).Nodup :=
  List.nodup_sublistsLen j (List.nodup_finRange n)

private theorem toFinset_sort_eq_of_mem_eventCards {n j : ℕ} {l : List (Fin n)}
    (hl : l ∈ eventCards n j) :
    l.toFinset.sort (· ≤ ·) = l := by
  have hpw := ((mem_eventCards_iff l).mp hl).1
  have hnd : l.Nodup := hpw.imp ne_of_lt
  have hperm : (l.toFinset.sort (· ≤ ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
    intro x
    simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) (hpw.imp le_of_lt)

private theorem sort_mem_eventCards {n j : ℕ} (S : Finset (Fin n)) (hS : S.card = j) :
    S.sort (· ≤ ·) ∈ eventCards n j := by
  rw [mem_eventCards_iff]
  refine ⟨?_, by rw [Finset.length_sort, hS]⟩
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := S.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

/-- General bridge: mutually inverse card maps `Φ, Ψ` on `j`-element subsets accompanied by
order-preserving vertex bijections `φ S : Fin n ≃ Fin n` (mapping `S` onto `Φ S`) certify
the exact `SameDeck r s j` relation. -/
private theorem sameDeck_of_card_bijection {n j : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (Φ Ψ : Finset (Fin n) → Finset (Fin n))
    (φ : Finset (Fin n) → Fin n ≃ Fin n)
    (hΦ_eq : ∀ S, S.card = j → Φ S = S.image (φ S))
    (hΨ_card : ∀ T, T.card = j → (Ψ T).card = j)
    (hΨΦ : ∀ S, S.card = j → Ψ (Φ S) = S)
    (hΦΨ : ∀ T, T.card = j → Φ (Ψ T) = T)
    (hrel : ∀ S, S.card = j → ∀ x ∈ S, ∀ y ∈ S, s (φ S x) (φ S y) ↔ r x y) :
    SameDeck r s j := by
  let ΦL : List (Fin n) → List (Fin n) := fun l => (Φ l.toFinset).sort (· ≤ ·)
  let ΨL : List (Fin n) → List (Fin n) := fun l => (Ψ l.toFinset).sort (· ≤ ·)
  have hΦ_card : ∀ S, S.card = j → (Φ S).card = j := by
    intro S hS
    rw [hΦ_eq S hS, Finset.card_image_of_injective _ (φ S).injective, hS]
  have hcard_l : ∀ l ∈ eventCards n j, l.toFinset.card = j := by
    intro l hl
    have ⟨hpw, hlen⟩ := (mem_eventCards_iff l).mp hl
    rw [List.toFinset_card_of_nodup (hpw.imp ne_of_lt), hlen]
  have hΦL_mem : ∀ l ∈ eventCards n j, ΦL l ∈ eventCards n j := by
    intro l hl
    exact sort_mem_eventCards _ (hΦ_card _ (hcard_l l hl))
  have hΨL_mem : ∀ l ∈ eventCards n j, ΨL l ∈ eventCards n j := by
    intro l hl
    exact sort_mem_eventCards _ (hΨ_card _ (hcard_l l hl))
  have hΨΦL : ∀ l ∈ eventCards n j, ΨL (ΦL l) = l := by
    intro l hl
    dsimp [ΨL, ΦL]
    rw [Finset.sort_toFinset, hΨΦ _ (hcard_l l hl)]
    exact toFinset_sort_eq_of_mem_eventCards hl
  have hΦΨL : ∀ l ∈ eventCards n j, ΦL (ΨL l) = l := by
    intro l hl
    dsimp [ΨL, ΦL]
    rw [Finset.sort_toFinset, hΦΨ _ (hcard_l l hl)]
    exact toFinset_sort_eq_of_mem_eventCards hl
  let g : List (Fin n) → List (Fin n) := fun l' =>
    if l' ∈ eventCards n j then (ΨL l').map (φ (ΨL l').toFinset) else l'
  refine ⟨id, g, fun _ => .refl _, ?_, ?_⟩
  · intro l'
    dsimp [g]
    split_ifs with hl'
    · have hl := hΨL_mem l' hl'
      have hnd_l : (ΨL l').Nodup := (((mem_eventCards_iff _).mp hl).1).imp ne_of_lt
      have hnd_map : ((ΨL l').map (φ (ΨL l').toFinset)).Nodup :=
        hnd_l.map (φ (ΨL l').toFinset).injective
      have hnd_l' : l'.Nodup := (((mem_eventCards_iff _).mp hl').1).imp ne_of_lt
      refine (List.perm_ext_iff_of_nodup hnd_map hnd_l').mpr fun y => ?_
      have heq_set : (ΨL l').toFinset.image (φ (ΨL l').toFinset) = l'.toFinset := by
        rw [← hΦ_eq _ (hcard_l _ hl)]
        have h1 : ΦL (ΨL l') = l' := hΦΨL l' hl'
        have h2 := congrArg List.toFinset h1
        simpa [ΦL, Finset.sort_toFinset] using h2
      rw [← List.mem_toFinset (l := l'), ← heq_set]
      simp
    · exact .refl _
  · have hperm_cards : ((eventCards n j).map ΦL).Perm (eventCards n j) := by
      have hnd_orig := eventCards_nodup n j
      have hnd_map : ((eventCards n j).map ΦL).Nodup := by
        rw [List.nodup_map_iff_inj_on hnd_orig]
        intro a ha b hb hab
        rw [← hΨΦL a ha, ← hΨΦL b hb, hab]
      refine (List.perm_ext_iff_of_nodup hnd_map hnd_orig).mpr fun l' => ?_
      simp only [List.mem_map]
      constructor
      · rintro ⟨l, hl, rfl⟩
        exact hΦL_mem l hl
      · intro hl'
        exact ⟨ΨL l', hΨL_mem l' hl', hΦΨL l' hl'⟩
    have hmap := hperm_cards.map (fun l' => cardMatrix s (g l'))
    rw [List.map_map] at hmap
    have heq_lhs : (eventCards n j).map (fun l => cardMatrix r l) =
        (eventCards n j).map ((fun l' => cardMatrix s (g l')) ∘ ΦL) := by
      apply List.map_congr_left
      intro l hl
      have hΦl := hΦL_mem l hl
      dsimp only [Function.comp_apply, g]
      rw [ite_eq_left_iff.mpr (fun h => (h hΦl).elim), hΨΦL l hl]
      unfold cardMatrix
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      dsimp only [Function.comp_apply]
      rw [List.map_map]
      apply List.map_congr_left
      intro y hy
      dsimp only [Function.comp_apply]
      exact (decide_eq_decide.mpr (hrel l.toFinset (hcard_l l hl) x
        (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy))).symm
    simpa only [id_eq] using heq_lhs.symm ▸ hmap

/-- Gap-swapping bijection on `Fin (2 * k + 2)` cards for `k >= 1`, transforming a `side`-card
that misses at least one interior level into a `!side`-card with identical induced order. -/
def gapSwapCard (k : ℕ) (side : Bool) (S : Finset (Fin (2 * k + 2))) : Finset (Fin (2 * k + 2)) :=
  let T := S.image (slotEquiv k).symm
  let g := firstGap k side T
  (T.image (swapBelow k g.val)).image (slotEquiv k)

private def gapSwapVert (k : ℕ) (side : Bool) (S : Finset (Fin (2 * k + 2))) :
    Fin (2 * k + 2) ≃ Fin (2 * k + 2) :=
  let T := S.image (slotEquiv k).symm
  let g := firstGap k side T
  (slotEquiv k).symm.trans ((swapBelowEquiv k g.val).trans (slotEquiv k))

private theorem gapSwapCard_eq_image (k : ℕ) (side : Bool) (S : Finset (Fin (2 * k + 2))) :
    gapSwapCard k side S = S.image (gapSwapVert k side S) := by
  ext y
  simp [gapSwapCard, gapSwapVert, swapBelowEquiv]

private theorem gapSwapCard_involutive (k : ℕ) (hk : 1 ≤ k) (side : Bool)
    (S : Finset (Fin (2 * k + 2))) :
    gapSwapCard k (!side) (gapSwapCard k side S) = S := by
  let T := S.image (slotEquiv k).symm
  let g := firstGap k side T
  have hg : g.val ≤ k := Nat.lt_succ_iff.mp g.isLt
  have hT' : (gapSwapCard k side S).image (slotEquiv k).symm = T.image (swapBelow k g.val) := by
    ext v
    simp [gapSwapCard, T, g]
  have hgap : firstGap k (!side) ((gapSwapCard k side S).image (slotEquiv k).symm) = g := by
    rw [hT']
    exact swapBelow_firstGap k g.val hk hg side T
  change (((gapSwapCard k side S).image (slotEquiv k).symm).image
    (swapBelow k (firstGap k (!side) ((gapSwapCard k side S).image (slotEquiv k).symm)).val)).image
    (slotEquiv k) = S
  rw [hgap, hT']
  ext x
  simp only [Finset.mem_image, T]
  constructor
  · rintro ⟨w, ⟨v, ⟨u, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simpa [swapBelow_involutive] using hz
  · intro hx
    refine ⟨(slotEquiv k).symm x, ⟨swapBelow k g.val ((slotEquiv k).symm x),
      ⟨(slotEquiv k).symm x, ⟨x, hx, rfl⟩, rfl⟩, swapBelow_involutive k g.val _⟩, by simp⟩

private theorem gapSwapVert_preserves_rel (k : ℕ) (hk : 1 ≤ k) (side : Bool)
    (S : Finset (Fin (2 * k + 2)))
    (hmiss : (occupiedLevels k side (S.image (slotEquiv k).symm)).card < k + 1)
    {x y : Fin (2 * k + 2)} (hx : x ∈ S) (hy : y ∈ S) :
    (pathPoset k (!side)).before (gapSwapVert k side S x) (gapSwapVert k side S y) ↔
      (pathPoset k side).before x y := by
  let T := S.image (slotEquiv k).symm
  let g := firstGap k side T
  have hgn : g ∉ occupiedLevels k side T := firstGap_not_mem k side T hmiss
  have hnot_x : IsSlotInterior k side ((slotEquiv k).symm x) →
      ((slotEquiv k).symm x).1 ≠ g := by
    intro hint heq
    apply hgn
    rw [← heq]
    exact Finset.mem_image.mpr ⟨(slotEquiv k).symm x,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hint⟩, rfl⟩
  have hnot_y : IsSlotInterior k side ((slotEquiv k).symm y) →
      ((slotEquiv k).symm y).1 ≠ g := by
    intro hint heq
    apply hgn
    rw [← heq]
    exact Finset.mem_image.mpr ⟨(slotEquiv k).symm y,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, hint⟩, rfl⟩
  change pathSlotRel k (!side) ((slotEquiv k).symm (slotEquiv k (swapBelow k g.val ((slotEquiv k).symm x))))
    ((slotEquiv k).symm (slotEquiv k (swapBelow k g.val ((slotEquiv k).symm y)))) ↔
    pathSlotRel k side ((slotEquiv k).symm x) ((slotEquiv k).symm y)
  simp only [Equiv.symm_apply_apply]
  exact swapBelow_preserves_pathSlotRel k hk side g _ _ hnot_x hnot_y

/-- Exact all-`k` directed induced `j`-deck agreement for every `j <= k`:
`P_k` and `Q_k` have identical directed `j`-decks for every `k : ℕ` and `j <= k`. -/
theorem bounded_path_decks (k j : ℕ) (hj : j ≤ k) :
    SameDeck (pathPoset k false).before (pathPoset k true).before j := by
  by_cases hk0 : k = 0
  · subst hk0
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨id, id, fun _ => .refl _, fun _ => .refl _, by
      have : eventCards 2 0 = [[]] := by decide +kernel
      simp [this, cardMatrix]⟩
  · have hk : 1 ≤ k := by omega
    refine sameDeck_of_card_bijection (pathPoset k false).before (pathPoset k true).before
      (gapSwapCard k false) (gapSwapCard k true) (gapSwapVert k false)
      (fun S _ => gapSwapCard_eq_image k false S)
      (fun T hT => by
        rw [gapSwapCard_eq_image, Finset.card_image_of_injective _ (gapSwapVert k true T).injective, hT])
      (fun S _ => gapSwapCard_involutive k hk false S)
      (fun T _ => gapSwapCard_involutive k hk true T)
      (fun S hS x hx y hy => ?_)
    have hmiss : (occupiedLevels k false (S.image (slotEquiv k).symm)).card < k + 1 := by
      have h1 : (occupiedLevels k false (S.image (slotEquiv k).symm)).card ≤
          ((S.image (slotEquiv k).symm).filter fun v => IsSlotInterior k false v).card :=
        Finset.card_image_le
      have h2 : ((S.image (slotEquiv k).symm).filter fun v => IsSlotInterior k false v).card ≤
          (S.image (slotEquiv k).symm).card := Finset.card_filter_le _ _
      have h3 : (S.image (slotEquiv k).symm).card ≤ S.card := Finset.card_image_le
      omega
    exact gapSwapVert_preserves_rel k hk false S hmiss hx hy

/-! ## Part III. Exact All-Five-Invariants Equality & Exact (k + 1)-Deck Separation -/

private def evenLevelsFin (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun l => l.val % 2 = 0

private def oddLevelsFin (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun l => l.val % 2 = 1

private theorem mem_evenLevelsFin {k : ℕ} {l : Fin (k + 1)} :
    l ∈ evenLevelsFin k ↔ l.val % 2 = 0 := by
  simp [evenLevelsFin]

private theorem mem_oddLevelsFin {k : ℕ} {l : Fin (k + 1)} :
    l ∈ oddLevelsFin k ↔ l.val % 2 = 1 := by
  simp [oddLevelsFin]

private theorem evenLevelsFin_card (k : ℕ) : (evenLevelsFin k).card = k / 2 + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have huniv : (Finset.univ : Finset (Fin (k + 2))) =
        insert (Fin.last (k + 1)) ((Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        true_and, true_iff]
      exact Fin.lastCases (Or.inl rfl) (fun y => Or.inr ⟨y, rfl⟩) x
    have hnotmem : Fin.last (k + 1) ∉ (Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Finset.mem_univ, Fin.castSuccEmb_apply, true_and, not_exists]
      exact fun y => Fin.castSucc_ne_last y
    have hfilter_map : (((Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb).filter
        fun l : Fin (k + 2) => l.val % 2 = 0).card = (evenLevelsFin k).card := by
      rw [Finset.filter_map, Finset.card_map]
      rfl
    unfold evenLevelsFin
    rw [huniv, Finset.filter_insert]
    split_ifs with hpar
    · rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1),
        hfilter_map, ih]
      simp [Fin.last] at hpar
      omega
    · rw [hfilter_map, ih]
      simp [Fin.last] at hpar
      omega

private theorem oddLevelsFin_card (k : ℕ) : (oddLevelsFin k).card = (k + 1) / 2 := by
  have hdisj : Disjoint (evenLevelsFin k) (oddLevelsFin k) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [evenLevelsFin, oddLevelsFin, Finset.mem_filter] at h1 h2
    omega
  have hunion : evenLevelsFin k ∪ oddLevelsFin k = Finset.univ := by
    ext l
    simp only [evenLevelsFin, oddLevelsFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, evenLevelsFin_card] at hsum
  omega

/-- Lower interior rank `L` (even levels) in `Fin (k + 1) × Bool`. -/
private def lowerSlots (k : ℕ) (side : Bool) : Finset (Fin (k + 1) × Bool) :=
  Finset.univ.filter fun v => IsSlotInterior k side v ∧ v.1.val % 2 = 0

/-- Upper interior rank `U` (odd levels) in `Fin (k + 1) × Bool`. -/
private def upperSlots (k : ℕ) (side : Bool) : Finset (Fin (k + 1) × Bool) :=
  Finset.univ.filter fun v => IsSlotInterior k side v ∧ v.1.val % 2 = 1

private theorem mem_lowerSlots {k : ℕ} {side : Bool} {v : Fin (k + 1) × Bool} :
    v ∈ lowerSlots k side ↔ IsSlotInterior k side v ∧ v.1.val % 2 = 0 := by
  simp [lowerSlots]

private theorem mem_upperSlots {k : ℕ} {side : Bool} {v : Fin (k + 1) × Bool} :
    v ∈ upperSlots k side ↔ IsSlotInterior k side v ∧ v.1.val % 2 = 1 := by
  simp [upperSlots]

private theorem lowerSlots_card (k : ℕ) (hk : 1 ≤ k) (side : Bool) :
    (lowerSlots k side).card = k := by
  let evAll : Finset (Fin (k + 1) × Bool) := evenLevelsFin k ×ˢ Finset.univ
  have hev_card : evAll.card = 2 * (k / 2 + 1) := by
    simp [evAll, evenLevelsFin_card, mul_comm]
  have hbot_mem : botSlot k side ∈ evAll := by
    simp [evAll, evenLevelsFin, botSlot]
  have hk0 : k ≠ 0 := by omega
  have hne : botSlot k side ≠ topSlot k side := botSlot_ne_topSlot k side
  by_cases hpar : k % 2 = 0
  · have htop_mem : topSlot k side ∈ evAll := by
      simp [evAll, evenLevelsFin, topSlot, hk0, Fin.last, hpar]
    have hlow : lowerSlots k side = (evAll.erase (botSlot k side)).erase (topSlot k side) := by
      ext ⟨l, r⟩
      simp only [mem_lowerSlots, IsSlotInterior, evAll, evenLevelsFin, Finset.mem_erase,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      tauto
    rw [hlow, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, htop_mem⟩),
      Finset.card_erase_of_mem hbot_mem, hev_card]
    omega
  · have htop_not : topSlot k side ∉ evAll := by
      simp [evAll, evenLevelsFin, topSlot, hk0, Fin.last, hpar]
    have hlow : lowerSlots k side = evAll.erase (botSlot k side) := by
      ext ⟨l, r⟩
      simp only [mem_lowerSlots, IsSlotInterior, evAll, evenLevelsFin, Finset.mem_erase,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨hb, _⟩, he⟩; exact ⟨hb, he⟩
      · rintro ⟨hb, he⟩
        refine ⟨⟨hb, fun ht => htop_not ?_⟩, he⟩
        rw [← ht]
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, Finset.mem_univ _⟩
    rw [hlow, Finset.card_erase_of_mem hbot_mem, hev_card]
    omega

private theorem upperSlots_card (k : ℕ) (hk : 1 ≤ k) (side : Bool) :
    (upperSlots k side).card = k := by
  have hdisj : Disjoint (lowerSlots k side) (upperSlots k side) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_lowerSlots, mem_upperSlots] at h1 h2
    omega
  have hunion : lowerSlots k side ∪ upperSlots k side =
      ((Finset.univ : Finset (Fin (k + 1) × Bool)).erase (botSlot k side)).erase (topSlot k side) := by
    ext v
    simp only [Finset.mem_union, mem_lowerSlots, mem_upperSlots, IsSlotInterior, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro (⟨⟨hb, ht⟩, _⟩ | ⟨⟨hb, ht⟩, _⟩) <;> exact ⟨ht, hb⟩
    · rintro ⟨ht, hb⟩
      by_cases hp : v.1.val % 2 = 0
      · exact Or.inl ⟨⟨hb, ht⟩, hp⟩
      · exact Or.inr ⟨⟨hb, ht⟩, by omega⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨(botSlot_ne_topSlot k side).symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, lowerSlots_card k hk side] at hcard
  omega

/-- Missing-edge neighbors of an interior slot inside the interior of `pathPoset k side`. -/
private def missNeighbors (k : ℕ) (side : Bool) (v : Fin (k + 1) × Bool) :
    Finset (Fin (k + 1) × Bool) :=
  Finset.univ.filter fun w => IsSlotInterior k side w ∧ pathMissingEdge v w

private theorem mem_missNeighbors {k : ℕ} {side : Bool} {v w : Fin (k + 1) × Bool} :
    w ∈ missNeighbors k side v ↔ IsSlotInterior k side w ∧ pathMissingEdge v w := by
  simp [missNeighbors]

private def lowerEndpoints (k : ℕ) (hk : 3 ≤ k) (side : Bool) : Finset (Fin (k + 1) × Bool) :=
  {(⟨0, by omega⟩, side),
   if k % 2 = 0 then (Fin.last k, true) else (⟨k - 1, by omega⟩, false)}

private def upperEndpoints (k : ℕ) (hk : 3 ≤ k) (side : Bool) : Finset (Fin (k + 1) × Bool) :=
  {(⟨1, by omega⟩, !side),
   if k % 2 = 0 then (⟨k - 1, by omega⟩, false) else (Fin.last k, true)}

private theorem lowerEndpoints_subset (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    lowerEndpoints k hk side ⊆ lowerSlots k side := by
  have hk0 : k ≠ 0 := by omega
  intro v hv
  simp only [lowerEndpoints, Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [mem_lowerSlots, IsSlotInterior]
  rcases hv with rfl | rfl
  · refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro h; have := congrArg Prod.snd h; cases side <;> simp [botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
  · split_ifs with hp
    · refine ⟨⟨?_, ?_⟩, by simp [Fin.last, hp]⟩
      · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot, Fin.last] at this; omega
      · intro h; have := congrArg Prod.snd h; simp [topSlot, hk0] at this
    · refine ⟨⟨?_, ?_⟩, by dsimp; omega⟩
      · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this; omega
      · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega

private theorem upperEndpoints_subset (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    upperEndpoints k hk side ⊆ upperSlots k side := by
  have hk0 : k ≠ 0 := by omega
  intro v hv
  simp only [upperEndpoints, Finset.mem_insert, Finset.mem_singleton] at hv
  simp only [mem_upperSlots, IsSlotInterior]
  rcases hv with rfl | rfl
  · refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this
    · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
  · split_ifs with hp
    · refine ⟨⟨?_, ?_⟩, by dsimp; omega⟩
      · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this; omega
      · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
    · refine ⟨⟨?_, ?_⟩, by simp [Fin.last]; omega⟩
      · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot, Fin.last] at this; omega
      · intro h; have := congrArg Prod.snd h; simp [topSlot, hk0] at this

private theorem lowerEndpoints_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    (lowerEndpoints k hk side).card = 2 := by
  unfold lowerEndpoints
  rw [Finset.card_pair]
  intro h
  have := congrArg (fun p => p.1.val) h
  split_ifs at this <;> simp [Fin.last] at this <;> omega

private theorem upperEndpoints_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    (upperEndpoints k hk side).card = 2 := by
  unfold upperEndpoints
  rw [Finset.card_pair]
  intro h
  have := congrArg (fun p => p.1.val) h
  split_ifs at this <;> simp [Fin.last] at this <;> omega

private theorem isEndpoint_iff (k : ℕ) (hk : 3 ≤ k) (side : Bool) (v : Fin (k + 1) × Bool) :
    (v ∈ lowerEndpoints k hk side ∨ v ∈ upperEndpoints k hk side) ↔
      (v = (⟨0, by omega⟩, side) ∨ v = (⟨1, by omega⟩, !side) ∨
       v = (⟨k - 1, by omega⟩, false) ∨ v = (Fin.last k, true)) := by
  simp only [lowerEndpoints, upperEndpoints, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> tauto

private theorem missNeighbors_card (k : ℕ) (hk : 3 ≤ k) (side : Bool)
    (v : Fin (k + 1) × Bool) (hv : IsSlotInterior k side v) :
    (missNeighbors k side v).card =
      if v ∈ lowerEndpoints k hk side ∨ v ∈ upperEndpoints k hk side then 1 else 2 := by
  have hk0 : k ≠ 0 := by omega
  rcases v with ⟨⟨l, hl⟩, r⟩
  have hmem_iff : ∀ w : Fin (k + 1) × Bool, w ∈ missNeighbors k side (⟨l, hl⟩, r) ↔
      IsSlotInterior k side w ∧ w.2 = r ∧ (l + 1 = w.1.val ∨ w.1.val + 1 = l) := by
    intro w
    simp [missNeighbors, pathMissingEdge, eq_comm]
  -- Check whether predecessor (l - 1, r) and successor (l + 1, r) are interior
  have hpred_int : (hlp : 0 < l) →
      IsSlotInterior k side (⟨l - 1, by omega⟩, r) ↔ ¬ (l = 1 ∧ r = !side) := by
    intro hlp
    simp only [IsSlotInterior, botSlot, topSlot, hk0, ↓reduceIte, ne_eq, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_last]
    constructor
    · rintro ⟨hb, _⟩ ⟨rfl, rfl⟩
      exact hb ⟨rfl, rfl⟩
    · intro h
      refine ⟨fun ⟨h1, h2⟩ => h ⟨by omega, h2⟩, fun ⟨h1, _⟩ => by omega⟩
  have hsucc_int : (hls : l < k) →
      IsSlotInterior k side (⟨l + 1, by omega⟩, r) ↔ ¬ (l = k - 1 ∧ r = false) := by
    intro hls
    simp only [IsSlotInterior, botSlot, topSlot, hk0, ↓reduceIte, ne_eq, Prod.mk.injEq, Fin.ext_iff,
      Fin.val_last]
    constructor
    · rintro ⟨_, ht⟩ ⟨rfl, rfl⟩
      exact ht ⟨by omega, rfl⟩
    · intro h
      refine ⟨fun ⟨h1, _⟩ => by omega, fun ⟨h1, h2⟩ => h ⟨by omega, h2⟩⟩
  simp only [isEndpoint_iff k hk side]
  by_cases h0 : l = 0
  · have hr : r = side := by
      by_contra hne
      apply hv.1
      apply Prod.ext (Fin.ext h0)
      cases side <;> cases r <;> simp [botSlot] at hne ⊢
    have hveq : ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨0, by omega⟩, side) :=
      Prod.ext (Fin.ext h0) hr
    have hset : missNeighbors k side (⟨l, hl⟩, r) = {(⟨1, by omega⟩, side)} := by
      ext ⟨⟨m, hm⟩, b⟩
      rw [hmem_iff]
      simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨_, rfl, h1 | h2⟩
        · exact ⟨by omega, hr⟩
        · omega
      · rintro ⟨rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, hr.symm, Or.inl (by omega)⟩
        · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this
        · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
    rw [hset]; simp [hveq]
  · by_cases h1 : l = 1 ∧ r = !side
    · have hveq : ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨1, by omega⟩, !side) :=
        Prod.ext (Fin.ext h1.1) h1.2
      have hset : missNeighbors k side (⟨l, hl⟩, r) = {(⟨2, by omega⟩, !side)} := by
        ext ⟨⟨m, hm⟩, b⟩
        rw [hmem_iff]
        simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨hw, rfl, h2 | h2⟩
          · exact ⟨by omega, h1.2⟩
          · exfalso
            apply hw.1
            exact Prod.ext (Fin.ext (by simp [botSlot]; omega)) h1.2
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨?_, ?_⟩, h1.2.symm, Or.inl (by omega)⟩
          · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this
          · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
      rw [hset]; simp [hveq]
    · by_cases hk1 : l = k - 1 ∧ r = false
      · have hveq : ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨k - 1, by omega⟩, false) :=
          Prod.ext (Fin.ext hk1.1) hk1.2
        have hset : missNeighbors k side (⟨l, hl⟩, r) = {(⟨k - 2, by omega⟩, false)} := by
          ext ⟨⟨m, hm⟩, b⟩
          rw [hmem_iff]
          simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
          constructor
          · rintro ⟨hw, rfl, h2 | h2⟩
            · exfalso
              apply hw.2
              exact Prod.ext (Fin.ext (by simp [topSlot, hk0, Fin.last]; omega)) (by simp [topSlot, hk0, hk1.2])
            · exact ⟨by omega, hk1.2⟩
          · rintro ⟨rfl, rfl⟩
            refine ⟨⟨?_, ?_⟩, hk1.2.symm, Or.inr (by omega)⟩
            · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this; omega
            · intro h; have := congrArg (fun p => p.1.val) h; simp [topSlot, hk0, Fin.last] at this; omega
        rw [hset]; simp [hveq]
      · by_cases hlk : l = k
        · have hr : r = true := by
            by_contra hne
            apply hv.2
            apply Prod.ext (Fin.ext (by simp [topSlot, hk0, Fin.last, hlk]))
            cases r <;> simp [topSlot, hk0] at hne ⊢
          have hveq : ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (Fin.last k, true) :=
            Prod.ext (Fin.ext (by simp [Fin.last, hlk])) hr
          have hset : missNeighbors k side (⟨l, hl⟩, r) = {(⟨k - 1, by omega⟩, true)} := by
            ext ⟨⟨m, hm⟩, b⟩
            rw [hmem_iff]
            simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
            constructor
            · rintro ⟨_, rfl, h2 | h2⟩
              · omega
              · exact ⟨by omega, hr⟩
            · rintro ⟨rfl, rfl⟩
              refine ⟨⟨?_, ?_⟩, hr.symm, Or.inr (by omega)⟩
              · intro h; have := congrArg (fun p => p.1.val) h; simp [botSlot] at this; omega
              · intro h; have := congrArg Prod.snd h; simp [topSlot, hk0] at this
          rw [hset]; simp [hveq]
        · have hnot_ep : ¬ (((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨0, by omega⟩, side) ∨
              ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨1, by omega⟩, !side) ∨
              ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (⟨k - 1, by omega⟩, false) ∨
              ((⟨l, hl⟩, r) : Fin (k + 1) × Bool) = (Fin.last k, true)) := by
            rintro (h | h | h | h)
            · exact h0 (congrArg (fun p => p.1.val) h)
            · exact h1 ⟨congrArg (fun p => p.1.val) h, congrArg Prod.snd h⟩
            · exact hk1 ⟨congrArg (fun p => p.1.val) h, congrArg Prod.snd h⟩
            · exact hlk (congrArg (fun p => p.1.val) h)
          have hlp : 0 < l := by omega
          have hls : l < k := by omega
          have hset : missNeighbors k side (⟨l, hl⟩, r) =
              {(⟨l - 1, by omega⟩, r), (⟨l + 1, by omega⟩, r)} := by
            ext ⟨⟨m, hm⟩, b⟩
            rw [hmem_iff]
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
            constructor
            · rintro ⟨_, rfl, h2 | h2⟩
              · exact Or.inr ⟨by omega, rfl⟩
              · exact Or.inl ⟨by omega, rfl⟩
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨(hpred_int hlp).mpr h1, rfl, Or.inr (by omega)⟩
              · exact ⟨(hsucc_int hls).mpr hk1, rfl, Or.inl (by omega)⟩
          rw [hset, Finset.card_pair]
          · exact (ite_eq_right_iff.mpr fun h => (hnot_ep h).elim).symm
          · intro h
            have := congrArg (fun p => p.1.val) h
            dsimp at this
            omega

private theorem missNeighbors_subset_upper (k : ℕ) (side : Bool) {v : Fin (k + 1) × Bool}
    (hv : v ∈ lowerSlots k side) :
    missNeighbors k side v ⊆ upperSlots k side := by
  intro w hw
  rw [mem_lowerSlots] at hv
  rw [mem_missNeighbors] at hw
  rw [mem_upperSlots]
  have hdiff := hw.2.2
  exact ⟨hw.1, by omega⟩

private theorem missNeighbors_subset_lower (k : ℕ) (side : Bool) {v : Fin (k + 1) × Bool}
    (hv : v ∈ upperSlots k side) :
    missNeighbors k side v ⊆ lowerSlots k side := by
  intro w hw
  rw [mem_upperSlots] at hv
  rw [mem_missNeighbors] at hw
  rw [mem_lowerSlots]
  have hdiff := hw.2.2
  exact ⟨hw.1, by omega⟩

private theorem lower_miss_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) {v : Fin (k + 1) × Bool}
    (hv : v ∈ lowerSlots k side) :
    (missNeighbors k side v).card = if v ∈ lowerEndpoints k hk side then 1 else 2 := by
  have hnot_u : v ∉ upperEndpoints k hk side := by
    intro hu
    have hu' := upperEndpoints_subset k hk side hu
    rw [mem_lowerSlots] at hv; rw [mem_upperSlots] at hu'
    omega
  rw [missNeighbors_card k hk side v (mem_lowerSlots.mp hv).1]
  simp [hnot_u]

private theorem upper_miss_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) {v : Fin (k + 1) × Bool}
    (hv : v ∈ upperSlots k side) :
    (missNeighbors k side v).card = if v ∈ upperEndpoints k hk side then 1 else 2 := by
  have hnot_l : v ∉ lowerEndpoints k hk side := by
    intro hl
    have hl' := lowerEndpoints_subset k hk side hl
    rw [mem_upperSlots] at hv; rw [mem_lowerSlots] at hl'
    omega
  rw [missNeighbors_card k hk side v (mem_upperSlots.mp hv).1]
  simp [hnot_l]

private theorem lower_rel_upper_filter (k : ℕ) (side : Bool) {u : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) :
    (upperSlots k side).filter (fun w => pathSlotRel k side u w) =
      upperSlots k side \ missNeighbors k side u := by
  rw [mem_lowerSlots] at hu
  ext w
  rw [Finset.mem_filter, Finset.mem_sdiff, mem_upperSlots, mem_missNeighbors]
  constructor
  · rintro ⟨⟨hw_int, hwo⟩, hrel⟩
    rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, _, hnm⟩
    · exact (hu.1.1 hb).elim
    · exact (hw_int.2 ht).elim
    · exact ⟨⟨hw_int, hwo⟩, fun h => hnm h.2⟩
  · rintro ⟨⟨hw_int, hwo⟩, hnm⟩
    exact ⟨⟨hw_int, hwo⟩, Or.inr (Or.inr ⟨hu.1, hw_int, hu.2, hwo, fun hm => hnm ⟨hw_int, hm⟩⟩)⟩

private theorem upper_rel_lower_filter (k : ℕ) (side : Bool) {w : Fin (k + 1) × Bool}
    (hw : w ∈ upperSlots k side) :
    (lowerSlots k side).filter (fun u => pathSlotRel k side u w) =
      lowerSlots k side \ missNeighbors k side w := by
  rw [mem_upperSlots] at hw
  ext u
  rw [Finset.mem_filter, Finset.mem_sdiff, mem_lowerSlots, mem_missNeighbors]
  constructor
  · rintro ⟨⟨hu_int, hue⟩, hrel⟩
    rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, _, hnm⟩
    · exact (hu_int.1 hb).elim
    · exact (hw.1.2 ht).elim
    · exact ⟨⟨hu_int, hue⟩, fun h => hnm ⟨h.2.1.symm, h.2.2.symm⟩⟩
  · rintro ⟨⟨hu_int, hue⟩, hnm⟩
    exact ⟨⟨hu_int, hue⟩, Or.inr (Or.inr ⟨hu_int, hw.1, hue, hw.2,
      fun hm => hnm ⟨hu_int, ⟨hm.1.symm, hm.2.symm⟩⟩⟩)⟩

private theorem lower_rel_upper_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) {u : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) :
    ((upperSlots k side).filter fun w => pathSlotRel k side u w).card =
      if u ∈ lowerEndpoints k hk side then k - 1 else k - 2 := by
  rw [lower_rel_upper_filter k side hu,
    Finset.card_sdiff_of_subset (missNeighbors_subset_upper k side hu),
    upperSlots_card k (by omega) side, lower_miss_card k hk side hu]
  split_ifs <;> rfl

private theorem upper_rel_lower_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) {w : Fin (k + 1) × Bool}
    (hw : w ∈ upperSlots k side) :
    ((lowerSlots k side).filter fun u => pathSlotRel k side u w).card =
      if w ∈ upperEndpoints k hk side then k - 1 else k - 2 := by
  rw [upper_rel_lower_filter k side hw,
    Finset.card_sdiff_of_subset (missNeighbors_subset_lower k side hw),
    lowerSlots_card k (by omega) side, upper_miss_card k hk side hw]
  split_ifs <;> rfl

private def interiorEdges (k : ℕ) (side : Bool) :
    Finset ((Fin (k + 1) × Bool) × (Fin (k + 1) × Bool)) :=
  (lowerSlots k side ×ˢ upperSlots k side).filter fun p => pathSlotRel k side p.1 p.2

private theorem interiorEdges_card (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    (interiorEdges k side).card = k * k - 2 * k + 2 := by
  unfold interiorEdges
  rw [Finset.card_filter, Finset.sum_product]
  have hrow : ∀ u ∈ lowerSlots k side,
      (∑ w ∈ upperSlots k side, if pathSlotRel k side u w then 1 else 0) =
        if u ∈ lowerEndpoints k hk side then k - 1 else k - 2 := by
    intro u hu
    rw [← Finset.card_filter]
    exact lower_rel_upper_card k hk side hu
  rw [Finset.sum_congr rfl hrow, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul]
  have hf1 : (lowerSlots k side).filter (fun u => u ∈ lowerEndpoints k hk side) =
      lowerEndpoints k hk side := by
    ext u
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => lowerEndpoints_subset k hk side h
  have hf2 : (lowerSlots k side).filter (fun u => u ∉ lowerEndpoints k hk side) =
      lowerSlots k side \ lowerEndpoints k hk side := by
    ext u; simp [Finset.mem_sdiff]
  rw [hf1, hf2, lowerEndpoints_card k hk side,
    Finset.card_sdiff_of_subset (lowerEndpoints_subset k hk side),
    lowerSlots_card k (by omega) side, lowerEndpoints_card k hk side]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  have : 2 * (3 + t - 1) + (3 + t - 2) * (3 + t - 2) = (3 + t) * (3 + t) - 2 * (3 + t) + 2 := by
    have h1 : 3 + t - 1 = t + 2 := by omega
    have h2 : 3 + t - 2 = t + 1 := by omega
    rw [h1, h2]
    zify
    have hle : 2 * (3 + t) ≤ (3 + t) * (3 + t) := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    ring
  exact this

/-! ### Exact Closed Forms for Four Invariant Families & Directed 3-Deck `subposet3Count` Equality -/

/-- Exact common `(outDeg, inDeg)` degree profile of `pathPoset k false` and `pathPoset k true`
for every `k >= 3`. -/
def pathDegreeProfile (k : ℕ) : Multiset (ℕ × ℕ) :=
  {(2 * k + 1, 0), (0, 2 * k + 1)} +
  Multiset.replicate 2 (k, 1) +
  Multiset.replicate 2 (1, k) +
  Multiset.replicate (k - 2) (k - 1, 1) +
  Multiset.replicate (k - 2) (1, k - 1)

/-- Exact common open-interval abundance profile of `pathPoset k false` and `pathPoset k true`
for every `k >= 3`: `(k^2 + 2) + (2k - 4) X^(k-2) + 4 X^(k-1) + X^(2k)`. -/
def pathIntervalProfile (k m : ℕ) : ℕ :=
  if m = 0 then k * k + 2
  else if m = k - 2 then 2 * k - 4
  else if m = k - 1 then 4
  else if m = 2 * k then 1
  else 0

/-- Exact common chain histogram of `pathPoset k false` and `pathPoset k true` for every `k >= 3`,
matching the coefficients of `(1 + X)^2 * (1 + 2k X + (k^2 - 2k + 2) X^2)`. -/
def pathChainProfile (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2 * k + 2
  | 2 => k * k + 2 * k + 3
  | 3 => 2 * k * k - 2 * k + 4
  | 4 => k * k - 2 * k + 2
  | _ => 0

/-- Exact common antichain histogram of `pathPoset k false` and `pathPoset k true` for every `k >= 3`,
matching `2(1 + X)^k - 1 + 2X + (2k - 2)X^2 + (2k - 4)X^3` at every size `m : ℕ`. -/
def pathAntichainProfile (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 2 * k + 2
  | 2 => 2 * k.choose 2 + (2 * k - 2)
  | 3 => 2 * k.choose 3 + (2 * k - 4)
  | m => 2 * k.choose m

private theorem outDeg_botSlot (k : ℕ) (side : Bool) :
    outDeg (pathSlotRel k side) (botSlot k side) = 2 * k + 1 := by
  unfold outDeg
  have hf : (Finset.univ.filter fun y => pathSlotRel k side (botSlot k side) y) =
      Finset.univ.erase (botSlot k side) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq]
    constructor
    · intro h heq; exact pathSlotRel_irrefl k side _ (heq ▸ h)
    · intro hne; exact Or.inl ⟨rfl, hne⟩
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem inDeg_botSlot (k : ℕ) (side : Bool) :
    inDeg (pathSlotRel k side) (botSlot k side) = 0 := by
  unfold inDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x _ => pathSlotRel_not_bot_right k side x

private theorem outDeg_topSlot (k : ℕ) (side : Bool) :
    outDeg (pathSlotRel k side) (topSlot k side) = 0 := by
  unfold outDeg
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y _ => pathSlotRel_not_top_left k side y

private theorem inDeg_topSlot (k : ℕ) (side : Bool) :
    inDeg (pathSlotRel k side) (topSlot k side) = 2 * k + 1 := by
  unfold inDeg
  have hf : (Finset.univ.filter fun x => pathSlotRel k side x (topSlot k side)) =
      Finset.univ.erase (topSlot k side) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, ne_eq]
    constructor
    · intro h heq; exact pathSlotRel_irrefl k side _ (heq ▸ h)
    · intro hne; exact Or.inr (Or.inl ⟨hne, rfl⟩)
  rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem deg_lowerSlot (k : ℕ) (hk : 3 ≤ k) (side : Bool) {u : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) :
    outDeg (pathSlotRel k side) u = (if u ∈ lowerEndpoints k hk side then k else k - 1) ∧
    inDeg (pathSlotRel k side) u = 1 := by
  have hu' := mem_lowerSlots.mp hu
  constructor
  · unfold outDeg
    have hf : (Finset.univ.filter fun y => pathSlotRel k side u y) =
        insert (topSlot k side) ((upperSlots k side).filter fun w => pathSlotRel k side u w) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_upperSlots]
      constructor
      · intro h
        rcases h with ⟨hb, _⟩ | ⟨_, rfl⟩ | ⟨_, hy, _, hyo, hnm⟩
        · exact (hu'.1.1 hb).elim
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hy, hyo⟩, Or.inr (Or.inr ⟨hu'.1, hy, hu'.2, hyo, hnm⟩)⟩
      · rintro (rfl | ⟨_, h⟩)
        · exact Or.inr (Or.inl ⟨hu'.1.2, rfl⟩)
        · exact h
    have hnot : topSlot k side ∉ (upperSlots k side).filter (fun w => pathSlotRel k side u w) := by
      simp [mem_upperSlots, IsSlotInterior]
    rw [hf, Finset.card_insert_of_notMem hnot, lower_rel_upper_card k hk side hu]
    split_ifs <;> omega
  · unfold inDeg
    have hf : (Finset.univ.filter fun x => pathSlotRel k side x u) = {botSlot k side} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, huo, _⟩)
        · rfl
        · exact (hu'.1.2 ht).elim
        · omega
      · rintro rfl
        exact Or.inl ⟨rfl, hu'.1.1⟩
    rw [hf, Finset.card_singleton]

private theorem deg_upperSlot (k : ℕ) (hk : 3 ≤ k) (side : Bool) {w : Fin (k + 1) × Bool}
    (hw : w ∈ upperSlots k side) :
    outDeg (pathSlotRel k side) w = 1 ∧
    inDeg (pathSlotRel k side) w = (if w ∈ upperEndpoints k hk side then k else k - 1) := by
  have hw' := mem_upperSlots.mp hw
  constructor
  · unfold outDeg
    have hf : (Finset.univ.filter fun y => pathSlotRel k side w y) = {topSlot k side} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (⟨hb, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hwe, _, _⟩)
        · exact (hw'.1.1 hb).elim
        · rfl
        · omega
      · rintro rfl
        exact Or.inr (Or.inl ⟨hw'.1.2, rfl⟩)
    rw [hf, Finset.card_singleton]
  · unfold inDeg
    have hf : (Finset.univ.filter fun x => pathSlotRel k side x w) =
        insert (botSlot k side) ((lowerSlots k side).filter fun u => pathSlotRel k side u w) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, mem_lowerSlots]
      constructor
      · intro h
        rcases h with ⟨rfl, _⟩ | ⟨_, ht⟩ | ⟨hx, _, hxe, _, hnm⟩
        · exact Or.inl rfl
        · exact (hw'.1.2 ht).elim
        · exact Or.inr ⟨⟨hx, hxe⟩, Or.inr (Or.inr ⟨hx, hw'.1, hxe, hw'.2, hnm⟩)⟩
      · rintro (rfl | ⟨_, h⟩)
        · exact Or.inl ⟨rfl, hw'.1.1⟩
        · exact h
    have hnot : botSlot k side ∉ (lowerSlots k side).filter (fun u => pathSlotRel k side u w) := by
      simp [mem_lowerSlots, IsSlotInterior]
    rw [hf, Finset.card_insert_of_notMem hnot, upper_rel_lower_card k hk side hw]
    split_ifs <;> omega

/-- Exact closed-form degree profile for `pathPoset k side` (`k >= 3`). -/
theorem pathPoset_degreeProfile (k : ℕ) (hk : 3 ≤ k) (side : Bool) :
    degreeProfile (pathPoset k side).before = pathDegreeProfile k := by
  rw [← degreeProfile_congr (pathSlotIso k side)]
  let b := botSlot k side
  let t := topSlot k side
  let le := lowerEndpoints k hk side
  let lm := lowerSlots k side \ le
  let ue := upperEndpoints k hk side
  let um := upperSlots k side \ ue
  have hpart : (Finset.univ : Finset (Fin (k + 1) × Bool)).val =
      ({b, t} : Finset _).val + le.val + ue.val + lm.val + um.val := by
    have hbt_le : Disjoint ({b, t} : Finset _) le := by
      rw [Finset.disjoint_left]; intro v hv hle
      have hi := (Finset.mem_filter.mp (lowerEndpoints_subset k hk side hle)).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hi.1 rfl
      · exact hi.2 rfl
    have hbtle_ue : Disjoint ({b, t} ∪ le) ue := by
      rw [Finset.disjoint_left]; intro v hv hue
      have hu := Finset.mem_filter.mp (upperEndpoints_subset k hk side hue)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (rfl | rfl) | hle
      · exact hu.2.1.1 rfl
      · exact hu.2.1.2 rfl
      · have hl := Finset.mem_filter.mp (lowerEndpoints_subset k hk side hle)
        omega
    have h123_lm : Disjoint ({b, t} ∪ le ∪ ue) lm := by
      rw [Finset.disjoint_left]; intro v hv hlm
      have hlm' := Finset.mem_sdiff.mp hlm
      have hl := Finset.mem_filter.mp hlm'.1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with ((rfl | rfl) | hle) | hue
      · exact hl.2.1.1 rfl
      · exact hl.2.1.2 rfl
      · exact hlm'.2 hle
      · have hu := Finset.mem_filter.mp (upperEndpoints_subset k hk side hue)
        omega
    have h1234_um : Disjoint ({b, t} ∪ le ∪ ue ∪ lm) um := by
      rw [Finset.disjoint_left]; intro v hv hum
      have hum' := Finset.mem_sdiff.mp hum
      have hu := Finset.mem_filter.mp hum'.1
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with (((rfl | rfl) | hle) | hue) | hlm
      · exact hu.2.1.1 rfl
      · exact hu.2.1.2 rfl
      · have hl := Finset.mem_filter.mp (lowerEndpoints_subset k hk side hle); omega
      · exact hum'.2 hue
      · have hl := Finset.mem_filter.mp (Finset.mem_sdiff.mp hlm).1; omega
    have hunion : {b, t} ∪ le ∪ ue ∪ lm ∪ um = (Finset.univ : Finset (Fin (k + 1) × Bool)) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
        iff_true, lm, um, Finset.mem_sdiff, mem_lowerSlots, mem_upperSlots, IsSlotInterior]
      by_cases hb : v = b
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
      · by_cases ht : v = t
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ht))))
        · by_cases hp : v.1.val % 2 = 0
          · by_cases hle : v ∈ le
            · exact Or.inl (Or.inl (Or.inl (Or.inr hle)))
            · exact Or.inl (Or.inr ⟨⟨⟨hb, ht⟩, hp⟩, hle⟩)
          · by_cases hue : v ∈ ue
            · exact Or.inl (Or.inl (Or.inr hue))
            · exact Or.inr ⟨⟨⟨hb, ht⟩, by omega⟩, hue⟩
    have hval_union : ∀ {s u : Finset (Fin (k + 1) × Bool)},
        Disjoint s u → (s ∪ u).val = s.val + u.val := by
      intro s u hd
      rw [← Finset.disjUnion_eq_union s u hd]
      rfl
    rw [← hunion, hval_union h1234_um, hval_union h123_lm,
      hval_union hbtle_ue, hval_union hbt_le]
  let f := fun x => (outDeg (pathSlotRel k side) x, inDeg (pathSlotRel k side) x)
  unfold degreeProfile
  change (Finset.univ : Finset (Fin (k + 1) × Bool)).val.map f = pathDegreeProfile k
  rw [hpart, Multiset.map_add, Multiset.map_add, Multiset.map_add, Multiset.map_add]
  have m_bt : ({b, t} : Finset _).val.map f = {(2 * k + 1, 0), (0, 2 * k + 1)} := by
    have hne : b ≠ t := botSlot_ne_topSlot k side
    have hv : ({b, t} : Finset _).val = b ::ₘ {t} := by
      rw [Finset.insert_val_of_notMem (by simp [hne])]; rfl
    rw [hv, Multiset.map_cons, Multiset.map_singleton]
    simp [f, b, t, outDeg_botSlot, inDeg_botSlot, outDeg_topSlot, inDeg_topSlot]
  have m_le : le.val.map f = Multiset.replicate 2 (k, 1) := by
    have hc : Multiset.card le.val = 2 := lowerEndpoints_card k hk side
    rw [Multiset.map_congr rfl (g := fun _ => (k, 1)) (fun x hx => by
      have hxle : x ∈ lowerEndpoints k hk side := Finset.mem_val.mp hx
      have hd := deg_lowerSlot k hk side (lowerEndpoints_subset k hk side hxle)
      exact Prod.ext (by simp [hxle] at hd; exact hd.1) hd.2),
      Multiset.map_const', hc]
  have m_ue : ue.val.map f = Multiset.replicate 2 (1, k) := by
    have hc : Multiset.card ue.val = 2 := upperEndpoints_card k hk side
    rw [Multiset.map_congr rfl (g := fun _ => (1, k)) (fun x hx => by
      have hxue : x ∈ upperEndpoints k hk side := Finset.mem_val.mp hx
      have hd := deg_upperSlot k hk side (upperEndpoints_subset k hk side hxue)
      exact Prod.ext hd.1 (by simp [hxue] at hd; exact hd.2)),
      Multiset.map_const', hc]
  have m_lm : lm.val.map f = Multiset.replicate (k - 2) (k - 1, 1) := by
    have hc : Multiset.card lm.val = k - 2 := by
      change lm.card = k - 2
      rw [Finset.card_sdiff_of_subset (lowerEndpoints_subset k hk side),
        lowerSlots_card k (by omega) side, lowerEndpoints_card k hk side]
    rw [Multiset.map_congr rfl (g := fun _ => (k - 1, 1)) (fun x hx => by
      have hx' := Finset.mem_sdiff.mp (Finset.mem_val.mp hx)
      have hnot : x ∉ lowerEndpoints k hk side := hx'.2
      have hd := deg_lowerSlot k hk side hx'.1
      exact Prod.ext (by simp [hnot] at hd; exact hd.1) hd.2),
      Multiset.map_const', hc]
  have m_um : um.val.map f = Multiset.replicate (k - 2) (1, k - 1) := by
    have hc : Multiset.card um.val = k - 2 := by
      change um.card = k - 2
      rw [Finset.card_sdiff_of_subset (upperEndpoints_subset k hk side),
        upperSlots_card k (by omega) side, upperEndpoints_card k hk side]
    rw [Multiset.map_congr rfl (g := fun _ => (1, k - 1)) (fun x hx => by
      have hx' := Finset.mem_sdiff.mp (Finset.mem_val.mp hx)
      have hnot : x ∉ upperEndpoints k hk side := hx'.2
      have hd := deg_upperSlot k hk side hx'.1
      exact Prod.ext hd.1 (by simp [hnot] at hd; exact hd.2)),
      Multiset.map_const', hc]
  rw [m_bt, m_le, m_ue, m_lm, m_um]
  rfl

private theorem intervalPoints_bot_top (k : ℕ) (hk : 1 ≤ k) (side : Bool) :
    (intervalPoints (pathSlotRel k side) (botSlot k side) (topSlot k side)).card = 2 * k := by
  have hf : intervalPoints (pathSlotRel k side) (botSlot k side) (topSlot k side) =
      lowerSlots k side ∪ upperSlots k side := by
    ext z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_lowerSlots, mem_upperSlots, IsSlotInterior]
    constructor
    · rintro ⟨h1, h2⟩
      have hnb : z ≠ botSlot k side := fun he => pathSlotRel_irrefl k side _ (he ▸ h1)
      have hnt : z ≠ topSlot k side := fun he => pathSlotRel_irrefl k side _ (he ▸ h2)
      by_cases hp : z.1.val % 2 = 0
      · exact Or.inl ⟨⟨hnb, hnt⟩, hp⟩
      · exact Or.inr ⟨⟨hnb, hnt⟩, by omega⟩
    · rintro (⟨⟨hnb, hnt⟩, _⟩ | ⟨⟨hnb, hnt⟩, _⟩) <;>
        exact ⟨Or.inl ⟨rfl, hnb⟩, Or.inr (Or.inl ⟨hnt, rfl⟩)⟩
  have hdisj : Disjoint (lowerSlots k side) (upperSlots k side) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rw [mem_lowerSlots] at h1; rw [mem_upperSlots] at h2; omega
  rw [hf, Finset.card_union_of_disjoint hdisj, lowerSlots_card k hk side, upperSlots_card k hk side]
  omega

private theorem intervalPoints_bot_lower (k : ℕ) (side : Bool) {u : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) :
    (intervalPoints (pathSlotRel k side) (botSlot k side) u).card = 0 := by
  have hu' := mem_lowerSlots.mp hu
  unfold intervalPoints
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z _ ⟨h1, h2⟩
  rcases h2 with ⟨rfl, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, huo, _⟩
  · exact pathSlotRel_irrefl k side _ h1
  · exact hu'.1.2 ht
  · omega

private theorem intervalPoints_upper_top (k : ℕ) (side : Bool) {w : Fin (k + 1) × Bool}
    (hw : w ∈ upperSlots k side) :
    (intervalPoints (pathSlotRel k side) w (topSlot k side)).card = 0 := by
  have hw' := mem_upperSlots.mp hw
  unfold intervalPoints
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z _ ⟨h1, h2⟩
  rcases h1 with ⟨hb, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hwe, _, _⟩
  · exact hw'.1.1 hb
  · exact pathSlotRel_irrefl k side _ h2
  · omega

private theorem intervalPoints_lower_upper (k : ℕ) (side : Bool) {u w : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) (hw : w ∈ upperSlots k side) :
    (intervalPoints (pathSlotRel k side) u w).card = 0 := by
  have hu' := mem_lowerSlots.mp hu
  have hw' := mem_upperSlots.mp hw
  unfold intervalPoints
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z _ ⟨h1, h2⟩
  rcases h1 with ⟨hb, _⟩ | ⟨_, rfl⟩ | ⟨_, _, _, hzo, _⟩
  · exact hu'.1.1 hb
  · exact pathSlotRel_not_top_left k side w h2
  · rcases h2 with ⟨rfl, _⟩ | ⟨_, ht⟩ | ⟨_, _, hze, _, _⟩
    · simp [botSlot] at hzo
    · exact hw'.1.2 ht
    · omega

private theorem intervalPoints_bot_upper (k : ℕ) (hk : 3 ≤ k) (side : Bool) {w : Fin (k + 1) × Bool}
    (hw : w ∈ upperSlots k side) :
    (intervalPoints (pathSlotRel k side) (botSlot k side) w).card =
      if w ∈ upperEndpoints k hk side then k - 1 else k - 2 := by
  have hw' := (Finset.mem_filter.mp hw).2
  have hf : intervalPoints (pathSlotRel k side) (botSlot k side) w =
      (lowerSlots k side).filter fun u => pathSlotRel k side u w := by
    ext u
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and, lowerSlots]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2 with ⟨rfl, _⟩ | ⟨_, ht⟩ | ⟨hu_int, _, hue, _, hnm⟩
      · exact (pathSlotRel_irrefl k side _ h1).elim
      · exact (hw'.1.2 ht).elim
      · exact ⟨⟨hu_int, hue⟩, Or.inr (Or.inr ⟨hu_int, hw'.1, hue, hw'.2, hnm⟩)⟩
    · rintro ⟨⟨hu_int, _⟩, h2⟩
      exact ⟨Or.inl ⟨rfl, hu_int.1⟩, h2⟩
  rw [hf]
  exact upper_rel_lower_card k hk side hw

private theorem intervalPoints_lower_top (k : ℕ) (hk : 3 ≤ k) (side : Bool) {u : Fin (k + 1) × Bool}
    (hu : u ∈ lowerSlots k side) :
    (intervalPoints (pathSlotRel k side) u (topSlot k side)).card =
      if u ∈ lowerEndpoints k hk side then k - 1 else k - 2 := by
  have hu' := (Finset.mem_filter.mp hu).2
  have hf : intervalPoints (pathSlotRel k side) u (topSlot k side) =
      (upperSlots k side).filter fun w => pathSlotRel k side u w := by
    ext w
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and, upperSlots]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with ⟨hb, _⟩ | ⟨_, rfl⟩ | ⟨_, hw_int, _, hwo, hnm⟩
      · exact (hu'.1.1 hb).elim
      · exact (pathSlotRel_irrefl k side _ h2).elim
      · exact ⟨⟨hw_int, hwo⟩, Or.inr (Or.inr ⟨hu'.1, hw_int, hu'.2, hwo, hnm⟩)⟩
    · rintro ⟨⟨hw_int, _⟩, h1⟩
      exact ⟨h1, Or.inr (Or.inl ⟨hw_int.2, rfl⟩)⟩
  rw [hf]
  exact lower_rel_upper_card k hk side hu

/-- Exact closed-form open-interval abundance for `pathPoset k side` (`k >= 3`). -/
theorem pathPoset_intervalAbundance (k : ℕ) (hk : 3 ≤ k) (side : Bool) (m : ℕ) :
    intervalAbundance (pathPoset k side).before m = pathIntervalProfile k m := by
  rw [← intervalAbundance_congr (pathSlotIso k side) m]
  let b := botSlot k side
  let t := topSlot k side
  let L := lowerSlots k side
  let U := upperSlots k side
  let E := interiorEdges k side
  let S_bt : Finset ((Fin (k + 1) × Bool) × (Fin (k + 1) × Bool)) := {(b, t)}
  let S_bL := ({b} : Finset _) ×ˢ L
  let S_bU := ({b} : Finset _) ×ˢ U
  let S_Lt := L ×ˢ ({t} : Finset _)
  let S_Ut := U ×ˢ ({t} : Finset _)
  have hrel_pairs : (Finset.univ.filter fun p : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) =>
      pathSlotRel k side p.1 p.2) = S_bt ∪ S_bL ∪ S_bU ∪ S_Lt ∪ S_Ut ∪ E := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      S_bt, S_bL, S_bU, S_Lt, S_Ut, E, interiorEdges, Finset.mem_singleton, Finset.mem_product,
      Prod.mk.injEq, L, U, mem_lowerSlots, mem_upperSlots, IsSlotInterior]
    constructor
    · rintro (⟨rfl, hnb⟩ | ⟨hnt, rfl⟩ | ⟨hx, hy, hxe, hyo, hnm⟩)
      · by_cases hyt : y = t
        · subst hyt; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))))
        · by_cases hp : y.1.val % 2 = 0
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ⟨hnb, hyt⟩, hp⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, ⟨hnb, hyt⟩, by omega⟩)))
      · by_cases hxb : x = b
        · subst hxb; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, rfl⟩))))
        · by_cases hp : x.1.val % 2 = 0
          · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨hxb, hnt⟩, hp⟩, rfl⟩))
          · exact Or.inl (Or.inr ⟨⟨⟨hxb, hnt⟩, by omega⟩, rfl⟩)
      · exact Or.inr ⟨⟨⟨hx, hxe⟩, ⟨hy, hyo⟩⟩, Or.inr (Or.inr ⟨hx, hy, hxe, hyo, hnm⟩)⟩
    · rintro (((((⟨rfl, rfl⟩ | ⟨rfl, ⟨hnb, _⟩, _⟩) | ⟨rfl, ⟨hnb, _⟩, _⟩) | ⟨⟨⟨_, hnt⟩, _⟩, rfl⟩) |
        ⟨⟨⟨_, hnt⟩, _⟩, rfl⟩) | ⟨_, hrel⟩)
      · exact Or.inl ⟨rfl, (botSlot_ne_topSlot k side).symm⟩
      · exact Or.inl ⟨rfl, hnb⟩
      · exact Or.inl ⟨rfl, hnb⟩
      · exact Or.inr (Or.inl ⟨hnt, rfl⟩)
      · exact Or.inr (Or.inl ⟨hnt, rfl⟩)
      · exact hrel
  have hd1 : Disjoint S_bt S_bL := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_bt, S_bL, L, mem_lowerSlots, IsSlotInterior, Finset.mem_singleton, Finset.mem_product] at h1 h2
    subst h1; exact h2.2.1.2 rfl
  have hd2 : Disjoint (S_bt ∪ S_bL) S_bU := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_bt, S_bL, S_bU, L, U, mem_lowerSlots, mem_upperSlots, IsSlotInterior, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_product] at h1 h2
    rcases h1 with rfl | h1
    · exact h2.2.1.2 rfl
    · omega
  have hd3 : Disjoint (S_bt ∪ S_bL ∪ S_bU) S_Lt := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_bt, S_bL, S_bU, S_Lt, L, U, mem_lowerSlots, mem_upperSlots, IsSlotInterior,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_product] at h1 h2
    rcases h1 with (rfl | h1) | h1
    · exact h2.1.1.1 rfl
    · exact h2.1.1.1 h1.1
    · exact h2.1.1.1 h1.1
  have hd4 : Disjoint (S_bt ∪ S_bL ∪ S_bU ∪ S_Lt) S_Ut := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_bt, S_bL, S_bU, S_Lt, S_Ut, L, U, mem_lowerSlots, mem_upperSlots, IsSlotInterior,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_product] at h1 h2
    rcases h1 with ((rfl | h1) | h1) | h1
    · exact h2.1.1.1 rfl
    · exact h2.1.1.1 h1.1
    · exact h2.1.1.1 h1.1
    · omega
  have hd5 : Disjoint (S_bt ∪ S_bL ∪ S_bU ∪ S_Lt ∪ S_Ut) E := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S_bt, S_bL, S_bU, S_Lt, S_Ut, E, interiorEdges, L, U, mem_lowerSlots, mem_upperSlots,
      IsSlotInterior, Finset.mem_union, Finset.mem_singleton, Finset.mem_product,
      Finset.mem_filter] at h1 h2
    rcases h1 with (((rfl | h1) | h1) | h1) | h1
    · exact h2.1.1.1.1 rfl
    · exact h2.1.1.1.1 h1.1
    · exact h2.1.1.1.1 h1.1
    · exact h2.1.2.1.2 h1.2
    · exact h2.1.2.1.2 h1.2
  let pred : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) → Prop :=
    fun p => (intervalPoints (pathSlotRel k side) p.1 p.2).card = m
  unfold intervalAbundance
  have hfilt : (Finset.univ.filter fun p : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) =>
      pathSlotRel k side p.1 p.2 ∧ pred p) =
      (Finset.univ.filter fun p => pathSlotRel k side p.1 p.2).filter pred := by
    ext p; simp [Finset.mem_filter]
  rw [hfilt, hrel_pairs]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (hd5.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint (hd4.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint (hd3.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint (hd2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    Finset.filter_union, Finset.card_union_of_disjoint (hd1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- Evaluate each of the 6 blocks
  have c_bt : (S_bt.filter pred).card = if m = 2 * k then 1 else 0 := by
    by_cases hm : m = 2 * k
    · subst hm
      have hf : S_bt.filter pred = S_bt := by
        apply Finset.filter_true_of_mem
        intro p hp
        rw [Finset.mem_singleton.mp hp]
        exact intervalPoints_bot_top k (by omega) side
      simp [hf, S_bt]
    · have hf : S_bt.filter pred = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hcard
        rw [Finset.mem_singleton.mp hp] at hcard
        exact hm ((intervalPoints_bot_top k (by omega) side).symm.trans hcard).symm
      simp [hf, hm]
  have c_bL : (S_bL.filter pred).card = if m = 0 then k else 0 := by
    have heq : S_bL.filter pred = if m = 0 then S_bL else ∅ := by
      ext ⟨x, y⟩
      split_ifs with hm
      · simp only [Finset.mem_filter, S_bL, Finset.mem_product, Finset.mem_singleton, pred]
        constructor
        · exact fun h => h.1
        · rintro ⟨rfl, hy⟩; exact ⟨⟨rfl, hy⟩, by rw [intervalPoints_bot_lower k side hy, hm]⟩
      · simp only [Finset.mem_filter, S_bL, Finset.mem_product, Finset.mem_singleton, pred,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨rfl, hy⟩, hcard⟩
        rw [intervalPoints_bot_lower k side hy] at hcard
        exact hm hcard.symm
    rw [heq]
    split_ifs with hm
    · simp [S_bL, L, lowerSlots_card k (by omega) side]
    · simp
  have c_Ut : (S_Ut.filter pred).card = if m = 0 then k else 0 := by
    have heq : S_Ut.filter pred = if m = 0 then S_Ut else ∅ := by
      ext ⟨x, y⟩
      split_ifs with hm
      · simp only [Finset.mem_filter, S_Ut, Finset.mem_product, Finset.mem_singleton, pred]
        constructor
        · exact fun h => h.1
        · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, rfl⟩, by rw [intervalPoints_upper_top k side hx, hm]⟩
      · simp only [Finset.mem_filter, S_Ut, Finset.mem_product, Finset.mem_singleton, pred,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨hx, rfl⟩, hcard⟩
        rw [intervalPoints_upper_top k side hx] at hcard
        exact hm hcard.symm
    rw [heq]
    split_ifs with hm
    · simp [S_Ut, U, upperSlots_card k (by omega) side]
    · simp
  have c_E : (E.filter pred).card = if m = 0 then k * k - 2 * k + 2 else 0 := by
    have heq : E.filter pred = if m = 0 then E else ∅ := by
      ext ⟨x, y⟩
      split_ifs with hm
      · simp only [Finset.mem_filter, E, interiorEdges, Finset.mem_product, pred]
        constructor
        · exact fun h => h.1
        · rintro ⟨⟨hx, hy⟩, hrel⟩
          exact ⟨⟨⟨hx, hy⟩, hrel⟩, by rw [intervalPoints_lower_upper k side hx hy, hm]⟩
      · simp only [Finset.mem_filter, E, interiorEdges, Finset.mem_product, pred,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨hx, hy⟩, _⟩, hcard⟩
        rw [intervalPoints_lower_upper k side hx hy] at hcard
        exact hm hcard.symm
    rw [heq]
    split_ifs with hm
    · exact interiorEdges_card k hk side
    · simp
  have c_bU : (S_bU.filter pred).card =
      if m = k - 1 then 2 else if m = k - 2 then k - 2 else 0 := by
    have hbij : (S_bU.filter pred).card =
        (U.filter fun w => (if w ∈ upperEndpoints k hk side then k - 1 else k - 2) = m).card := by
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨x, w⟩ h
        simp only [Finset.mem_filter, S_bU, Finset.mem_product, Finset.mem_singleton, pred] at h ⊢
        obtain ⟨⟨rfl, hw⟩, hcard⟩ := h
        exact ⟨hw, by rw [← intervalPoints_bot_upper k hk side hw]; exact hcard⟩
      · rintro ⟨x1, w1⟩ h1 ⟨x2, w2⟩ h2 hw
        simp only [Finset.mem_filter, S_bU, Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact Prod.ext (h1.1.1.trans h2.1.1.symm) hw
      · intro w hw
        simp only [Finset.mem_filter] at hw
        refine ⟨(b, w), ?_, rfl⟩
        simp only [Finset.mem_filter, S_bU, Finset.mem_product, Finset.mem_singleton, pred]
        exact ⟨⟨trivial, hw.1⟩, by rw [intervalPoints_bot_upper k hk side (show w ∈ upperSlots k side from hw.1)]; exact hw.2⟩
    rw [hbij]
    split_ifs with hm1 hm2
    · have hf : (U.filter fun w => (if w ∈ upperEndpoints k hk side then k - 1 else k - 2) = m) =
          upperEndpoints k hk side := by
        ext w; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, h⟩; split_ifs at h with hw
          · exact hw
          · omega
        · intro hw; exact ⟨upperEndpoints_subset k hk side hw, by simp [hw, hm1]⟩
      rw [hf, upperEndpoints_card k hk side]
    · have hf : (U.filter fun w => (if w ∈ upperEndpoints k hk side then k - 1 else k - 2) = m) =
          U \ upperEndpoints k hk side := by
        ext w; simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwU, h⟩; split_ifs at h with hw
          · omega
          · exact ⟨hwU, hw⟩
        · rintro ⟨hwU, hw⟩; exact ⟨hwU, by simp [hw, hm2]⟩
      rw [hf, Finset.card_sdiff_of_subset (upperEndpoints_subset k hk side),
        upperSlots_card k (by omega) side, upperEndpoints_card k hk side]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h; split_ifs at h <;> omega
  have c_Lt : (S_Lt.filter pred).card =
      if m = k - 1 then 2 else if m = k - 2 then k - 2 else 0 := by
    have hbij : (S_Lt.filter pred).card =
        (L.filter fun u => (if u ∈ lowerEndpoints k hk side then k - 1 else k - 2) = m).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨u, y⟩ h
        simp only [Finset.mem_filter, S_Lt, Finset.mem_product, Finset.mem_singleton, pred] at h ⊢
        obtain ⟨⟨hu, rfl⟩, hcard⟩ := h
        exact ⟨hu, by rw [← intervalPoints_lower_top k hk side hu]; exact hcard⟩
      · rintro ⟨u1, y1⟩ h1 ⟨u2, y2⟩ h2 hu
        simp only [Finset.mem_filter, S_Lt, Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact Prod.ext hu (h1.1.2.trans h2.1.2.symm)
      · intro u hu
        simp only [Finset.mem_filter] at hu
        refine ⟨(u, t), ?_, rfl⟩
        simp only [Finset.mem_filter, S_Lt, Finset.mem_product, Finset.mem_singleton, pred]
        exact ⟨⟨hu.1, trivial⟩, by rw [intervalPoints_lower_top k hk side (show u ∈ lowerSlots k side from hu.1)]; exact hu.2⟩
    rw [hbij]
    split_ifs with hm1 hm2
    · have hf : (L.filter fun u => (if u ∈ lowerEndpoints k hk side then k - 1 else k - 2) = m) =
          lowerEndpoints k hk side := by
        ext u; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, h⟩; split_ifs at h with hu
          · exact hu
          · omega
        · intro hu; exact ⟨lowerEndpoints_subset k hk side hu, by simp [hu, hm1]⟩
      rw [hf, lowerEndpoints_card k hk side]
    · have hf : (L.filter fun u => (if u ∈ lowerEndpoints k hk side then k - 1 else k - 2) = m) =
          L \ lowerEndpoints k hk side := by
        ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨huL, h⟩; split_ifs at h with hu
          · omega
          · exact ⟨huL, hu⟩
        · rintro ⟨huL, hu⟩; exact ⟨huL, by simp [hu, hm2]⟩
      rw [hf, Finset.card_sdiff_of_subset (lowerEndpoints_subset k hk side),
        lowerSlots_card k (by omega) side, lowerEndpoints_card k hk side]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ h; split_ifs at h <;> omega
  rw [c_bt, c_bL, c_bU, c_Lt, c_Ut, c_E]
  unfold pathIntervalProfile
  have h2k_le : 2 * k ≤ k * k := by nlinarith
  split_ifs <;> omega

private def slotRank (k : ℕ) (side : Bool) (v : Fin (k + 1) × Bool) : ℕ :=
  if v = botSlot k side then 0
  else if v = topSlot k side then 3
  else if v.1.val % 2 = 0 then 1
  else 2

private theorem slotRank_lt_of_rel (k : ℕ) (side : Bool) {x y : Fin (k + 1) × Bool}
    (h : pathSlotRel k side x y) : slotRank k side x < slotRank k side y := by
  have hne := botSlot_ne_topSlot k side
  unfold slotRank
  rcases h with ⟨rfl, hnb⟩ | ⟨hnt, rfl⟩ | ⟨hx, hy, hxe, hyo, _⟩
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · simp [hx.1, hx.2, hy.1, hy.2, hxe, hyo]

private theorem isChain_slotRank_strict {k : ℕ} {side : Bool} :
    ∀ {w : List (Fin (k + 1) × Bool)}, w.IsChain (pathSlotRel k side) →
      (w.map (slotRank k side)).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    have hcons := List.isChain_cons_cons.mp h
    have ih := isChain_slotRank_strict hcons.2
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact slotRank_lt_of_rel k side hcons.1
    · exact lt_trans (slotRank_lt_of_rel k side hcons.1) ((List.pairwise_cons.mp ih).1 r hr')

/-- Exact closed-form chain histogram for `pathPoset k side` (`k >= 3`). -/
theorem pathPoset_chainHistogram (k : ℕ) (hk : 3 ≤ k) (side : Bool) (m : ℕ) :
    chainHistogram (pathPoset k side).before m = pathChainProfile k m := by
  rw [← chainHistogram_congr (pathSlotIso k side) m]
  let b := botSlot k side
  let t := topSlot k side
  let L := lowerSlots k side
  let U := upperSlots k side
  let E := interiorEdges k side
  have h2k_le : 2 * k ≤ k * k := by nlinarith
  match m with
  | 0 =>
    simp [chainHistogram, chainWords, pathChainProfile]
  | 1 =>
    unfold chainHistogram
    have hbij : (chainWords (pathSlotRel k side) 1).card =
        (Finset.univ : Finset (Fin (k + 1) × Bool)).card := by
      refine Finset.card_bij (fun w _ => w.headD b) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 h1 w2 h2 heq
        rw [mem_chainWords] at h1 h2
        rcases List.length_eq_one_iff.mp h1.1 with ⟨a, rfl⟩
        rcases List.length_eq_one_iff.mp h2.1 with ⟨c, rfl⟩
        simpa using heq
      · intro a _
        refine ⟨[a], (mem_chainWords _ _ _).mpr ⟨rfl, List.isChain_singleton a⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp [pathChainProfile]; omega
  | 2 =>
    unfold chainHistogram
    have hbij : (chainWords (pathSlotRel k side) 2).card =
        (Finset.univ.filter fun p : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) =>
          pathSlotRel k side p.1 p.2).card := by
      refine Finset.card_bij (fun w _ => (w.getD 0 b, w.getD 1 b)) ?_ ?_ ?_
      · intro w hw
        rw [mem_chainWords] at hw
        rcases hw with ⟨hlen, hch⟩
        match w with
        | [x, y] =>
          simp only [List.isChain_cons_cons] at hch
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch.1⟩
      · intro w1 h1 w2 h2 heq
        rw [mem_chainWords] at h1 h2
        match w1, w2 with
        | [x1, y1], [x2, y2] =>
          have h12 := Prod.mk.inj heq
          simp only [List.getD_cons_zero, List.getD_cons_succ] at h12
          rw [h12.1, h12.2]
      · rintro ⟨x, y⟩ hp
        have hrel := (Finset.mem_filter.mp hp).2
        refine ⟨[x, y], (mem_chainWords _ _ _).mpr ⟨rfl, ?_⟩, rfl⟩
        simp [hrel]
    rw [hbij]
    -- Total comparable pairs = sum of intervalAbundance = (k^2 + 2) + (2k - 4) + 4 + 1 = k^2 + 2k + 3
    have htot : (Finset.univ.filter fun p : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) =>
        pathSlotRel k side p.1 p.2).card =
        ∑ r ∈ Finset.range (2 * k + 3), intervalAbundance (pathSlotRel k side) r := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun p : (Fin (k + 1) × Bool) × (Fin (k + 1) × Bool) =>
          pathSlotRel k side p.1 p.2)
        (t := Finset.range (2 * k + 3))
        (f := fun p => (intervalPoints (pathSlotRel k side) p.1 p.2).card)
        (fun p _ => by
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          have hle := Finset.card_le_univ (intervalPoints (pathSlotRel k side) p.1 p.2)
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
          omega)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      unfold intervalAbundance
      congr 1; ext p; simp [Finset.mem_filter]
    rw [htot]
    have hterms : ∀ r, intervalAbundance (pathSlotRel k side) r = pathIntervalProfile k r := by
      intro r
      rw [intervalAbundance_congr (pathSlotIso k side) r]
      exact pathPoset_intervalAbundance k hk side r
    simp_rw [hterms]
    have hsum : (∑ r ∈ Finset.range (2 * k + 3), pathIntervalProfile k r) =
        pathIntervalProfile k 0 + pathIntervalProfile k (k - 2) +
        pathIntervalProfile k (k - 1) + pathIntervalProfile k (2 * k) := by
      let S4 : Finset ℕ := {0, k - 2, k - 1, 2 * k}
      have hsub : S4 ⊆ Finset.range (2 * k + 3) := by
        intro r hr; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hr
        rw [Finset.mem_range]; rcases hr with rfl | rfl | rfl | rfl <;> omega
      rw [← Finset.sum_subset hsub (fun r _ hr => by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [pathIntervalProfile, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2])]
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    rw [hsum]
    have p0 : pathIntervalProfile k 0 = k * k + 2 := by simp [pathIntervalProfile]
    have pk2 : pathIntervalProfile k (k - 2) = 2 * k - 4 := by
      unfold pathIntervalProfile; split_ifs <;> omega
    have pk1 : pathIntervalProfile k (k - 1) = 4 := by
      unfold pathIntervalProfile; split_ifs <;> omega
    have p2k : pathIntervalProfile k (2 * k) = 1 := by
      unfold pathIntervalProfile; split_ifs <;> omega
    rw [p0, pk2, pk1, p2k]
    simp only [pathChainProfile]
    omega
  | 3 =>
    unfold chainHistogram
    -- 3-chains split into 4 disjoint classes by their 3 strictly increasing ranks in {0, 1, 2, 3}:
    -- (0, 1, 3): k, (0, 2, 3): k, (0, 1, 2): E, (1, 2, 3): E.
    let C1 := L.image fun u => [b, u, t]
    let C2 := U.image fun w => [b, w, t]
    let C3 := E.image fun p => [b, p.1, p.2]
    let C4 := E.image fun p => [p.1, p.2, t]
    have hcw : chainWords (pathSlotRel k side) 3 = C1 ∪ C2 ∪ C3 ∪ C4 := by
      ext w
      rw [mem_chainWords]
      simp only [Finset.mem_union, C1, C2, C3, C4, Finset.mem_image, L, U, E, interiorEdges,
        mem_lowerSlots, mem_upperSlots, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hlen, hch⟩
        match w with
        | [x, y, z] =>
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
          have r1 := slotRank_lt_of_rel k side hch.1
          have r2 := slotRank_lt_of_rel k side hch.2
          have r_le : slotRank k side z ≤ 3 := by unfold slotRank; split_ifs <;> omega
          by_cases hxb : x = b
          · subst hxb
            by_cases hzt : z = t
            · subst hzt
              have hy_int : IsSlotInterior k side y :=
                ⟨fun h => pathSlotRel_irrefl k side _ (h ▸ hch.1),
                 fun h => pathSlotRel_irrefl k side _ (h ▸ hch.2)⟩
              by_cases hp : y.1.val % 2 = 0
              · exact Or.inl (Or.inl (Or.inl ⟨y, ⟨hy_int, hp⟩, rfl⟩))
              · exact Or.inl (Or.inl (Or.inr ⟨y, ⟨hy_int, by omega⟩, rfl⟩))
            · rcases hch.2 with ⟨hyb, _⟩ | ⟨_, hzt'⟩ | ⟨hy, hz, hye, hzo, hnm⟩
              · exact (pathSlotRel_irrefl k side _ (hyb ▸ hch.1)).elim
              · exact (hzt hzt').elim
              · exact Or.inl (Or.inr ⟨(y, z), ⟨⟨⟨hy, hye⟩, ⟨hz, hzo⟩⟩,
                  Or.inr (Or.inr ⟨hy, hz, hye, hzo, hnm⟩)⟩, rfl⟩)
          · have hzt : z = t := by
              by_contra hne
              have hx_ge : 1 ≤ slotRank k side x := by
                unfold slotRank; dsimp [b] at hxb; split_ifs with h1 h2 <;> simp_all
              have hz_le : slotRank k side z ≤ 2 := by
                unfold slotRank; dsimp [t] at hne; split_ifs with h1 h2 <;> simp_all
              omega
            subst hzt
            rcases hch.1 with ⟨hxb', _⟩ | ⟨_, hyt⟩ | ⟨hx, hy, hxe, hyo, hnm⟩
            · exact (hxb hxb').elim
            · exact (pathSlotRel_irrefl k side _ (hyt ▸ hch.2)).elim
            · exact Or.inr ⟨(x, y), ⟨⟨⟨hx, hxe⟩, ⟨hy, hyo⟩⟩,
                Or.inr (Or.inr ⟨hx, hy, hxe, hyo, hnm⟩)⟩, rfl⟩
      · rintro (((⟨u, ⟨hu, _⟩, rfl⟩ | ⟨u, ⟨hu, _⟩, rfl⟩) | ⟨⟨u, v⟩, ⟨⟨⟨hu, _⟩, _⟩, hrel⟩, rfl⟩) |
          ⟨⟨u, v⟩, ⟨⟨_, ⟨hv, _⟩⟩, hrel⟩, rfl⟩)
        · have h1 : pathSlotRel k side b u := Or.inl ⟨rfl, hu.1⟩
          have h2 : pathSlotRel k side u t := Or.inr (Or.inl ⟨hu.2, rfl⟩)
          exact ⟨rfl, by simp [h1, h2]⟩
        · have h1 : pathSlotRel k side b u := Or.inl ⟨rfl, hu.1⟩
          have h2 : pathSlotRel k side u t := Or.inr (Or.inl ⟨hu.2, rfl⟩)
          exact ⟨rfl, by simp [h1, h2]⟩
        · have h1 : pathSlotRel k side b u := Or.inl ⟨rfl, hu.1⟩
          exact ⟨rfl, by simp [h1, hrel]⟩
        · have h2 : pathSlotRel k side v t := Or.inr (Or.inl ⟨hv.2, rfl⟩)
          exact ⟨rfl, by simp [hrel, h2]⟩
    have hd12 : Disjoint C1 C2 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [C1, C2, L, U, lowerSlots, upperSlots, Finset.mem_image, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨u, hu, rfl⟩; rcases h2 with ⟨v, hv, heq⟩
      have : v = u := by simpa using heq
      subst this; omega
    have hd123 : Disjoint (C1 ∪ C2) C3 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_union, C1, C2, C3, E, interiorEdges, mem_upperSlots, IsSlotInterior,
        Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases h2 with ⟨⟨u, v⟩, hv, rfl⟩
      rcases h1 with ⟨x, _, heq⟩ | ⟨x, _, heq⟩ <;>
        (have : t = v := (List.cons.inj (List.cons.inj (List.cons.inj heq).2).2).1
         exact hv.1.2.1.2 this.symm)
    have hd1234 : Disjoint (C1 ∪ C2 ∪ C3) C4 := by
      rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_union, C1, C2, C3, C4, E, interiorEdges, mem_lowerSlots, IsSlotInterior,
        Finset.mem_image, Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases h2 with ⟨⟨u, v⟩, hu, rfl⟩
      rcases h1 with (⟨x, _, heq⟩ | ⟨x, _, heq⟩) | ⟨⟨x, y⟩, _, heq⟩ <;>
        (have : b = u := (List.cons.inj heq).1
         exact hu.1.1.1.1 this.symm)
    rw [hcw, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
      Finset.card_union_of_disjoint hd12]
    have ic1 : C1.card = k := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      exact lowerSlots_card k (by omega) side
    have ic2 : C2.card = k := by
      rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]
      exact upperSlots_card k (by omega) side
    have ic3 : C3.card = k * k - 2 * k + 2 := by
      rw [Finset.card_image_of_injective _ (fun p q h => by
        have h1 := List.cons.inj (List.cons.inj h).2
        exact Prod.ext h1.1 (List.cons.inj h1.2).1)]
      exact interiorEdges_card k hk side
    have ic4 : C4.card = k * k - 2 * k + 2 := by
      rw [Finset.card_image_of_injective _ (fun p q h => by
        have h1 := List.cons.inj h
        exact Prod.ext h1.1 (List.cons.inj h1.2).1)]
      exact interiorEdges_card k hk side
    rw [ic1, ic2, ic3, ic4]
    simp only [pathChainProfile]
    have hmul : 2 * k * k = 2 * (k * k) := by ring
    rw [hmul]
    omega
  | 4 =>
    unfold chainHistogram
    have hcw : chainWords (pathSlotRel k side) 4 = E.image fun p => [b, p.1, p.2, t] := by
      ext w
      rw [mem_chainWords]
      simp only [Finset.mem_image, E, interiorEdges, mem_lowerSlots, mem_upperSlots, Finset.mem_filter,
        Finset.mem_product]
      constructor
      · rintro ⟨hlen, hch⟩
        match w with
        | [w0, w1, w2, w3] =>
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
          have r01 := slotRank_lt_of_rel k side hch.1
          have r12 := slotRank_lt_of_rel k side hch.2.1
          have r23 := slotRank_lt_of_rel k side hch.2.2
          have r3 : slotRank k side w3 ≤ 3 := by unfold slotRank; split_ifs <;> omega
          have hw0 : w0 = b := by
            by_contra hne
            have : 1 ≤ slotRank k side w0 := by unfold slotRank; dsimp [b] at hne; split_ifs <;> simp_all
            omega
          have hw3 : w3 = t := by
            by_contra hne
            have : slotRank k side w3 ≤ 2 := by unfold slotRank; dsimp [t] at hne; split_ifs <;> simp_all
            omega
          subst hw0; subst hw3
          rcases hch.2.1 with ⟨h1b, _⟩ | ⟨_, h2t⟩ | ⟨h1, h2, h1e, h2o, hnm⟩
          · exact (pathSlotRel_irrefl k side _ (h1b ▸ hch.1)).elim
          · exact (pathSlotRel_irrefl k side _ (h2t ▸ hch.2.2)).elim
          · exact ⟨(w1, w2), ⟨⟨⟨h1, h1e⟩, ⟨h2, h2o⟩⟩,
              Or.inr (Or.inr ⟨h1, h2, h1e, h2o, hnm⟩)⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨⟨hu, _⟩, ⟨hv, _⟩⟩, hrel⟩, rfl⟩
        have hbu : pathSlotRel k side b u := Or.inl ⟨rfl, hu.1⟩
        have hvt : pathSlotRel k side v t := Or.inr (Or.inl ⟨hv.2, rfl⟩)
        exact ⟨rfl, by simp [hbu, hrel, hvt]⟩
    rw [hcw, Finset.card_image_of_injective _ (fun p q h => by
      have h1 := List.cons.inj (List.cons.inj h).2
      exact Prod.ext h1.1 (List.cons.inj h1.2).1), interiorEdges_card k hk side]
    rfl
  | m + 5 =>
    change (chainWords (pathSlotRel k side) (m + 5)).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_chainWords] at hw
    have hpw := isChain_slotRank_strict hw.2
    have hnd : (w.map (slotRank k side)).Nodup := hpw.imp ne_of_lt
    have hsub : (w.map (slotRank k side)).toFinset ⊆ Finset.range 4 := by
      intro r hr
      rcases List.mem_map.mp (List.mem_toFinset.mp hr) with ⟨v, _, rfl⟩
      rw [Finset.mem_range]
      unfold slotRank; split_ifs <;> omega
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hw.1, Finset.card_range] at hle
    omega

private abbrev PosetAntichain {α : Type*} (r : α → α → Prop) (s : Finset α) : Prop :=
  DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain r s

private theorem mixed_antichain_structure (k : ℕ) (side : Bool)
    {A : Finset (Fin (k + 1) × Bool)} (hA : PosetAntichain (pathSlotRel k side) A)
    (hL : (A ∩ lowerSlots k side).Nonempty) (hU : (A ∩ upperSlots k side).Nonempty) :
    (botSlot k side ∉ A ∧ topSlot k side ∉ A) ∧
    (∀ u ∈ A ∩ lowerSlots k side, ∀ w ∈ A ∩ upperSlots k side, pathMissingEdge u w) ∧
    ((A ∩ lowerSlots k side).card ≤ 2 ∧ (A ∩ upperSlots k side).card ≤ 2) ∧
    ¬ ((A ∩ lowerSlots k side).card = 2 ∧ (A ∩ upperSlots k side).card = 2) := by
  obtain ⟨u0, hu0⟩ := hL
  obtain ⟨w0, hw0⟩ := hU
  have hnb : botSlot k side ∉ A := by
    intro hb
    have hu0A := (Finset.mem_inter.mp hu0).1
    have hu0_int := (mem_lowerSlots.mp (Finset.mem_inter.mp hu0).2).1
    exact hA _ hb _ hu0A (Or.inl ⟨rfl, hu0_int.1⟩)
  have hnt : topSlot k side ∉ A := by
    intro ht
    have hu0A := (Finset.mem_inter.mp hu0).1
    have hu0_int := (mem_lowerSlots.mp (Finset.mem_inter.mp hu0).2).1
    exact hA _ hu0A _ ht (Or.inr (Or.inl ⟨hu0_int.2, rfl⟩))
  have hmiss : ∀ u ∈ A ∩ lowerSlots k side, ∀ w ∈ A ∩ upperSlots k side, pathMissingEdge u w := by
    intro u hu w hw
    have huA := (Finset.mem_inter.mp hu).1
    have huL := mem_lowerSlots.mp (Finset.mem_inter.mp hu).2
    have hwA := (Finset.mem_inter.mp hw).1
    have hwU := mem_upperSlots.mp (Finset.mem_inter.mp hw).2
    by_contra hnm
    exact hA u huA w hwA (Or.inr (Or.inr ⟨huL.1, hwU.1, huL.2, hwU.2, hnm⟩))
  have hL_sub : A ∩ lowerSlots k side ⊆ missNeighbors k side w0 := by
    intro u hu
    have hm := hmiss u hu w0 hw0
    exact mem_missNeighbors.mpr ⟨(mem_lowerSlots.mp (Finset.mem_inter.mp hu).2).1, ⟨hm.1.symm, hm.2.symm⟩⟩
  have hU_sub : A ∩ upperSlots k side ⊆ missNeighbors k side u0 := by
    intro w hw
    exact mem_missNeighbors.mpr ⟨(mem_upperSlots.mp (Finset.mem_inter.mp hw).2).1, hmiss u0 hu0 w hw⟩
  have hmiss_le2 : ∀ v : Fin (k + 1) × Bool, (missNeighbors k side v).card ≤ 2 := by
    intro ⟨⟨l, hl⟩, r⟩
    have hsub : missNeighbors k side (⟨l, hl⟩, r) ⊆
        {(⟨l - 1, by omega⟩, r), (⟨min (l + 1) k, by omega⟩, r)} := by
      intro ⟨⟨m, hm⟩, b⟩ h
      have h' := (mem_missNeighbors.mp h).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
      rcases h'.2 with h1 | h2
      · dsimp at h1; exact Or.inr ⟨by omega, h'.1.symm⟩
      · dsimp at h2; exact Or.inl ⟨by omega, h'.1.symm⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hL_le2 : (A ∩ lowerSlots k side).card ≤ 2 :=
    (Finset.card_le_card hL_sub).trans (hmiss_le2 w0)
  have hU_le2 : (A ∩ upperSlots k side).card ≤ 2 :=
    (Finset.card_le_card hU_sub).trans (hmiss_le2 u0)
  have hno22 : ¬ ((A ∩ lowerSlots k side).card = 2 ∧ (A ∩ upperSlots k side).card = 2) := by
    rintro ⟨hLc, hUc⟩
    obtain ⟨u1, u2, hu12, hLeq⟩ := Finset.card_eq_two.mp hLc
    obtain ⟨w1, w2, hw12, hUeq⟩ := Finset.card_eq_two.mp hUc
    have m11 := hmiss u1 (hLeq ▸ by simp) w1 (hUeq ▸ by simp)
    have m12 := hmiss u1 (hLeq ▸ by simp) w2 (hUeq ▸ by simp)
    have m21 := hmiss u2 (hLeq ▸ by simp) w1 (hUeq ▸ by simp)
    have m22 := hmiss u2 (hLeq ▸ by simp) w2 (hUeq ▸ by simp)
    have hrow_u : u1.2 = u2.2 := m11.1.trans m21.1.symm
    have hrow_w : w1.2 = w2.2 := m11.1.symm.trans m12.1
    have hne_u : u1.1.val ≠ u2.1.val := fun h => hu12 (Prod.ext (Fin.ext h) hrow_u)
    have hne_w : w1.1.val ≠ w2.1.val := fun h => hw12 (Prod.ext (Fin.ext h) hrow_w)
    have d11 := m11.2; have d12 := m12.2; have d21 := m21.2; have d22 := m22.2
    omega
  exact ⟨⟨hnb, hnt⟩, hmiss, ⟨hL_le2, hU_le2⟩, hno22⟩

/-- Exact closed-form antichain histogram for `pathPoset k side` (`k >= 3`), valid for ALL `m : ℕ`. -/
theorem pathPoset_antichainHistogram (k : ℕ) (hk : 3 ≤ k) (side : Bool) (m : ℕ) :
    antichainHistogram (pathPoset k side).before m = pathAntichainProfile k m := by
  rw [← antichainHistogram_congr (pathSlotIso k side) m]
  let b := botSlot k side
  let t := topSlot k side
  let L := lowerSlots k side
  let U := upperSlots k side
  have hLU_disj : Disjoint L U := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rw [mem_lowerSlots] at h1; rw [mem_upperSlots] at h2; omega
  have hL_anti : ∀ A ⊆ L, PosetAntichain (pathSlotRel k side) A := by
    intro A hA x hx y hy hrel
    have hx' := mem_lowerSlots.mp (hA hx)
    have hy' := mem_lowerSlots.mp (hA hy)
    rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, hyo, _⟩
    · exact hx'.1.1 hb
    · exact hy'.1.2 ht
    · omega
  have hU_anti : ∀ A ⊆ U, PosetAntichain (pathSlotRel k side) A := by
    intro A hA x hx y hy hrel
    have hx' := mem_upperSlots.mp (hA hx)
    have hy' := mem_upperSlots.mp (hA hy)
    rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, hxe, _, _⟩
    · exact hx'.1.1 hb
    · exact hy'.1.2 ht
    · omega
  have hA_split : ∀ A : Finset (Fin (k + 1) × Bool), b ∉ A → t ∉ A →
      A = (A ∩ L) ∪ (A ∩ U) := by
    intro A hnb hnt
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, L, U, mem_lowerSlots, mem_upperSlots, IsSlotInterior]
    constructor
    · intro hv
      have hv_int : v ≠ b ∧ v ≠ t := ⟨fun h => hnb (h ▸ hv), fun h => hnt (h ▸ hv)⟩
      by_cases hp : v.1.val % 2 = 0
      · exact Or.inl ⟨hv, hv_int, hp⟩
      · exact Or.inr ⟨hv, hv_int, by omega⟩
    · rintro (h | h) <;> exact h.1
  rcases m with _ | _ | m
  · change (((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard 0).filter
        (PosetAntichain (pathSlotRel k side))).card = 1
    have hf : ((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard 0).filter
        (PosetAntichain (pathSlotRel k side)) = {∅} := by
      ext A
      simp only [Finset.mem_filter, Finset.powersetCard_zero, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => (Finset.notMem_empty a (h ▸ ha)).elim⟩⟩
    rw [hf, Finset.card_singleton]
  · change (((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard 1).filter
        (PosetAntichain (pathSlotRel k side))).card = 2 * k + 2
    have hf : ((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard 1).filter
        (PosetAntichain (pathSlotRel k side)) = (Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard 1 := by
      apply Finset.filter_true_of_mem
      intro A hA
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2
      intro a ha b' hb'
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb']
      exact pathSlotRel_irrefl k side x
    rw [hf, Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Nat.choose_one_right]
    omega
  · -- For size m + 2 >= 2, neither bot nor top can appear in any antichain!
    have hno_bounds : ∀ A ∈ ((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard (m + 2)).filter
        (PosetAntichain (pathSlotRel k side)), b ∉ A ∧ t ∉ A := by
      intro A hA
      have ⟨hcard, hanti⟩ := Finset.mem_filter.mp hA
      have hc := (Finset.mem_powersetCard.mp hcard).2
      constructor
      · intro hb
        have hgt : 1 < A.card := by omega
        obtain ⟨x, hxA, hxb⟩ := Finset.exists_mem_ne hgt b
        exact hanti b hb x hxA (Or.inl ⟨rfl, hxb⟩)
      · intro ht
        have hgt : 1 < A.card := by omega
        obtain ⟨x, hxA, hxt⟩ := Finset.exists_mem_ne hgt t
        exact hanti x hxA t ht (Or.inr (Or.inl ⟨hxt, rfl⟩))
    let PureL := L.powersetCard (m + 2)
    let PureU := U.powersetCard (m + 2)
    let Mixed := (((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard (m + 2)).filter
      (PosetAntichain (pathSlotRel k side))).filter fun A => (A ∩ L).Nonempty ∧ (A ∩ U).Nonempty
    have hpart : ((Finset.univ : Finset (Fin (k + 1) × Bool)).powersetCard (m + 2)).filter
        (PosetAntichain (pathSlotRel k side)) = PureL ∪ PureU ∪ Mixed := by
      ext A
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, PureL, PureU, Mixed]
      constructor
      · rintro ⟨hc, hanti⟩
        have ⟨hnb, hnt⟩ := hno_bounds A (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hanti⟩)
        have hsp := hA_split A hnb hnt
        by_cases hLne : (A ∩ L).Nonempty
        · by_cases hUne : (A ∩ U).Nonempty
          · exact Or.inr ⟨⟨hc, hanti⟩, hLne, hUne⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hUne
            rw [hUne, Finset.union_empty] at hsp
            exact Or.inl (Or.inl ⟨by rw [hsp]; exact Finset.inter_subset_right, hc⟩)
        · rw [Finset.not_nonempty_iff_eq_empty] at hLne
          rw [hLne, Finset.empty_union] at hsp
          exact Or.inl (Or.inr ⟨by rw [hsp]; exact Finset.inter_subset_right, hc⟩)
      · rintro ((⟨hsub, hc⟩ | ⟨hsub, hc⟩) | ⟨h, _⟩)
        · exact ⟨hc, hL_anti A hsub⟩
        · exact ⟨hc, hU_anti A hsub⟩
        · exact h
    have hdLU : Disjoint PureL PureU := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have h1' := Finset.mem_powersetCard.mp h1
      have h2' := Finset.mem_powersetCard.mp h2
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact Finset.disjoint_left.mp hLU_disj (h1'.1 hx) (h2'.1 hx)
    have hdMix : Disjoint (PureL ∪ PureU) Mixed := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hLsub | hUsub
      · obtain ⟨x, hx⟩ := h2'.2
        exact Finset.disjoint_left.mp hLU_disj
          ((Finset.mem_powersetCard.mp hLsub).1 (Finset.mem_inter.mp hx).1)
          (Finset.mem_inter.mp hx).2
      · obtain ⟨x, hx⟩ := h2'.1
        exact Finset.disjoint_left.mp hLU_disj
          (Finset.mem_inter.mp hx).2
          ((Finset.mem_powersetCard.mp hUsub).1 (Finset.mem_inter.mp hx).1)
    unfold antichainHistogram
    rw [hpart, Finset.card_union_of_disjoint hdMix, Finset.card_union_of_disjoint hdLU,
      Finset.card_powersetCard, Finset.card_powersetCard,
      lowerSlots_card k (by omega) side, upperSlots_card k (by omega) side]
    rcases m with _ | _ | m'
    · -- Mixed size 2: bijects with missing edges {(u, w) ∈ L × U | pathMissingEdge u w}
      have hmix2 : Mixed.card = 2 * k - 2 := by
        let MEdges := (L ×ˢ U).filter fun p => pathMissingEdge p.1 p.2
        have hbij : MEdges.card = Mixed.card := by
          refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin (k + 1) × Bool))) ?_ ?_ ?_
          · rintro ⟨u, w⟩ hp
            simp only [MEdges, Finset.mem_filter, Finset.mem_product] at hp
            have hne : u ≠ w := fun h => Finset.disjoint_left.mp hLU_disj hp.1.1 (h ▸ hp.1.2)
            have hanti : PosetAntichain (pathSlotRel k side) {u, w} := by
              intro a ha c hc hrel
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
              have hu' := mem_lowerSlots.mp hp.1.1
              have hw' := mem_upperSlots.mp hp.1.2
              rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
              · exact pathSlotRel_irrefl k side _ hrel
              · rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, _, hnm⟩
                · exact hu'.1.1 hb
                · exact hw'.1.2 ht
                · exact hnm hp.2
              · rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, hwe, _, _⟩
                · exact hw'.1.1 hb
                · exact hu'.1.2 ht
                · omega
              · exact pathSlotRel_irrefl k side _ hrel
            have hiL : ({u, w} : Finset _) ∩ L = {u} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxL⟩
                · rfl
                · exact (Finset.disjoint_left.mp hLU_disj hxL hp.1.2).elim
              · rintro rfl; exact ⟨Or.inl rfl, hp.1.1⟩
            have hiU : ({u, w} : Finset _) ∩ U = {w} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxU⟩
                · exact (Finset.disjoint_left.mp hLU_disj hp.1.1 hxU).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hp.1.2⟩
            simp only [Mixed, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, hiL, hiU]
            exact ⟨⟨Finset.card_pair hne, hanti⟩, Finset.singleton_nonempty u,
              Finset.singleton_nonempty w⟩
          · rintro ⟨u1, w1⟩ h1 ⟨u2, w2⟩ h2 heq
            simp only [MEdges, Finset.mem_filter, Finset.mem_product] at h1 h2
            have hiL : ∀ (u w : Fin (k + 1) × Bool), u ∈ L → w ∈ U → ({u, w} : Finset _) ∩ L = {u} := by
              intro u w hu hw; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxL⟩
                · rfl
                · exact (Finset.disjoint_left.mp hLU_disj hxL hw).elim
              · rintro rfl; exact ⟨Or.inl rfl, hu⟩
            have hiU : ∀ (u w : Fin (k + 1) × Bool), u ∈ L → w ∈ U → ({u, w} : Finset _) ∩ U = {w} := by
              intro u w hu hw; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxU⟩
                · exact (Finset.disjoint_left.mp hLU_disj hu hxU).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hw⟩
            have hu : ({u1} : Finset _) = {u2} := by
              rw [← hiL u1 w1 h1.1.1 h1.1.2, ← hiL u2 w2 h2.1.1 h2.1.2, heq]
            have hw : ({w1} : Finset _) = {w2} := by
              rw [← hiU u1 w1 h1.1.1 h1.1.2, ← hiU u2 w2 h2.1.1 h2.1.2, heq]
            exact Prod.ext (Finset.singleton_injective hu) (Finset.singleton_injective hw)
          · intro A hA
            have hM := Finset.mem_filter.mp hA
            have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM.1).1).2
            have hanti := (Finset.mem_filter.mp hM.1).2
            have hst := mixed_antichain_structure k side hanti hM.2.1 hM.2.2
            have hsp := hA_split A hst.1.1 hst.1.2
            have hd : Disjoint (A ∩ L) (A ∩ U) :=
              hLU_disj.mono Finset.inter_subset_right Finset.inter_subset_right
            have hsum := Finset.card_union_of_disjoint hd
            rw [← hsp, hAc] at hsum
            have hLpos := hM.2.1.card_pos
            have hUpos := hM.2.2.card_pos
            have hL1 : (A ∩ L).card = 1 := by omega
            have hU1 : (A ∩ U).card = 1 := by omega
            obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hL1
            obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hU1
            have hu_mem : u ∈ A ∩ L := huEq ▸ Finset.mem_singleton_self u
            have hw_mem : w ∈ A ∩ U := hwEq ▸ Finset.mem_singleton_self w
            refine ⟨(u, w), ?_, ?_⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨(Finset.mem_inter.mp hu_mem).2, (Finset.mem_inter.mp hw_mem).2⟩,
                hst.2.1 u hu_mem w hw_mem⟩
            · rw [hsp, huEq, hwEq, Finset.singleton_union]
        rw [← hbij]
        unfold MEdges
        rw [Finset.card_filter, Finset.sum_product]
        have hrow : ∀ u ∈ L, (∑ w ∈ U, if pathMissingEdge u w then 1 else 0) =
            if u ∈ lowerEndpoints k hk side then 1 else 2 := by
          intro u hu
          rw [← Finset.card_filter]
          have hf : U.filter (fun w => pathMissingEdge u w) = missNeighbors k side u := by
            ext w
            rw [Finset.mem_filter, mem_upperSlots, mem_missNeighbors]
            constructor
            · exact fun h => ⟨h.1.1, h.2⟩
            · rintro ⟨hw_int, hm⟩
              have hue := (mem_lowerSlots.mp hu).2
              have hwo : w.1.val % 2 = 1 := by have := hm.2; omega
              exact ⟨⟨hw_int, hwo⟩, hm⟩
          rw [hf]
          exact lower_miss_card k hk side hu
        rw [Finset.sum_congr rfl hrow, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
        have hf1 : L.filter (fun u => u ∈ lowerEndpoints k hk side) = lowerEndpoints k hk side := by
          ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun h => lowerEndpoints_subset k hk side h
        have hf2 : L.filter (fun u => u ∉ lowerEndpoints k hk side) = L \ lowerEndpoints k hk side := by
          ext u; simp [Finset.mem_sdiff]
        rw [hf1, hf2, lowerEndpoints_card k hk side,
          Finset.card_sdiff_of_subset (lowerEndpoints_subset k hk side),
          lowerSlots_card k (by omega) side, lowerEndpoints_card k hk side]
        omega
      rw [hmix2]
      simp [pathAntichainProfile]
      omega
    · -- Mixed size 3: bijects with degree-2 interior vertices (2-edge stars in H)
      have hmix3 : Mixed.card = 2 * k - 4 := by
        let Deg2 := (L \ lowerEndpoints k hk side) ∪ (U \ upperEndpoints k hk side)
        have hbij : Deg2.card = Mixed.card := by
          refine Finset.card_bij (fun v _ => insert v (missNeighbors k side v)) ?_ ?_ ?_
          · intro v hv
            have hdeg2 : (missNeighbors k side v).card = 2 := by
              rcases Finset.mem_union.mp hv with hvL | hvU
              · have h := Finset.mem_sdiff.mp hvL
                simpa [h.2] using lower_miss_card k hk side h.1
              · have h := Finset.mem_sdiff.mp hvU
                simpa [h.2] using upper_miss_card k hk side h.1
            have hv_not : v ∉ missNeighbors k side v := by
              simp [mem_missNeighbors, pathMissingEdge]
            have hcard3 : (insert v (missNeighbors k side v)).card = 3 := by
              rw [Finset.card_insert_of_notMem hv_not, hdeg2]
            have hanti : PosetAntichain (pathSlotRel k side) (insert v (missNeighbors k side v)) := by
              intro a ha c hc hrel
              rcases Finset.mem_union.mp hv with hvL | hvU
              · have hvL' := (Finset.mem_sdiff.mp hvL).1
                have hv_int := mem_lowerSlots.mp hvL'
                have hmU := missNeighbors_subset_upper k side hvL'
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                · exact pathSlotRel_irrefl k side _ hrel
                · have hcm := mem_missNeighbors.mp hc'
                  rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, _, hnm⟩
                  · exact hv_int.1.1 hb
                  · exact hcm.1.2 ht
                  · exact hnm hcm.2
                · have ham := mem_upperSlots.mp (hmU ha')
                  rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, h1, _, _⟩
                  · exact ham.1.1 hb
                  · exact hv_int.1.2 ht
                  · omega
                · exact hU_anti _ hmU a ha' c hc' hrel
              · have hvU' := (Finset.mem_sdiff.mp hvU).1
                have hv_int := mem_upperSlots.mp hvU'
                have hmL := missNeighbors_subset_lower k side hvU'
                rcases Finset.mem_insert.mp ha with rfl | ha' <;>
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                · exact pathSlotRel_irrefl k side _ hrel
                · have hcm := mem_lowerSlots.mp (hmL hc')
                  rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, h1, _, _⟩
                  · exact hv_int.1.1 hb
                  · exact hcm.1.2 ht
                  · omega
                · have ham := mem_missNeighbors.mp ha'
                  rcases hrel with ⟨hb, _⟩ | ⟨_, ht⟩ | ⟨_, _, _, _, hnm⟩
                  · exact ham.1.1 hb
                  · exact hv_int.1.2 ht
                  · exact hnm ⟨ham.2.1.symm, ham.2.2.symm⟩
                · exact hL_anti _ hmL a ha' c hc' hrel
            have hne_m : (missNeighbors k side v).Nonempty :=
              Finset.card_pos.mp (by omega)
            obtain ⟨w, hw⟩ := hne_m
            have hLU_ne : ((insert v (missNeighbors k side v)) ∩ L).Nonempty ∧
                ((insert v (missNeighbors k side v)) ∩ U).Nonempty := by
              rcases Finset.mem_union.mp hv with hvL | hvU
              · exact ⟨⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp hvL).1⟩⟩,
                  ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw,
                    missNeighbors_subset_upper k side (Finset.mem_sdiff.mp hvL).1 hw⟩⟩⟩
              · exact ⟨⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hw,
                    missNeighbors_subset_lower k side (Finset.mem_sdiff.mp hvU).1 hw⟩⟩,
                  ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, (Finset.mem_sdiff.mp hvU).1⟩⟩⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩, hanti⟩, hLU_ne⟩
          · intro v1 h1 v2 h2 heq
            have huniq : ∀ v ∈ Deg2,
                (insert v (missNeighbors k side v) ∩ L).card = 1 ∧
                  insert v (missNeighbors k side v) ∩ L = {v} ∨
                (insert v (missNeighbors k side v) ∩ U).card = 1 ∧
                  insert v (missNeighbors k side v) ∩ U = {v} := by
              intro v hv
              rcases Finset.mem_union.mp hv with hvL | hvU
              · left
                have hvL' := (Finset.mem_sdiff.mp hvL).1
                have hi : insert v (missNeighbors k side v) ∩ L = {v} := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | hxm, hxL⟩
                    · rfl
                    · exact (Finset.disjoint_left.mp hLU_disj hxL
                        (missNeighbors_subset_upper k side hvL' hxm)).elim
                  · rintro rfl; exact ⟨Or.inl rfl, hvL'⟩
                exact ⟨by rw [hi, Finset.card_singleton], hi⟩
              · right
                have hvU' := (Finset.mem_sdiff.mp hvU).1
                have hi : insert v (missNeighbors k side v) ∩ U = {v} := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | hxm, hxU⟩
                    · rfl
                    · exact (Finset.disjoint_left.mp hLU_disj
                        (missNeighbors_subset_lower k side hvU' hxm) hxU).elim
                  · rintro rfl; exact ⟨Or.inl rfl, hvU'⟩
                exact ⟨by rw [hi, Finset.card_singleton], hi⟩
            rcases huniq v1 h1 with ⟨_, eq1⟩ | ⟨_, eq1⟩ <;>
              rcases huniq v2 h2 with ⟨_, eq2⟩ | ⟨_, eq2⟩
            · have : ({v1} : Finset _) = {v2} := eq1.symm.trans (by rw [heq]; exact eq2)
              exact Finset.singleton_injective this
            · exfalso
              have h1d := (Finset.mem_sdiff.mp (by
                rcases Finset.mem_union.mp h1 with hL1 | hU1
                · exact hL1
                · have hv1U := (Finset.mem_sdiff.mp hU1).1
                  have hv1L : v1 ∈ L := by
                    have : v1 ∈ insert v1 (missNeighbors k side v1) ∩ L := eq1 ▸ Finset.mem_singleton_self v1
                    exact (Finset.mem_inter.mp this).2
                  exact (Finset.disjoint_left.mp hLU_disj hv1L hv1U).elim)).1
              have h1m : (missNeighbors k side v1).card = 2 := by
                rcases Finset.mem_union.mp h1 with hL1 | hU1
                · simpa [(Finset.mem_sdiff.mp hL1).2] using lower_miss_card k hk side (Finset.mem_sdiff.mp hL1).1
                · have hv1L : v1 ∈ L := (Finset.mem_inter.mp (eq1 ▸ Finset.mem_singleton_self v1)).2
                  exact (Finset.disjoint_left.mp hLU_disj hv1L (Finset.mem_sdiff.mp hU1).1).elim
              have hU_sub : missNeighbors k side v1 ⊆ insert v1 (missNeighbors k side v1) ∩ U := by
                intro x hx
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,
                  missNeighbors_subset_upper k side h1d hx⟩
              have hle := Finset.card_le_card hU_sub
              rw [heq, eq2, Finset.card_singleton, h1m] at hle
              omega
            · exfalso
              have h2d : v2 ∈ L := (Finset.mem_inter.mp (eq2 ▸ Finset.mem_singleton_self v2)).2
              have h2m : (missNeighbors k side v2).card = 2 := by
                rcases Finset.mem_union.mp h2 with hL2 | hU2
                · simpa [(Finset.mem_sdiff.mp hL2).2] using lower_miss_card k hk side (Finset.mem_sdiff.mp hL2).1
                · exact (Finset.disjoint_left.mp hLU_disj h2d (Finset.mem_sdiff.mp hU2).1).elim
              have hU_sub : missNeighbors k side v2 ⊆ insert v2 (missNeighbors k side v2) ∩ U := by
                intro x hx
                exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx,
                  missNeighbors_subset_upper k side h2d hx⟩
              have hle := Finset.card_le_card hU_sub
              rw [← heq, eq1, Finset.card_singleton, h2m] at hle
              omega
            · have : ({v1} : Finset _) = {v2} := eq1.symm.trans (by rw [heq]; exact eq2)
              exact Finset.singleton_injective this
          · intro A hA
            have hAM := Finset.mem_filter.mp hA
            have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAM.1).1).2
            have hanti := (Finset.mem_filter.mp hAM.1).2
            have hst := mixed_antichain_structure k side hanti hAM.2.1 hAM.2.2
            have hsp := hA_split A hst.1.1 hst.1.2
            have hd : Disjoint (A ∩ L) (A ∩ U) :=
              hLU_disj.mono Finset.inter_subset_right Finset.inter_subset_right
            have hsum := Finset.card_union_of_disjoint hd
            rw [← hsp, hAc] at hsum
            have hLpos := hAM.2.1.card_pos
            have hUpos := hAM.2.2.card_pos
            have hcases : ((A ∩ L).card = 1 ∧ (A ∩ U).card = 2) ∨
                ((A ∩ L).card = 2 ∧ (A ∩ U).card = 1) := by
              have := hst.2.2.1.1; have := hst.2.2.1.2; omega
            rcases hcases with ⟨hL1, hU2⟩ | ⟨hL2, hU1⟩
            · obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hL1
              have huL : u ∈ L := (Finset.mem_inter.mp (huEq ▸ Finset.mem_singleton_self u)).2
              have hAU_sub : A ∩ U ⊆ missNeighbors k side u := by
                intro w hw
                exact mem_missNeighbors.mpr ⟨(mem_upperSlots.mp (Finset.mem_inter.mp hw).2).1,
                  hst.2.1 u (huEq ▸ Finset.mem_singleton_self u) w hw⟩
              have hle := Finset.card_le_card hAU_sub
              rw [hU2, lower_miss_card k hk side huL] at hle
              have hnot_ep : u ∉ lowerEndpoints k hk side := by
                intro hep; simp [hep] at hle
              have hAU_eq : A ∩ U = missNeighbors k side u := by
                apply Finset.eq_of_subset_of_card_le hAU_sub
                rw [lower_miss_card k hk side huL]; simp [hnot_ep, hU2]
              refine ⟨u, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huL, hnot_ep⟩), ?_⟩
              rw [hsp, huEq, hAU_eq, Finset.singleton_union]
            · obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp hU1
              have hwU : w ∈ U := (Finset.mem_inter.mp (hwEq ▸ Finset.mem_singleton_self w)).2
              have hAL_sub : A ∩ L ⊆ missNeighbors k side w := by
                intro u hu
                have hm := hst.2.1 u hu w (hwEq ▸ Finset.mem_singleton_self w)
                exact mem_missNeighbors.mpr ⟨(mem_lowerSlots.mp (Finset.mem_inter.mp hu).2).1,
                  ⟨hm.1.symm, hm.2.symm⟩⟩
              have hle := Finset.card_le_card hAL_sub
              rw [hL2, upper_miss_card k hk side hwU] at hle
              have hnot_ep : w ∉ upperEndpoints k hk side := by
                intro hep; simp [hep] at hle
              have hAL_eq : A ∩ L = missNeighbors k side w := by
                apply Finset.eq_of_subset_of_card_le hAL_sub
                rw [upper_miss_card k hk side hwU]; simp [hnot_ep, hL2]
              refine ⟨w, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwU, hnot_ep⟩), ?_⟩
              rw [hsp, hwEq, hAL_eq, Finset.union_comm, Finset.singleton_union]
        rw [← hbij]
        have hd : Disjoint (L \ lowerEndpoints k hk side) (U \ upperEndpoints k hk side) :=
          hLU_disj.mono Finset.sdiff_subset Finset.sdiff_subset
        rw [Finset.card_union_of_disjoint hd,
          Finset.card_sdiff_of_subset (lowerEndpoints_subset k hk side),
          Finset.card_sdiff_of_subset (upperEndpoints_subset k hk side),
          lowerSlots_card k (by omega) side, upperSlots_card k (by omega) side,
          lowerEndpoints_card k hk side, upperEndpoints_card k hk side]
        omega
      rw [hmix3]
      simp [pathAntichainProfile]
      omega
    · -- Size m' + 4 >= 4: ZERO mixed interior antichains!
      have hmix0 : Mixed.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have hAM := Finset.mem_filter.mp hA
        have hAc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAM.1).1).2
        have hanti := (Finset.mem_filter.mp hAM.1).2
        have hst := mixed_antichain_structure k side hanti hAM.2.1 hAM.2.2
        have hsp := hA_split A hst.1.1 hst.1.2
        have hd : Disjoint (A ∩ L) (A ∩ U) :=
          hLU_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hsum := Finset.card_union_of_disjoint hd
        rw [← hsp, hAc] at hsum
        dsimp only [L, U] at hsum
        have := hst.2.2.1.1; have := hst.2.2.1.2; have := hst.2.2.2
        omega
      rw [hmix0, add_zero]
      have hidx : m' + 1 + 1 + 2 = m' + 4 := by omega
      have hprof : pathAntichainProfile k (m' + 4) = 2 * k.choose (m' + 4) := rfl
      rw [show m' + 2 + 2 = m' + 4 by omega, hprof]
      omega

/-! ### Directed 3-Deck Bridge for `subposet3Count` & Full Five-Invariant Equality -/

private theorem eventCards_countP_eq_powersetCard {n j : ℕ} (P : Finset (Fin n) → Bool) :
    (eventCards n j).countP (fun l => P l.toFinset) =
      (((Finset.univ : Finset (Fin n)).powersetCard j).filter (fun s => P s = true)).card := by
  have hnd := eventCards_nodup n j
  have hfilter_nd : ((eventCards n j).filter (fun l => P l.toFinset)).Nodup := hnd.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilter_nd]
  refine Finset.card_bij (fun l _ => l.toFinset) ?_ ?_ ?_
  · intro l hl
    rw [List.mem_toFinset, List.mem_filter] at hl
    have hpw := ((mem_eventCards_iff l).mp hl.1).1
    have hlen := ((mem_eventCards_iff l).mp hl.1).2
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨by rw [List.toFinset_card_of_nodup (hpw.imp ne_of_lt), hlen], hl.2⟩
  · intro l1 h1 l2 h2 heq
    rw [List.mem_toFinset, List.mem_filter] at h1 h2
    rw [← toFinset_sort_eq_of_mem_eventCards h1.1, ← toFinset_sort_eq_of_mem_eventCards h2.1, heq]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    refine ⟨s.sort (· ≤ ·), ?_, by ext x; simp⟩
    rw [List.mem_toFinset, List.mem_filter]
    have hto : (s.sort (· ≤ ·)).toFinset = s := by ext x; simp
    exact ⟨sort_mem_eventCards s hs.1, by rw [hto]; exact hs.2⟩

private def matEdgeCount (M : List (List Bool)) : ℕ :=
  M.foldl (fun acc row => acc + row.countP id) 0

private def matHasRowGe2 (M : List (List Bool)) : Bool :=
  M.any fun row => 2 ≤ row.countP id

private def matColTrueCount (M : List (List Bool)) (j : ℕ) : ℕ :=
  M.countP fun row => row[j]?.getD false

private def matHasColGe2 (M : List (List Bool)) : Bool :=
  (List.range M.length).any fun j => 2 ≤ matColTrueCount M j

private def matIsSubposet3 (t : Subposet3) (M : List (List Bool)) : Bool :=
  match t with
  | .antichain3 => decide (matEdgeCount M = 0)
  | .chain2Plus1 => decide (matEdgeCount M = 1)
  | .vee => decide (matEdgeCount M = 2) && matHasRowGe2 M
  | .wedge => decide (matEdgeCount M = 2) && matHasColGe2 M
  | .chain3 => decide (matEdgeCount M = 3)

private theorem matEdgeCount_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matEdgeCount (cardMatrix r l) =
      (l.map fun a => l.countP fun b => decide (r a b)).sum := by
  have hfold : ∀ (rows : List (List Bool)) (init : ℕ),
      rows.foldl (fun acc row => acc + row.countP id) init =
        init + (rows.map fun row => row.countP id).sum := by
    intro rows
    induction rows with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  unfold matEdgeCount cardMatrix
  rw [hfold, zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [List.countP_map]

private theorem matEdgeCount_perm {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l l' : List (Fin n)} (hp : l.Perm l') :
    matEdgeCount (cardMatrix r l) = matEdgeCount (cardMatrix r l') := by
  rw [matEdgeCount_cardMatrix, matEdgeCount_cardMatrix]
  have h1 : (l.map fun a => l.countP fun b => decide (r a b)) =
      (l.map fun a => l'.countP fun b => decide (r a b)) :=
    List.map_congr_left fun a _ => hp.countP_eq _
  rw [h1]
  exact (hp.map _).sum_eq

private theorem matHasRowGe2_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matHasRowGe2 (cardMatrix r l) = true ↔ ∃ a ∈ l, 2 ≤ l.countP (fun b => decide (r a b)) := by
  simp [matHasRowGe2, cardMatrix, List.countP_map, Function.comp_def]

private theorem matColTrueCount_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) (j : ℕ) (hj : j < l.length) :
    matColTrueCount (cardMatrix r l) j = l.countP (fun a => decide (r a (l[j]'hj))) := by
  unfold matColTrueCount cardMatrix
  rw [List.countP_map]
  apply List.countP_congr
  intro a _
  simp [hj]

private theorem matHasColGe2_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matHasColGe2 (cardMatrix r l) = true ↔ ∃ b ∈ l, 2 ≤ l.countP (fun a => decide (r a b)) := by
  unfold matHasColGe2
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hlen : (cardMatrix r l).length = l.length := by simp [cardMatrix]
  rw [hlen]
  constructor
  · rintro ⟨j, hj, hge⟩
    rw [matColTrueCount_cardMatrix r l j hj] at hge
    exact ⟨l[j]'hj, List.getElem_mem hj, hge⟩
  · rintro ⟨b, hb, hge⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [matColTrueCount_cardMatrix r l j hj]
    exact hge

private theorem matEdgeCount_eq_subsetEdgeCount {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l : List (Fin n)} (hnd : l.Nodup) :
    matEdgeCount (cardMatrix r l) = subsetEdgeCount r l.toFinset := by
  rw [matEdgeCount_cardMatrix]
  unfold subsetEdgeCount
  rw [Finset.card_filter, Finset.sum_product]
  rw [← List.sum_toFinset (f := fun a => l.countP fun b => decide (r a b)) hnd]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.card_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext b
  simp

private theorem countP_ge2_iff_exists_ne {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (p : α → Bool) :
    2 ≤ l.countP p ↔ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ p x = true ∧ p y = true := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    show (2 : ℕ) = 1 + 1 from rfl, Nat.succ_le_iff, Finset.one_lt_card_iff]
  simp only [List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨x, y, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hne⟩
    exact ⟨x, hx, y, hy, hne, hpx, hpy⟩
  · rintro ⟨x, hx, y, hy, hne, hpx, hpy⟩
    exact ⟨x, y, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hne⟩

/-- Directed 3-deck equality implies equality of all five `subposet3Count` bins. -/
theorem sameDeck_three_preserves_subposet3Count {n : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hdeck : SameDeck r s 3) (t : Subposet3) :
    subposet3Count r t = subposet3Count s t := by
  have hinv : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
      l.Perm l' → matIsSubposet3 t (cardMatrix q l) = matIsSubposet3 t (cardMatrix q l') := by
    intro q _ l l' hp
    cases t <;> simp only [matIsSubposet3, matEdgeCount_perm q hp]
    · congr 1
      apply Bool.eq_iff_iff.mpr
      rw [matHasRowGe2_cardMatrix, matHasRowGe2_cardMatrix]
      constructor <;> rintro ⟨a, ha, hge⟩
      · exact ⟨a, hp.subset ha, by rwa [← hp.countP_eq]⟩
      · exact ⟨a, hp.symm.subset ha, by rwa [hp.countP_eq]⟩
    · congr 1
      apply Bool.eq_iff_iff.mpr
      rw [matHasColGe2_cardMatrix, matHasColGe2_cardMatrix]
      constructor <;> rintro ⟨b, hb, hge⟩
      · exact ⟨b, hp.subset hb, by rwa [← hp.countP_eq]⟩
      · exact ⟨b, hp.symm.subset hb, by rwa [hp.countP_eq]⟩
  have hcp := same_deck_preserves_induced_counts r s hdeck (matIsSubposet3 t) hinv
  have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
      (eventCards n 3).countP (fun l => matIsSubposet3 t (cardMatrix q l)) =
        subposet3Count q t := by
    intro q _
    have hcongr : (eventCards n 3).countP (fun l => matIsSubposet3 t (cardMatrix q l)) =
        (eventCards n 3).countP (fun l => decide (IsSubposet3Type q t l.toFinset)) := by
      apply List.countP_congr
      intro l hl
      have hnd : l.Nodup := (((mem_eventCards_iff l).mp hl).1).imp ne_of_lt
      cases t <;> simp only [matIsSubposet3, IsSubposet3Type, matEdgeCount_eq_subsetEdgeCount q hnd,
        decide_eq_true_eq, Bool.and_eq_true]
      · refine and_congr Iff.rfl ?_
        rw [matHasRowGe2_cardMatrix]
        constructor
        · rintro ⟨a, ha, hge⟩
          rcases (countP_ge2_iff_exists_ne hnd _).mp hge with ⟨b, hb, c, hc, hne, hab, hac⟩
          exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb,
            c, List.mem_toFinset.mpr hc, hne, of_decide_eq_true hab, of_decide_eq_true hac⟩
        · rintro ⟨a, ha, b, hb, c, hc, hne, hab, hac⟩
          refine ⟨a, List.mem_toFinset.mp ha, (countP_ge2_iff_exists_ne hnd _).mpr ?_⟩
          exact ⟨b, List.mem_toFinset.mp hb, c, List.mem_toFinset.mp hc, hne,
            decide_eq_true hab, decide_eq_true hac⟩
      · refine and_congr Iff.rfl ?_
        rw [matHasColGe2_cardMatrix]
        constructor
        · rintro ⟨c, hc, hge⟩
          rcases (countP_ge2_iff_exists_ne hnd _).mp hge with ⟨a, ha, b, hb, hne, hac, hbc⟩
          exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb,
            c, List.mem_toFinset.mpr hc, hne, of_decide_eq_true hac, of_decide_eq_true hbc⟩
        · rintro ⟨a, ha, b, hb, c, hc, hne, hac, hbc⟩
          refine ⟨c, List.mem_toFinset.mp hc, (countP_ge2_iff_exists_ne hnd _).mpr ?_⟩
          exact ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb, hne,
            decide_eq_true hac, decide_eq_true hbc⟩
    rw [hcongr, eventCards_countP_eq_powersetCard (fun u => decide (IsSubposet3Type q t u))]
    unfold subposet3Count
    simp only [decide_eq_true_eq]
  rw [← hbridge r, ← hbridge s]
  exact hcp

/-- Exact all-five-invariants equality between `P_k` and `Q_k` for every `k >= 3`. -/
theorem pathPoset_same_five_invariants (k : ℕ) (hk : 3 ≤ k) :
    SameFiveInvariants (pathPoset k false) (pathPoset k true) :=
  ⟨fun m => (pathPoset_chainHistogram k hk false m).trans (pathPoset_chainHistogram k hk true m).symm,
   fun m => (pathPoset_intervalAbundance k hk false m).trans (pathPoset_intervalAbundance k hk true m).symm,
   fun m => (pathPoset_antichainHistogram k hk false m).trans (pathPoset_antichainHistogram k hk true m).symm,
   (pathPoset_degreeProfile k hk false).trans (pathPoset_degreeProfile k hk true).symm,
   sameDeck_three_preserves_subposet3Count _ _ (bounded_path_decks k 3 hk)⟩

/-! ### Exact Quantitative `(k + 1)`-Deck Separation Polynomial -/

/-- The `m`-card comparability generating polynomial `∑_{|S| = m} X^(e(S))` over `ℤ[X]`. -/
noncomputable def cardCompPoly {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (m : ℕ) :
    Polynomial ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
    (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount r S)

/-- Count of `m`-cards having an even number of strict comparable pairs. -/
def evenCompCardCount {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (m : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S =>
    subsetEdgeCount r S % 2 = 0).card

private def rowOfChanges (k : ℕ) (C : Finset (Fin k)) (j : Fin (k + 1)) : Bool :=
  decide ((C.filter fun i : Fin k => j.val ≤ i.val).card % 2 = 0)

private theorem rowOfChanges_last (k : ℕ) (C : Finset (Fin k)) :
    rowOfChanges k C (Fin.last k) = true := by
  unfold rowOfChanges
  have hf : C.filter (fun i : Fin k => (Fin.last k).val ≤ i.val) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    simp only [Fin.val_last, not_le]
    exact i.isLt
  rw [hf]
  rfl

private theorem rowOfChanges_zero (k : ℕ) (C : Finset (Fin k)) :
    rowOfChanges k C ⟨0, Nat.zero_lt_succ k⟩ = decide (C.card % 2 = 0) := by
  unfold rowOfChanges
  have hf : C.filter (fun i : Fin k => 0 ≤ i.val) = C := by
    ext i; simp
  rw [hf]

private theorem rowOfChanges_step_iff (k : ℕ) (C : Finset (Fin k)) (i : Fin k) :
    rowOfChanges k C i.castSucc ≠ rowOfChanges k C i.succ ↔ i ∈ C := by
  unfold rowOfChanges
  let S1 := C.filter fun r : Fin k => i.val ≤ r.val
  let S2 := C.filter fun r : Fin k => i.val + 1 ≤ r.val
  have hS1_eq : S1 = if i ∈ C then insert i S2 else S2 := by
    ext r
    split_ifs with hi
    · simp only [S1, S2, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨hr, hle⟩
        by_cases hri : r = i
        · exact Or.inl hri
        · exact Or.inr ⟨hr, by have : r.val ≠ i.val := fun h => hri (Fin.ext h); omega⟩
      · rintro (rfl | ⟨hr, hle⟩)
        · exact ⟨hi, le_rfl⟩
        · exact ⟨hr, by omega⟩
    · simp only [S1, S2, Finset.mem_filter]
      constructor
      · rintro ⟨hr, hle⟩
        have hri : r ≠ i := fun h => hi (h ▸ hr)
        exact ⟨hr, by have : r.val ≠ i.val := fun h => hri (Fin.ext h); omega⟩
      · rintro ⟨hr, hle⟩; exact ⟨hr, by omega⟩
  have hnot : i ∉ S2 := by simp [S2]
  change (decide (S1.card % 2 = 0) ≠ decide (S2.card % 2 = 0)) ↔ i ∈ C
  rw [hS1_eq]
  split_ifs with hi
  · rw [Finset.card_insert_of_notMem hnot]
    simp only [hi, iff_true, ne_eq, decide_eq_decide]
    omega
  · simp [hi]

private def transversalOfChanges (k : ℕ) (C : Finset (Fin k)) : Finset (Fin (k + 1) × Bool) :=
  Finset.univ.image fun j : Fin (k + 1) => (j, rowOfChanges k C j)

private theorem transversal_subsetEdgeCount (k : ℕ) (hk : 1 ≤ k) (side : Bool)
    (C : Finset (Fin k)) (hpar : decide (C.card % 2 = 0) = side) :
    subsetEdgeCount (pathSlotRel k side) (transversalOfChanges k C) =
      (k - 1) ^ 2 / 4 + C.card := by
  have hk0 : k ≠ 0 := by omega
  let T := transversalOfChanges k C
  let row := rowOfChanges k C
  have hall_int : ∀ j : Fin (k + 1), IsSlotInterior k side (j, row j) := by
    intro j
    refine ⟨?_, ?_⟩
    · intro hb
      have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := congrArg Prod.fst hb
      have hr : row j = !side := congrArg Prod.snd hb
      rw [hj0, show row ⟨0, Nat.zero_lt_succ k⟩ = side from (rowOfChanges_zero k C).trans hpar] at hr
      cases side <;> simp at hr
    · intro ht
      have hjk : j = Fin.last k := by
        have := congrArg Prod.fst ht; simpa [topSlot, hk0] using this
      have hr : row j = false := by
        have := congrArg Prod.snd ht; simpa [topSlot, hk0] using this
      rw [hjk, show row (Fin.last k) = true from rowOfChanges_last k C] at hr
      simp at hr
  have hbij : subsetEdgeCount (pathSlotRel k side) T =
      ((evenLevelsFin k ×ˢ oddLevelsFin k).filter fun p =>
        ¬ pathMissingEdge (p.1, row p.1) (p.2, row p.2)).card := by
    unfold subsetEdgeCount
    refine Finset.card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, T, transversalOfChanges,
        Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, hrel⟩
      have ha := hall_int a
      have hb := hall_int b
      rcases hrel with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, hae, hbo, hnm⟩
      · exact (ha.1 h1).elim
      · exact (hb.2 h2).elim
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hae⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbo⟩⟩, hnm⟩
    · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, T, transversalOfChanges,
        Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1.1 with ⟨⟨a1, rfl⟩, ⟨b1, rfl⟩⟩
      rcases h2.1 with ⟨⟨a2, rfl⟩, ⟨b2, rfl⟩⟩
      have h12 := Prod.mk.inj heq
      dsimp at h12
      rw [h12.1, h12.2]
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, evenLevelsFin, oddLevelsFin,
        Finset.mem_univ, true_and] at hp
      refine ⟨((a, row a), (b, row b)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, T, transversalOfChanges,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, Or.inr (Or.inr ⟨hall_int a, hall_int b, hp.1.1, hp.1.2, hp.2⟩)⟩
  rw [hbij]
  have hcomp := Finset.card_filter_add_card_filter_not (s := evenLevelsFin k ×ˢ oddLevelsFin k)
    (fun p => pathMissingEdge (p.1, row p.1) (p.2, row p.2))
  -- Count missing pairs in evenLevelsFin × oddLevelsFin = (univ \ C).card = k - C.card
  have hmiss_card : ((evenLevelsFin k ×ˢ oddLevelsFin k).filter fun p =>
      pathMissingEdge (p.1, row p.1) (p.2, row p.2)).card = k - C.card := by
    have hbij2 : ((Finset.univ : Finset (Fin k)) \ C).card =
        ((evenLevelsFin k ×ˢ oddLevelsFin k).filter fun p =>
          pathMissingEdge (p.1, row p.1) (p.2, row p.2)).card := by
      refine Finset.card_bij (fun i _ =>
        if i.val % 2 = 0 then (i.castSucc, i.succ) else (i.succ, i.castSucc)) ?_ ?_ ?_
      · intro i hi
        have hnotC : i ∉ C := (Finset.mem_sdiff.mp hi).2
        have hrow_eq : row i.castSucc = row i.succ := by
          by_contra hne
          exact hnotC ((rowOfChanges_step_iff k C i).mp hne)
        rw [Finset.mem_filter, Finset.mem_product]
        split_ifs with hp
        · rw [mem_evenLevelsFin, mem_oddLevelsFin]
          exact ⟨⟨hp, by simp; omega⟩, hrow_eq, Or.inl (by simp)⟩
        · rw [mem_evenLevelsFin, mem_oddLevelsFin]
          exact ⟨⟨by simp; omega, by simp; omega⟩, hrow_eq.symm, Or.inr (by simp)⟩
      · intro i1 _ i2 _ heq
        split_ifs at heq with h1 h2
        · exact Fin.ext (by have := congrArg (fun p => p.1.val) heq; simpa using this)
        · exfalso
          have e1 := congrArg (fun p => p.1.val) heq
          have e2 := congrArg (fun p => p.2.val) heq
          simp at e1 e2; omega
        · exfalso
          have e1 := congrArg (fun p => p.1.val) heq
          have e2 := congrArg (fun p => p.2.val) heq
          simp at e1 e2; omega
        · exact Fin.ext (by have := congrArg (fun p => p.2.val) heq; simpa using this)
      · rintro ⟨a, b⟩ hp
        rw [Finset.mem_filter, Finset.mem_product, mem_evenLevelsFin, mem_oddLevelsFin] at hp
        rcases hp with ⟨⟨hae, hbo⟩, hrow_eq, h1 | h2⟩
        · have hblt := b.isLt
          dsimp at h1
          let i : Fin k := ⟨a.val, by omega⟩
          have hiC : i ∉ C := by
            intro hi
            have hne := (rowOfChanges_step_iff k C i).mpr hi
            have ha_eq : i.castSucc = a := Fin.ext rfl
            have hb_eq : i.succ = b := Fin.ext (by simp [i]; omega)
            rw [ha_eq, hb_eq] at hne
            exact hne hrow_eq
          refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩, ?_⟩
          simp only [i, hae, ↓reduceIte]
          exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
        · have halt := a.isLt
          dsimp at h2
          let i : Fin k := ⟨b.val, by omega⟩
          have hiC : i ∉ C := by
            intro hi
            have hne := (rowOfChanges_step_iff k C i).mpr hi
            have hb_eq : i.castSucc = b := Fin.ext rfl
            have ha_eq : i.succ = a := Fin.ext (by simp [i]; omega)
            rw [hb_eq, ha_eq] at hne
            exact hne hrow_eq.symm
          refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiC⟩, ?_⟩
          have hi_odd : ¬ i.val % 2 = 0 := by simp [i]; omega
          simp only [hi_odd, ↓reduceIte]
          exact Prod.ext (Fin.ext (by dsimp [i]; omega)) (Fin.ext rfl)
    rw [← hbij2, Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_product, evenLevelsFin_card, oddLevelsFin_card, hmiss_card] at hcomp
  have hC_le : C.card ≤ k := by simpa using Finset.card_le_univ C
  have harith : (k / 2 + 1) * ((k + 1) / 2) = (k - 1) ^ 2 / 4 + k := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : 1 ≤ m := by omega
      have h1 : (m + m) / 2 = m := by omega
      have h2 : (m + m + 1) / 2 = m := by omega
      have hle1 : 1 ≤ m + m := by omega
      have hle2 : m ≤ m * m := by nlinarith
      have h3 : (m + m - 1) ^ 2 = 4 * (m * m - m) + 1 := by
        zify [hle1, hle2]
        ring
      rw [h1, h2, h3]
      have : (4 * (m * m - m) + 1) / 4 = m * m - m := by omega
      rw [this]
      zify [hle2]
      ring
    · have h1 : (2 * m + 1) / 2 = m := by omega
      have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h3 : (2 * m + 1 - 1) ^ 2 = 4 * (m * m) := by
        rw [Nat.add_sub_cancel]; ring
      rw [h1, h2, h3]
      have : (4 * (m * m)) / 4 = m * m := by omega
      rw [this]
      ring
  omega

private theorem sum_powerset_neg_X (k : ℕ) :
    (∑ C : Finset (Fin k), (-Polynomial.X : Polynomial ℤ) ^ C.card) = (1 - Polynomial.X) ^ k := by
  have hfib : (∑ C : Finset (Fin k), (-Polynomial.X : Polynomial ℤ) ^ C.card) =
      ∑ m ∈ Finset.range (k + 1),
        ∑ C ∈ (Finset.univ : Finset (Fin k)).powersetCard m, (-Polynomial.X : Polynomial ℤ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin k))))
      (t := Finset.range (k + 1)) (g := Finset.card) (fun C _ => by
        rw [Finset.mem_range]; have := Finset.card_le_univ C; simp at this; omega)]
    apply Finset.sum_congr rfl
    intro m _
    have hset : (Finset.univ : Finset (Finset (Fin k))).filter (fun C => C.card = m) =
        (Finset.univ : Finset (Fin k)).powersetCard m := by
      ext C; simp [Finset.mem_powersetCard]
    rw [hset]
    apply Finset.sum_congr rfl
    intro C hC
    rw [(Finset.mem_powersetCard.mp hC).2]
  rw [hfib]
  have hterms : ∀ m ∈ Finset.range (k + 1),
      (∑ _C ∈ (Finset.univ : Finset (Fin k)).powersetCard m, (-Polynomial.X : Polynomial ℤ) ^ m) =
        (-Polynomial.X : Polynomial ℤ) ^ m * (1 : Polynomial ℤ) ^ (k - m) * (k.choose m : Polynomial ℤ) := by
    intro m _
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, one_pow, mul_one, mul_comm]
  rw [Finset.sum_congr rfl hterms, ← add_pow]
  ring

private theorem subsetEdgeCount_image_bij {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : α → α → Prop) (s : β → β → Prop) [DecidableRel r] [DecidableRel s]
    (f : α ≃ β) (S : Finset α) (hrel : ∀ x ∈ S, ∀ y ∈ S, s (f x) (f y) ↔ r x y) :
    subsetEdgeCount s (S.image f) = subsetEdgeCount r S := by
  unfold subsetEdgeCount
  refine Finset.card_bij (fun p _ => (f.symm p.1, f.symm p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hs⟩
    simp only [Finset.mem_filter, Finset.mem_product, Equiv.symm_apply_apply]
    exact ⟨⟨hx, hy⟩, (hrel x hx y hy).mp hs⟩
  · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
    have h := Prod.mk.inj heq
    exact Prod.ext (f.symm.injective h.1) (f.symm.injective h.2)
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(f x, f y), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    exact ⟨⟨⟨x, hp.1.1, rfl⟩, ⟨y, hp.1.2, rfl⟩⟩, (hrel x hp.1.1 y hp.1.2).mpr hp.2⟩

/-- Exact `(k + 1)`-card comparability generating polynomial difference:
`F_{Q_k}(X) - F_{P_k}(X) = X^((k - 1)^2 / 4) * (1 - X)^k` for every `k >= 1`. -/
theorem cardCompPoly_pathPoset_diff (k : ℕ) (hk : 1 ≤ k) :
    cardCompPoly (pathPoset k true).before (k + 1) -
      cardCompPoly (pathPoset k false).before (k + 1) =
    (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) * (1 - Polynomial.X) ^ k := by
  have hk0 : k ≠ 0 := by omega
  let isTrans (side : Bool) (S : Finset (Fin (2 * k + 2))) : Prop :=
    (occupiedLevels k side (S.image (slotEquiv k).symm)).card = k + 1
  -- Split each side into transversals and non-transversals
  have hsplit : ∀ side : Bool,
      cardCompPoly (pathPoset k side).before (k + 1) =
        (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter (isTrans side),
          (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount (pathPoset k side).before S)) +
        (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter (fun S => ¬ isTrans side S),
          (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount (pathPoset k side).before S)) := by
    intro side
    unfold cardCompPoly
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Non-transversals cancel identically via gapSwapCard
  have hcancel :
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter (fun S => ¬ isTrans true S),
        (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount (pathPoset k true).before S)) =
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter (fun S => ¬ isTrans false S),
        (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount (pathPoset k false).before S)) := by
    refine Finset.sum_bij (fun S _ => gapSwapCard k true S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, isTrans] at hS ⊢
      have hcard : (gapSwapCard k true S).card = k + 1 := by
        rw [gapSwapCard_eq_image, Finset.card_image_of_injective _ (gapSwapVert k true S).injective, hS.1]
      have hocc : occupiedLevels k false ((gapSwapCard k true S).image (slotEquiv k).symm) =
          occupiedLevels k true (S.image (slotEquiv k).symm) := by
        let T := S.image (slotEquiv k).symm
        let g := firstGap k true T
        have hT' : (gapSwapCard k true S).image (slotEquiv k).symm = T.image (swapBelow k g.val) := by
          ext v; simp [gapSwapCard, T, g]
        rw [hT']
        exact swapBelow_occupiedLevels k g.val hk (Nat.lt_succ_iff.mp g.isLt) true T
      exact ⟨hcard, by rw [hocc]; exact hS.2⟩
    · intro S1 _ S2 _ heq
      rw [← gapSwapCard_involutive k hk true S1, ← gapSwapCard_involutive k hk true S2, heq]
    · intro S' hS'
      refine ⟨gapSwapCard k false S', ?_, gapSwapCard_involutive k hk false S'⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, isTrans] at hS' ⊢
      have hcard : (gapSwapCard k false S').card = k + 1 := by
        rw [gapSwapCard_eq_image, Finset.card_image_of_injective _ (gapSwapVert k false S').injective, hS'.1]
      have hocc : occupiedLevels k true ((gapSwapCard k false S').image (slotEquiv k).symm) =
          occupiedLevels k false (S'.image (slotEquiv k).symm) := by
        let T := S'.image (slotEquiv k).symm
        let g := firstGap k false T
        have hT' : (gapSwapCard k false S').image (slotEquiv k).symm = T.image (swapBelow k g.val) := by
          ext v; simp [gapSwapCard, T, g]
        rw [hT']
        exact swapBelow_occupiedLevels k g.val hk (Nat.lt_succ_iff.mp g.isLt) false T
      exact ⟨hcard, by rw [hocc]; exact hS'.2⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, isTrans] at hS
      have hle : (occupiedLevels k true (S.image (slotEquiv k).symm)).card ≤ k + 1 := by
        simpa using Finset.card_le_univ (occupiedLevels k true (S.image (slotEquiv k).symm))
      have hmiss : (occupiedLevels k true (S.image (slotEquiv k).symm)).card < k + 1 := by omega
      congr 1
      rw [gapSwapCard_eq_image]
      exact (subsetEdgeCount_image_bij (pathPoset k true).before (pathPoset k false).before
        (gapSwapVert k true S) S (fun x hx y hy =>
          gapSwapVert_preserves_rel k hk true S hmiss hx hy)).symm
  -- Helper characterizing every transversal slot set via its change set
  have htrans_char : ∀ (side : Bool) (S : Finset (Fin (2 * k + 2))),
      S.card = k + 1 → isTrans side S →
      let T := S.image (slotEquiv k).symm
      let C := Finset.univ.filter fun i : Fin k => ¬ ∃ r : Bool, (i.castSucc, r) ∈ T ∧ (i.succ, r) ∈ T
      T = transversalOfChanges k C ∧ decide (C.card % 2 = 0) = side := by
    intro side S hSc hSt
    dsimp only
    let T := S.image (slotEquiv k).symm
    let C := Finset.univ.filter fun i : Fin k => ¬ ∃ r : Bool, (i.castSucc, r) ∈ T ∧ (i.succ, r) ∈ T
    have hT_card : T.card = k + 1 := by
      rw [Finset.card_image_of_injective _ (slotEquiv k).symm.injective, hSc]
    have hocc_card : (occupiedLevels k side T).card = k + 1 := hSt
    have hocc_all : occupiedLevels k side T = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hocc_card, Fintype.card_fin])
    have hTint : ∀ v ∈ T, IsSlotInterior k side v := by
      have hle1 : (occupiedLevels k side T).card ≤ (T.filter fun v => IsSlotInterior k side v).card :=
        Finset.card_image_le
      have hle2 : (T.filter fun v => IsSlotInterior k side v).card ≤ T.card :=
        Finset.card_filter_le _ _
      have heq : T.filter (fun v => IsSlotInterior k side v) = T :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro v hv
      exact (Finset.mem_filter.mp (heq ▸ hv)).2
    have hex_row : ∀ j : Fin (k + 1), ∃! r : Bool, (j, r) ∈ T := by
      have hsurj : ∀ j : Fin (k + 1), ∃ r : Bool, (j, r) ∈ T := by
        intro j
        have hj : j ∈ occupiedLevels k side T := hocc_all ▸ Finset.mem_univ j
        rcases Finset.mem_image.mp hj with ⟨⟨l, r⟩, hlr, rfl⟩
        exact ⟨r, (Finset.mem_filter.mp hlr).1⟩
      have hinj : Set.InjOn Prod.fst (T : Set (Fin (k + 1) × Bool)) := by
        have h1 : occupiedLevels k side T ⊆ T.image Prod.fst :=
          Finset.image_subset_image (Finset.filter_subset _ _)
        have h2 := Finset.card_le_card h1
        have h3 : (T.image Prod.fst).card ≤ T.card := Finset.card_image_le
        exact Finset.injOn_of_card_image_eq (by omega)
      intro j
      obtain ⟨r, hr⟩ := hsurj j
      exact ⟨r, hr, fun r' hr' => congrArg Prod.snd (hinj hr' hr rfl)⟩
    choose row hrow_mem hrow_uniq using hex_row
    have hrow0 : row ⟨0, Nat.zero_lt_succ k⟩ = side := by
      have hi := hTint _ (hrow_mem ⟨0, Nat.zero_lt_succ k⟩)
      by_contra hne
      apply hi.1
      change ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)), row ⟨0, Nat.zero_lt_succ k⟩) =
        ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)), !side)
      congr 1
      have hne' : row ⟨0, Nat.zero_lt_succ k⟩ ≠ side := hne
      cases side <;> cases h : row ⟨0, Nat.zero_lt_succ k⟩ <;> simp_all
    have hrowk : row (Fin.last k) = true := by
      have hi := hTint _ (hrow_mem (Fin.last k))
      by_contra hne
      apply hi.2
      have htop : topSlot k side = (Fin.last k, false) := by simp [topSlot, hk0]
      rw [htop]
      congr 1
      cases h : row (Fin.last k) <;> simp_all
    have hC_iff : ∀ i : Fin k, i ∈ C ↔ row i.castSucc ≠ row i.succ := by
      intro i
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h heq
        exact h ⟨row i.castSucc, hrow_mem i.castSucc, heq ▸ hrow_mem i.succ⟩
      · rintro hne ⟨r, h1, h2⟩
        exact hne ((hrow_uniq _ r h1).symm.trans (hrow_uniq _ r h2))
    have hrow_eq : ∀ j : Fin (k + 1), row j = rowOfChanges k C j := by
      have hback : ∀ d : ℕ, (hd : d ≤ k) →
          row ⟨k - d, by omega⟩ = rowOfChanges k C ⟨k - d, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro _
          have hlast : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last])
          rw [hlast, hrowk, rowOfChanges_last]
        | succ d ih =>
          intro hd
          let i : Fin k := ⟨k - (d + 1), by omega⟩
          have hcs : i.castSucc = ⟨k - (d + 1), by omega⟩ := Fin.ext rfl
          have hsc : i.succ = ⟨k - d, by omega⟩ := Fin.ext (by simp [i]; omega)
          have ih' := ih (by omega)
          rw [← hsc] at ih'
          rw [← hcs]
          by_cases hi : i ∈ C
          · have h1 := (hC_iff i).mp hi
            have h2 := (rowOfChanges_step_iff k C i).mpr hi
            rw [ih'] at h1
            cases hA : row i.castSucc <;> cases hB : rowOfChanges k C i.castSucc <;>
              cases hC' : rowOfChanges k C i.succ <;> simp_all
          · have h1 : row i.castSucc = row i.succ := not_not.mp fun h => hi ((hC_iff i).mpr h)
            have h2 : rowOfChanges k C i.castSucc = rowOfChanges k C i.succ :=
              not_not.mp fun h => hi ((rowOfChanges_step_iff k C i).mp h)
            rw [h1, ih', h2]
      intro ⟨j, hj⟩
      have h := hback (k - j) (by omega)
      have heq : (⟨k - (k - j), by omega⟩ : Fin (k + 1)) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    refine ⟨?_, ?_⟩
    · ext ⟨j, r⟩
      change (j, r) ∈ T ↔ (j, r) ∈ transversalOfChanges k C
      simp only [transversalOfChanges, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · intro hmem
        exact ⟨j, rfl, ((hrow_uniq j r hmem).trans (hrow_eq j)).symm⟩
      · rintro ⟨j', rfl, rfl⟩
        rw [← hrow_eq j']
        exact hrow_mem j'
    · have h0 := hrow_eq ⟨0, Nat.zero_lt_succ k⟩
      rw [hrow0, rowOfChanges_zero] at h0
      exact h0.symm
  -- Evaluate the transversal sum on each side
  have htrans_sum : ∀ side : Bool,
      (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter (isTrans side),
        (Polynomial.X : Polynomial ℤ) ^ (subsetEdgeCount (pathPoset k side).before S)) =
      ∑ C ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun C => decide (C.card % 2 = 0) = side),
        (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4 + C.card) := by
    intro side
    refine Finset.sum_bij (fun S _ =>
      let T := S.image (slotEquiv k).symm
      Finset.univ.filter fun i : Fin k =>
        ¬ (∃ r : Bool, (i.castSucc, r) ∈ T ∧ (i.succ, r) ∈ T)) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_powerset] at hS ⊢
      exact (htrans_char side S hS.1 hS.2).2
    · intro S1 h1 S2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at h1 h2
      have hT_eq : S1.image (slotEquiv k).symm = S2.image (slotEquiv k).symm := by
        rw [(htrans_char side S1 h1.1 h1.2).1, (htrans_char side S2 h2.1 h2.2).1, heq]
      ext x
      have hx := Finset.ext_iff.mp hT_eq ((slotEquiv k).symm x)
      simpa using hx
    · intro C hC
      have hpar : decide (C.card % 2 = 0) = side := (Finset.mem_filter.mp hC).2
      let T := transversalOfChanges k C
      let S := T.image (slotEquiv k)
      have hS_im : S.image (slotEquiv k).symm = T := by
        ext v
        simp only [S, Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
        · intro hv; exact ⟨slotEquiv k v, ⟨v, hv, rfl⟩, by simp⟩
      have hT_card : T.card = k + 1 := by
        unfold T transversalOfChanges
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ,
          Fintype.card_fin]
      have hS_card : S.card = k + 1 := by
        rw [Finset.card_image_of_injective _ (slotEquiv k).injective, hT_card]
      have hall_int : ∀ j : Fin (k + 1), IsSlotInterior k side (j, rowOfChanges k C j) := by
        intro j
        refine ⟨?_, ?_⟩
        · intro hb
          have hj0 : j = ⟨0, Nat.zero_lt_succ k⟩ := congrArg Prod.fst hb
          have hr : rowOfChanges k C j = !side := congrArg Prod.snd hb
          rw [hj0, rowOfChanges_zero, hpar] at hr
          cases side <;> simp at hr
        · intro ht
          have hjk : j = Fin.last k := by
            have := congrArg Prod.fst ht; simpa [topSlot, hk0] using this
          have hr : rowOfChanges k C j = false := by
            have := congrArg Prod.snd ht; simpa [topSlot, hk0] using this
          rw [hjk, rowOfChanges_last] at hr
          simp at hr
      have hocc : occupiedLevels k side T = Finset.univ := by
        ext j
        simp only [occupiedLevels, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, iff_true]
        exact ⟨(j, rowOfChanges k C j),
          ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hall_int j⟩, rfl⟩
      refine ⟨S, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩, ?_⟩
        change (occupiedLevels k side (S.image (slotEquiv k).symm)).card = k + 1
        rw [hS_im, hocc, Finset.card_univ, Fintype.card_fin]
      · dsimp only
        rw [hS_im]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, transversalOfChanges,
          Finset.mem_image, Prod.mk.injEq]
        rw [← rowOfChanges_step_iff k C i]
        constructor
        · intro h heq
          exact h ⟨rowOfChanges k C i.castSucc, ⟨i.castSucc, rfl, rfl⟩, ⟨i.succ, rfl, heq.symm⟩⟩
        · rintro hne ⟨r, ⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩
          subst ha1; subst hb1
          exact hne (ha2.trans hb2.symm)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      have hch := htrans_char side S hS.1 hS.2
      congr 1
      let T := S.image (slotEquiv k).symm
      let C := Finset.univ.filter fun i : Fin k => ¬ ∃ r : Bool, (i.castSucc, r) ∈ T ∧ (i.succ, r) ∈ T
      have hS_eq : S = T.image (slotEquiv k) := by
        ext x
        simp only [T, Finset.mem_image]
        constructor
        · intro hx; exact ⟨(slotEquiv k).symm x, ⟨x, hx, rfl⟩, by simp⟩
        · rintro ⟨v, ⟨y, hy, rfl⟩, hxy⟩; simpa [← hxy] using hy
      have h_sub : subsetEdgeCount (pathPoset k side).before S =
          subsetEdgeCount (pathSlotRel k side) T := by
        rw [hS_eq]
        exact subsetEdgeCount_image_bij (pathSlotRel k side) (pathPoset k side).before
          (slotEquiv k) T (fun x _ y _ => (pathSlotIso k side).map_rel_iff)
      have hT_eq : T = transversalOfChanges k C := hch.1
      have hC_par : decide (C.card % 2 = 0) = side := hch.2
      calc subsetEdgeCount (pathPoset k side).before S
          = subsetEdgeCount (pathSlotRel k side) T := h_sub
        _ = subsetEdgeCount (pathSlotRel k side) (transversalOfChanges k C) := by rw [hT_eq]
        _ = (k - 1) ^ 2 / 4 + C.card := transversal_subsetEdgeCount k hk side C hC_par
  rw [hsplit true, hsplit false, hcancel, add_sub_add_right_eq_sub, htrans_sum true, htrans_sum false]
  -- Combine even C (with +1) minus odd C (with -1) into ∑ C, (-X)^|C|
  have hcomb :
      (∑ C ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun C => decide (C.card % 2 = 0) = true),
        (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4 + C.card)) -
      (∑ C ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun C => decide (C.card % 2 = 0) = false),
        (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4 + C.card)) =
      (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) *
        ∑ C : Finset (Fin k), (-Polynomial.X : Polynomial ℤ) ^ C.card := by
    rw [Finset.mul_sum]
    have hsplitC := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Finset (Fin k))))
      (p := fun C => C.card % 2 = 0)
      (f := fun C => (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) * (-Polynomial.X : Polynomial ℤ) ^ C.card)
    rw [← hsplitC]
    have hpow_univ : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by
      ext C; simp
    rw [hpow_univ]
    have hf_true : (Finset.univ : Finset (Finset (Fin k))).filter (fun C => decide (C.card % 2 = 0) = true) =
        (Finset.univ : Finset (Finset (Fin k))).filter (fun C => C.card % 2 = 0) := by
      ext C; simp
    have hf_false : (Finset.univ : Finset (Finset (Fin k))).filter (fun C => decide (C.card % 2 = 0) = false) =
        (Finset.univ : Finset (Finset (Fin k))).filter (fun C => ¬ C.card % 2 = 0) := by
      ext C; simp
    rw [hf_true, hf_false]
    have h1 : (∑ C ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun C => C.card % 2 = 0),
        (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) * (-Polynomial.X : Polynomial ℤ) ^ C.card) =
        ∑ C ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun C => C.card % 2 = 0),
          (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4 + C.card) := by
      apply Finset.sum_congr rfl
      intro C hC
      have hev : Even C.card := Nat.even_iff.mpr (Finset.mem_filter.mp hC).2
      rw [hev.neg_pow, pow_add]
    have h2 : (∑ C ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun C => ¬ C.card % 2 = 0),
        (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) * (-Polynomial.X : Polynomial ℤ) ^ C.card) =
        - ∑ C ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun C => ¬ C.card % 2 = 0),
          (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4 + C.card) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro C hC
      have hodd : Odd C.card := Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hC).2; omega)
      rw [hodd.neg_pow, pow_add, mul_neg]
    rw [h1, h2, sub_eq_add_neg]
  rw [hcomb, sum_powerset_neg_X]

private theorem evenCompCardCount_of_sameDeck {n m : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hdeck : SameDeck r s m) :
    evenCompCardCount r m = evenCompCardCount s m := by
  let P : List (List Bool) → Bool := fun M => decide (matEdgeCount M % 2 = 0)
  have hinv : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
      l.Perm l' → P (cardMatrix q l) = P (cardMatrix q l') := by
    intro q _ l l' hp
    simp only [P, matEdgeCount_perm q hp]
  have hcp := same_deck_preserves_induced_counts r s hdeck P hinv
  have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
      (eventCards n m).countP (fun l => P (cardMatrix q l)) = evenCompCardCount q m := by
    intro q _
    have hcongr : (eventCards n m).countP (fun l => P (cardMatrix q l)) =
        (eventCards n m).countP (fun l => decide (subsetEdgeCount q l.toFinset % 2 = 0)) := by
      apply List.countP_congr
      intro l hl
      have hnd : l.Nodup := (((mem_eventCards_iff l).mp hl).1).imp ne_of_lt
      simp only [P, matEdgeCount_eq_subsetEdgeCount q hnd]
    rw [hcongr, eventCards_countP_eq_powersetCard (fun u => decide (subsetEdgeCount q u % 2 = 0))]
    unfold evenCompCardCount
    simp only [decide_eq_true_eq]
  rw [← hbridge r, ← hbridge s]
  exact hcp

private theorem evenCompCardCount_of_isoOrDual {n m : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (h : IsoOrDual r s) :
    evenCompCardCount r m = evenCompCardCount s m := by
  have hflip : ∀ u : Finset (Fin n), subsetEdgeCount (flipRel s) u = subsetEdgeCount s u := by
    intro u
    unfold subsetEdgeCount
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ heq; exact Prod.swap_injective heq
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hcongr : ∀ {q : Fin n → Fin n → Prop} [DecidableRel q] (e : r ≃r q),
      evenCompCardCount r m = evenCompCardCount q m := by
    intro q _ e
    unfold evenCompCardCount
    refine Finset.card_bij (fun S _ => S.image e.toEquiv) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      refine ⟨by rw [Finset.card_image_of_injective _ e.toEquiv.injective, hS.1], ?_⟩
      rw [subsetEdgeCount_image_bij r q e.toEquiv S (fun _ _ _ _ => e.map_rel_iff)]
      exact hS.2
    · intro S1 _ S2 _ heq
      ext x
      have := Finset.ext_iff.mp heq (e x)
      simpa [e.injective.eq_iff] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      refine ⟨T.image e.symm.toEquiv, ?_, by ext y; simp⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by rw [Finset.card_image_of_injective _ e.symm.toEquiv.injective, hT.1], ?_⟩
      have heq' : (T.image e.symm.toEquiv).image e.toEquiv = T := by ext y; simp
      rw [← subsetEdgeCount_image_bij r q e.toEquiv (T.image e.symm.toEquiv)
        (fun _ _ _ _ => e.map_rel_iff), heq']
      exact hT.2
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact hcongr e
  · obtain ⟨e⟩ := h
    rw [hcongr e]
    unfold evenCompCardCount
    congr 1; ext S; simp [hflip]

/-- Exact quantitative `(k + 1)`-deck separation for `pathPoset k false` and `pathPoset k true`:
exact generating polynomial difference `X^((k - 1)^2 / 4) * (1 - X)^k`, exact parity-bin gap
`2^(k - 1)`, non-equality of `(k + 1)`-decks, and `¬ IsoOrDual` for every `k >= 1`. -/
theorem pathPoset_exact_k_plus_1_separation (k : ℕ) (hk : 1 ≤ k) :
    cardCompPoly (pathPoset k true).before (k + 1) -
      cardCompPoly (pathPoset k false).before (k + 1) =
      (Polynomial.X : Polynomial ℤ) ^ ((k - 1) ^ 2 / 4) * (1 - Polynomial.X) ^ k ∧
    ((evenCompCardCount (pathPoset k true).before (k + 1) : ℤ) -
      (evenCompCardCount (pathPoset k false).before (k + 1) : ℤ)).natAbs = 2 ^ (k - 1) ∧
    ¬ SameDeck (pathPoset k false).before (pathPoset k true).before (k + 1) ∧
    ¬ IsoOrDual (pathPoset k false).before (pathPoset k true).before := by
  have hpoly := cardCompPoly_pathPoset_diff k hk
  have heval_side : ∀ side : Bool,
      (cardCompPoly (pathPoset k side).before (k + 1)).eval (-1) =
        2 * (evenCompCardCount (pathPoset k side).before (k + 1) : ℤ) -
          ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).card := by
    intro side
    unfold cardCompPoly evenCompCardCount
    change (Polynomial.evalRingHom (-1)) _ = _
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom]
    have hsp := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1))
      (p := fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0)
      (f := fun S => Polynomial.eval (-1) ((Polynomial.X : Polynomial ℤ) ^
        subsetEdgeCount (pathPoset k side).before S))
    rw [← hsp]
    have h1 : (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
        (fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0),
        Polynomial.eval (-1) ((Polynomial.X : Polynomial ℤ) ^
          subsetEdgeCount (pathPoset k side).before S)) =
        (((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
          (fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0)).card := by
      calc (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
              (fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0),
              Polynomial.eval (-1) ((Polynomial.X : Polynomial ℤ) ^
                subsetEdgeCount (pathPoset k side).before S))
          = ∑ _S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
              (fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0), (1 : ℤ) :=
            Finset.sum_congr rfl fun S hS => by
              rw [Polynomial.eval_pow, Polynomial.eval_X]
              exact (Nat.even_iff.mpr (Finset.mem_filter.mp hS).2).neg_one_pow
        _ = _ := by simp
    have h2 : (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
        (fun S => ¬ subsetEdgeCount (pathPoset k side).before S % 2 = 0),
        Polynomial.eval (-1) ((Polynomial.X : Polynomial ℤ) ^
          subsetEdgeCount (pathPoset k side).before S)) =
        - ((((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
          (fun S => ¬ subsetEdgeCount (pathPoset k side).before S % 2 = 0)).card : ℤ) := by
      calc (∑ S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
              (fun S => ¬ subsetEdgeCount (pathPoset k side).before S % 2 = 0),
              Polynomial.eval (-1) ((Polynomial.X : Polynomial ℤ) ^
                subsetEdgeCount (pathPoset k side).before S))
          = ∑ _S ∈ ((Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1)).filter
              (fun S => ¬ subsetEdgeCount (pathPoset k side).before S % 2 = 0), (-1 : ℤ) :=
            Finset.sum_congr rfl fun S hS => by
              rw [Polynomial.eval_pow, Polynomial.eval_X]
              exact (Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hS).2; omega)).neg_one_pow
        _ = _ := by simp
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k + 2))).powersetCard (k + 1))
      (p := fun S => subsetEdgeCount (pathPoset k side).before S % 2 = 0)
    rw [h1, h2]
    omega
  have heval_diff :
      2 * ((evenCompCardCount (pathPoset k true).before (k + 1) : ℤ) -
        (evenCompCardCount (pathPoset k false).before (k + 1) : ℤ)) =
      (-1 : ℤ) ^ ((k - 1) ^ 2 / 4) * (2 : ℤ) ^ k := by
    have h := congrArg (Polynomial.eval (-1)) hpoly
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, heval_side true,
      heval_side false] at h
    have hsub : (1 : ℤ) - (-1 : ℤ) = 2 := by norm_num
    rw [hsub] at h
    linarith
  have hnatAbs :
      ((evenCompCardCount (pathPoset k true).before (k + 1) : ℤ) -
        (evenCompCardCount (pathPoset k false).before (k + 1) : ℤ)).natAbs = 2 ^ (k - 1) := by
    have h := congrArg Int.natAbs heval_diff
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h
    have h2 : Int.natAbs (2 : ℤ) = 2 := rfl
    simp only [h2, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul] at h
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    rw [hpow] at h
    omega
  have hne : evenCompCardCount (pathPoset k false).before (k + 1) ≠
      evenCompCardCount (pathPoset k true).before (k + 1) := by
    intro heq
    rw [heq, sub_self, Int.natAbs_zero] at hnatAbs
    exact (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide : 0 < 2))) hnatAbs.symm
  exact ⟨hpoly, hnatAbs,
    fun hd => hne (evenCompCardCount_of_sameDeck _ _ hd),
    fun hi => hne (evenCompCardCount_of_isoOrDual _ _ hi)⟩

/-! ## Part IV. Connected Order-8 Witness, Universal k + 3 Floor, Crown Rigidity & Linear Bounds -/

/-! ### Part IV-A. Connected 8-Event Bounded Witness for k <= 3 -/

private def maskEdge8 (rows : List ℕ) (i j : Fin 8) : Bool :=
  (rows[i.val]?.getD 0).testBit j.val

private def conn8LeftRows : List ℕ := [254, 240, 160, 192, 192, 128, 128, 0]
private def conn8RightRows : List ℕ := [254, 240, 192, 192, 160, 128, 128, 0]

/-- First connected 8-event bounded witness (interior successor masks `[56, 16, 32, 32, 0, 0]`),
handling `k = 0, 1, 2, 3` with connected interior Hasse diagram. -/
def conn8Left : BoundedCausalSet (Fin 8) where
  before i j := maskEdge8 conn8LeftRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 7
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel conn8Left.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge8 conn8LeftRows i j = true))

/-- Second connected 8-event bounded witness (interior successor masks `[56, 32, 32, 16, 0, 0]`),
handling `k = 0, 1, 2, 3` with connected interior Hasse diagram. -/
def conn8Right : BoundedCausalSet (Fin 8) where
  before i j := maskEdge8 conn8RightRows i j = true
  irrefl := by decide +kernel
  trans := by decide +kernel
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := 7
  bot_before := by decide +kernel
  before_top := by decide +kernel

instance : DecidableRel conn8Right.before := fun i j =>
  inferInstanceAs (Decidable (maskEdge8 conn8RightRows i j = true))

private def labelCard8 (r : Fin 8 → Fin 8 → Prop) [DecidableRel r]
    (l : List (Fin 8)) : List (Fin 8) :=
  let degree := fun i => 8 * l.countP (fun j => decide (r j i)) + l.countP (fun j => decide (r i j))
  let base := l.insertionSort fun i j => degree i ≤ degree j
  let key := fun i =>
    let neighbors := l.foldl (fun a j => if r i j then a + degree j else a) 0
    let predecessors := base.foldl (fun a j => 2 * a + (decide (r j i)).toNat) 0
    (500 * degree i + neighbors) * 2 ^ l.length + predecessors
  l.insertionSort fun i j => key i ≤ key j

private theorem label8_perm (r : Fin 8 → Fin 8 → Prop) [DecidableRel r] (l : List (Fin 8)) :
    (labelCard8 r l).Perm l := List.perm_insertionSort _ _

private def radix8 {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, a :: xs =>
    let p := fun x => (key x).testBit k
    radix8 key k ((a :: xs).filter p) ++ radix8 key k ((a :: xs).filter fun x => !p x)

private theorem radix8_perm {α : Type} (key : α → ℕ) (k : ℕ) (xs : List α) :
    (radix8 key k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => exact .refl _
    | cons a l => exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

private def matrixKey8 (m : List (List Bool)) : ℕ :=
  m.foldl (fun v row => row.foldl (fun a b => 2 * a + b.toNat) v) 0

private def labeledDeck8 (r : Fin 8 → Fin 8 → Prop) [DecidableRel r] (k : ℕ) :=
  radix8 matrixKey8 (k * k) ((eventCards 8 k).map fun l => cardMatrix r (labelCard8 r l))

private theorem deck8_of_labels (r s : Fin 8 → Fin 8 → Prop) [DecidableRel r] [DecidableRel s]
    (k : ℕ) (h : labeledDeck8 r k = labeledDeck8 s k) : SameDeck r s k := by
  refine ⟨labelCard8 r, labelCard8 s, label8_perm r, label8_perm s, ?_⟩
  apply (radix8_perm matrixKey8 (k * k) _).symm.trans
  change (labeledDeck8 r k).Perm _
  rw [h]
  exact radix8_perm _ _ _

/-- Count of `m`-cards with exactly one strictly comparable pair. -/
def oneEdgeCardCount {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (m : ℕ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard m).filter fun S =>
    subsetEdgeCount r S = 1).card

private theorem oneEdgeCardCount_of_sameDeck {n m : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hdeck : SameDeck r s m) :
    oneEdgeCardCount r m = oneEdgeCardCount s m := by
  let P : List (List Bool) → Bool := fun M => decide (matEdgeCount M = 1)
  have hinv : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
      l.Perm l' → P (cardMatrix q l) = P (cardMatrix q l') := by
    intro q _ l l' hp
    simp only [P, matEdgeCount_perm q hp]
  have hcp := same_deck_preserves_induced_counts r s hdeck P hinv
  have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
      (eventCards n m).countP (fun l => P (cardMatrix q l)) = oneEdgeCardCount q m := by
    intro q _
    have hcongr : (eventCards n m).countP (fun l => P (cardMatrix q l)) =
        (eventCards n m).countP (fun l => decide (subsetEdgeCount q l.toFinset = 1)) := by
      apply List.countP_congr
      intro l hl
      have hnd : l.Nodup := (((mem_eventCards_iff l).mp hl).1).imp ne_of_lt
      simp only [P, matEdgeCount_eq_subsetEdgeCount q hnd]
    rw [hcongr, eventCards_countP_eq_powersetCard (fun u => decide (subsetEdgeCount q u = 1))]
    unfold oneEdgeCardCount
    simp only [decide_eq_true_eq]
  rw [← hbridge r, ← hbridge s]
  exact hcp

private theorem oneEdgeCardCount_of_isoOrDual {n m : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (h : IsoOrDual r s) :
    oneEdgeCardCount r m = oneEdgeCardCount s m := by
  have hflip : ∀ u : Finset (Fin n), subsetEdgeCount (flipRel s) u = subsetEdgeCount s u := by
    intro u
    unfold subsetEdgeCount
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ heq; exact Prod.swap_injective heq
    · intro q hq
      refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
  have hcongr : ∀ {q : Fin n → Fin n → Prop} [DecidableRel q] (e : r ≃r q),
      oneEdgeCardCount r m = oneEdgeCardCount q m := by
    intro q _ e
    unfold oneEdgeCardCount
    refine Finset.card_bij (fun S _ => S.image e.toEquiv) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      refine ⟨by rw [Finset.card_image_of_injective _ e.toEquiv.injective, hS.1], ?_⟩
      rw [subsetEdgeCount_image_bij r q e.toEquiv S (fun _ _ _ _ => e.map_rel_iff)]
      exact hS.2
    · intro S1 _ S2 _ heq
      ext x
      have := Finset.ext_iff.mp heq (e x)
      simpa [e.injective.eq_iff] using this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      refine ⟨T.image e.symm.toEquiv, ?_, by ext y; simp⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨by rw [Finset.card_image_of_injective _ e.symm.toEquiv.injective, hT.1], ?_⟩
      have heq' : (T.image e.symm.toEquiv).image e.toEquiv = T := by ext y; simp
      rw [← subsetEdgeCount_image_bij r q e.toEquiv (T.image e.symm.toEquiv)
        (fun _ _ _ _ => e.map_rel_iff), heq']
      exact hT.2
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact hcongr e
  · obtain ⟨e⟩ := h
    rw [hcongr e]
    unfold oneEdgeCardCount
    congr 1; ext S; simp [hflip]

private theorem conn8Left_connected : InteriorConnected conn8Left := by
  have hreach : ∀ x : Fin 8, IsInterior conn8Left x →
      Relation.ReflTransGen (interiorAdj conn8Left) 1 x := by
    intro x hx
    fin_cases x
    · exact (hx.1 rfl).elim
    · exact .refl
    · exact (Relation.ReflTransGen.single (b := (5 : Fin 8))
        ⟨by decide, by decide, Or.inl (by decide)⟩).tail
        ⟨by decide, by decide, Or.inr (by decide)⟩
    · exact (Relation.ReflTransGen.single (b := (6 : Fin 8))
        ⟨by decide, by decide, Or.inl (by decide)⟩).tail
        ⟨by decide, by decide, Or.inr (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact (hx.2 rfl).elim
  refine ⟨⟨1, by decide, by decide⟩, fun x y hx hy => ?_⟩
  exact (reflTransGen_interiorAdj_symm _ (hreach x hx)).trans (hreach y hy)

private theorem conn8Right_connected : InteriorConnected conn8Right := by
  have hreach : ∀ x : Fin 8, IsInterior conn8Right x →
      Relation.ReflTransGen (interiorAdj conn8Right) 1 x := by
    intro x hx
    fin_cases x
    · exact (hx.1 rfl).elim
    · exact .refl
    · exact (Relation.ReflTransGen.single (b := (6 : Fin 8))
        ⟨by decide, by decide, Or.inl (by decide)⟩).tail
        ⟨by decide, by decide, Or.inr (by decide)⟩
    · exact (Relation.ReflTransGen.single (b := (6 : Fin 8))
        ⟨by decide, by decide, Or.inl (by decide)⟩).tail
        ⟨by decide, by decide, Or.inr (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by decide, Or.inl (by decide)⟩
    · exact (hx.2 rfl).elim
  refine ⟨⟨1, by decide, by decide⟩, fun x y hx hy => ?_⟩
  exact (reflTransGen_interiorAdj_symm _ (hreach x hx)).trans (hreach y hy)

/-- Certified connected 8-event bounded witness for `k <= 3`:
both interiors are connected, all five global invariants and all directed `<= 3`-decks agree,
while four-cards with exactly one comparable pair occur `2` versus `3` times. -/
theorem conn8_connected_deck3_collision :
    InteriorConnected conn8Left ∧ InteriorConnected conn8Right ∧
    SameFiveInvariants conn8Left conn8Right ∧
    (∀ i : Fin 4, SameDeck conn8Left.before conn8Right.before i) ∧
    oneEdgeCardCount conn8Left.before 4 = 2 ∧
    oneEdgeCardCount conn8Right.before 4 = 3 ∧
    ¬ SameDeck conn8Left.before conn8Right.before 4 ∧
    ¬ IsoOrDual conn8Left.before conn8Right.before := by
  have hfive : SameFiveInvariants conn8Left conn8Right := by
    apply five_invariants_of_finite_tables _ _ 6 <;>
      first | decide +kernel | (intro t; cases t <;> decide +kernel)
  have hdecks : ∀ i : Fin 4, SameDeck conn8Left.before conn8Right.before i := by
    intro i
    apply deck8_of_labels
    fin_cases i <;> decide +kernel
  have hL : oneEdgeCardCount conn8Left.before 4 = 2 := by decide +kernel
  have hR : oneEdgeCardCount conn8Right.before 4 = 3 := by decide +kernel
  have hne : oneEdgeCardCount conn8Left.before 4 ≠ oneEdgeCardCount conn8Right.before 4 := by
    rw [hL, hR]; decide
  exact ⟨conn8Left_connected, conn8Right_connected, hfive, hdecks, hL, hR,
    fun hd => hne (oneEdgeCardCount_of_sameDeck _ _ hd),
    fun hi => hne (oneEdgeCardCount_of_isoOrDual _ _ hi)⟩

/-! ### Part IV-B. Universal All-k Deck Subtraction Lower Bound (`k + 3 <= n`) -/

private theorem list_perm_exists_equiv {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ π : Equiv.Perm (Fin l.length),
      ∀ i : Fin l.length, l'[i.val]'(hp.length_eq ▸ i.isLt) = l[π i] := by
  induction hp with
  | nil =>
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 h ih =>
    obtain ⟨π, hπ⟩ := ih
    let σ : Equiv.Perm (Fin (l1.length + 1)) :=
      { toFun := Fin.cases 0 (fun j => (π j).succ)
        invFun := Fin.cases 0 (fun j => (π.symm j).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨σ, fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simpa [σ] using hπ j
  | swap x y l =>
    let σ : Equiv.Perm (Fin (l.length + 2)) :=
      Equiv.swap (⟨0, by omega⟩ : Fin (l.length + 2)) (⟨1, by omega⟩ : Fin (l.length + 2))
    refine ⟨σ, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => simp [σ, Equiv.swap_apply_left]
    | 1 => simp [σ, Equiv.swap_apply_right]
    | j + 2 =>
      have hne0 : (⟨j + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨0, by omega⟩ := fun h => by cases h
      have hne1 : (⟨j + 2, hi⟩ : Fin (l.length + 2)) ≠ ⟨1, by omega⟩ := fun h => by cases h
      have hfix : σ ⟨j + 2, hi⟩ = ⟨j + 2, hi⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp [hfix]
  | @trans l1 l2 l3 h12 h23 ih12 ih23 =>
    obtain ⟨π1, hπ1⟩ := ih12
    obtain ⟨π2, hπ2⟩ := ih23
    let eLen : Fin l1.length ≃ Fin l2.length := finCongr h12.length_eq
    let σ : Equiv.Perm (Fin l1.length) := (eLen.trans (π2.trans eLen.symm)).trans π1
    refine ⟨σ, fun i => ?_⟩
    have h2 := hπ2 (eLen i)
    have h1 := hπ1 (eLen.symm (π2 (eLen i)))
    simpa [σ, eLen] using h2.trans h1

private noncomputable def matIsoTo {j : ℕ} (H : Fin j → Fin j → Prop) (M : List (List Bool)) : Bool :=
  letI := Classical.propDecidable
  decide (M.length = j ∧ ∃ σ : Equiv.Perm (Fin j),
    ∀ a b : Fin j, ((M[a.val]?.getD [])[b.val]?.getD false = true) ↔ H (σ a) (σ b))

private theorem cardMatrix_getElem_getElem {n : ℕ} (q : Fin n → Fin n → Prop) [DecidableRel q]
    (l : List (Fin n)) {a b : ℕ} (ha : a < l.length) (hb : b < l.length) :
    (((cardMatrix q l)[a]?.getD [])[b]?.getD false = true) ↔ q (l[a]'ha) (l[b]'hb) := by
  have hlen : (cardMatrix q l).length = l.length := by simp [cardMatrix]
  have ha' : a < (cardMatrix q l).length := hlen.symm ▸ ha
  rw [List.getElem?_eq_getElem ha', Option.getD_some]
  have hrow : (cardMatrix q l)[a]'ha' = l.map (fun j => decide (q (l[a]'ha) j)) := by
    simp [cardMatrix]
  rw [hrow]
  have hb' : b < (l.map (fun j => decide (q (l[a]'ha) j))).length := by simp [hb]
  rw [List.getElem?_eq_getElem hb', Option.getD_some, List.getElem_map, decide_eq_true_eq]

private theorem matIsoTo_perm {n j : ℕ} (H : Fin j → Fin j → Prop)
    (q : Fin n → Fin n → Prop) [DecidableRel q] {l l' : List (Fin n)} (hp : l.Perm l') :
    matIsoTo H (cardMatrix q l) = matIsoTo H (cardMatrix q l') := by
  classical
  unfold matIsoTo
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, cardMatrix, List.length_map]
  obtain ⟨π, hπ⟩ := list_perm_exists_equiv hp
  have hlen_eq : l.length = l'.length := hp.length_eq
  constructor
  · rintro ⟨hlen, σ, hσ⟩
    refine ⟨hlen_eq.symm.trans hlen, ?_⟩
    let e : Fin j ≃ Fin l.length := finCongr hlen.symm
    let σ' : Equiv.Perm (Fin j) := ((e.trans π).trans e.symm).trans σ
    refine ⟨σ', fun a b => ?_⟩
    have ha : a.val < l'.length := by omega
    have hb : b.val < l'.length := by omega
    change (((cardMatrix q l')[a.val]?.getD [])[b.val]?.getD false = true) ↔ H (σ' a) (σ' b)
    rw [cardMatrix_getElem_getElem q l' ha hb]
    have hpa : l'[a.val]'ha = l[π (e a)] := hπ (e a)
    have hpb : l'[b.val]'hb = l[π (e b)] := hπ (e b)
    rw [hpa, hpb]
    have horig := hσ (e.symm (π (e a))) (e.symm (π (e b)))
    change (((cardMatrix q l)[(e.symm (π (e a))).val]?.getD [])[(e.symm (π (e b))).val]?.getD false = true) ↔ _ at horig
    rw [cardMatrix_getElem_getElem q l (by simp [e]) (by simp [e])] at horig
    simpa [σ', e] using horig
  · rintro ⟨hlen', σ, hσ⟩
    refine ⟨hlen_eq.trans hlen', ?_⟩
    let e : Fin j ≃ Fin l.length := finCongr (hlen_eq.trans hlen').symm
    let σ' : Equiv.Perm (Fin j) := ((e.trans π.symm).trans e.symm).trans σ
    refine ⟨σ', fun a b => ?_⟩
    have ha : a.val < l.length := by omega
    have hb : b.val < l.length := by omega
    change (((cardMatrix q l)[a.val]?.getD [])[b.val]?.getD false = true) ↔ H (σ' a) (σ' b)
    rw [cardMatrix_getElem_getElem q l ha hb]
    have hpa : l'[(e.symm (π.symm (e a))).val]'(by simp [e]; omega) = l[a.val]'ha := by
      simpa [e] using hπ (π.symm (e a))
    have hpb : l'[(e.symm (π.symm (e b))).val]'(by simp [e]; omega) = l[b.val]'hb := by
      simpa [e] using hπ (π.symm (e b))
    rw [← hpa, ← hpb]
    have horig := hσ (e.symm (π.symm (e a))) (e.symm (π.symm (e b)))
    change (((cardMatrix q l')[(e.symm (π.symm (e a))).val]?.getD [])[(e.symm (π.symm (e b))).val]?.getD false = true) ↔ _ at horig
    rw [cardMatrix_getElem_getElem q l' (by simp [e]; omega) (by simp [e]; omega)] at horig
    simpa [σ', e] using horig

private theorem matIsoTo_cardMatrix_iff {n j : ℕ} (H : Fin j → Fin j → Prop)
    (q : Fin n → Fin n → Prop) [DecidableRel q] {l : List (Fin n)} (hnd : l.Nodup) (hlen : l.length = j) :
    matIsoTo H (cardMatrix q l) = true ↔
      Nonempty ((fun a b : l.toFinset => q a.1 b.1) ≃r H) := by
  classical
  unfold matIsoTo
  simp only [decide_eq_true_eq, cardMatrix, List.length_map, hlen, true_and]
  -- Canonical bijection between Fin j and l.toFinset via indexing into l
  have hbij_inj : Function.Injective (fun a : Fin j => (⟨l[a.val]'(hlen.symm ▸ a.isLt),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩ : l.toFinset)) := by
    intro a b hab
    have hv : l[a.val]'(hlen.symm ▸ a.isLt) = l[b.val]'(hlen.symm ▸ b.isLt) :=
      congrArg Subtype.val hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv)
  have hbij_surj : Function.Surjective (fun a : Fin j => (⟨l[a.val]'(hlen.symm ▸ a.isLt),
      List.mem_toFinset.mpr (List.getElem_mem _)⟩ : l.toFinset)) := by
    rintro ⟨x, hx⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact ⟨⟨idx, hlen ▸ hidx⟩, rfl⟩
  let eIdx : Fin j ≃ l.toFinset := Equiv.ofBijective _ ⟨hbij_inj, hbij_surj⟩
  have heIdx_val : ∀ a : Fin j, (eIdx a).1 = l[a.val]'(hlen.symm ▸ a.isLt) := fun _ => rfl
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨{ toEquiv := eIdx.symm.trans σ, map_rel_iff' := ?_ }⟩
    intro x y
    obtain ⟨a, rfl⟩ := eIdx.surjective x
    obtain ⟨b, rfl⟩ := eIdx.surjective y
    have h1 := hσ a b
    change (((cardMatrix q l)[a.val]?.getD [])[b.val]?.getD false = true) ↔ H (σ a) (σ b) at h1
    rw [cardMatrix_getElem_getElem q l (hlen.symm ▸ a.isLt) (hlen.symm ▸ b.isLt)] at h1
    simpa [heIdx_val] using h1.symm
  · rintro ⟨iso⟩
    refine ⟨eIdx.trans iso.toEquiv, fun a b => ?_⟩
    change (((cardMatrix q l)[a.val]?.getD [])[b.val]?.getD false = true) ↔ _
    rw [cardMatrix_getElem_getElem q l (hlen.symm ▸ a.isLt) (hlen.symm ▸ b.isLt)]
    simpa [heIdx_val] using (iso.map_rel_iff (a := eIdx a) (b := eIdx b)).symm

private noncomputable def relIsoCardCount {n : ℕ} (r : Fin n → Fin n → Prop)
    (S : Finset (Fin n)) {j : ℕ} (H : Fin j → Fin j → Prop) : ℕ := by
  classical
  exact ((S.powersetCard j).filter fun (u : Finset (Fin n)) =>
    Nonempty ((fun a b : ↥u => r a.1 b.1) ≃r H)).card

private theorem sameDeck_preserves_bounded_isoCount {n j : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (hdeck : SameDeck r s j) (H : Fin j → Fin j → Prop) :
    relIsoCardCount r Finset.univ H = relIsoCardCount s Finset.univ H := by
  classical
  have hcp := same_deck_preserves_induced_counts r s hdeck (matIsoTo H) (fun q _ _ _ hp => matIsoTo_perm H q hp)
  have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
      (eventCards n j).countP (fun l => matIsoTo H (cardMatrix q l)) =
        relIsoCardCount q Finset.univ H := by
    intro q _
    let P : Finset (Fin n) → Bool :=
      fun u => decide (Nonempty ((fun a b : ↥u => q a.1 b.1) ≃r H))
    have hcongr : (eventCards n j).countP (fun l => matIsoTo H (cardMatrix q l)) =
        (eventCards n j).countP (fun l => P l.toFinset) := by
      apply List.countP_congr
      intro l hl
      have ⟨hpw, hlen⟩ := (mem_eventCards_iff l).mp hl
      exact (matIsoTo_cardMatrix_iff H q (hpw.imp ne_of_lt) hlen).trans decide_eq_true_iff.symm
    rw [hcongr, eventCards_countP_eq_powersetCard P]
    unfold relIsoCardCount
    congr 1
  rw [← hbridge r, ← hbridge s]
  exact hcp

private def interiorFinset {n : ℕ} (P : BoundedCausalSet (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x => IsInterior P x

private def IsStrictMin {j : ℕ} (H : Fin j → Fin j → Prop) (b : Fin j) : Prop :=
  (∀ x, x ≠ b → H b x) ∧ (∀ x, ¬ H x b)

private def IsStrictMax {j : ℕ} (H : Fin j → Fin j → Prop) (t : Fin j) : Prop :=
  (∀ x, x ≠ t → H x t) ∧ (∀ x, ¬ H t x)

private theorem isStrictMin_unique {j : ℕ} {H : Fin j → Fin j → Prop} {b1 b2 : Fin j}
    (h1 : IsStrictMin H b1) (h2 : IsStrictMin H b2) : b1 = b2 := by
  by_contra hne
  exact h1.2 b2 (h2.1 b1 hne)

private theorem isStrictMax_unique {j : ℕ} {H : Fin j → Fin j → Prop} {t1 t2 : Fin j}
    (h1 : IsStrictMax H t1) (h2 : IsStrictMax H t2) : t1 = t2 := by
  by_contra hne
  exact h1.2 t2 (h2.1 t1 hne)

private def delIdxRel {m : ℕ} (H : Fin (m + 1) → Fin (m + 1) → Prop) (b : Fin (m + 1)) :
    Fin m → Fin m → Prop :=
  fun x y => H (b.succAbove x) (b.succAbove y)

private theorem iso_insert_bot_iff {n m : ℕ} (P : BoundedCausalSet (Fin n))
    (v : Finset (Fin n)) (hv : P.bot ∉ v) (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (b : Fin (m + 1)) (hb : IsStrictMin H b) :
    Nonempty ((fun x y : ↥(insert P.bot v) => P.before x.1 y.1) ≃r H) ↔
      Nonempty ((fun x y : ↥v => P.before x.1 y.1) ≃r delIdxRel H b) := by
  classical
  constructor
  · rintro ⟨e⟩
    have heb : e ⟨P.bot, Finset.mem_insert_self _ _⟩ = b := by
      apply isStrictMin_unique _ hb
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · obtain ⟨x, rfl⟩ := e.surjective y
        have hne : x.1 ≠ P.bot := fun h => hy (congrArg e (Subtype.ext h))
        exact e.map_rel_iff.mpr (P.bot_before x.1 hne)
      · obtain ⟨x, rfl⟩ := e.surjective y
        have hx := e.map_rel_iff.mp hy
        by_cases hxb : x.1 = P.bot
        · rw [hxb] at hx; exact P.irrefl P.bot hx
        · exact P.asymm (P.bot_before x.1 hxb) hx
    have hmap_ne : ∀ x : v, e ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ≠ b := by
      intro x h
      have := e.injective (h.trans heb.symm)
      have hxb : x.1 = P.bot := congrArg Subtype.val this
      exact hv (hxb ▸ x.2)
    have hsurj_sa : ∀ y : Fin (m + 1), y ≠ b → ∃ z : Fin m, b.succAbove z = y :=
      fun y hy => Fin.exists_succAbove_eq hy
    let invSA : {y : Fin (m + 1) // y ≠ b} ≃ Fin m :=
      Equiv.symm (Equiv.ofBijective (fun z : Fin m => (⟨b.succAbove z, Fin.succAbove_ne b z⟩ : {y // y ≠ b}))
        ⟨fun z1 z2 h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨y, hy⟩ => let ⟨z, hz⟩ := hsurj_sa y hy; ⟨z, Subtype.ext hz⟩⟩)
    have h_sa_inv : ∀ y (hy : y ≠ b), b.succAbove (invSA ⟨y, hy⟩) = y := by
      intro y hy
      exact congrArg Subtype.val (invSA.symm_apply_apply ⟨y, hy⟩)
    let f : v → Fin m := fun x => invSA ⟨e ⟨x.1, Finset.mem_insert_of_mem x.2⟩, hmap_ne x⟩
    have hf_inj : Function.Injective f := by
      intro x1 x2 h
      have h1 := congrArg Subtype.val (invSA.injective h)
      have h2 := congrArg Subtype.val (e.injective h1)
      exact Subtype.ext h2
    have hf_surj : Function.Surjective f := by
      intro z
      let y := b.succAbove z
      have hyb : y ≠ b := Fin.succAbove_ne b z
      let x := e.symm y
      have hxb : x.1 ≠ P.bot := by
        intro h
        have hx_eq : x = ⟨P.bot, Finset.mem_insert_self _ _⟩ := Subtype.ext h
        have : y = b := by rw [← e.apply_symm_apply y, show e.symm y = x from rfl, hx_eq, heb]
        exact hyb this
      have hxv : x.1 ∈ v := (Finset.mem_insert.mp x.2).resolve_left hxb
      refine ⟨⟨x.1, hxv⟩, ?_⟩
      apply invSA.symm.injective
      apply Subtype.ext
      change b.succAbove (invSA ⟨e ⟨x.1, Finset.mem_insert_of_mem hxv⟩, _⟩) = b.succAbove z
      rw [h_sa_inv]
      have hx' : (⟨x.1, Finset.mem_insert_of_mem hxv⟩ : ↥(insert P.bot v)) = x := Subtype.ext rfl
      rw [hx']
      exact e.apply_symm_apply y
    refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, map_rel_iff' := ?_ }⟩
    intro x1 x2
    change delIdxRel H b (f x1) (f x2) ↔ P.before x1.1 x2.1
    unfold delIdxRel f
    rw [h_sa_inv, h_sa_inv]
    exact e.map_rel_iff
  · rintro ⟨e⟩
    let toF : ↥(insert P.bot v) → Fin (m + 1) := fun x =>
      if h : x.1 = P.bot then b
      else b.succAbove (e ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩)
    have h_inj : Function.Injective toF := by
      intro x1 x2 h
      dsimp only [toF] at h
      split_ifs at h with h1 h2 h2
      · exact Subtype.ext (h1.trans h2.symm)
      · exact (Fin.succAbove_ne b _ h.symm).elim
      · exact (Fin.succAbove_ne b _ h).elim
      · have he := e.injective (Fin.succAbove_right_injective h)
        exact Subtype.ext (congrArg (Subtype.val : ↥v → Fin n) he)
    have h_surj : Function.Surjective toF := by
      intro y
      by_cases hyb : y = b
      · subst hyb
        exact ⟨⟨P.bot, Finset.mem_insert_self _ _⟩, by simp [toF]⟩
      · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hyb
        let x := e.symm z
        have hxb : x.1 ≠ P.bot := fun h => hv (h ▸ x.2)
        refine ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, ?_⟩
        simp only [toF, hxb, ↓reduceDIte]
        have hx' : (⟨x.1, (Finset.mem_insert.mp (Finset.mem_insert_of_mem x.2)).resolve_left hxb⟩ : ↥v) = x :=
          Subtype.ext rfl
        rw [hx', e.apply_symm_apply]
    refine ⟨{ toEquiv := Equiv.ofBijective toF ⟨h_inj, h_surj⟩, map_rel_iff' := ?_ }⟩
    intro x1 x2
    change H (toF x1) (toF x2) ↔ P.before x1.1 x2.1
    dsimp only [toF]
    split_ifs with h1 h2 h2
    · rw [h1, h2]
      exact ⟨fun h => (hb.2 b h).elim, fun h => (P.irrefl P.bot h).elim⟩
    · rw [h1]
      exact ⟨fun _ => P.bot_before x2.1 h2, fun _ => hb.1 _ (Fin.succAbove_ne b _)⟩
    · rw [h2]
      exact ⟨fun h => (hb.2 _ h).elim, fun h => (P.asymm (P.bot_before x1.1 h1) h).elim⟩
    · exact e.map_rel_iff

private theorem iso_insert_top_iff {n m : ℕ} (P : BoundedCausalSet (Fin n))
    (v : Finset (Fin n)) (hv : P.top ∉ v) (H : Fin (m + 1) → Fin (m + 1) → Prop)
    (t : Fin (m + 1)) (ht : IsStrictMax H t) :
    Nonempty ((fun x y : ↥(insert P.top v) => P.before x.1 y.1) ≃r H) ↔
      Nonempty ((fun x y : ↥v => P.before x.1 y.1) ≃r delIdxRel H t) := by
  classical
  -- Apply `iso_insert_bot_iff` to the order dual of `P`!
  let Pdual : BoundedCausalSet (Fin n) :=
    { before := flipRel P.before
      irrefl := P.irrefl
      trans := fun h1 h2 => P.trans h2 h1
      finiteDiamond := fun _ _ => Set.toFinite _
      bot := P.top
      top := P.bot
      bot_before := P.before_top
      before_top := P.bot_before }
  have hmin : IsStrictMin (flipRel H) t := ht
  have hiff := iso_insert_bot_iff Pdual v hv (flipRel H) t hmin
  have h1 : Nonempty ((fun x y : ↥(insert P.top v) => P.before x.1 y.1) ≃r H) ↔
      Nonempty ((fun x y : ↥(insert Pdual.bot v) => Pdual.before x.1 y.1) ≃r flipRel H) :=
    ⟨fun ⟨e⟩ => ⟨relIsoFlip e⟩, fun ⟨e⟩ => ⟨(relIsoFlipFlip _).symm.trans ((relIsoFlip e).trans (relIsoFlipFlip H))⟩⟩
  have h2 : Nonempty ((fun x y : ↥v => P.before x.1 y.1) ≃r delIdxRel H t) ↔
      Nonempty ((fun x y : ↥v => Pdual.before x.1 y.1) ≃r delIdxRel (flipRel H) t) :=
    ⟨fun ⟨e⟩ => ⟨relIsoFlip e⟩, fun ⟨e⟩ => ⟨(relIsoFlipFlip _).symm.trans ((relIsoFlip e).trans (relIsoFlipFlip _))⟩⟩
  exact h1.trans (hiff.trans h2.symm)

private theorem iso_implies_strictMin_of_bot_mem {n j : ℕ} (P : BoundedCausalSet (Fin n))
    (u : Finset (Fin n)) (hb : P.bot ∈ u) (H : Fin j → Fin j → Prop)
    (he : Nonempty ((fun x y : u => P.before x.1 y.1) ≃r H)) :
    ∃ b : Fin j, IsStrictMin H b := by
  obtain ⟨e⟩ := he
  refine ⟨e ⟨P.bot, hb⟩, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hne : x.1 ≠ P.bot := fun h => hy (congrArg e (Subtype.ext h))
    exact e.map_rel_iff.mpr (P.bot_before x.1 hne)
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx := e.map_rel_iff.mp hy
    by_cases hxb : x.1 = P.bot
    · rw [hxb] at hx; exact P.irrefl P.bot hx
    · exact P.asymm (P.bot_before x.1 hxb) hx

private theorem iso_implies_strictMax_of_top_mem {n j : ℕ} (P : BoundedCausalSet (Fin n))
    (u : Finset (Fin n)) (ht : P.top ∈ u) (H : Fin j → Fin j → Prop)
    (he : Nonempty ((fun x y : u => P.before x.1 y.1) ≃r H)) :
    ∃ t : Fin j, IsStrictMax H t := by
  obtain ⟨e⟩ := he
  refine ⟨e ⟨P.top, ht⟩, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hne : x.1 ≠ P.top := fun h => hy (congrArg e (Subtype.ext h))
    exact e.map_rel_iff.mpr (P.before_top x.1 hne)
  · obtain ⟨x, rfl⟩ := e.surjective y
    have hx := e.map_rel_iff.mp hy
    by_cases hxt : x.1 = P.top
    · rw [hxt] at hx; exact P.irrefl P.top hx
    · exact P.asymm (P.before_top x.1 hxt) hx

private noncomputable def isoCards {n j : ℕ} (P : BoundedCausalSet (Fin n))
    (H : Fin j → Fin j → Prop) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard j).filter
    fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)

private theorem bounded_isoCount_split {n j : ℕ} (P : BoundedCausalSet (Fin n))
    (H : Fin j → Fin j → Prop) :
    relIsoCardCount P.before Finset.univ H =
      relIsoCardCount P.before (interiorFinset P) H +
      ((isoCards P H).filter fun u => P.bot ∈ u ∧ P.top ∉ u).card +
      ((isoCards P H).filter fun u => P.bot ∉ u ∧ P.top ∈ u).card +
      ((isoCards P H).filter fun u => P.bot ∈ u ∧ P.top ∈ u).card := by
  let U := isoCards P H
  let U00 := U.filter fun u => P.bot ∉ u ∧ P.top ∉ u
  let U10 := U.filter fun u => P.bot ∈ u ∧ P.top ∉ u
  let U01 := U.filter fun u => P.bot ∉ u ∧ P.top ∈ u
  let U11 := U.filter fun u => P.bot ∈ u ∧ P.top ∈ u
  have hU_card : relIsoCardCount P.before Finset.univ H = U.card := by
    unfold relIsoCardCount U isoCards
    congr 1
  have hU00_eq : U00.card = relIsoCardCount P.before (interiorFinset P) H := by
    unfold relIsoCardCount
    congr 1
    ext u
    simp only [U00, U, isoCards, interiorFinset, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨hc, hiso⟩, hnb, hnt⟩
      refine ⟨⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hnb (h ▸ hx), fun h => hnt (h ▸ hx)⟩, hc⟩, hiso⟩
    · rintro ⟨⟨hsub, hc⟩, hiso⟩
      exact ⟨⟨hc, hiso⟩, fun hb => (Finset.mem_filter.mp (hsub hb)).2.1 rfl,
        fun ht => (Finset.mem_filter.mp (hsub ht)).2.2 rfl⟩
  have hpart : U = U00 ∪ U10 ∪ U01 ∪ U11 := by
    ext u
    simp only [Finset.mem_union, U00, U10, U01, U11, Finset.mem_filter]
    by_cases hb : P.bot ∈ u <;> by_cases ht : P.top ∈ u <;> tauto
  have hd1 : Disjoint U00 U10 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hd2 : Disjoint (U00 ∪ U10) U01 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_union.mp h1 with h | h
    · exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h2).2.2
    · exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h2).2.2
  have hd3 : Disjoint (U00 ∪ U10 ∪ U01) U11 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_union.mp h1 with h | h
    · rcases Finset.mem_union.mp h with h' | h'
      · exact (Finset.mem_filter.mp h').2.1 (Finset.mem_filter.mp h2).2.1
      · exact (Finset.mem_filter.mp h').2.2 (Finset.mem_filter.mp h2).2.2
    · exact (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp h2).2.1
  rw [hU_card, hpart, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1, hU00_eq]

private theorem interior_decks_eq_of_bounded_decks {n k : ℕ}
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hbtA : A.bot ≠ A.top) (hbtB : B.bot ≠ B.top)
    (hdecks : ∀ i : Fin (k + 1), SameDeck A.before B.before i) :
    ∀ j ≤ k, ∀ (H : Fin j → Fin j → Prop),
      relIsoCardCount A.before (interiorFinset A) H =
        relIsoCardCount B.before (interiorFinset B) H := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjk H
    have hbd : relIsoCardCount A.before Finset.univ H = relIsoCardCount B.before Finset.univ H :=
      sameDeck_preserves_bounded_isoCount A.before B.before (hdecks ⟨j, Nat.lt_succ_of_le hjk⟩) H
    have hspA := bounded_isoCount_split A H
    have hspB := bounded_isoCount_split B H
    let UA := ((Finset.univ : Finset (Fin n)).powersetCard j).filter
      fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => A.before a.1 b.1) ≃r H)
    let UB := ((Finset.univ : Finset (Fin n)).powersetCard j).filter
      fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => B.before a.1 b.1) ≃r H)
    have hUA_eq : isoCards A H = UA := by ext u; simp [isoCards, UA]
    have hUB_eq : isoCards B H = UB := by ext u; simp [isoCards, UB]
    rw [hUA_eq] at hspA
    rw [hUB_eq] at hspB
    -- Show the three boundary terms agree between A and B using IH at j - 1 and j - 2!
    have hbot_eq : (UA.filter fun u => A.bot ∈ u ∧ A.top ∉ u).card =
        (UB.filter fun u => B.bot ∈ u ∧ B.top ∉ u).card := by
      cases j with
      | zero =>
        have hzero : ∀ P : BoundedCausalSet (Fin n),
            ((((Finset.univ : Finset (Fin n)).powersetCard 0).filter
              fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
              fun u => P.bot ∈ u ∧ P.top ∉ u).card = 0 := by
          intro P
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hbt
          have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2
          rw [Finset.card_eq_zero.mp hc] at hbt
          exact Finset.notMem_empty _ hbt.1
        rw [hzero A, hzero B]
      | succ m =>
        by_cases hmin : ∃ b : Fin (m + 1), IsStrictMin H b
        · obtain ⟨b, hb⟩ := hmin
          have hside : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∈ u ∧ P.top ∉ u).card =
              relIsoCardCount P.before (interiorFinset P) (delIdxRel H b) := by
            intro P hbtP
            unfold relIsoCardCount
            refine Finset.card_bij (fun u _ => u.erase P.bot) ?_ ?_ ?_
            · intro u hu
              have hu1 := Finset.mem_filter.mp hu
              have hu2 := Finset.mem_filter.mp hu1.1
              have huc := (Finset.mem_powersetCard.mp hu2.1).2
              have hsub : u.erase P.bot ⊆ interiorFinset P := by
                intro x hx
                have hx' := Finset.mem_erase.mp hx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1,
                  fun ht => hu1.2.2 (ht ▸ hx'.2)⟩
              have hcard : (u.erase P.bot).card = m := by
                rw [Finset.card_erase_of_mem hu1.2.1, huc]; omega
              have hins : insert P.bot (u.erase P.bot) = u := Finset.insert_erase hu1.2.1
              have hiso := (iso_insert_bot_iff P (u.erase P.bot) (Finset.notMem_erase _ _) H b hb).mp
                (hins.symm ▸ hu2.2)
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hiso⟩
            · intro u1 h1 u2 h2 heq
              rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.1,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2.1, heq]
            · intro v hv
              have hv' := Finset.mem_filter.mp hv
              have hvp := Finset.mem_powersetCard.mp hv'.1
              have hnb : P.bot ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.1 rfl
              have hnt : P.top ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.2 rfl
              have hiso := (iso_insert_bot_iff P v hnb H b hb).mpr hv'.2
              refine ⟨insert P.bot v, ?_, Finset.erase_insert hnb⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_insert_of_notMem hnb, hvp.2]⟩, hiso⟩,
                Finset.mem_insert_self _ _, fun ht => ?_⟩
              rcases Finset.mem_insert.mp ht with h | h
              · exact hbtP h.symm
              · exact hnt h
          rw [hside A hbtA, hside B hbtB]
          exact ih m (by omega) (by omega) (delIdxRel H b)
        · have hzero : ∀ P : BoundedCausalSet (Fin n),
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∈ u ∧ P.top ∉ u).card = 0 := by
            intro P
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hbt
            exact hmin (iso_implies_strictMin_of_bot_mem P u hbt.1 H (Finset.mem_filter.mp hu).2)
          rw [hzero A, hzero B]
    have htop_eq : (UA.filter fun u => A.bot ∉ u ∧ A.top ∈ u).card =
        (UB.filter fun u => B.bot ∉ u ∧ B.top ∈ u).card := by
      cases j with
      | zero =>
        have hzero : ∀ P : BoundedCausalSet (Fin n),
            ((((Finset.univ : Finset (Fin n)).powersetCard 0).filter
              fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
              fun u => P.bot ∉ u ∧ P.top ∈ u).card = 0 := by
          intro P
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hbt
          have hc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2
          rw [Finset.card_eq_zero.mp hc] at hbt
          exact Finset.notMem_empty _ hbt.2
        rw [hzero A, hzero B]
      | succ m =>
        by_cases hmax : ∃ t : Fin (m + 1), IsStrictMax H t
        · obtain ⟨t, ht⟩ := hmax
          have hside : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∉ u ∧ P.top ∈ u).card =
              relIsoCardCount P.before (interiorFinset P) (delIdxRel H t) := by
            intro P hbtP
            unfold relIsoCardCount
            refine Finset.card_bij (fun u _ => u.erase P.top) ?_ ?_ ?_
            · intro u hu
              have hu1 := Finset.mem_filter.mp hu
              have hu2 := Finset.mem_filter.mp hu1.1
              have huc := (Finset.mem_powersetCard.mp hu2.1).2
              have hsub : u.erase P.top ⊆ interiorFinset P := by
                intro x hx
                have hx' := Finset.mem_erase.mp hx
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun hb => hu1.2.1 (hb ▸ hx'.2), hx'.1⟩
              have hcard : (u.erase P.top).card = m := by
                rw [Finset.card_erase_of_mem hu1.2.2, huc]; omega
              have hins : insert P.top (u.erase P.top) = u := Finset.insert_erase hu1.2.2
              have hiso := (iso_insert_top_iff P (u.erase P.top) (Finset.notMem_erase _ _) H t ht).mp
                (hins.symm ▸ hu2.2)
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hiso⟩
            · intro u1 h1 u2 h2 heq
              rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.2,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2.2, heq]
            · intro v hv
              have hv' := Finset.mem_filter.mp hv
              have hvp := Finset.mem_powersetCard.mp hv'.1
              have hnb : P.bot ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.1 rfl
              have hnt : P.top ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.2 rfl
              have hiso := (iso_insert_top_iff P v hnt H t ht).mpr hv'.2
              refine ⟨insert P.top v, ?_, Finset.erase_insert hnt⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                  by rw [Finset.card_insert_of_notMem hnt, hvp.2]⟩, hiso⟩,
                fun hb => ?_, Finset.mem_insert_self _ _⟩
              rcases Finset.mem_insert.mp hb with h | h
              · exact hbtP h
              · exact hnb h
          rw [hside A hbtA, hside B hbtB]
          exact ih m (by omega) (by omega) (delIdxRel H t)
        · have hzero : ∀ P : BoundedCausalSet (Fin n),
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 1)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∉ u ∧ P.top ∈ u).card = 0 := by
            intro P
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hbt
            exact hmax (iso_implies_strictMax_of_top_mem P u hbt.2 H (Finset.mem_filter.mp hu).2)
          rw [hzero A, hzero B]
    have hboth_eq : (UA.filter fun u => A.bot ∈ u ∧ A.top ∈ u).card =
        (UB.filter fun u => B.bot ∈ u ∧ B.top ∈ u).card := by
      rcases j with _ | _ | m
      · have hzero : ∀ P : BoundedCausalSet (Fin n),
            ((((Finset.univ : Finset (Fin n)).powersetCard 0).filter
              fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
              fun u => P.bot ∈ u ∧ P.top ∈ u).card = 0 := by
          intro P; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hbt
          rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2] at hbt
          exact Finset.notMem_empty _ hbt.1
        rw [hzero A, hzero B]
      · have hzero : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
            ((((Finset.univ : Finset (Fin n)).powersetCard 1).filter
              fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
              fun u => P.bot ∈ u ∧ P.top ∈ u).card = 0 := by
          intro P hbtP; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u hu hbt
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).2
          rw [hx, Finset.mem_singleton, Finset.mem_singleton] at hbt
          exact hbtP (hbt.1.trans hbt.2.symm)
        rw [hzero A hbtA, hzero B hbtB]
      · by_cases hboth : ∃ (b t : Fin (m + 2)), b ≠ t ∧ IsStrictMin H b ∧ IsStrictMax H t
        · obtain ⟨b, t, hbtH, hb, ht⟩ := hboth
          obtain ⟨t', ht'eq⟩ := Fin.exists_succAbove_eq (Ne.symm hbtH)
          have ht'_max : IsStrictMax (delIdxRel H b) t' := by
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · unfold delIdxRel
              rw [ht'eq]
              exact ht.1 (b.succAbove x) (fun h => hx (Fin.succAbove_right_injective (h.trans ht'eq.symm)))
            · unfold delIdxRel at hx
              rw [ht'eq] at hx
              exact ht.2 (b.succAbove x) hx
          have hside : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 2)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∈ u ∧ P.top ∈ u).card =
              relIsoCardCount P.before (interiorFinset P) (delIdxRel (delIdxRel H b) t') := by
            intro P hbtP
            unfold relIsoCardCount
            refine Finset.card_bij (fun u _ => (u.erase P.bot).erase P.top) ?_ ?_ ?_
            · intro u hu
              have hu1 := Finset.mem_filter.mp hu
              have hu2 := Finset.mem_filter.mp hu1.1
              have huc := (Finset.mem_powersetCard.mp hu2.1).2
              have ht_mem : P.top ∈ u.erase P.bot := Finset.mem_erase.mpr ⟨hbtP.symm, hu1.2.2⟩
              have hsub : (u.erase P.bot).erase P.top ⊆ interiorFinset P := by
                intro x hx
                have hx1 := Finset.mem_erase.mp hx
                have hx2 := Finset.mem_erase.mp hx1.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2.1, hx1.1⟩
              have hcard : ((u.erase P.bot).erase P.top).card = m := by
                rw [Finset.card_erase_of_mem ht_mem, Finset.card_erase_of_mem hu1.2.1, huc]; omega
              have hins1 : insert P.bot (u.erase P.bot) = u := Finset.insert_erase hu1.2.1
              have hiso1 := (iso_insert_bot_iff P (u.erase P.bot) (Finset.notMem_erase _ _) H b hb).mp
                (hins1.symm ▸ hu2.2)
              have hins2 : insert P.top ((u.erase P.bot).erase P.top) = u.erase P.bot :=
                Finset.insert_erase ht_mem
              have hiso2 := (iso_insert_top_iff P ((u.erase P.bot).erase P.top)
                (Finset.notMem_erase _ _) (delIdxRel H b) t' ht'_max).mp (hins2.symm ▸ hiso1)
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hiso2⟩
            · intro u1 h1 u2 h2 heq
              have ht1 : P.top ∈ u1.erase P.bot := Finset.mem_erase.mpr ⟨hbtP.symm, (Finset.mem_filter.mp h1).2.2⟩
              have ht2 : P.top ∈ u2.erase P.bot := Finset.mem_erase.mpr ⟨hbtP.symm, (Finset.mem_filter.mp h2).2.2⟩
              have he1 : u1.erase P.bot = u2.erase P.bot := by
                rw [← Finset.insert_erase ht1, ← Finset.insert_erase ht2, heq]
              rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2.1,
                ← Finset.insert_erase (Finset.mem_filter.mp h2).2.1, he1]
            · intro v hv
              have hv' := Finset.mem_filter.mp hv
              have hvp := Finset.mem_powersetCard.mp hv'.1
              have hnb : P.bot ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.1 rfl
              have hnt : P.top ∉ v := fun h => (Finset.mem_filter.mp (hvp.1 h)).2.2 rfl
              have hnb' : P.bot ∉ insert P.top v := fun h => by
                rcases Finset.mem_insert.mp h with h1 | h1
                · exact hbtP h1
                · exact hnb h1
              have hiso1 := (iso_insert_top_iff P v hnt (delIdxRel H b) t' ht'_max).mpr hv'.2
              have hiso2 := (iso_insert_bot_iff P (insert P.top v) hnb' H b hb).mpr hiso1
              refine ⟨insert P.bot (insert P.top v), ?_, ?_⟩
              · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                    by rw [Finset.card_insert_of_notMem hnb', Finset.card_insert_of_notMem hnt, hvp.2]⟩,
                  hiso2⟩,
                  Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
              · rw [Finset.erase_insert hnb', Finset.erase_insert hnt]
          rw [hside A hbtA, hside B hbtB]
          exact ih m (by omega) (by omega) (delIdxRel (delIdxRel H b) t')
        · have hzero : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
              ((((Finset.univ : Finset (Fin n)).powersetCard (m + 2)).filter
                fun (u : Finset (Fin n)) => Nonempty ((fun a b : ↥u => P.before a.1 b.1) ≃r H)).filter
                fun u => P.bot ∈ u ∧ P.top ∈ u).card = 0 := by
            intro P hbtP
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hbt
            have hiso := (Finset.mem_filter.mp hu).2
            obtain ⟨b, hb⟩ := iso_implies_strictMin_of_bot_mem P u hbt.1 H hiso
            obtain ⟨t, ht⟩ := iso_implies_strictMax_of_top_mem P u hbt.2 H hiso
            obtain ⟨e⟩ := hiso
            have hne : b ≠ t := by
              have h1 : b = e ⟨P.bot, hbt.1⟩ := isStrictMin_unique hb ⟨fun y hy => by
                obtain ⟨x, rfl⟩ := e.surjective y
                exact e.map_rel_iff.mpr (P.bot_before x.1 (fun h => hy (congrArg e (Subtype.ext h)))),
                fun y hy => by
                  obtain ⟨x, rfl⟩ := e.surjective y
                  have hx := e.map_rel_iff.mp hy
                  by_cases hxb : x.1 = P.bot
                  · rw [hxb] at hx; exact P.irrefl P.bot hx
                  · exact P.asymm (P.bot_before x.1 hxb) hx⟩
              have h2 : t = e ⟨P.top, hbt.2⟩ := isStrictMax_unique ht ⟨fun y hy => by
                obtain ⟨x, rfl⟩ := e.surjective y
                exact e.map_rel_iff.mpr (P.before_top x.1 (fun h => hy (congrArg e (Subtype.ext h)))),
                fun y hy => by
                  obtain ⟨x, rfl⟩ := e.surjective y
                  have hx := e.map_rel_iff.mp hy
                  by_cases hxt : x.1 = P.top
                  · rw [hxt] at hx; exact P.irrefl P.top hx
                  · exact P.asymm (P.before_top x.1 hxt) hx⟩
              rw [h1, h2]
              intro heq
              exact hbtP (congrArg Subtype.val (e.injective heq))
            exact hboth ⟨b, t, hne, hb, ht⟩
          rw [hzero A hbtA, hzero B hbtB]
    omega

/-- Universal all-`k` lower bound via inductive bounded-to-interior deck subtraction:
if two bounded causal sets on `Fin n` belong to `CollisionSizes k`, then `k + 3 <= n`. -/
theorem collisionSizes_ge_k_add_three (k n : ℕ) (hn : n ∈ CollisionSizes k) :
    k + 3 ≤ n := by
  classical
  have hn8 : 8 ≤ n := causal_deck_threshold_bounds.2.2 k n hn
  obtain ⟨A, B, _, _, _, hdecks, hnotIso⟩ := hn
  by_contra hlt
  have hle : n - 2 ≤ k := by omega
  have hbtA : A.bot ≠ A.top := by
    apply A.bot_ne_top_of_nontrivial
    by_contra! hall
    have h1 : Fintype.card (Fin n) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => (hall x).trans (hall y).symm
    simp at h1; omega
  have hbtB : B.bot ≠ B.top := by
    apply B.bot_ne_top_of_nontrivial
    by_contra! hall
    have h1 : Fintype.card (Fin n) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun x y => (hall x).trans (hall y).symm
    simp at h1; omega
  have hint_card : ∀ P : BoundedCausalSet (Fin n), P.bot ≠ P.top →
      (interiorFinset P).card = n - 2 := by
    intro P hbtP
    have heq : interiorFinset P = ((Finset.univ : Finset (Fin n)).erase P.bot).erase P.top := by
      ext x
      simp only [interiorFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact and_comm
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbtP.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardA : (interiorFinset A).card = n - 2 := hint_card A hbtA
  have hcardB : (interiorFinset B).card = n - 2 := hint_card B hbtB
  let eA : interiorFinset A ≃ Fin (n - 2) := (Fintype.equivFin (interiorFinset A)).trans
    (finCongr (by rw [Fintype.card_coe, hcardA]))
  let HA : Fin (n - 2) → Fin (n - 2) → Prop :=
    fun i j => A.before (eA.symm i).1 (eA.symm j).1
  have hA_iso : (fun x y : interiorFinset A => A.before x.1 y.1) ≃r HA :=
    { toEquiv := eA, map_rel_iff' := fun {x y} => by simp [HA] }
  have hposA : 0 < relIsoCardCount A.before (interiorFinset A) HA := by
    unfold relIsoCardCount
    refine Finset.card_pos.mpr ⟨interiorFinset A, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, hcardA⟩, ⟨hA_iso⟩⟩
  have heq_int := interior_decks_eq_of_bounded_decks A B hbtA hbtB hdecks (n - 2) hle HA
  rw [heq_int] at hposA
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hposA
  have hu' := Finset.mem_filter.mp hu
  have hup := Finset.mem_powersetCard.mp hu'.1
  have hu_eq : u = interiorFinset B :=
    Finset.eq_of_subset_of_card_le hup.1 (by rw [hup.2, hcardB])
  obtain ⟨eB⟩ := hu'.2
  let eInt : (fun x y : interiorFinset A => A.before x.1 y.1) ≃r
      (fun x y : interiorFinset B => B.before x.1 y.1) :=
    hA_iso.trans (hu_eq ▸ eB).symm
  -- Extend interior isomorphism `eInt` to full bounded isomorphism `A.before ≃r B.before`
  let toFull : Fin n → Fin n := fun x =>
    if h1 : x = A.bot then B.bot
    else if h2 : x = A.top then B.top
    else (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1
  let invFull : Fin n → Fin n := fun y =>
    if h1 : y = B.bot then A.bot
    else if h2 : y = B.top then A.top
    else (eInt.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1
  have hleft : Function.LeftInverse invFull toFull := by
    intro x
    dsimp only [toFull, invFull]
    by_cases h1 : x = A.bot
    · simp [h1]
    · by_cases h2 : x = A.top
      · simp [h2, hbtA.symm, hbtB.symm]
      · simp only [h1, h2, ↓reduceDIte]
        have hmem := (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).2
        have hnb : (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1 ≠ B.bot :=
          (Finset.mem_filter.mp hmem).2.1
        have hnt : (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1 ≠ B.top :=
          (Finset.mem_filter.mp hmem).2.2
        simp only [hnb, hnt, ↓reduceDIte]
        exact congrArg Subtype.val (eInt.symm_apply_apply _)
  have hright : Function.RightInverse invFull toFull := by
    intro y
    dsimp only [toFull, invFull]
    by_cases h1 : y = B.bot
    · simp [h1]
    · by_cases h2 : y = B.top
      · simp [h2, hbtA.symm, hbtB.symm]
      · simp only [h1, h2, ↓reduceDIte]
        have hmem := (eInt.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).2
        have hnb : (eInt.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1 ≠ A.bot :=
          (Finset.mem_filter.mp hmem).2.1
        have hnt : (eInt.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩).1 ≠ A.top :=
          (Finset.mem_filter.mp hmem).2.2
        simp only [hnb, hnt, ↓reduceDIte]
        exact congrArg Subtype.val (eInt.apply_symm_apply _)
  let eFull : A.before ≃r B.before :=
    { toEquiv := ⟨toFull, invFull, hleft, hright⟩
      map_rel_iff' := by
        intro x y
        change B.before (toFull x) (toFull y) ↔ A.before x y
        dsimp only [toFull]
        by_cases hx1 : x = A.bot <;> by_cases hx2 : x = A.top <;>
          by_cases hy1 : y = A.bot <;> by_cases hy2 : y = A.top
        · exact (hbtA (hx1.symm.trans hx2)).elim
        · exact (hbtA (hx1.symm.trans hx2)).elim
        · exact (hbtA (hx1.symm.trans hx2)).elim
        · exact (hbtA (hx1.symm.trans hx2)).elim
        · exact (hbtA (hy1.symm.trans hy2)).elim
        · simp [hx1, hy1, B.irrefl, A.irrefl]
        · simp [hx1, hy2, hbtA.symm, B.bot_before B.top hbtB.symm, A.bot_before A.top hbtA.symm]
        · have hny : (eInt ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2⟩⟩).1 ≠ B.bot :=
            (Finset.mem_filter.mp (eInt _).2).2.1
          simp [hx1, hy1, hy2, B.bot_before _ hny, A.bot_before y hy1]
        · exact (hbtA (hy1.symm.trans hy2)).elim
        · simp only [hx2, hy1, hbtA.symm, ↓reduceDIte]
          exact ⟨fun h => (B.asymm (B.bot_before B.top hbtB.symm) h).elim,
            fun h => (A.asymm (A.bot_before A.top hbtA.symm) h).elim⟩
        · simp [hx2, hy2, hbtA.symm, B.irrefl, A.irrefl]
        · have hny : (eInt ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hy2⟩⟩).1 ≠ B.top :=
            (Finset.mem_filter.mp (eInt _).2).2.2
          simp only [hx2, hy1, hy2, hbtA.symm, ↓reduceDIte]
          exact ⟨fun h => (B.asymm (B.before_top _ hny) h).elim,
            fun h => (A.asymm (A.before_top y hy2) h).elim⟩
        · exact (hbtA (hy1.symm.trans hy2)).elim
        · have hnx : (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩⟩).1 ≠ B.bot :=
            (Finset.mem_filter.mp (eInt _).2).2.1
          simp only [hx1, hx2, hy1, ↓reduceDIte]
          exact ⟨fun h => (B.asymm (B.bot_before _ hnx) h).elim,
            fun h => (A.asymm (A.bot_before x hx1) h).elim⟩
        · have hnx : (eInt ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩⟩).1 ≠ B.top :=
            (Finset.mem_filter.mp (eInt _).2).2.2
          simp [hx1, hx2, hy2, hbtA.symm, B.before_top _ hnx, A.before_top x hx2]
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte]
          exact eInt.map_rel_iff }
  exact hnotIso (Or.inl ⟨eFull⟩)

/-! ### Part IV-C. Why Pure Crown Products Cannot Cancel (Lucas Cycle Rigidity) -/

/-- The `2 × 2` Lucas transfer matrix `[[1, x], [1, 0]]` whose `r`-th trace is the
cycle independence polynomial `L_r(x)`. -/
noncomputable def lucasTransferMatrix (x : Polynomial ℤ) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  !![1, x; 1, 0]

/-- The `r`-th Lucas cycle independence polynomial `L_r(X) = tr(M(X)^r)` in `ℤ[X]`. -/
noncomputable def lucasPoly (r : ℕ) : Polynomial ℤ :=
  ((lucasTransferMatrix Polynomial.X) ^ r).trace

private theorem lucasPoly_zero : lucasPoly 0 = 2 := by
  unfold lucasPoly
  simp [Matrix.trace]

private theorem lucasPoly_one : lucasPoly 1 = 1 := by
  unfold lucasPoly lucasTransferMatrix
  simp [Matrix.trace, Fin.sum_univ_two]

private theorem lucasTransferMatrix_sq (x : Polynomial ℤ) :
    lucasTransferMatrix x ^ 2 = lucasTransferMatrix x + x • (1 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lucasTransferMatrix, sq, Matrix.mul_apply, Fin.sum_univ_two]

private theorem lucasPoly_succ_succ (r : ℕ) :
    lucasPoly (r + 2) = lucasPoly (r + 1) + Polynomial.X * lucasPoly r := by
  unfold lucasPoly
  rw [pow_add, lucasTransferMatrix_sq, mul_add, Matrix.mul_smul, mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, ← pow_succ]

private theorem lucasPoly_natDegree_le (r : ℕ) : 2 * (lucasPoly r).natDegree ≤ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · rw [lucasPoly_zero]; simp
    · rw [lucasPoly_one]; simp
    · rw [lucasPoly_succ_succ]
      have h1 := ih (r + 1) (by omega)
      have h2 := ih r (by omega)
      have hd_add : (lucasPoly (r + 1) + Polynomial.X * lucasPoly r).natDegree ≤
          max (lucasPoly (r + 1)).natDegree (Polynomial.X * lucasPoly r).natDegree :=
        Polynomial.natDegree_add_le _ _
      have hd_mul : (Polynomial.X * lucasPoly r).natDegree ≤ 1 + (lucasPoly r).natDegree := by
        calc (Polynomial.X * lucasPoly r).natDegree
            ≤ (Polynomial.X : Polynomial ℤ).natDegree + (lucasPoly r).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 1 + (lucasPoly r).natDegree := by simp
      omega

private theorem lucasPoly_coeff_zero_one (r : ℕ) (hr : 2 ≤ r) :
    (lucasPoly r).coeff 0 = 1 ∧ (lucasPoly r).coeff 1 = (r : ℤ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t
    · have h2 : lucasPoly 2 = 1 + 2 * Polynomial.X := by
        rw [lucasPoly_succ_succ 0, lucasPoly_one, lucasPoly_zero]; ring
      rw [h2]; simp [Polynomial.coeff_one]
    · have h3 : lucasPoly 3 = 1 + 3 * Polynomial.X := by
        rw [lucasPoly_succ_succ 1, show lucasPoly 2 = 1 + 2 * Polynomial.X from by
          rw [lucasPoly_succ_succ 0, lucasPoly_one, lucasPoly_zero]; ring, lucasPoly_one]
        ring
      rw [h3]; simp [Polynomial.coeff_one]
    · have hstep : 2 + (t + 2) = (2 + t) + 2 := by omega
      rw [hstep, lucasPoly_succ_succ]
      have ih1 := ih (t + 1) (by omega)
      have ih0 := ih t (by omega)
      rw [show 2 + (t + 1) = (2 + t) + 1 by omega] at ih1
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul,
        add_zero, ih1.1, ih1.2, ih0.1]
      exact ⟨trivial, by push_cast; ring⟩

/-- Fraction-free cleared-denominator substitution `(1 + X)^N * p(-X / (1 + X)^2)` in `ℤ[X]`,
valid for all `p : Polynomial ℤ` with `2 * p.natDegree <= N`. -/
noncomputable def lucasSubst (N : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  p.sum fun j c => Polynomial.C c * (-Polynomial.X : Polynomial ℤ) ^ j * (1 + Polynomial.X) ^ (N - 2 * j)

private theorem lucasSubst_add (N : ℕ) (p q : Polynomial ℤ) :
    lucasSubst N (p + q) = lucasSubst N p + lucasSubst N q := by
  unfold lucasSubst
  rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def]
  have hsub1 : (p + q).support ⊆ p.support ∪ q.support := Polynomial.support_add
  have hsub2 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have hsub3 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  rw [Finset.sum_subset hsub1 (fun j _ hnot => by
      rw [Polynomial.mem_support_iff, not_not] at hnot; rw [hnot]; simp),
    Finset.sum_subset hsub2 (fun j _ hnot => by
      rw [Polynomial.mem_support_iff, not_not] at hnot; rw [hnot]; simp),
    Finset.sum_subset hsub3 (fun j _ hnot => by
      rw [Polynomial.mem_support_iff, not_not] at hnot; rw [hnot]; simp),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeff_add, map_add]
  ring

private theorem lucasSubst_eq_sum_range (N : ℕ) (p : Polynomial ℤ) (hp : 2 * p.natDegree ≤ N) :
    lucasSubst N p = ∑ j ∈ Finset.range (N / 2 + 1),
      Polynomial.C (p.coeff j) * (-Polynomial.X : Polynomial ℤ) ^ j * (1 + Polynomial.X) ^ (N - 2 * j) := by
  unfold lucasSubst
  rw [Polynomial.sum_def]
  apply Finset.sum_subset
  · intro j hj
    rw [Finset.mem_range]
    have hle : j ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  · intro j _ hnot
    rw [Polynomial.mem_support_iff, not_not] at hnot
    simp [hnot]

private theorem lucasSubst_succ_deg (N : ℕ) (p : Polynomial ℤ) (hp : 2 * p.natDegree ≤ N) :
    lucasSubst (N + 1) p = (1 + Polynomial.X) * lucasSubst N p := by
  rw [lucasSubst_eq_sum_range (N + 1) p (by omega), lucasSubst_eq_sum_range N p hp, Finset.mul_sum]
  have hsub : Finset.range (N / 2 + 1) ⊆ Finset.range ((N + 1) / 2 + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun j hj hnot => by
    rw [Finset.mem_range] at hj hnot
    have hgt : p.natDegree < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hpow : N + 1 - 2 * j = (N - 2 * j) + 1 := by omega
  rw [hpow, pow_succ]
  ring

private theorem lucasSubst_C_mul_X_pow_mul (N1 N2 i : ℕ) (c : ℤ) (q : Polynomial ℤ)
    (hi : 2 * i ≤ N1) (hq : 2 * q.natDegree ≤ N2) :
    lucasSubst (N1 + N2) (Polynomial.C c * Polynomial.X ^ i * q) =
      (Polynomial.C c * (-Polynomial.X : Polynomial ℤ) ^ i * (1 + Polynomial.X) ^ (N1 - 2 * i)) *
        lucasSubst N2 q := by
  have hdeg : 2 * (Polynomial.C c * Polynomial.X ^ i * q).natDegree ≤ N1 + N2 := by
    have h1 : (Polynomial.C c * Polynomial.X ^ i * q).natDegree ≤
        (Polynomial.C c * Polynomial.X ^ i).natDegree + q.natDegree := Polynomial.natDegree_mul_le
    have h2 : (Polynomial.C c * Polynomial.X ^ i).natDegree ≤ i :=
      (Polynomial.natDegree_C_mul_le c _).trans (by simp)
    omega
  rw [lucasSubst_eq_sum_range (N1 + N2) _ hdeg, lucasSubst_eq_sum_range N2 q hq, Finset.mul_sum]
  let S : Finset ℕ := (Finset.range (N2 / 2 + 1)).image (fun r => i + r)
  have hS_sub : S ⊆ Finset.range ((N1 + N2) / 2 + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr ⊢
    omega
  have hS_zero : ∀ j ∈ Finset.range ((N1 + N2) / 2 + 1), j ∉ S →
      Polynomial.C ((Polynomial.C c * Polynomial.X ^ i * q).coeff j) *
        (-Polynomial.X : Polynomial ℤ) ^ j * (1 + Polynomial.X) ^ (N1 + N2 - 2 * j) = 0 := by
    intro j _ hnot
    have hcoeff0 : (Polynomial.C c * Polynomial.X ^ i * q).coeff j = 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      by_cases hij : i ≤ j
      · have hgt : q.natDegree < j - i := by
          by_contra hle
          have hmem : j - i ∈ Finset.range (N2 / 2 + 1) := by
            rw [Finset.mem_range]; omega
          exact hnot (Finset.mem_image.mpr ⟨j - i, hmem, by omega⟩)
        simp [hij, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      · simp [hij]
    rw [hcoeff0]; simp
  rw [← Finset.sum_subset hS_sub hS_zero,
    Finset.sum_image (fun a _ b _ h => Nat.add_left_cancel h)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  have hcoeff : (Polynomial.C c * Polynomial.X ^ i * q).coeff (i + r) = c * q.coeff r := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    simp
  have hpow : N1 + N2 - 2 * (i + r) = (N1 - 2 * i) + (N2 - 2 * r) := by omega
  rw [hcoeff, map_mul, pow_add, hpow, pow_add]
  ring

/-- Exact cleared-denominator Lucas substitution identity:
`(1 + X)^r * L_r(-X / (1 + X)^2) = 1 + X^r` in `ℤ[X]` for every `r : ℕ`. -/
theorem lucasPoly_subst_identity (r : ℕ) :
    lucasSubst r (lucasPoly r) = 1 + Polynomial.X ^ r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | r
    · rw [lucasPoly_zero]
      unfold lucasSubst
      rw [show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.sum_C_index (by simp)]
      norm_num
    · rw [lucasPoly_one]
      unfold lucasSubst
      rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from rfl, Polynomial.sum_C_index (by simp)]
      simp
    · rw [lucasPoly_succ_succ, lucasSubst_add,
        lucasSubst_succ_deg (r + 1) _ (lucasPoly_natDegree_le (r + 1)), ih (r + 1) (by omega)]
      have hmul : lucasSubst (2 + r) (Polynomial.C 1 * Polynomial.X ^ 1 * lucasPoly r) =
          (Polynomial.C 1 * (-Polynomial.X : Polynomial ℤ) ^ 1 * (1 + Polynomial.X) ^ (2 - 2 * 1)) *
            lucasSubst r (lucasPoly r) :=
        lucasSubst_C_mul_X_pow_mul 2 r 1 1 (lucasPoly r) (by omega) (lucasPoly_natDegree_le r)
      rw [show r + 2 = 2 + r by omega,
        show Polynomial.X * lucasPoly r = Polynomial.C 1 * Polynomial.X ^ 1 * lucasPoly r by simp,
        hmul, ih r (by omega)]
      simp
      ring

private theorem lucasSubst_mul (N1 N2 : ℕ) (p q : Polynomial ℤ)
    (hp : 2 * p.natDegree ≤ N1) (hq : 2 * q.natDegree ≤ N2) :
    lucasSubst (N1 + N2) (p * q) = lucasSubst N1 p * lucasSubst N2 q := by
  have hp_eq : p = ∑ i ∈ Finset.range (N1 / 2 + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hnot
    rw [Finset.mem_range] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  rw [lucasSubst_eq_sum_range N1 p hp, Finset.sum_mul]
  conv_lhs => rw [hp_eq, Finset.sum_mul]
  have hsum_add : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
      lucasSubst (N1 + N2) (∑ i ∈ s, f i) = ∑ i ∈ s, lucasSubst (N1 + N2) (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => unfold lucasSubst; simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lucasSubst_add, ih]
  rw [hsum_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  exact lucasSubst_C_mul_X_pow_mul N1 N2 i (p.coeff i) q (by omega) hq

private theorem multiset_prod_lucas_deg (S : Multiset ℕ) :
    2 * (S.map lucasPoly).prod.natDegree ≤ S.sum := by
  induction S using Multiset.induction with
  | empty => simp
  | cons r S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have h1 := Polynomial.natDegree_mul_le (p := lucasPoly r) (q := (S.map lucasPoly).prod)
    have h2 := lucasPoly_natDegree_le r
    omega

private theorem lucasSubst_prod_lucasPoly (S : Multiset ℕ) :
    lucasSubst S.sum (S.map lucasPoly).prod = (S.map fun r => 1 + Polynomial.X ^ r).prod := by
  induction S using Multiset.induction with
  | empty =>
    simp only [Multiset.sum_zero, Multiset.map_zero, Multiset.prod_zero]
    unfold lucasSubst
    rw [show (1 : Polynomial ℤ) = Polynomial.C 1 from rfl, Polynomial.sum_C_index (by simp)]
    simp
  | cons r S ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons]
    rw [lucasSubst_mul r S.sum (lucasPoly r) (S.map lucasPoly).prod
      (lucasPoly_natDegree_le r) (multiset_prod_lucas_deg S),
      lucasPoly_subst_identity r, ih]

private theorem coeff_zero_one_prod_lucasPoly (S : Multiset ℕ) (hS : ∀ r ∈ S, 2 ≤ r) :
    (S.map lucasPoly).prod.coeff 0 = 1 ∧ (S.map lucasPoly).prod.coeff 1 = (S.sum : ℤ) := by
  induction S using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons r S ih =>
    have hr : 2 ≤ r := hS r (Multiset.mem_cons_self r S)
    have hS' : ∀ x ∈ S, 2 ≤ x := fun x hx => hS x (Multiset.mem_cons_of_mem hx)
    have hih := ih hS'
    have hr01 := lucasPoly_coeff_zero_one r hr
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    constructor
    · rw [Polynomial.mul_coeff_zero, hr01.1, hih.1]; ring
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [hr01.1, hr01.2, hih.1, hih.2]
      push_cast; ring

private theorem coeff_prod_one_add_X_pow_le (A : Multiset ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hA : ∀ r ∈ A, m ≤ r) :
    (A.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod.coeff 0 = 1 ∧
    (∀ d, 0 < d → d < m → (A.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod.coeff d = 0) ∧
    (A.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod.coeff m = (A.count m : ℤ) := by
  induction A using Multiset.induction with
  | empty =>
    refine ⟨by simp, fun d hd _ => by
      simp [Polynomial.coeff_one, show d ≠ 0 by omega], ?_⟩
    simp [Polynomial.coeff_one, show m ≠ 0 by omega]
  | cons r A ih =>
    have hr : m ≤ r := hA r (Multiset.mem_cons_self r A)
    have hA' : ∀ x ∈ A, m ≤ x := fun x hx => hA x (Multiset.mem_cons_of_mem hx)
    obtain ⟨h0, hlt, hm_eq⟩ := ih hA'
    simp only [Multiset.map_cons, Multiset.prod_cons, add_mul, one_mul, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_mul']
    refine ⟨?_, ?_, ?_⟩
    · have hnot0 : ¬ r ≤ 0 := by omega
      simp [h0, hnot0]
    · intro d hd1 hd2
      have hnotd : ¬ r ≤ d := by omega
      simp [hlt d hd1 hd2, hnotd]
    · rw [hm_eq, Multiset.count_cons]
      by_cases hrm : r = m
      · subst hrm
        simp [h0]
      · have hnot : ¬ r ≤ m := by omega
        simp [hnot, Ne.symm hrm]

private theorem prod_one_add_X_pow_inj (S T : Multiset ℕ)
    (hS : ∀ r ∈ S, 1 ≤ r) (hT : ∀ r ∈ T, 1 ≤ r)
    (heq : (S.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod =
      (T.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod) :
    S = T := by
  generalize hn : S.card = n
  induction n using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    by_cases hSe : S = 0
    · subst hSe
      by_contra hTe
      obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm hTe)
      let Tfin : Finset ℕ := T.toFinset
      have hTne : Tfin.Nonempty := ⟨r, Multiset.mem_toFinset.mpr hr⟩
      let m := Tfin.min' hTne
      have hm_mem : m ∈ T := Multiset.mem_toFinset.mp (Finset.min'_mem Tfin hTne)
      have hm1 : 1 ≤ m := hT m hm_mem
      have hm_le : ∀ x ∈ T, m ≤ x := fun x hx => Finset.min'_le Tfin x (Multiset.mem_toFinset.mpr hx)
      have hTm := (coeff_prod_one_add_X_pow_le T m hm1 hm_le).2.2
      have hSm : ((0 : Multiset ℕ).map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod.coeff m = 0 := by
        simp [Polynomial.coeff_one, show m ≠ 0 by omega]
      rw [heq, hTm] at hSm
      have hpos : 0 < T.count m := Multiset.count_pos.mpr hm_mem
      omega
    · obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hSe
      let Sfin : Finset ℕ := S.toFinset
      have hSne : Sfin.Nonempty := ⟨r0, Multiset.mem_toFinset.mpr hr0⟩
      let m := Sfin.min' hSne
      have hm_memS : m ∈ S := Multiset.mem_toFinset.mp (Finset.min'_mem Sfin hSne)
      have hm1 : 1 ≤ m := hS m hm_memS
      have hm_leS : ∀ x ∈ S, m ≤ x := fun x hx => Finset.min'_le Sfin x (Multiset.mem_toFinset.mpr hx)
      have hSm := coeff_prod_one_add_X_pow_le S m hm1 hm_leS
      have hTe : T ≠ 0 := by
        intro hT0; subst hT0
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff m) heq
        rw [hSm.2.2] at hc
        have h0 : ((0 : Multiset ℕ).map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod.coeff m = 0 := by
          simp [Polynomial.coeff_one, show m ≠ 0 by omega]
        rw [h0] at hc
        have hpos : 0 < S.count m := Multiset.count_pos.mpr hm_memS
        omega
      obtain ⟨t0, ht0⟩ := Multiset.exists_mem_of_ne_zero hTe
      let Tfin : Finset ℕ := T.toFinset
      have hTne : Tfin.Nonempty := ⟨t0, Multiset.mem_toFinset.mpr ht0⟩
      let m' := Tfin.min' hTne
      have hm'_memT : m' ∈ T := Multiset.mem_toFinset.mp (Finset.min'_mem Tfin hTne)
      have hm'1 : 1 ≤ m' := hT m' hm'_memT
      have hm'_leT : ∀ x ∈ T, m' ≤ x := fun x hx => Finset.min'_le Tfin x (Multiset.mem_toFinset.mpr hx)
      have hTm' := coeff_prod_one_add_X_pow_le T m' hm'1 hm'_leT
      have hm_leT : ∀ x ∈ T, m ≤ x := by
        intro x hx
        have h1 : m' ≤ x := hm'_leT x hx
        have h2 : m ≤ m' := by
          by_contra hlt
          have hc := congrArg (fun p : Polynomial ℤ => p.coeff m') heq
          rw [hSm.2.1 m' (by omega) (by omega), hTm'.2.2] at hc
          have hpos : 0 < T.count m' := Multiset.count_pos.mpr hm'_memT
          omega
        omega
      have hTm := coeff_prod_one_add_X_pow_le T m hm1 hm_leT
      have hm_memT : m ∈ T := by
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff m) heq
        rw [hSm.2.2, hTm.2.2] at hc
        have hpos : 0 < S.count m := Multiset.count_pos.mpr hm_memS
        exact Multiset.count_pos.mp (by omega)
      obtain ⟨S', hS'_eq⟩ := Multiset.exists_cons_of_mem hm_memS
      obtain ⟨T', hT'_eq⟩ := Multiset.exists_cons_of_mem hm_memT
      rw [hS'_eq, hT'_eq] at heq ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons] at heq
      have hne0 : ((1 : Polynomial ℤ) + Polynomial.X ^ m) ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
        have hm0 : 0 ≠ m := by omega
        simp [hm0] at hc
      have heq' := mul_left_cancel₀ hne0 heq
      have hcard' : S'.card < n := by rw [← hn, hS'_eq, Multiset.card_cons]; omega
      have hS' : ∀ r ∈ S', 1 ≤ r := fun r hr => hS r (hS'_eq.symm ▸ Multiset.mem_cons_of_mem hr)
      have hT' : ∀ r ∈ T', 1 ≤ r := fun r hr => hT r (hT'_eq.symm ▸ Multiset.mem_cons_of_mem hr)
      rw [ih S'.card hcard' S' T' hS' hT' heq' rfl]

/-- **Why pure crown products cannot cancel:** products of Lucas cycle independence polynomials
`L_r(X) = tr(M(X)^r)` (with all cycle lengths `r >= 2`) uniquely determine the entire multiset
of cycle lengths! -/
theorem lucas_cycle_product_determines_multiset (S T : Multiset ℕ)
    (hS : ∀ r ∈ S, 2 ≤ r) (hT : ∀ r ∈ T, 2 ≤ r)
    (heq : (S.map lucasPoly).prod = (T.map lucasPoly).prod) :
    S = T := by
  have hsum : S.sum = T.sum := by
    have h1 := (coeff_zero_one_prod_lucasPoly S hS).2
    have h2 := (coeff_zero_one_prod_lucasPoly T hT).2
    rw [heq] at h1
    exact_mod_cast h1.symm.trans h2
  have hsub : (S.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod =
      (T.map fun r => (1 : Polynomial ℤ) + Polynomial.X ^ r).prod := by
    rw [← lucasSubst_prod_lucasPoly S, ← lucasSubst_prod_lucasPoly T, hsum, heq]
  exact prod_one_add_X_pow_inj S T
    (fun r hr => by have := hS r hr; omega)
    (fun r hr => by have := hT r hr; omega) hsub

/-! ### Part IV-D. Grand All-k Connected Five-Invariant Causal-Deck Linear Bounds Theorem -/

private theorem pathPoset_mem_collisionSizes (k : ℕ) (hk : 3 ≤ k) :
    2 * k + 2 ∈ CollisionSizes k :=
  ⟨pathPoset k false, pathPoset k true, inferInstance, inferInstance,
   pathPoset_same_five_invariants k hk,
   fun i => bounded_path_decks k i.val (Nat.lt_succ_iff.mp i.isLt),
   (pathPoset_exact_k_plus_1_separation k (by omega)).2.2.2⟩

private theorem pathPoset_mem_connectedCollisionSizes (k : ℕ) (hk : 4 ≤ k) :
    2 * k + 2 ∈ ConnectedCollisionSizes k :=
  ⟨pathPoset k false, pathPoset k true, inferInstance, inferInstance,
   pathPoset_same_five_invariants k (by omega),
   fun i => bounded_path_decks k i.val (Nat.lt_succ_iff.mp i.isLt),
   (pathPoset_exact_k_plus_1_separation k (by omega)).2.2.2,
   pathPoset_interior_connected k hk false,
   pathPoset_interior_connected k hk true⟩

private theorem conn8_mem_connectedCollisionSizes (k : ℕ) (hk : k ≤ 3) :
    8 ∈ ConnectedCollisionSizes k := by
  obtain ⟨hcL, hcR, hfive, hdecks, _, _, _, hne⟩ := conn8_connected_deck3_collision
  exact ⟨conn8Left, conn8Right, inferInstance, inferInstance, hfive,
    fun i => hdecks ⟨i.val, by omega⟩, hne, hcL, hcR⟩

private theorem connectedCollisionSizes_subset (k : ℕ) :
    ConnectedCollisionSizes k ⊆ CollisionSizes k := by
  rintro n ⟨A, B, da, db, h5, hd, hne, _, _⟩
  exact ⟨A, B, da, db, h5, hd, hne⟩

/-- **Grand All-`k` Connected Five-Invariant Causal-Set Higher-Deck Theorem:**
for EVERY `k : ℕ`,
`max 8 (k + 3) <= sInf (CollisionSizes k) <= sInf (ConnectedCollisionSizes k) <= max 8 (2 * k + 2)`,
with exact sharpness `= 8` for all `k <= 3`, `2 * k + 2 ∈ ConnectedCollisionSizes k` for all
`k >= 4`, `2 * k + 2 ∈ CollisionSizes k` for all `k >= 3`, and explicit small-`k` windows through `k = 6`. -/
theorem connected_five_invariant_causal_deck_linear_bounds :
    (∀ k : ℕ,
      max 8 (k + 3) ≤ sInf (CollisionSizes k) ∧
      sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
      sInf (ConnectedCollisionSizes k) ≤ max 8 (2 * k + 2)) ∧
    (∀ k : ℕ, k ≤ 3 →
      8 ∈ ConnectedCollisionSizes k ∧
      sInf (CollisionSizes k) = 8 ∧
      sInf (ConnectedCollisionSizes k) = 8) ∧
    (∀ k : ℕ, 4 ≤ k → 2 * k + 2 ∈ ConnectedCollisionSizes k) ∧
    (∀ k : ℕ, 3 ≤ k → 2 * k + 2 ∈ CollisionSizes k) ∧
    (sInf (CollisionSizes 3) = 8 ∧ sInf (ConnectedCollisionSizes 3) = 8 ∧
      8 ≤ sInf (CollisionSizes 4) ∧ sInf (ConnectedCollisionSizes 4) ≤ 10 ∧
      8 ≤ sInf (CollisionSizes 5) ∧ sInf (ConnectedCollisionSizes 5) ≤ 12 ∧
      9 ≤ sInf (CollisionSizes 6) ∧ sInf (ConnectedCollisionSizes 6) ≤ 14) := by
  have hmem_max : ∀ k : ℕ, max 8 (2 * k + 2) ∈ ConnectedCollisionSizes k := by
    intro k
    by_cases hk : k ≤ 3
    · rw [show max 8 (2 * k + 2) = 8 by omega]
      exact conn8_mem_connectedCollisionSizes k hk
    · rw [show max 8 (2 * k + 2) = 2 * k + 2 by omega]
      exact pathPoset_mem_connectedCollisionSizes k (by omega)
  have hmain : ∀ k : ℕ,
      max 8 (k + 3) ≤ sInf (CollisionSizes k) ∧
      sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
      sInf (ConnectedCollisionSizes k) ≤ max 8 (2 * k + 2) := by
    intro k
    have hne_conn : (ConnectedCollisionSizes k).Nonempty := ⟨max 8 (2 * k + 2), hmem_max k⟩
    have hne_all : (CollisionSizes k).Nonempty :=
      ⟨max 8 (2 * k + 2), connectedCollisionSizes_subset k (hmem_max k)⟩
    have hmem_inf_all : sInf (CollisionSizes k) ∈ CollisionSizes k := Nat.sInf_mem hne_all
    have hmem_inf_conn : sInf (ConnectedCollisionSizes k) ∈ ConnectedCollisionSizes k :=
      Nat.sInf_mem hne_conn
    refine ⟨max_le (causal_deck_threshold_bounds.2.2 k _ hmem_inf_all)
      (collisionSizes_ge_k_add_three k _ hmem_inf_all),
      Nat.sInf_le (connectedCollisionSizes_subset k hmem_inf_conn),
      Nat.sInf_le (hmem_max k)⟩
  have hsmall : ∀ k : ℕ, k ≤ 3 →
      8 ∈ ConnectedCollisionSizes k ∧
      sInf (CollisionSizes k) = 8 ∧
      sInf (ConnectedCollisionSizes k) = 8 := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hmain k
    have hm1 : max 8 (k + 3) = 8 := by omega
    have hm2 : max 8 (2 * k + 2) = 8 := by omega
    rw [hm1] at h1; rw [hm2] at h3
    exact ⟨conn8_mem_connectedCollisionSizes k hk, by omega, by omega⟩
  have h3 := hsmall 3 (by omega)
  have h4 := hmain 4
  have h5 := hmain 5
  have h6 := hmain 6
  refine ⟨hmain, hsmall, pathPoset_mem_connectedCollisionSizes, pathPoset_mem_collisionSizes,
    h3.2.1, h3.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by decide : 8 ≤ max 8 (4 + 3)) h4.1
  · exact h4.2.2
  · exact le_trans (by decide : 8 ≤ max 8 (5 + 3)) h5.1
  · exact h5.2.2
  · exact le_trans (by decide : 9 ≤ max 8 (6 + 3)) h6.1
  · exact h6.2.2

/-! ## Part V. Cross-Layer Transfers (`XFER.W18CCD.*`), Master Theorem, Witness, & Audit -/

/-- Combined causal observable for `pathPoset k b`: all five global invariants
(`chainHistogram`, `intervalAbundance`, `antichainHistogram`, `degreeProfile`,
`subposet3Count`), every linear Benincasa-Dowker `intervalAction`, and every directed
`<= k`-card isomorphism multiplicity. -/
noncomputable def pathCombinedSignature (k : ℕ) (b : Bool) :
    (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × Multiset (ℕ × ℕ) × (Subposet3 → ℕ) ×
    (ℝ → (ℕ → ℝ) → ℝ) × (∀ i : Fin (k + 1), (Fin i.val → Fin i.val → Prop) → ℕ) :=
  (chainHistogram (pathPoset k b).before,
   intervalAbundance (pathPoset k b).before,
   antichainHistogram (pathPoset k b).before,
   degreeProfile (pathPoset k b).before,
   subposet3Count (pathPoset k b).before,
   intervalAction (pathPoset k b),
   fun _i H => relIsoCardCount (pathPoset k b).before Finset.univ H)

/-- Transfer target `XFER.W18CCD.READOUT` (`.forbids`): for every `k >= 3`, no predicate readout
of the combined `<= k` signature (all five global invariants, every linear Benincasa-Dowker
action, and all directed `<= k`-card isomorphism multiplicities) can determine the number of
`(k + 1)`-cards with even comparability count (`evenCompCardCount (pathPoset k b).before (k + 1)`),
which differs between `pathPoset k true` and `pathPoset k false` by `2^(k - 1)` (with both
interiors connected for all `k >= 4`; at `k = 3`, `pathPoset 3 false` has two interior Hasse components,
while the separate connected 8-event witness `conn8Left`/`conn8Right` supplies a connected
order-8 pair). -/
theorem no_all_k_signature_readout_of_next_deck_parity (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∃ test :
        ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) × Multiset (ℕ × ℕ) × (Subposet3 → ℕ) ×
          (ℝ → (ℕ → ℝ) → ℝ) × (∀ i : Fin (k + 1), (Fin i.val → Fin i.val → Prop) → ℕ)) → Prop,
      ∀ b : Bool,
        test (pathCombinedSignature k b) ↔
          evenCompCardCount (pathPoset k b).before (k + 1) =
            evenCompCardCount (pathPoset k false).before (k + 1) := by
  have h5 := pathPoset_same_five_invariants k hk
  have hobs : pathCombinedSignature k false = pathCombinedSignature k true := by
    unfold pathCombinedSignature
    refine Prod.ext (funext h5.1) (Prod.ext (funext h5.2.1) (Prod.ext (funext h5.2.2.1)
      (Prod.ext h5.2.2.2.1 (Prod.ext (funext h5.2.2.2.2) (Prod.ext ?_ ?_)))))
    · funext v c
      unfold intervalAction
      apply congrArg (v * (2 * k + 2 : ℕ) + ·)
      exact Finset.sum_congr rfl fun m _ => congrArg (fun x : ℕ => c m * (x : ℝ)) (h5.2.1 m)
    · funext i H
      exact sameDeck_preserves_bounded_isoCount (pathPoset k false).before (pathPoset k true).before
        (bounded_path_decks k i.val (Nat.lt_succ_iff.mp i.isLt)) H
  have hgap := (pathPoset_exact_k_plus_1_separation k (by omega)).2.1
  have hne : evenCompCardCount (pathPoset k true).before (k + 1) ≠
      evenCompCardCount (pathPoset k false).before (k + 1) := by
    intro heq
    rw [heq, sub_self] at hgap
    have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
    change 0 = 2 ^ (k - 1) at hgap
    omega
  exact no_readout_of_fiber_split (x := false) (y := true) hobs rfl hne

/-- Interior levels of `Fin (k + 1)` funded at or above unit threshold
(`1 ≤ E.allocation i`) under the budgeted envelope `E`. -/
noncomputable def fundedDeckLevels (k : ℕ) (E : BudgetedEnvelope (Fin (k + 1))) :
    Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter (fun i => 1 ≤ E.allocation i)

private theorem card_fundedDeckLevels_le_k_of_underfunded (k : ℕ)
    (E : BudgetedEnvelope (Fin (k + 1))) {i : Fin (k + 1)} (hi : E.allocation i < 1) :
    i ∉ fundedDeckLevels k E ∧ (fundedDeckLevels k E).card ≤ k := by
  classical
  have hiNot : i ∉ fundedDeckLevels k E := by
    simp only [fundedDeckLevels, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le.mpr hi
  have hss : fundedDeckLevels k E ⊂ (Finset.univ : Finset (Fin (k + 1))) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun hEq => hiNot (hEq ▸ Finset.mem_univ i)⟩
  have hlt : (fundedDeckLevels k E).card < k + 1 := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  exact ⟨hiNot, Nat.lt_succ_iff.mp hlt⟩

private theorem no_funded_deck_readout_of_card_le (k : ℕ) (hk : 3 ≤ k)
    (E : BudgetedEnvelope (Fin (k + 1))) (hcard : (fundedDeckLevels k E).card ≤ k) :
    ¬ ∃ test : ((Fin (fundedDeckLevels k E).card → Fin (fundedDeckLevels k E).card → Prop) → ℕ) → Prop,
      ∀ b : Bool,
        test (fun H => relIsoCardCount (pathPoset k b).before Finset.univ H) ↔
          evenCompCardCount (pathPoset k b).before (k + 1) =
            evenCompCardCount (pathPoset k false).before (k + 1) := by
  have hobs :
      (fun H : Fin (fundedDeckLevels k E).card → Fin (fundedDeckLevels k E).card → Prop =>
        relIsoCardCount (pathPoset k false).before Finset.univ H) =
      (fun H : Fin (fundedDeckLevels k E).card → Fin (fundedDeckLevels k E).card → Prop =>
        relIsoCardCount (pathPoset k true).before Finset.univ H) := by
    funext H
    exact sameDeck_preserves_bounded_isoCount (pathPoset k false).before (pathPoset k true).before
      (bounded_path_decks k (fundedDeckLevels k E).card hcard) H
  have hgap := (pathPoset_exact_k_plus_1_separation k (by omega)).2.1
  have hne : evenCompCardCount (pathPoset k true).before (k + 1) ≠
      evenCompCardCount (pathPoset k false).before (k + 1) := by
    intro heq
    rw [heq, sub_self] at hgap
    have hpos : 0 < 2 ^ (k - 1) := Nat.pow_pos (by decide)
    change 0 = 2 ^ (k - 1) at hgap
    omega
  exact no_readout_of_fiber_split (x := false) (y := true) hobs rfl hne

/-- Transfer target `XFER.W18CCD.BUDGET` (`.prices`): whenever total budget falls strictly below
`k + 1`, the set `fundedDeckLevels k E` of unit-funded interior levels (`1 ≤ E.allocation i`)
has cardinality at most `k`, which directly forces `SameDeck` between `pathPoset k false` and
`pathPoset k true` at every card size `j ≤ (fundedDeckLevels k E).card` and (for `3 ≤ k`)
forbids any test on the `(fundedDeckLevels k E).card`-deck from reading out the `(k + 1)`-deck
even-comparability split. -/
theorem transversal_separation_budget_floor (k : ℕ)
    (E : BudgetedEnvelope (Fin (k + 1))) (hshort : E.budget < (k + 1 : ℝ)) :
    (fundedDeckLevels k E).card ≤ k ∧
    (∀ j ≤ (fundedDeckLevels k E).card,
      SameDeck (pathPoset k false).before (pathPoset k true).before j) ∧
    (3 ≤ k →
      ¬ ∃ test : ((Fin (fundedDeckLevels k E).card → Fin (fundedDeckLevels k E).card → Prop) → ℕ) → Prop,
        ∀ b : Bool,
          test (fun H => relIsoCardCount (pathPoset k b).before Finset.univ H) ↔
            evenCompCardCount (pathPoset k b).before (k + 1) =
              evenCompCardCount (pathPoset k false).before (k + 1)) := by
  obtain ⟨i, hi⟩ := no_universal_escape E (fun _ => (1 : ℝ))
    (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hshort)
  have hcard : (fundedDeckLevels k E).card ≤ k :=
    (card_fundedDeckLevels_le_k_of_underfunded k E hi).2
  exact ⟨hcard,
    fun j hj => bounded_path_decks k j (le_trans hj hcard),
    fun hk => no_funded_deck_readout_of_card_le k hk E hcard⟩

/-- Transfer target `XFER.W18CCD.STRICT_EXC` (`.prices`): at contact budget `E.budget ≤ k + 1`,
strictly over-funding any single level (`1 < E.allocation j`) excludes a peer level `i ≠ j`
from `fundedDeckLevels k E`, directly bounding `(fundedDeckLevels k E).card ≤ k`, forcing
`SameDeck` between `pathPoset k false` and `pathPoset k true` at all card sizes
`d ≤ (fundedDeckLevels k E).card`, and (for `3 ≤ k`) forbidding any readout of the `(k + 1)`-deck
even-comparability split from the `(fundedDeckLevels k E).card`-deck. -/
theorem transversal_overfund_forces_gap (k : ℕ)
    (E : BudgetedEnvelope (Fin (k + 1))) (hcontact : E.budget ≤ (k + 1 : ℝ))
    {j : Fin (k + 1)} (hexcess : (1 : ℝ) < E.allocation j) :
    (∃ i : Fin (k + 1), i ≠ j ∧ i ∉ fundedDeckLevels k E) ∧
    (fundedDeckLevels k E).card ≤ k ∧
    (∀ d ≤ (fundedDeckLevels k E).card,
      SameDeck (pathPoset k false).before (pathPoset k true).before d) ∧
    (3 ≤ k →
      ¬ ∃ test : ((Fin (fundedDeckLevels k E).card → Fin (fundedDeckLevels k E).card → Prop) → ℕ) → Prop,
        ∀ b : Bool,
          test (fun H => relIsoCardCount (pathPoset k b).before Finset.univ H) ↔
            evenCompCardCount (pathPoset k b).before (k + 1) =
              evenCompCardCount (pathPoset k false).before (k + 1)) := by
  obtain ⟨i, hne, hi⟩ := strict_exclusion E (fun _ => (1 : ℝ))
    (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcontact) hexcess
  obtain ⟨hiNot, hcard⟩ := card_fundedDeckLevels_le_k_of_underfunded k E hi
  exact ⟨⟨i, hne, hiNot⟩, hcard,
    fun d hd => bounded_path_decks k d (le_trans hd hcard),
    fun hk => no_funded_deck_readout_of_card_le k hk E hcard⟩

/-- Transfer target `XFER.W18CCD.DECK_INV` (`.shapes`): for every `k`, every `j <= k`, and every
relabeling-invariant directed card predicate `P`, `pathPoset k false` and `pathPoset k true`
have identical `j`-card counts. -/
theorem pathPoset_all_le_k_induced_counts_agree (k j : ℕ) (hj : j ≤ k)
    (P : List (List Bool) → Bool)
    (hinv : ∀ (q : Fin (2 * k + 2) → Fin (2 * k + 2) → Prop) [DecidableRel q]
      (l l' : List (Fin (2 * k + 2))), l.Perm l' → P (cardMatrix q l) = P (cardMatrix q l')) :
    (eventCards (2 * k + 2) j).countP (fun l => P (cardMatrix (pathPoset k false).before l)) =
      (eventCards (2 * k + 2) j).countP (fun l => P (cardMatrix (pathPoset k true).before l)) :=
  same_deck_preserves_induced_counts (pathPoset k false).before (pathPoset k true).before
    (bounded_path_decks k j hj) P hinv

/-- Transfer target `XFER.W18CCD.GLOBAL_FLOOR` (`.shapes`): combining the inherited eight-event
five-invariant minimum with universal bounded-to-interior deck subtraction bounds every member of
`ConnectedCollisionSizes k` below by `max 8 (k + 3)`. -/
theorem connected_collision_sizes_global_floor (k n : ℕ) (hn : n ∈ ConnectedCollisionSizes k) :
    max 8 (k + 3) ≤ n := by
  obtain ⟨A, B, da, db, h5, hd, hne, _, _⟩ := hn
  exact max_le
    (exact_global_minimum_five_invariants_is_eight.1.2 ⟨A, B, da, db, h5, hne⟩)
    (collisionSizes_ge_k_add_three k n ⟨A, B, da, db, h5, hd, hne⟩)

/-- Transfer target `XFER.W18CCD.BD_ACTION` (`.shapes`): for every `k >= 3`, every bounded
causal set `Q` order-isomorphic to `pathPoset k false`, and every linear Benincasa-Dowker
coupling `(v, c)`, `Q` and `pathPoset k true` evaluate to the exact same discrete action. -/
theorem pathPoset_all_bd_actions_agree (k : ℕ) (hk : 3 ≤ k)
    (Q : BoundedCausalSet (Fin (2 * k + 2))) [DecidableRel Q.before]
    (e : (pathPoset k false).before ≃r Q.before) (v : ℝ) (c : ℕ → ℝ) :
    intervalAction Q v c = intervalAction (pathPoset k true) v c := by
  unfold intervalAction
  apply congrArg (v * (2 * k + 2 : ℕ) + ·)
  refine Finset.sum_congr rfl fun m _ => congrArg (fun x : ℕ => c m * (x : ℝ)) ?_
  rw [← intervalAbundance_congr e m, pathPoset_intervalAbundance k hk false m,
    pathPoset_intervalAbundance k hk true m]

/-- Transfer target `XFER.W18CCD.OPEN_WINDOW` (`.leavesOpen`): packages the `k = 4, 5`
thresholds together with the uniform all-`k` linear window
`max 8 (k + 3) <= sInf (CollisionSizes k) <= sInf (ConnectedCollisionSizes k) <= max 8 (2 * k + 2)`
(width `k - 1` for `k >= 5`, exact equality `= 8` for `k <= 3`). -/
theorem connected_higher_deck_open_window :
    (8 ≤ sInf (CollisionSizes 4) ∧ sInf (CollisionSizes 4) ≤ 10 ∧
      8 ≤ sInf (CollisionSizes 5) ∧ sInf (CollisionSizes 5) ≤ 12) ∧
    (∀ k : ℕ, max 8 (k + 3) ≤ sInf (CollisionSizes k) ∧
      sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
      sInf (ConnectedCollisionSizes k) ≤ max 8 (2 * k + 2)) :=
  ⟨causal_minimum_deck_sizes, connected_five_invariant_causal_deck_linear_bounds.1⟩

/-- Direct-pruned cross-layer transfer catalog for Connected All-`k` Five-Invariant
Causal Decks in systems theology. -/
def frontierTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.mkPrefixed "XFER.W18CCD." "READOUT"
      .r2_causalRole .informationalQuantumSubstrate
      ``no_readout_of_fiber_split ``no_all_k_signature_readout_of_next_deck_parity .forbids
      ["determining the number of (k + 1)-cards with even comparability count from all five invariants, all Benincasa-Dowker actions, and all <= k directed decks"]
      "Both missing-path bounded orders sit in the same fiber of the full <= k combined signature for every k >= 3 while their counts of even-comparability (k + 1)-cards differ by 2^(k - 1)."
      "Observables reading full (k + 1)-element transversals or labeled coordinates."
      "All k >= 3 on pathPoset k (both interiors connected for all k >= 4; at k = 3, pathPoset 3 false has two interior Hasse components, while conn8Left/conn8Right provides a connected 8-event pair)."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "BUDGET"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``no_universal_escape ``transversal_separation_budget_floor .prices
      ["separating pathPoset k false from pathPoset k true via any test on the unit-funded deck of size (fundedDeckLevels k E).card when total budget < k + 1"]
      "Budget < k + 1 forces (fundedDeckLevels k E).card <= k, which directly forces SameDeck on pathPoset k at every size j <= (fundedDeckLevels k E).card and (for k >= 3) forbids any readout of the (k + 1)-deck even-comparability split from the funded-size deck."
      "Which interior level falls outside fundedDeckLevels k E, and probes above budget k + 1."
      "Nonnegative real allocations E on Fin (k + 1) coupled via fundedDeckLevels k E to pathPoset k."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "STRICT_EXC"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``strict_exclusion ``transversal_overfund_forces_gap .prices
      ["strictly over-funding one level (> 1) at contact budget <= k + 1 while still separating pathPoset k false from pathPoset k true on the unit-funded deck"]
      "At contact budget <= k + 1, excess weight on j excludes a peer level i != j from fundedDeckLevels k E, bounding (fundedDeckLevels k E).card <= k, forcing SameDeck at every size <= (fundedDeckLevels k E).card, and forbidding readout of the (k + 1)-deck parity split."
      "Allocation profiles with budget > k + 1."
      "Contact-budgeted allocations on Fin (k + 1) coupled via fundedDeckLevels k E to pathPoset k."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "DECK_INV"
      .informationalQuantumSubstrate .r2_causalRole
      ``same_deck_preserves_induced_counts ``pathPoset_all_le_k_induced_counts_agree .shapes
      ["any relabeling-invariant directed <= k-card count separating P_k from Q_k"]
      "The first-gap swap bijection forces all relabeling-invariant j-card statistics to agree for every j <= k."
      "Statistics on (k + 1)-element cards for k >= 1, where exact 2^(k - 1) separation in even-comparability card counts occurs (at k = 0 both orders have 2 even singleton cards, gap 0)."
      "All k : ℕ, all j <= k, and all permutation-invariant boolean matrix predicates."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "GLOBAL_FLOOR"
      .informationalQuantumSubstrate .r2_causalRole
      ``exact_global_minimum_five_invariants_is_eight ``connected_collision_sizes_global_floor .shapes
      ["any connected combined-signature collision on fewer than max 8 (k + 3) events"]
      "Inherited five-invariant minimality combines with inductive bounded-to-interior deck subtraction."
      "Exact sharp values of sInf (ConnectedCollisionSizes k) for k >= 4."
      "All finite bounded causal sets matching five invariants, all <= k decks, and interior connectedness."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "BD_ACTION"
      .r1_disposition .r2_causalRole
      ``intervalAbundance_congr ``pathPoset_all_bd_actions_agree .shapes
      ["any linear Benincasa-Dowker action separating P_k from Q_k"]
      "Closed-form interval abundance equality equates every linear interval action across all couplings (v, c)."
      "Nonlinear or nonlocal action functionals sensitive to the count of even-comparability (k + 1)-cards."
      "All k >= 3 and all real volume factors and interval coefficient functions."
  , ConstraintTransfer.mkPrefixed "XFER.W18CCD." "OPEN_WINDOW"
      .informationalQuantumSubstrate .r2_causalRole
      ``causal_minimum_deck_sizes ``connected_higher_deck_open_window .leavesOpen
      ["minimum connected collision size above max 8 (2 * k + 2) or combined-signature collision size below max 8 (k + 3)"]
      "Confines both sInf (CollisionSizes k) and sInf (ConnectedCollisionSizes k) to [max 8 (k + 3), max 8 (2 * k + 2)] (width k - 1 for k >= 5), with exact equality to 8 for k <= 3."
      "Exact sharp values for k >= 4, whether the connected-vs-unrestricted additive gap stays bounded, and whether an asymptotic slope exists in [1, 2]."
      "All k : ℕ for finite bounded causal sets up to isomorphism and time reversal."
  ]

/-- Core theorems of Parts I through IV (all-k missing-path construction, connectedness for
`k >= 4`, gap-swapping deck bijection, four closed-form invariant families plus directed `3`-deck
`subposet3Count` equality, exact `(k + 1)`-deck polynomial separation, connected order-8 witness,
universal `k + 3` lower bound, Lucas crown rigidity, and the grand linear bounds theorem). -/
def ConnectedCausalDeckCore : Prop :=
  (type_of% pathPoset_interior_connected) ∧
  (type_of% bounded_path_decks) ∧
  (type_of% pathPoset_degreeProfile) ∧
  (type_of% pathPoset_intervalAbundance) ∧
  (type_of% pathPoset_chainHistogram) ∧
  (type_of% pathPoset_antichainHistogram) ∧
  (type_of% @sameDeck_three_preserves_subposet3Count) ∧
  (type_of% pathPoset_same_five_invariants) ∧
  (type_of% cardCompPoly_pathPoset_diff) ∧
  (type_of% pathPoset_exact_k_plus_1_separation) ∧
  (type_of% conn8_connected_deck3_collision) ∧
  (type_of% collisionSizes_ge_k_add_three) ∧
  (type_of% lucasPoly_subst_identity) ∧
  (type_of% lucas_cycle_product_determines_multiset) ∧
  (type_of% connected_five_invariant_causal_deck_linear_bounds)

/-- Cross-layer transfer consequence bundle for Connected All-`k` Five-Invariant Causal Decks. -/
def ConnectedCausalDeckTransfers : Prop :=
  (type_of% no_all_k_signature_readout_of_next_deck_parity) ∧
  (type_of% transversal_separation_budget_floor) ∧
  (type_of% transversal_overfund_forces_gap) ∧
  (type_of% pathPoset_all_le_k_induced_counts_agree) ∧
  (type_of% connected_collision_sizes_global_floor) ∧
  (type_of% @pathPoset_all_bd_actions_agree) ∧
  (type_of% connected_higher_deck_open_window)

/-- Auto-generated Lean simplifier congruence and equational lemmas bundled separately from the
core mathematical theorems so `masterCoverExempt := []` remains empty. -/
private def Wave18AutoGeneratedCongrLemmas : Prop :=
  type_of% @DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.intervalAbundance.congr_simp.{0} ∧
  type_of% @DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.CausalSet.mk.congr_simp.{0} ∧
  type_of% @DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.BoundedCausalSet.mk.congr_simp.{0} ∧
  type_of% @cardCompPoly.congr_simp ∧
  type_of% @evenCompCardCount.congr_simp

/-- Universe-monomorphic master theorem for the Connected All-`k` Five-Invariant
Causal-Set Higher-Deck Theorem. -/
theorem wave18_connected_five_invariant_causal_decks_master :
    ConnectedCausalDeckCore ∧ ConnectedCausalDeckTransfers ∧
    ConstraintTransfer.CatalogOk "XFER.W18CCD." 7 frontierTransfers ∧
    Wave18AutoGeneratedCongrLemmas :=
  ⟨⟨pathPoset_interior_connected,
    bounded_path_decks,
    pathPoset_degreeProfile,
    pathPoset_intervalAbundance,
    pathPoset_chainHistogram,
    pathPoset_antichainHistogram,
    @sameDeck_three_preserves_subposet3Count,
    pathPoset_same_five_invariants,
    cardCompPoly_pathPoset_diff,
    pathPoset_exact_k_plus_1_separation,
    conn8_connected_deck3_collision,
    collisionSizes_ge_k_add_three,
    lucasPoly_subst_identity,
    lucas_cycle_product_determines_multiset,
    connected_five_invariant_causal_deck_linear_bounds⟩,
   ⟨no_all_k_signature_readout_of_next_deck_parity,
    transversal_separation_budget_floor,
    transversal_overfund_forces_gap,
    pathPoset_all_le_k_induced_counts_agree,
    connected_collision_sizes_global_floor,
    @pathPoset_all_bd_actions_agree,
    connected_higher_deck_open_window⟩,
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel),
   ⟨@DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.intervalAbundance.congr_simp.{0},
    @DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.CausalSet.mk.congr_simp.{0},
    @DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.BoundedCausalSet.mk.congr_simp.{0},
    @cardCompPoly.congr_simp,
    @evenCompCardCount.congr_simp⟩⟩

#ddf_witness wave18_connected_five_invariant_causal_decks_master :
    8 ∈ ConnectedCollisionSizes 3 ∧
    sInf (CollisionSizes 3) = 8 ∧
    sInf (ConnectedCollisionSizes 3) = 8 ∧
    10 ∈ ConnectedCollisionSizes 4 ∧
    12 ∈ ConnectedCollisionSizes 5 ∧
    14 ∈ ConnectedCollisionSizes 6 ∧
    Int.natAbs ((evenCompCardCount (pathPoset 3 true).before 4 : ℤ) -
      (evenCompCardCount (pathPoset 3 false).before 4 : ℤ)) = 4 ∧
    Int.natAbs ((evenCompCardCount (pathPoset 4 true).before 5 : ℤ) -
      (evenCompCardCount (pathPoset 4 false).before 5 : ℤ)) = 8 ∧
    Int.natAbs ((evenCompCardCount (pathPoset 5 true).before 6 : ℤ) -
      (evenCompCardCount (pathPoset 5 false).before 6 : ℤ)) = 16 ∧
    Int.natAbs ((evenCompCardCount (pathPoset 6 true).before 7 : ℤ) -
      (evenCompCardCount (pathPoset 6 false).before 7 : ℤ)) = 32 := by
  obtain ⟨core, _, _, _⟩ := wave18_connected_five_invariant_causal_decks_master
  have hsep := core.2.2.2.2.2.2.2.2.2.1
  have hlin := core.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h3 := hlin.2.1 3 (by decide)
  have h4 := hlin.2.2.1 4 (by decide)
  have h5 := hlin.2.2.1 5 (by decide)
  have h6 := hlin.2.2.1 6 (by decide)
  refine ⟨h3.1, h3.2.1, h3.2.2, h4, h5, h6, ?_, ?_, ?_, ?_⟩
  · simpa using (hsep 3 (by decide)).2.1
  · simpa using (hsep 4 (by decide)).2.1
  · simpa using (hsep 5 (by decide)).2.1
  · simpa using (hsep 6 (by decide)).2.1

end DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks in
open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Connected All-k Five-Invariant Causal Decks"
  master := some ``wave18_connected_five_invariant_causal_decks_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  masterCoverExempt := []
  nonVacuousExempt := []
  bridgeIdPrefix := "XFER.W18CCD."
  transfers := AuditTransfer.ofList frontierTransfers
  expectedTransferCount := some 7
  requireAllFourKinds := true
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
}
