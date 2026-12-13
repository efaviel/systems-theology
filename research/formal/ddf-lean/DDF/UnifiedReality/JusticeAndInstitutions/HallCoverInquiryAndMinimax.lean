/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress
import Mathlib.Topology.Sion

/-!
# Hall-Feasible Cover Inquiry, Exact Sion Minimax, and Worldview-vs-Justice Separation

This module extends
`RecognitionAndRobustBearerRedress`'s `RepairArena` redress frontier with exact adaptive binary
query complexity, general von Neumann and Sion minimax pricing, infeasible-fiber failure
honesty, an explicit family `subsetArena m k` (`A(m, k)`), an exponential separation between
worldview identification and guaranteed named-bearer repair, and an exact surviving-column
correspondence back to `threeWorldRepairArena`.

## For Mathematical & Formal-Methods Researchers

- **Per-Fiber Hall Cover Numbers & Exact Binary Decision-Tree Complexity:** Defines
  `HallFeasibleSet`, `hallCoverNumber`, and `fractionalHallCover` on arbitrary finite
  `RepairArena W O B R` fibers, proving `costSet_eq_feasibleSetCostSet` (assignment-indicator
  LP costs coincide with `HallFeasibleSet` cover costs) and exact binary inquiry depth
  characterizations (`tree_depth_iff`, `global_depth_iff`, `finite_identification_depth_iff`):
  adaptive depth `d` restores deterministic uniform repair iff `worstFiberHallCover A h ≤ 2 ^ d`.
- **General Sion Minimax & Infeasible-Fiber Honesty:** Uses Mathlib's
  `Sion.exists_isSaddlePointOn` over finite probability simplices to establish primal-dual
  optimality (`hall_minimax`, `global_hall_minimax`) with exact randomized worst-case failure
  floor `1 - 1 / fractionalHallCover A F` and honest saturation at `1` on infeasible fibers
  (`minimaxFailureRate_honesty`).
- **Exponential Separation Family `A(2k, k + 1)` & Surviving-Column Bridge:** Characterizes
  `subsetArena m k` completely (`hallCoverNumber = m - k + 1`, `fractionalHallCover = m / k`,
  minimax failure `1 - k / m`), proves that `A(2k, k + 1)` separates full worldview
  identification (`≥ k + 1` bits for `k ≥ 3`) from guaranteed named-bearer repair
  (`Nat.clog 2 k` bits or `1` common spare at `0` bits) while keeping exponentially many worlds
  unreadable in a maximal surviving transcript fiber, and maps `threeWorldRepairArena`
  bijectively onto `subsetArena 3 2` across its `3` surviving valid-assignment columns.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Operationalizes Rules 6, 8, and 9 of systems theology:
  concrete, non-fungible justice for injured bearers is mathematically decoupled from forcing
  total metaphysical uniformity. Even when full worldview identification scales linearly
  (`≥ k + 1` queries), guaranteed bearer-exact redress scales only logarithmically
  (`Nat.clog 2 k` queries) or drops to zero queries via a single universally cleared common
  spare.
- **Scriptural Resonances (Structural & Theological):** Framed strictly as structural and
  theological resonance rather than deductive exegesis, the priority of verifiable,
  bearer-indexed restitution over abstract partisan totality echoes Exodus 22:1-15 and
  Luke 19:8 (exact named restitution), Proverbs 11:1 and Isaiah 61:8 (honest scales and hatred
  of fraudulent offsets), and Micah 6:8 alongside Amos 5:24 (concrete justice paired with
  epistemic humility).
- **Epistemic Boundary:** The kernel proves exact query-complexity, LP-duality, and minimax
  failure inequalities over finite repair arenas; it explicitly shows that faithful repair
  leaves rival admissible worldviews inside surviving transcript fibers unresolved.

## Detailed Technical Inventory

1. **Per-Fiber Hall-Feasible Cover Number (`hallCoverNumber`) and Fractional Cover (`fractionalHallCover`):**
   For any finite `RepairArena W O B R` and worldwise-feasible fiber `F : Finset W`, a subset
   `S : Finset W` is `HallFeasibleSet` iff it admits a uniform injective repair assignment iff
   `commonEligible (onSet A S) ()` satisfies Hall's marriage condition. The integral cover number
   `hallCoverNumber A F h` minimizes the number of single-use embeddings (equivalently,
   Hall-feasible subsets) covering `F`. For fractional covers, `costSet_eq_feasibleSetCostSet`
   proves that on every nonempty worldwise-feasible fiber `F`, the attainable LP costs over
   assignment indicators (`CostSet A F`) equal those over `HallFeasibleSet` subsets
   (`FeasibleSetCostSet A F`).
2. **Exact Unrestricted Binary Decision-Tree Query Depth (`tree_depth_iff`, `global_depth_iff`,
   `finite_identification_depth_iff`):**
   Using concrete inductive adaptive binary decision trees `Questions X d`, a depth-`d` tree
   restores deterministic uniform public repair on fiber `F` iff `hallCoverNumber A F h ≤ 2 ^ d`
   (equivalently `Nat.clog 2 (hallCoverNumber A F h) ≤ d`), and uniquely identifies a finite
   state space `X` iff `Nat.clog 2 (Fintype.card X) ≤ d`. Globally across all reachable archive
   fibers, depth `d` suffices iff `worstFiberHallCover A h ≤ 2 ^ d` (equivalently
   `Nat.clog 2 (worstFiberHallCover A h) ≤ d`).
3. **General von Neumann / Sion Minimax Theorem and Infeasible-Fiber Honesty (`hall_minimax`,
   `minimaxFailureRate_honesty`, `global_hall_minimax`):**
   Via `Sion.exists_isSaddlePointOn` on finite probability simplices, every nonempty worldwise
   fiber `F` of every finite `RepairArena` admits a saddle pair `(p, μ)` attaining exact LP
   primal-dual optimality `IsLeast (CostSet A F) (fractionalHallCover A F)` and exact worst-case
   randomized failure floor `1 - 1 / fractionalHallCover A F`. Explicit `minimaxFailureRate` and
   `globalMinimaxFailureRate` handle infeasible fibers honestly (returning `1` whenever any
   world admits no valid assignment, and agreeing with `1 - 1 / worstFiberFractionalHallCover A`
   under `WorldwiseRepairable A`). `global_hall_minimax` exports the attaining worst fiber `o`,
   its `IsLeast` LP certificate, and a global adversarial prior `p : FiniteLaw ℝ W` supported on
   `fiber A o` forcing expected failure at least `globalMinimaxFailureRate A` on every policy.
4. **Exact Characterization of `subsetArena m k` (`A(m, k)`, `1 ≤ k ≤ m`):**
   `Fintype.card (World m k) = m.choose k`, `hallCoverNumber = m - k + 1`,
   `fractionalHallCover = m / k`, `worstFiberDeficiency = if k < m then 1 else 0`, with an
   explicit uniform randomized matching policy attaining failure `1 - k / m` in every world and
   an explicit uniform world prior certifying failure at least `1 - k / m` for every randomized
   policy.
5. **Exponential Worldview-vs-Justice Separation (`A(2 * k, k + 1)`, `2 ≤ k`) and Three-World Bridge:**
   For `k ≥ 3`, `2 ^ k < (2 * k).choose (k + 1)` forces exact worldview identification depth
   `Nat.clog 2 ((2 * k).choose (k + 1)) ≥ k + 1` bits (and `2` bits at `k = 2`), attained by an
   explicit adaptive tree. Guaranteed named-bearer repair needs only `Nat.clog 2 k` binary query
   bits or `1` universally cleared common spare at zero queries
   (`common_spares_suffice_iff_worst_fiber_deficiency`), with strict integrality gap
   `(2 * k : ℝ) / (k + 1) < k` and minimax failure `(k - 1 : ℝ) / (2 * k)`. Moreover, for every
   adaptive binary tree of depth `d ≤ Nat.clog 2 k`, some transcript fiber holds at least
   `((2 * k).choose (k + 1) + 2 ^ d - 1) / 2 ^ d` worlds (strictly more than `2 ^ k / (2 * k)`
   for `k ≥ 3`), leaving distinct worlds unreadable via `no_readout_of_fiber_split` (while
   individual non-maximal fibers may narrow further). Finally, `threeWorld_valid_iff` and
   `threeWorld_subsetArena_bridge` establish an exact correspondence between
   `RecognitionAndRobustBearerRedress.threeWorldRepairArena` and `subsetArena 3 2` on worlds
   and on the `3` surviving valid-assignment columns (out of `16` raw functions `Fin 2 → Fin 4`),
   preserving cover numbers, deficiency, query depth, and minimax failure `1 / 3` across all
   randomized policies.
-/

namespace DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax

open scoped BigOperators
open DDF.Foundations.NonFungibleMatchingAndPhase
  (HallFeasible HallCondition hallFeasible_iff_hall subsetDeficiency hallDeficiency
   subsetDeficiency_le_hallDeficiency hallDeficiency_le_iff hallDeficiency_eq_zero_iff_feasible)
open DDF.Foundations.FiniteProbabilityAndTilting
  (FiniteLaw expectation expectation_congr expectation_sub expectation_const
   eventProb eventProb_nonneg eventProb_le_one)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress
  (RepairArena PublicRepairPolicy PublicRepairPolicyExists reachableObs commonEligible
   fiberDeficiency worstFiberDeficiency robust_public_repair_iff_fiber_hall
   common_spares_suffice_iff_worst_fiber_deficiency threeWorldRepairArena ValidAssignmentIn
   failProb slotAssign uniformThreeSlotLaw
   three_world_sharp_witness_and_unresolved_hinge_redress)
open DDF.Reality.TypedBridgeConstitution

noncomputable section

/-! ## Section 1: Per-Fiber Hall-Feasible Covers and Cover Number -/

/-- A single-use slot embedding `e : B ↪ R` is safe in candidate world `w` if every bearer `b`
receives an eligible slot in `A.eligible w b`. -/
def Safe {W O B R : Type} (A : RepairArena W O B R) (w : W) (e : B ↪ R) : Prop :=
  ∀ b, e b ∈ A.eligible w b

/-- A finite subset `S : Finset W` of candidate worlds is Hall-feasible if one single-use
embedding `e : B ↪ R` is simultaneously safe across every world in `S`. -/
def HallFeasibleSet {W O B R : Type} (A : RepairArena W O B R) (S : Finset W) : Prop :=
  ∃ e : B ↪ R, ∀ w ∈ S, Safe A w e

/-- Worldwise Hall feasibility across a fiber `F : Finset W`: every individual world in `F`
admits a valid single-use repair assignment. -/
def Worldwise {W O B R : Type} (A : RepairArena W O B R) (F : Finset W) : Prop :=
  ∀ w ∈ F, HallFeasible (A.eligible w)

/-- Worldwise Hall feasibility across every candidate world of `A`. -/
def WorldwiseRepairable {W O B R : Type} (A : RepairArena W O B R) : Prop :=
  ∀ w, HallFeasible (A.eligible w)

/-- A finite dictionary `C : Finset (B ↪ R)` of single-use embeddings covers fiber `F` if every
world in `F` is safely repaired by at least one embedding in `C`. -/
def Covers {W O B R : Type} (A : RepairArena W O B R) (F : Finset W)
    (C : Finset (B ↪ R)) : Prop :=
  ∀ w ∈ F, ∃ e ∈ C, Safe A w e

/-- Restrict a `RepairArena` to a finite subset of candidate worlds `F : Finset W` pooled under
one trivial observation `()`. -/
def onSet {W O B R : Type} (A : RepairArena W O B R) (F : Finset W) :
    RepairArena (↥F) Unit B R where
  obs _ := ()
  eligible w := A.eligible w.val

/-- The candidate-world fiber of a finite `RepairArena` producing public archive `o`. -/
def fiber {W O B R : Type} [Fintype W] [DecidableEq O]
    (A : RepairArena W O B R) (o : O) : Finset W :=
  Finset.univ.filter fun w => A.obs w = o

/-- **Hall-Feasible Set Characterization:** a finite world subset `S : Finset W` admits a single
uniform repair embedding iff the single-fiber intersected eligibility `commonEligible (onSet A S) ()`
satisfies Hall's marriage condition. -/
theorem hallFeasibleSet_iff_hallCondition {W O B R : Type}
    [Fintype R] [DecidableEq R]
    (A : RepairArena W O B R) (S : Finset W) :
    HallFeasibleSet A S ↔ HallCondition (commonEligible (onSet A S) ()) := by
  rw [← hallFeasible_iff_hall]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, e.injective, fun b => ?_⟩
    unfold commonEligible
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro w _
    exact he w.val w.property b
  · rintro ⟨f, hinj, hmem⟩
    refine ⟨⟨f, hinj⟩, fun w hw b => ?_⟩
    have hm := hmem b
    unfold commonEligible at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm ⟨w, hw⟩ trivial

private theorem exists_cover_of_worldwise {W O B R : Type}
    (A : RepairArena W O B R) (F : Finset W) (h : Worldwise A F) :
    ∃ n : ℕ, ∃ C : Finset (B ↪ R), C.card ≤ n ∧ Covers A F C := by
  classical
  have hsafe : ∀ w : ↥F, ∃ e : B ↪ R, Safe A w.val e := by
    intro w
    obtain ⟨f, hinj, hmem⟩ := h w.val w.property
    exact ⟨⟨f, hinj⟩, hmem⟩
  choose f hf using hsafe
  refine ⟨F.card, F.attach.image f, Finset.card_image_le.trans_eq F.card_attach, ?_⟩
  intro w hw
  exact ⟨f ⟨w, hw⟩, Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩, hf ⟨w, hw⟩⟩

/-- **Per-Fiber Hall-Feasible Cover Number (`χ_Hall`):** the minimum number of single-use repair
embeddings (equivalently, Hall-feasible subsets) needed to cover every world in fiber `F`. -/
def hallCoverNumber {W O B R : Type}
    (A : RepairArena W O B R) (F : Finset W) (h : Worldwise A F) : ℕ :=
  @Nat.find (fun n => ∃ C : Finset (B ↪ R), C.card ≤ n ∧ Covers A F C)
    (Classical.decPred _) (exists_cover_of_worldwise A F h)

private theorem hallCoverNumber_congr {W O B R : Type}
    (A : RepairArena W O B R) {F₁ F₂ : Finset W} (hF : F₁ = F₂)
    (h₁ : Worldwise A F₁) (h₂ : Worldwise A F₂) :
    hallCoverNumber A F₁ h₁ = hallCoverNumber A F₂ h₂ := by
  subst hF
  rfl

/-- Worst-case Hall-feasible cover number across all reachable public archive fibers of `A`. -/
def worstFiberHallCover {W O B R : Type} [Fintype W] [DecidableEq O]
    (A : RepairArena W O B R) (h : ∀ w, HallFeasible (A.eligible w)) : ℕ :=
  (reachableObs A).sup (fun o => hallCoverNumber A (fiber A o) (fun w _ => h w))

/-- **Exact Cover-Number Threshold Characterization:** `hallCoverNumber A F h ≤ n` holds iff `F`
is covered by at most `n` single-use embeddings, and equivalently iff `F` is covered by at most
`n` Hall-feasible subsets of candidate worlds. -/
theorem hallCoverNumber_le_iff {W O B R : Type}
    (A : RepairArena W O B R) (F : Finset W) (h : Worldwise A F) (n : ℕ) :
    (hallCoverNumber A F h ≤ n ↔
      ∃ C : Finset (B ↪ R), C.card ≤ n ∧ Covers A F C) ∧
    (hallCoverNumber A F h ≤ n ↔
      ∃ U : Finset (Finset W), U.card ≤ n ∧
        (∀ S ∈ U, HallFeasibleSet A S) ∧ ∀ w ∈ F, ∃ S ∈ U, w ∈ S) := by
  have hmain : hallCoverNumber A F h ≤ n ↔
      ∃ C : Finset (B ↪ R), C.card ≤ n ∧ Covers A F C := by
    constructor
    · intro hle
      obtain ⟨C, hcard, hcov⟩ :=
        @Nat.find_spec (fun m => ∃ C : Finset (B ↪ R), C.card ≤ m ∧ Covers A F C)
          (Classical.decPred _) (exists_cover_of_worldwise A F h)
      exact ⟨C, hcard.trans hle, hcov⟩
    · rintro ⟨C, hcard, hcov⟩
      have hmin : hallCoverNumber A F h ≤ C.card :=
        @Nat.find_min' (fun m => ∃ C : Finset (B ↪ R), C.card ≤ m ∧ Covers A F C)
          (Classical.decPred _) (exists_cover_of_worldwise A F h) C.card ⟨C, le_rfl, hcov⟩
      exact hmin.trans hcard
  have hsets : (∃ C : Finset (B ↪ R), C.card ≤ n ∧ Covers A F C) ↔
      (∃ U : Finset (Finset W), U.card ≤ n ∧
        (∀ S ∈ U, HallFeasibleSet A S) ∧ ∀ w ∈ F, ∃ S ∈ U, w ∈ S) := by
    classical
    constructor
    · rintro ⟨C, hcard, hcov⟩
      let U : Finset (Finset W) := C.image (fun e => F.filter (fun w => Safe A w e))
      refine ⟨U, Finset.card_image_le.trans hcard, ?_, ?_⟩
      · intro S hS
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hS
        exact ⟨e, fun w hw => (Finset.mem_filter.mp hw).2⟩
      · intro w hw
        obtain ⟨e, heC, hsafe⟩ := hcov w hw
        exact ⟨F.filter (fun w' => Safe A w' e),
          Finset.mem_image.mpr ⟨e, heC, rfl⟩,
          Finset.mem_filter.mpr ⟨hw, hsafe⟩⟩
    · rintro ⟨U, hcard, hfeas, hcov⟩
      have hpick : ∀ S : ↥U, ∃ e : B ↪ R, ∀ w ∈ S.val, Safe A w e :=
        fun S => hfeas S.val S.property
      choose e he using hpick
      let C : Finset (B ↪ R) := U.attach.image e
      refine ⟨C, (Finset.card_image_le.trans_eq U.card_attach).trans hcard, ?_⟩
      intro w hw
      obtain ⟨S, hSU, hwS⟩ := hcov w hw
      exact ⟨e ⟨S, hSU⟩, Finset.mem_image.mpr ⟨⟨S, hSU⟩, Finset.mem_attach _ _, rfl⟩,
        he ⟨S, hSU⟩ w hwS⟩
  exact ⟨hmain, hmain.trans hsets⟩

private theorem hallCoverNumber_pos {W O B R : Type}
    (A : RepairArena W O B R) (F : Finset W) (hF : F.Nonempty) (h : Worldwise A F) :
    1 ≤ hallCoverNumber A F h := by
  by_contra hlt
  have h0 : hallCoverNumber A F h ≤ 0 := by omega
  obtain ⟨C, hcard, hcov⟩ := (hallCoverNumber_le_iff A F h 0).1.mp h0
  have hCempty : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  obtain ⟨w, hw⟩ := hF
  obtain ⟨e, heC, _⟩ := hcov w hw
  rw [hCempty] at heC
  exact Finset.notMem_empty e heC

/-! ## Section 2: Exact Unrestricted Binary Decision-Tree Query Depth -/

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Concrete adaptive binary decision trees of depth `d` over state space `X`. Each internal node
asks an arbitrary Boolean question `q : X → Bool` and branches adaptively on the answer. -/
inductive Questions (X : Type) : ℕ → Type
  | leaf : Questions X 0
  | ask {d : ℕ} (q : X → Bool) (next : Bool → Questions X d) : Questions X (d + 1)

/-- Transcript generated by running an adaptive depth-`d` binary decision tree on state `x : X`. -/
def Questions.run {X : Type} {d : ℕ} (t : Questions X d) : X → Fin d → Bool :=
  @Questions.rec X (fun n _ => X → Fin n → Bool)
    (fun _ => Fin.elim0)
    (fun q _ ih x => Fin.cons (q x) (ih (q x) x))
    d t

/-- Realize any `d`-bit Boolean code `c : X → Fin d → Bool` as a depth-`d` decision tree whose
transcript equals `c`. -/
def Questions.ofCode {X : Type} : {d : ℕ} → (X → Fin d → Bool) → Questions X d
  | 0, _ => .leaf
  | _ + 1, c => .ask (fun x => c x 0) (fun _ => Questions.ofCode (fun x i => c x i.succ))

private theorem Questions.run_ofCode {X : Type} :
    ∀ {d : ℕ} (c : X → Fin d → Bool), (Questions.ofCode c).run = c
  | 0, c => by
    funext x i
    exact Fin.elim0 i
  | d + 1, c => by
    funext x i
    have hstep : (Questions.ofCode c).run x =
        Fin.cons (c x 0) ((Questions.ofCode (fun x j => c x j.succ)).run x) := rfl
    rw [hstep, Questions.run_ofCode (fun x j => c x j.succ)]
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

/-- Global depth-`d` binary query sufficiency: there exists a `d`-bit refinement `q : W → Fin d → Bool`
restoring deterministic robust public repair across every candidate world of `A`. -/
def GlobalDepth {W O B R : Type} (A : RepairArena W O B R) (d : ℕ) : Prop :=
  ∃ q : W → Fin d → Bool, PublicRepairPolicyExists (A.refineObs q)

/-- **Exact Per-Fiber Adaptive Binary Decision-Tree Query Depth Theorem:**
on any nonempty worldwise-feasible fiber `F : Finset W` of a finite `RepairArena`, a depth-`d`
adaptive binary decision tree restoring deterministic uniform repair on every leaf exists iff
`hallCoverNumber A F h ≤ 2 ^ d`, equivalently iff `Nat.clog 2 (hallCoverNumber A F h) ≤ d`. -/
theorem tree_depth_iff {W O B R : Type}
    [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W)
    (hF : F.Nonempty) (h : Worldwise A F) (d : ℕ) :
    ((∃ t : Questions (↥F) d,
      PublicRepairPolicyExists ((onSet A F).refineObs t.run)) ↔
      hallCoverNumber A F h ≤ 2 ^ d) ∧
    ((∃ t : Questions (↥F) d,
      PublicRepairPolicyExists ((onSet A F).refineObs t.run)) ↔
      Nat.clog 2 (hallCoverNumber A F h) ≤ d) := by
  have hmain : (∃ t : Questions (↥F) d,
      PublicRepairPolicyExists ((onSet A F).refineObs t.run)) ↔
      hallCoverNumber A F h ≤ 2 ^ d := by
    classical
    have : Nonempty (↥F) := hF.to_subtype
    constructor
    · rintro ⟨t, ⟨π⟩⟩
      rw [(hallCoverNumber_le_iff A F h (2 ^ d)).1]
      let C : Finset (B ↪ R) :=
        (Finset.univ : Finset (Fin d → Bool)).image
          (fun code => ⟨π.assign ((), code), π.injective ((), code)⟩)
      refine ⟨C, ?_, ?_⟩
      · calc
          C.card ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
          _ = 2 ^ d := by simp
      · intro w hw
        refine ⟨⟨π.assign ((), t.run ⟨w, hw⟩), π.injective ((), t.run ⟨w, hw⟩)⟩, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨t.run ⟨w, hw⟩, Finset.mem_univ _, rfl⟩
        · intro b
          exact π.valid ⟨w, hw⟩ b
    · intro hle
      obtain ⟨C, hcard, hcov⟩ := (hallCoverNumber_le_iff A F h (2 ^ d)).1.mp hle
      have hcard' : Fintype.card (↥C) ≤ Fintype.card (Fin d → Bool) := by
        simpa [Fintype.card_coe] using hcard
      obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard'
      have hpick : ∀ w : ↥F, ∃ e : ↥C, Safe A w.val e.val := by
        intro w
        obtain ⟨e, heC, hsafe⟩ := hcov w.val w.property
        exact ⟨⟨e, heC⟩, hsafe⟩
      choose pick hpick_safe using hpick
      let c : ↥F → Fin d → Bool := fun w => enc (pick w)
      refine ⟨Questions.ofCode c, ?_⟩
      rw [Questions.run_ofCode]
      apply (robust_public_repair_iff_fiber_hall ((onSet A F).refineObs c)).1.mpr
      rintro ⟨u, code⟩ ⟨w₀, hw₀⟩
      apply (hallFeasible_iff_hall _).mp
      refine ⟨(pick w₀).val, (pick w₀).val.injective, fun b => ?_⟩
      unfold commonEligible
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      have hcode : c w = c w₀ := by
        have h1 : ((onSet A F).refineObs c).obs w = ((onSet A F).refineObs c).obs w₀ :=
          hw.trans hw₀.symm
        exact congrArg Prod.snd h1
      have hpeq : pick w = pick w₀ := enc.injective hcode
      rw [← hpeq]
      exact hpick_safe w b
  have hclog : Nat.clog 2 (hallCoverNumber A F h) ≤ d ↔ hallCoverNumber A F h ≤ 2 ^ d :=
    Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)
  exact ⟨hmain, hmain.trans hclog.symm⟩

/-- **Exact Global Multi-Fiber Adaptive Query Depth Theorem:**
for any finite worldwise-feasible `RepairArena` (`[Nonempty W]`), global depth-`d` binary
refinement (equivalently, a depth-`d` adaptive decision tree `Questions W d`) restores robust
public repair across every candidate world iff `worstFiberHallCover A h ≤ 2 ^ d`, equivalently
iff `Nat.clog 2 (worstFiberHallCover A h) ≤ d`. -/
theorem global_depth_iff {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (h : ∀ w, HallFeasible (A.eligible w)) (d : ℕ) :
    (GlobalDepth A d ↔ worstFiberHallCover A h ≤ 2 ^ d) ∧
    (GlobalDepth A d ↔ Nat.clog 2 (worstFiberHallCover A h) ≤ d) ∧
    ((∃ t : Questions W d, PublicRepairPolicyExists (A.refineObs t.run)) ↔ GlobalDepth A d) := by
  have hmain : GlobalDepth A d ↔ worstFiberHallCover A h ≤ 2 ^ d := by
    classical
    constructor
    · rintro ⟨q, ⟨π⟩⟩
      unfold worstFiberHallCover
      rw [Finset.sup_le_iff]
      intro o _
      rw [(hallCoverNumber_le_iff A (fiber A o) (fun w _ => h w) (2 ^ d)).1]
      let C : Finset (B ↪ R) :=
        (Finset.univ : Finset (Fin d → Bool)).image
          (fun code => ⟨π.assign (o, code), π.injective (o, code)⟩)
      refine ⟨C, ?_, ?_⟩
      · calc
          C.card ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
          _ = 2 ^ d := by simp
      · intro w hw
        have hobs : A.obs w = o := (Finset.mem_filter.mp hw).2
        refine ⟨⟨π.assign (o, q w), π.injective (o, q w)⟩,
          Finset.mem_image.mpr ⟨q w, Finset.mem_univ _, rfl⟩, fun b => ?_⟩
        simpa [RepairArena.refineObs, hobs] using π.valid w b
    · intro hle
      unfold worstFiberHallCover at hle
      rw [Finset.sup_le_iff] at hle
      have hfiber_code : ∀ o : ↥(reachableObs A),
          ∃ (C : Finset (B ↪ R)) (enc : ↥C ↪ (Fin d → Bool))
            (pick : ↥(fiber A o.val) → ↥C),
            ∀ w : ↥(fiber A o.val), Safe A w.val (pick w).val := by
        intro o
        have ho := hle o.val o.property
        obtain ⟨C, hcard, hcov⟩ :=
          (hallCoverNumber_le_iff A (fiber A o.val) (fun w _ => h w) (2 ^ d)).1.mp ho
        have hcard' : Fintype.card (↥C) ≤ Fintype.card (Fin d → Bool) := by
          simpa [Fintype.card_coe] using hcard
        obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard'
        have hpick : ∀ w : ↥(fiber A o.val), ∃ e : ↥C, Safe A w.val e.val := by
          intro w
          obtain ⟨e, heC, hsafe⟩ := hcov w.val w.property
          exact ⟨⟨e, heC⟩, hsafe⟩
        choose pick hpick_safe using hpick
        exact ⟨C, enc, pick, hpick_safe⟩
      choose C enc pick hpick_safe using hfiber_code
      have hreach (w : W) : A.obs w ∈ reachableObs A :=
        Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      have hmem_fib (w : W) : w ∈ fiber A (A.obs w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
      let q : W → Fin d → Bool := fun w =>
        enc ⟨A.obs w, hreach w⟩ (pick ⟨A.obs w, hreach w⟩ ⟨w, hmem_fib w⟩)
      refine ⟨q, ?_⟩
      apply (robust_public_repair_iff_fiber_hall (A.refineObs q)).1.mpr
      rintro ⟨o, code⟩ ⟨w₀, hw₀⟩
      have ho₀ : A.obs w₀ = o := congrArg Prod.fst hw₀
      have hq₀ : q w₀ = code := congrArg Prod.snd hw₀
      let e₀ : B ↪ R := (pick ⟨A.obs w₀, hreach w₀⟩ ⟨w₀, hmem_fib w₀⟩).val
      apply (hallFeasible_iff_hall _).mp
      refine ⟨e₀, e₀.injective, fun b => ?_⟩
      unfold commonEligible
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w hw
      have ho_eq : A.obs w = A.obs w₀ := (congrArg Prod.fst hw).trans ho₀.symm
      have hq_eq : q w = q w₀ := (congrArg Prod.snd hw).trans hq₀.symm
      have hsub : (⟨A.obs w, hreach w⟩ : ↥(reachableObs A)) = ⟨A.obs w₀, hreach w₀⟩ :=
        Subtype.ext ho_eq
      have hsafe_w : Safe A w (pick ⟨A.obs w, hreach w⟩ ⟨w, hmem_fib w⟩).val :=
        hpick_safe ⟨A.obs w, hreach w⟩ ⟨w, hmem_fib w⟩
      have hsame_pick :
          ∀ (o₁ o₂ : ↥(reachableObs A))
            (w₁ : ↥(fiber A o₁.val)) (w₂ : ↥(fiber A o₂.val)),
            o₁ = o₂ → enc o₁ (pick o₁ w₁) = enc o₂ (pick o₂ w₂) →
            (pick o₁ w₁).val = (pick o₂ w₂).val := by
        rintro o₁ _ w₁ w₂ rfl hqeq
        exact congrArg Subtype.val ((enc o₁).injective hqeq)
      have heq_e : (pick ⟨A.obs w, hreach w⟩ ⟨w, hmem_fib w⟩).val = e₀ :=
        hsame_pick ⟨A.obs w, hreach w⟩ ⟨A.obs w₀, hreach w₀⟩
          ⟨w, hmem_fib w⟩ ⟨w₀, hmem_fib w₀⟩ hsub hq_eq
      rw [← heq_e]
      exact hsafe_w b
  have hclog : Nat.clog 2 (worstFiberHallCover A h) ≤ d ↔ worstFiberHallCover A h ≤ 2 ^ d :=
    Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)
  have htree : (∃ t : Questions W d, PublicRepairPolicyExists (A.refineObs t.run)) ↔
      GlobalDepth A d := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.run, ht⟩
    · rintro ⟨q, hq⟩
      exact ⟨Questions.ofCode q, by rwa [Questions.run_ofCode]⟩
  exact ⟨hmain, hmain.trans hclog.symm, htree⟩

/-- **Exact Finite State Identification Depth:**
for any finite state space `X : Type` and query budget `d : ℕ`, an injective `d`-bit encoding
(equivalently, an adaptive binary decision tree `Questions X d` with injective transcript) exists
iff `Nat.clog 2 (Fintype.card X) ≤ d`. -/
theorem finite_identification_depth_iff {X : Type} [Fintype X] (d : ℕ) :
    ((∃ id : X → Fin d → Bool, Function.Injective id) ↔
      Nat.clog 2 (Fintype.card X) ≤ d) ∧
    ((∃ t : Questions X d, Function.Injective t.run) ↔
      Nat.clog 2 (Fintype.card X) ≤ d) := by
  have hcode : (∃ id : X → Fin d → Bool, Function.Injective id) ↔
      Nat.clog 2 (Fintype.card X) ≤ d := by
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    constructor
    · rintro ⟨id, hinj⟩
      have hle := Fintype.card_le_of_injective id hinj
      simpa using hle
    · intro hle
      have hle' : Fintype.card X ≤ Fintype.card (Fin d → Bool) := by
        simpa using hle
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle'
      exact ⟨e, e.injective⟩
  have htree : (∃ t : Questions X d, Function.Injective t.run) ↔
      (∃ id : X → Fin d → Bool, Function.Injective id) := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.run, ht⟩
    · rintro ⟨id, hid⟩
      exact ⟨Questions.ofCode id, by rwa [Questions.run_ofCode]⟩
  exact ⟨hcode, htree.trans hcode⟩

/-! ## Section 3: Fractional Hall Cover and General von Neumann / Sion Minimax Theorem -/

/-- Set of total real weights `∑ f, a f` of feasible fractional Hall covers over assignment
indicators on candidate-world fiber `F : Finset W`. -/
def CostSet {W O B R : Type} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W) : Set ℝ :=
  {c | ∃ a : (B → R) → ℝ, (∀ f, 0 ≤ a f) ∧
    (∀ w ∈ F, 1 ≤ ∑ f, if ValidAssignmentIn A w f then a f else 0) ∧
    c = ∑ f, a f}

/-- Set of total real weights `∑ S ∈ F.powerset, x S` of feasible fractional Hall covers indexed
by Hall-feasible subsets `S ⊆ F`. -/
def FeasibleSetCostSet {W O B R : Type} [DecidableEq W]
    (A : RepairArena W O B R) (F : Finset W) : Set ℝ :=
  {c | ∃ x : Finset W → ℝ,
    (∀ S, 0 ≤ x S) ∧
    (∀ S, x S ≠ 0 → S ⊆ F ∧ HallFeasibleSet A S) ∧
    (∀ w ∈ F, 1 ≤ ∑ S ∈ F.powerset, if w ∈ S then x S else 0) ∧
    c = ∑ S ∈ F.powerset, x S}

/-- **Fractional Hall Cover Number (`χ*_Hall`):** the LP infimum of total weight covering every
candidate world in fiber `F` with nonnegative assignment weights. -/
def fractionalHallCover {W O B R : Type} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W) : ℝ :=
  sInf (CostSet A F)

/-- Failure probability in candidate world `w` of a randomized slot-assignment law `μ`. -/
def failure {W O B R : Type} [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (μ : FiniteLaw ℝ (B → R)) (w : W) : ℝ :=
  eventProb μ (fun f => ¬ ValidAssignmentIn A w f)

/-- Exact per-fiber minimax failure rate handling empty and infeasible fibers explicitly:
returns `0` on `F = ∅`, `1 - 1 / fractionalHallCover A F` when every world in `F` admits a
valid single-use assignment, and `1` when some world in `F` admits no valid assignment. -/
def minimaxFailureRate {W O B R : Type}
    [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W) : ℝ :=
  open Classical in
  if F = ∅ then 0
  else if ∀ w ∈ F, ∃ f : B → R, ValidAssignmentIn A w f then
    1 - 1 / fractionalHallCover A F
  else 1

private theorem reachableObs_nonempty {W O B R : Type}
    [Fintype W] [Nonempty W] [DecidableEq O]
    (A : RepairArena W O B R) : (reachableObs A).Nonempty :=
  Finset.univ_nonempty.image A.obs

/-- Worst-case fractional Hall cover across all reachable public archive fibers of a nonempty
finite `RepairArena` (sound under `WorldwiseRepairable A`; see `globalMinimaxFailureRate` for
the unconditionally honest failure rate including infeasible fibers). -/
def worstFiberFractionalHallCover {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) : ℝ :=
  (reachableObs A).sup' (reachableObs_nonempty A)
    (fun o => fractionalHallCover A (fiber A o))

/-- Exact global minimax failure rate across all reachable archive fibers of a finite
`RepairArena`, returning `0` when no archive observation is reachable and `1` whenever any
reachable fiber contains an impossible world. -/
def globalMinimaxFailureRate {W O B R : Type}
    [Fintype W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) : ℝ :=
  if h : (reachableObs A).Nonempty then
    (reachableObs A).sup' h (fun o => minimaxFailureRate A (fiber A o))
  else 0

/-- **Hall-Feasible-Set LP Equivalence:**
on every nonempty worldwise-feasible fiber `F : Finset W`, the attainable fractional cover costs
over valid assignment indicators (`CostSet A F`) equal those over `HallFeasibleSet` subsets of
`F` (`FeasibleSetCostSet A F`), so both LPs have identical optimum `fractionalHallCover A F`. -/
theorem costSet_eq_feasibleSetCostSet {W O B R : Type}
    [DecidableEq W] [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W)
    (hF : F.Nonempty) (h : Worldwise A F) :
    CostSet A F = FeasibleSetCostSet A F ∧
    sInf (FeasibleSetCostSet A F) = fractionalHallCover A F := by
  classical
  obtain ⟨w₀, hw₀⟩ := hF
  obtain ⟨f₀, hf₀_inj, _⟩ := h w₀ hw₀
  let e₀ : B ↪ R := ⟨f₀, hf₀_inj⟩
  have hEq : CostSet A F = FeasibleSetCostSet A F := by
    ext c
    constructor
    · rintro ⟨a, ha0, hacov, rfl⟩
      let supp : (B → R) → Finset W := fun f => F.filter (fun w => ValidAssignmentIn A w f)
      let x : Finset W → ℝ := fun S => ∑ f : B → R, if supp f = S then a f else 0
      refine ⟨x, ?_, ?_, ?_, ?_⟩
      · intro S
        apply Finset.sum_nonneg
        intro f _
        by_cases hs : supp f = S
        · rw [ite_eq_left hs]; exact ha0 f
        · rw [ite_eq_right hs]
      · intro S hxne
        have hex : ∃ f : B → R, supp f = S ∧ a f ≠ 0 := by
          by_contra hnone
          push Not at hnone
          apply hxne
          apply Finset.sum_eq_zero
          intro f _
          by_cases hs : supp f = S
          · rw [ite_eq_left hs]
            exact hnone f hs
          · exact ite_eq_right hs
        obtain ⟨f, hsf, _⟩ := hex
        refine ⟨?_, ?_⟩
        · rw [← hsf]
          exact Finset.filter_subset _ F
        · rcases S.eq_empty_or_nonempty with rfl | ⟨w₁, hw₁⟩
          · exact ⟨e₀, fun w hw => (Finset.notMem_empty w hw).elim⟩
          · have hv₁ : ValidAssignmentIn A w₁ f := by
              rw [← hsf] at hw₁
              exact (Finset.mem_filter.mp hw₁).2
            refine ⟨⟨f, hv₁.1⟩, fun w hw => ?_⟩
            rw [← hsf] at hw
            exact (Finset.mem_filter.mp hw).2.2
      · intro w hw
        have hsum_eq : (∑ S ∈ F.powerset, if w ∈ S then x S else 0) =
            ∑ f : B → R, if ValidAssignmentIn A w f then a f else 0 := by
          calc
            (∑ S ∈ F.powerset, if w ∈ S then x S else 0)
              = ∑ S ∈ F.powerset, ∑ f : B → R,
                  if w ∈ S then (if supp f = S then a f else 0) else 0 := by
                apply Finset.sum_congr rfl
                intro S _
                by_cases hwS : w ∈ S
                · simp [x, hwS]
                · simp [hwS]
            _ = ∑ f : B → R, ∑ S ∈ F.powerset,
                  if w ∈ S then (if supp f = S then a f else 0) else 0 := Finset.sum_comm
            _ = ∑ f : B → R, if ValidAssignmentIn A w f then a f else 0 := by
                apply Finset.sum_congr rfl
                intro f _
                have hmem_pow : supp f ∈ F.powerset :=
                  Finset.mem_powerset.mpr (Finset.filter_subset _ F)
                rw [Finset.sum_eq_single (supp f)]
                · have hiff : w ∈ supp f ↔ ValidAssignmentIn A w f := by
                    simp [supp, hw]
                  by_cases hv : ValidAssignmentIn A w f
                  · simp [hiff.mpr hv, hv]
                  · simp [mt hiff.mp hv, hv]
                · intro S _ hne
                  by_cases hwS : w ∈ S <;> simp [hwS, Ne.symm hne]
                · intro hnot
                  exact (hnot hmem_pow).elim
        rw [hsum_eq]
        exact hacov w hw
      · have htot : (∑ S ∈ F.powerset, x S) = ∑ f : B → R, a f := by
          calc
            (∑ S ∈ F.powerset, x S)
              = ∑ f : B → R, ∑ S ∈ F.powerset, if supp f = S then a f else 0 := Finset.sum_comm
            _ = ∑ f : B → R, a f := by
              apply Finset.sum_congr rfl
              intro f _
              have hmem_pow : supp f ∈ F.powerset :=
                Finset.mem_powerset.mpr (Finset.filter_subset _ F)
              rw [Finset.sum_eq_single (supp f)]
              · simp
              · intro S _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot hmem_pow).elim
        exact htot.symm
    · rintro ⟨x, hx0, hxsupp, hxcov, rfl⟩
      let pickEmb : Finset W → B ↪ R := fun S =>
        if hs : HallFeasibleSet A S then Classical.choose hs else e₀
      have hpick_safe : ∀ S, HallFeasibleSet A S → ∀ w ∈ S, Safe A w (pickEmb S) := by
        intro S hs
        dsimp only [pickEmb]
        rw [dite_eq_left hs]
        exact Classical.choose_spec hs
      let a : (B → R) → ℝ := fun f =>
        ∑ S ∈ F.powerset, if (pickEmb S : B → R) = f then x S else 0
      refine ⟨a, ?_, ?_, ?_⟩
      · intro f
        apply Finset.sum_nonneg
        intro S _
        by_cases heq : (pickEmb S : B → R) = f
        · rw [ite_eq_left heq]; exact hx0 S
        · rw [ite_eq_right heq]
      · intro w hw
        have hsum_eq : (∑ f : B → R, if ValidAssignmentIn A w f then a f else 0) =
            ∑ S ∈ F.powerset, if ValidAssignmentIn A w (pickEmb S : B → R) then x S else 0 := by
          calc
            (∑ f : B → R, if ValidAssignmentIn A w f then a f else 0)
              = ∑ f : B → R, ∑ S ∈ F.powerset,
                  if ValidAssignmentIn A w f then
                    (if (pickEmb S : B → R) = f then x S else 0) else 0 := by
                apply Finset.sum_congr rfl
                intro f _
                by_cases hv : ValidAssignmentIn A w f
                · simp [a, hv]
                · simp [hv]
            _ = ∑ S ∈ F.powerset, ∑ f : B → R,
                  if ValidAssignmentIn A w f then
                    (if (pickEmb S : B → R) = f then x S else 0) else 0 := Finset.sum_comm
            _ = ∑ S ∈ F.powerset, if ValidAssignmentIn A w (pickEmb S : B → R) then x S else 0 := by
                apply Finset.sum_congr rfl
                intro S _
                rw [Finset.sum_eq_single (pickEmb S : B → R)]
                · by_cases hv : ValidAssignmentIn A w (pickEmb S : B → R) <;> simp [hv]
                · intro f _ hne
                  by_cases hv : ValidAssignmentIn A w f <;> simp [hv, Ne.symm hne]
                · intro hnot
                  exact (hnot (Finset.mem_univ _)).elim
        rw [hsum_eq]
        refine (hxcov w hw).trans (Finset.sum_le_sum fun S _ => ?_)
        by_cases hxS : x S = 0
        · by_cases hwS : w ∈ S <;> by_cases hv : ValidAssignmentIn A w (pickEmb S : B → R) <;>
            simp [hwS, hv, hxS]
        · have hfeas : HallFeasibleSet A S := (hxsupp S hxS).2
          by_cases hwS : w ∈ S
          · have hvalid : ValidAssignmentIn A w (pickEmb S : B → R) :=
              ⟨(pickEmb S).injective, hpick_safe S hfeas w hwS⟩
            simp [hwS, hvalid]
          · by_cases hv : ValidAssignmentIn A w (pickEmb S : B → R)
            · simp [hwS, hv, hx0 S]
            · simp [hwS, hv]
      · have htot : (∑ f : B → R, a f) = ∑ S ∈ F.powerset, x S := by
          calc
            (∑ f : B → R, a f)
              = ∑ S ∈ F.powerset, ∑ f : B → R, if (pickEmb S : B → R) = f then x S else 0 :=
                Finset.sum_comm
            _ = ∑ S ∈ F.powerset, x S := by
              apply Finset.sum_congr rfl
              intro S _
              rw [Finset.sum_eq_single (pickEmb S : B → R)]
              · simp
              · intro f _ hne; simp [Ne.symm hne]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        exact htot.symm
  exact ⟨hEq, by rw [← hEq]; rfl⟩

private def probSimplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem single_mem_probSimplex {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ probSimplex ι := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

private theorem convex_probSimplex (ι : Type) [Fintype ι] : Convex ℝ (probSimplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  change ∑ i, (a * p i + b * q i) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
  linarith

private theorem isCompact_probSimplex (ι : Type) [Fintype ι] : IsCompact (probSimplex ι) := by
  have hbox : IsCompact (Set.pi (Set.univ : Set ι) fun _ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : probSimplex ι ⊆ Set.pi (Set.univ : Set ι) fun _ => Set.Icc (0 : ℝ) 1 := by
    intro p hp i _
    exact ⟨hp.1 i, hp.2 ▸ Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)⟩
  have hclosed : IsClosed (probSimplex ι) := by
    have heq : probSimplex ι = (⋂ i : ι, {p : ι → ℝ | 0 ≤ p i}) ∩ {p : ι → ℝ | ∑ i, p i = 1} := by
      ext p
      simp [probSimplex]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop : Continuous fun p : ι → ℝ => ∑ i, p i) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private theorem success_add_failure {W O B R : Type}
    [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (μ : FiniteLaw ℝ (B → R)) (w : W) :
    eventProb μ (fun f => ValidAssignmentIn A w f) + failure A μ w = 1 := by
  unfold failure eventProb
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ f : B → R,
      (if ValidAssignmentIn A w f then μ.prob f else 0) +
      (if ¬ ValidAssignmentIn A w f then μ.prob f else 0) = μ.prob f := by
    intro f
    by_cases h : ValidAssignmentIn A w f <;> simp [h]
  simp_rw [hterm]
  exact μ.sum_one

private theorem failure_eq_one_sub_success {W O B R : Type}
    [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (μ : FiniteLaw ℝ (B → R)) (w : W) :
    failure A μ w = 1 - eventProb μ (fun f => ValidAssignmentIn A w f) := by
  linarith [success_add_failure A μ w]

/-- **General von Neumann / Sion Minimax Theorem for Finite Repair Arenas:**
on ANY nonempty worldwise-feasible fiber `F : Finset W` of ANY finite `RepairArena`:
1. `1 ≤ fractionalHallCover A F ≤ hallCoverNumber A F h`.
2. `IsLeast (CostSet A F) (fractionalHallCover A F)` certifies exact LP primal-dual attainment.
3. Every randomized assignment law `μ : FiniteLaw ℝ (B → R)` incurs worst-case failure at least
   `t = 1 - 1 / fractionalHallCover A F ≥ 0` in some world `w ∈ F`.
4. There exists a minimax-optimal randomized assignment law `μ` attaining failure at most `t`
   in every world `w ∈ F`.
5. There exists an adversarial world prior `p : FiniteLaw ℝ (↥F)` limiting the success
   probability of every deterministic assignment `f : B → R` to at most `1 / fractionalHallCover A F`. -/
theorem hall_minimax {W O B R : Type}
    [Fintype B] [Fintype R] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (F : Finset W)
    (hF : F.Nonempty) (h : Worldwise A F) :
    let chi := fractionalHallCover A F
    let t := 1 - 1 / chi
    1 ≤ chi ∧
    chi ≤ (hallCoverNumber A F h : ℝ) ∧
    IsLeast (CostSet A F) chi ∧
    (∀ μ : FiniteLaw ℝ (B → R), 0 ≤ t ∧ ∃ w ∈ F, t ≤ failure A μ w) ∧
    (∃ μ : FiniteLaw ℝ (B → R), ∀ w ∈ F, failure A μ w ≤ t) ∧
    (∃ p : FiniteLaw ℝ (↥F), ∀ f : B → R,
      eventProb p (fun w => ValidAssignmentIn A w.val f) ≤ 1 / chi) := by
  classical
  dsimp only
  obtain ⟨w₀, hw₀⟩ := hF
  obtain ⟨f₀, hf₀_inj, hf₀_mem⟩ := h w₀ hw₀
  let M : Matrix (↥F) (B → R) ℝ := fun w f => if ValidAssignmentIn A w.val f then 1 else 0
  let L : (↥F → ℝ) →ₗ[ℝ] ((B → R) → ℝ) →ₗ[ℝ] ℝ := Matrix.toLinearMap₂' ℝ M
  let X : Set (↥F → ℝ) := probSimplex (↥F)
  let Y : Set ((B → R) → ℝ) := probSimplex (B → R)
  have hneX : X.Nonempty := ⟨Pi.single (⟨w₀, hw₀⟩ : ↥F) (1 : ℝ), single_mem_probSimplex (⟨w₀, hw₀⟩ : ↥F)⟩
  have hneY : Y.Nonempty := ⟨Pi.single f₀ (1 : ℝ), single_mem_probSimplex f₀⟩
  have hcX : Convex ℝ X := convex_probSimplex (↥F)
  have hcY : Convex ℝ Y := convex_probSimplex (B → R)
  have hkX : IsCompact X := isCompact_probSimplex (↥F)
  have hkY : IsCompact Y := isCompact_probSimplex (B → R)
  have hfy : ∀ q ∈ Y, LowerSemicontinuousOn (fun p : ↥F → ℝ => L p q) X := fun q _ =>
    (LinearMap.continuous_of_finiteDimensional (L.flip q)).lowerSemicontinuous.lowerSemicontinuousOn X
  have hfy' : ∀ q ∈ Y, QuasiconvexOn ℝ X (fun p : ↥F → ℝ => L p q) := fun q _ =>
    ((L.flip q).convexOn hcX).quasiconvexOn
  have hfx : ∀ p ∈ X, UpperSemicontinuousOn (fun q : (B → R) → ℝ => L p q) Y := fun p _ =>
    (LinearMap.continuous_of_finiteDimensional (L p)).upperSemicontinuous.upperSemicontinuousOn Y
  have hfx' : ∀ p ∈ X, QuasiconcaveOn ℝ Y (fun q : (B → R) → ℝ => L p q) := fun p _ =>
    ((L p).concaveOn hcY).quasiconcaveOn
  obtain ⟨p₀, hp₀, q₀, hq₀, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hneX hcX hkX hfy hfy' hcY hneY hkY hfx hfx'
  let v : ℝ := L p₀ q₀
  let pLaw : FiniteLaw ℝ (↥F) := ⟨p₀, hp₀.1, hp₀.2⟩
  let qLaw : FiniteLaw ℝ (B → R) := ⟨q₀, hq₀.1, hq₀.2⟩
  have hL_eval : ∀ (p : ↥F → ℝ) (q : (B → R) → ℝ),
      L p q = ∑ w : ↥F, p w * ∑ f : B → R, M w f * q f := by
    intro p q
    change (Matrix.toLinearMap₂' ℝ M p) q = _
    simp [Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec]
  have hL_single_left : ∀ (w : ↥F) (q : (B → R) → ℝ),
      L (Pi.single w 1) q = ∑ f : B → R, if ValidAssignmentIn A w.val f then q f else 0 := by
    intro w q
    rw [hL_eval]
    rw [Finset.sum_eq_single w]
    · simp only [Pi.single_eq_same, one_mul]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hv : ValidAssignmentIn A w.val f <;> simp [M, hv]
    · intro w' _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hmem
      exact (hmem (Finset.mem_univ w)).elim
  have hL_single_right : ∀ (p : ↥F → ℝ) (f : B → R),
      L p (Pi.single f 1) = ∑ w : ↥F, if ValidAssignmentIn A w.val f then p w else 0 := by
    intro p f
    rw [hL_eval]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single f]
    · by_cases hv : ValidAssignmentIn A w.val f <;> simp [M, hv]
    · intro f' _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hmem
      exact (hmem (Finset.mem_univ f)).elim
  have hq_succ : ∀ w : ↥F, v ≤ eventProb qLaw (fun f => ValidAssignmentIn A w.val f) := by
    intro w
    have hle := hsaddle (Pi.single w 1) (single_mem_probSimplex w) q₀ hq₀
    simpa [v, eventProb, qLaw, hL_single_left] using hle
  have hp_succ : ∀ f : B → R, eventProb pLaw (fun w => ValidAssignmentIn A w.val f) ≤ v := by
    intro f
    have hle := hsaddle p₀ hp₀ (Pi.single f 1) (single_mem_probSimplex f)
    simpa [v, eventProb, pLaw, hL_single_right] using hle
  have hv_pos : 0 < v := by
    obtain ⟨w₁, hw₁_pos⟩ := pLaw.exists_pos
    obtain ⟨f₁, hf₁_inj, hf₁_mem⟩ := h w₁.val w₁.property
    have hf₁_valid : ValidAssignmentIn A w₁.val f₁ := ⟨hf₁_inj, hf₁_mem⟩
    have hsingle : p₀ w₁ ≤ eventProb pLaw (fun w => ValidAssignmentIn A w.val f₁) := by
      unfold eventProb
      have hterm := Finset.single_le_sum
        (f := fun w : ↥F => if ValidAssignmentIn A w.val f₁ then p₀ w else 0)
        (fun w _ => by
          by_cases hv : ValidAssignmentIn A w.val f₁
          · simp only [ite_eq_left hv]; exact hp₀.1 w
          · simp only [ite_eq_right hv]; exact le_rfl)
        (Finset.mem_univ w₁)
      simpa [hf₁_valid] using hterm
    exact lt_of_lt_of_le hw₁_pos (hsingle.trans (hp_succ f₁))
  have hv_le_one : v ≤ 1 :=
    (hq_succ ⟨w₀, hw₀⟩).trans (eventProb_le_one qLaw _)
  have hleast : IsLeast (CostSet A F) (1 / v) := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun f => q₀ f / v, fun f => div_nonneg (hq₀.1 f) hv_pos.le, ?_, ?_⟩
      · intro w hw
        have hsum : (∑ f : B → R, if ValidAssignmentIn A w f then q₀ f / v else 0) =
            eventProb qLaw (fun f => ValidAssignmentIn A w f) / v := by
          unfold eventProb
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro f _
          by_cases hv : ValidAssignmentIn A w f <;> simp [qLaw, hv]
        rw [hsum, one_le_div hv_pos]
        exact hq_succ ⟨w, hw⟩
      · rw [← Finset.sum_div, hq₀.2]
    · rintro c ⟨a, ha0, hacov, rfl⟩
      have h1 : (1 : ℝ) ≤ v * ∑ f : B → R, a f := by
        calc
          (1 : ℝ) = ∑ w : ↥F, p₀ w * 1 := by simp_rw [mul_one]; exact hp₀.2.symm
          _ ≤ ∑ w : ↥F, p₀ w * (∑ f : B → R, if ValidAssignmentIn A w.val f then a f else 0) := by
            apply Finset.sum_le_sum
            intro w _
            exact mul_le_mul_of_nonneg_left (hacov w.val w.property) (hp₀.1 w)
          _ = ∑ w : ↥F, ∑ f : B → R, if ValidAssignmentIn A w.val f then p₀ w * a f else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hv : ValidAssignmentIn A w.val f <;> simp [hv]
          _ = ∑ f : B → R, ∑ w : ↥F, if ValidAssignmentIn A w.val f then p₀ w * a f else 0 :=
            Finset.sum_comm
          _ = ∑ f : B → R, eventProb pLaw (fun w => ValidAssignmentIn A w.val f) * a f := by
            apply Finset.sum_congr rfl
            intro f _
            unfold eventProb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            by_cases hv : ValidAssignmentIn A w.val f <;> simp [pLaw, hv]
          _ ≤ ∑ f : B → R, v * a f := by
            apply Finset.sum_le_sum
            intro f _
            exact mul_le_mul_of_nonneg_right (hp_succ f) (ha0 f)
          _ = v * ∑ f : B → R, a f := by rw [← Finset.mul_sum]
      exact (div_le_iff₀' hv_pos).mpr h1
  have hchi_eq : fractionalHallCover A F = 1 / v := hleast.csInf_eq
  have hrec : 1 / fractionalHallCover A F = v := by
    rw [hchi_eq, one_div_one_div]
  have hchi_ge_one : 1 ≤ fractionalHallCover A F := by
    rw [hchi_eq, one_le_div hv_pos]
    exact hv_le_one
  have hchi_le_int : fractionalHallCover A F ≤ (hallCoverNumber A F h : ℝ) := by
    obtain ⟨C, hcard, hcov⟩ := (hallCoverNumber_le_iff A F h (hallCoverNumber A F h)).1.mp le_rfl
    let S : Finset (B → R) := C.image (fun e : B ↪ R => (e : B → R))
    have hmem_cost : (S.card : ℝ) ∈ CostSet A F := by
      refine ⟨fun f => if f ∈ S then (1 : ℝ) else 0, ?_, ?_, ?_⟩
      · intro f
        by_cases hf : f ∈ S <;> simp [hf]
      · intro w hw
        obtain ⟨e, heC, hsafe⟩ := hcov w hw
        have hfS : (e : B → R) ∈ S := Finset.mem_image.mpr ⟨e, heC, rfl⟩
        have hvalid : ValidAssignmentIn A w (e : B → R) := ⟨e.injective, hsafe⟩
        have hle := Finset.single_le_sum
          (f := fun f : B → R => if ValidAssignmentIn A w f then (if f ∈ S then (1 : ℝ) else 0) else 0)
          (fun f _ => by
            by_cases h1 : ValidAssignmentIn A w f <;> by_cases h2 : f ∈ S <;> simp [h1, h2])
          (Finset.mem_univ (e : B → R))
        simpa [hvalid, hfS] using hle
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hleS : fractionalHallCover A F ≤ (S.card : ℝ) := by
      rw [hchi_eq]
      exact hleast.2 hmem_cost
    have hScard : S.card ≤ hallCoverNumber A F h := Finset.card_image_le.trans hcard
    exact hleS.trans (by exact_mod_cast hScard)
  have hlower : ∀ μ : FiniteLaw ℝ (B → R),
      0 ≤ 1 - 1 / fractionalHallCover A F ∧
      ∃ w ∈ F, 1 - 1 / fractionalHallCover A F ≤ failure A μ w := by
    intro μ
    rw [hrec]
    refine ⟨sub_nonneg.mpr hv_le_one, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsucc_gt : ∀ w : ↥F, v < eventProb μ (fun f => ValidAssignmentIn A w.val f) := by
      intro w
      have hfw := hlt w.val w.property
      rw [failure_eq_one_sub_success] at hfw
      linarith
    obtain ⟨w₁, hw₁_pos⟩ := pLaw.exists_pos
    have havg_gt : v < ∑ w : ↥F, p₀ w * eventProb μ (fun f => ValidAssignmentIn A w.val f) := by
      calc
        v = ∑ w : ↥F, p₀ w * v := by rw [← Finset.sum_mul, hp₀.2, one_mul]
        _ < ∑ w : ↥F, p₀ w * eventProb μ (fun f => ValidAssignmentIn A w.val f) := by
          apply Finset.sum_lt_sum
          · intro w _
            exact mul_le_mul_of_nonneg_left (hsucc_gt w).le (hp₀.1 w)
          · exact ⟨w₁, Finset.mem_univ w₁, mul_lt_mul_of_pos_left (hsucc_gt w₁) hw₁_pos⟩
    have havg_le : ∑ w : ↥F, p₀ w * eventProb μ (fun f => ValidAssignmentIn A w.val f) ≤ v := by
      calc
        ∑ w : ↥F, p₀ w * eventProb μ (fun f => ValidAssignmentIn A w.val f)
          = ∑ w : ↥F, ∑ f : B → R, if ValidAssignmentIn A w.val f then p₀ w * μ.prob f else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            unfold eventProb
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hv : ValidAssignmentIn A w.val f <;> simp [hv]
        _ = ∑ f : B → R, ∑ w : ↥F, if ValidAssignmentIn A w.val f then p₀ w * μ.prob f else 0 :=
            Finset.sum_comm
        _ = ∑ f : B → R, eventProb pLaw (fun w => ValidAssignmentIn A w.val f) * μ.prob f := by
            apply Finset.sum_congr rfl
            intro f _
            unfold eventProb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            by_cases hv : ValidAssignmentIn A w.val f <;> simp [pLaw, hv]
        _ ≤ ∑ f : B → R, v * μ.prob f := by
            apply Finset.sum_le_sum
            intro f _
            exact mul_le_mul_of_nonneg_right (hp_succ f) (μ.nonneg f)
        _ = v := by rw [← Finset.mul_sum, μ.sum_one, mul_one]
    linarith
  have hupper : ∃ μ : FiniteLaw ℝ (B → R), ∀ w ∈ F,
      failure A μ w ≤ 1 - 1 / fractionalHallCover A F := by
    refine ⟨qLaw, fun w hw => ?_⟩
    rw [hrec, failure_eq_one_sub_success]
    linarith [hq_succ ⟨w, hw⟩]
  have hdual : ∃ p : FiniteLaw ℝ (↥F), ∀ f : B → R,
      eventProb p (fun w => ValidAssignmentIn A w.val f) ≤ 1 / fractionalHallCover A F := by
    refine ⟨pLaw, fun f => ?_⟩
    rw [hrec]
    exact hp_succ f
  exact ⟨hchi_ge_one, hchi_le_int, hchi_eq ▸ hleast, hlower, hupper, hdual⟩

/-- **Infeasible-Fiber Honesty and Worldwise Agreement for `minimaxFailureRate`:**
1. On any nonempty worldwise-feasible fiber `F`, `minimaxFailureRate A F = 1 - 1 / fractionalHallCover A F`.
2. On any fiber `F` containing an impossible world (no valid assignment exists),
   `minimaxFailureRate A F = 1` and every randomized law fails with probability `1` at that world.
3. Globally on any finite `RepairArena` containing an impossible world,
   `globalMinimaxFailureRate A = 1` and every observation-indexed policy fails with probability `1`.
4. Under `WorldwiseRepairable A`, `globalMinimaxFailureRate A = 1 - 1 / worstFiberFractionalHallCover A`. -/
theorem minimaxFailureRate_honesty {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) :
    (∀ F : Finset W, F.Nonempty → Worldwise A F →
      minimaxFailureRate A F = 1 - 1 / fractionalHallCover A F) ∧
    (∀ F : Finset W, (∃ w ∈ F, ∀ f : B → R, ¬ ValidAssignmentIn A w f) →
      minimaxFailureRate A F = 1 ∧
      ∀ μ : FiniteLaw ℝ (B → R), ∃ w ∈ F, failure A μ w = 1) ∧
    ((∃ w : W, ∀ f : B → R, ¬ ValidAssignmentIn A w f) →
      globalMinimaxFailureRate A = 1 ∧
      ∀ π : O → FiniteLaw ℝ (B → R), ∃ w : W, failure A (π (A.obs w)) w = 1) ∧
    (WorldwiseRepairable A →
      globalMinimaxFailureRate A = 1 - 1 / worstFiberFractionalHallCover A) := by
  classical
  have hfib_feas : ∀ F : Finset W, F.Nonempty → Worldwise A F →
      minimaxFailureRate A F = 1 - 1 / fractionalHallCover A F := by
    intro F hF hW
    have hne : F ≠ ∅ := hF.ne_empty
    have hall : ∀ w ∈ F, ∃ f : B → R, ValidAssignmentIn A w f := by
      intro w hw
      obtain ⟨f, hinj, hmem⟩ := hW w hw
      exact ⟨f, hinj, hmem⟩
    unfold minimaxFailureRate
    rw [ite_eq_right hne, ite_eq_left hall]
  have hfib_le_one : ∀ F : Finset W, minimaxFailureRate A F ≤ 1 := by
    intro F
    unfold minimaxFailureRate
    by_cases hE : F = ∅
    · rw [ite_eq_left hE]; norm_num
    · rw [ite_eq_right hE]
      by_cases hall : ∀ w ∈ F, ∃ f : B → R, ValidAssignmentIn A w f
      · rw [ite_eq_left hall]
        have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
        have hW : Worldwise A F := fun w hw => by
          obtain ⟨f, hinj, hmem⟩ := hall w hw
          exact ⟨f, hinj, hmem⟩
        have hchi1 : 1 ≤ fractionalHallCover A F := (hall_minimax A F hFne hW).1
        have hrec_pos : 0 ≤ 1 / fractionalHallCover A F := by positivity
        linarith
      · rw [ite_eq_right hall]
  have hfib_infeas : ∀ F : Finset W, (∃ w ∈ F, ∀ f : B → R, ¬ ValidAssignmentIn A w f) →
      minimaxFailureRate A F = 1 ∧
      ∀ μ : FiniteLaw ℝ (B → R), ∃ w ∈ F, failure A μ w = 1 := by
    rintro F ⟨w₀, hw₀, himp⟩
    have hne : F ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨w₀, hw₀⟩
    have hnot : ¬ ∀ w ∈ F, ∃ f : B → R, ValidAssignmentIn A w f := by
      intro hall
      obtain ⟨f, hf⟩ := hall w₀ hw₀
      exact himp f hf
    refine ⟨?_, ?_⟩
    · unfold minimaxFailureRate
      rw [ite_eq_right hne, ite_eq_right hnot]
    · intro μ
      refine ⟨w₀, hw₀, ?_⟩
      unfold failure eventProb
      have hterm : ∀ f : B → R,
          (if ¬ ValidAssignmentIn A w₀ f then μ.prob f else 0) = μ.prob f :=
        fun f => ite_eq_left (himp f)
      simp_rw [hterm]
      exact μ.sum_one
  have hglob_infeas : (∃ w : W, ∀ f : B → R, ¬ ValidAssignmentIn A w f) →
      globalMinimaxFailureRate A = 1 ∧
      ∀ π : O → FiniteLaw ℝ (B → R), ∃ w : W, failure A (π (A.obs w)) w = 1 := by
    rintro ⟨w₀, himp⟩
    have hreach_ne : (reachableObs A).Nonempty := reachableObs_nonempty A
    have ho₀ : A.obs w₀ ∈ reachableObs A := Finset.mem_image.mpr ⟨w₀, Finset.mem_univ w₀, rfl⟩
    have hw₀_fib : w₀ ∈ fiber A (A.obs w₀) := Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, rfl⟩
    have h1 : minimaxFailureRate A (fiber A (A.obs w₀)) = 1 :=
      (hfib_infeas (fiber A (A.obs w₀)) ⟨w₀, hw₀_fib, himp⟩).1
    refine ⟨?_, ?_⟩
    · unfold globalMinimaxFailureRate
      rw [dite_eq_left hreach_ne]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro o _
        exact hfib_le_one (fiber A o)
      · rw [← h1]
        exact Finset.le_sup' (f := fun o => minimaxFailureRate A (fiber A o)) ho₀
    · intro π
      obtain ⟨w, _, hfw⟩ := (hfib_infeas (fiber A (A.obs w₀)) ⟨w₀, hw₀_fib, himp⟩).2 (π (A.obs w₀))
      have hobs : A.obs w = A.obs w₀ := (Finset.mem_filter.mp ‹w ∈ fiber A (A.obs w₀)›).2
      exact ⟨w, by rw [hobs]; exact hfw⟩
  have hglob_worldwise : WorldwiseRepairable A →
      globalMinimaxFailureRate A = 1 - 1 / worstFiberFractionalHallCover A := by
    intro hW
    have hreach_ne : (reachableObs A).Nonempty := reachableObs_nonempty A
    have hfiber_ne : ∀ o ∈ reachableObs A, (fiber A o).Nonempty := by
      intro o ho
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ho
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
    obtain ⟨o_max, ho_max_mem, ho_max_eq⟩ :=
      Finset.exists_mem_eq_sup' hreach_ne (fun o => fractionalHallCover A (fiber A o))
    unfold globalMinimaxFailureRate
    rw [dite_eq_left hreach_ne]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro o ho
      rw [hfib_feas (fiber A o) (hfiber_ne o ho) (fun w _ => hW w)]
      have hpos_fib : 0 < fractionalHallCover A (fiber A o) :=
        lt_of_lt_of_le zero_lt_one (hall_minimax A (fiber A o) (hfiber_ne o ho) (fun w _ => hW w)).1
      have hle_sup : fractionalHallCover A (fiber A o) ≤ worstFiberFractionalHallCover A :=
        Finset.le_sup' (f := fun o' => fractionalHallCover A (fiber A o')) ho
      have hrec_le : 1 / worstFiberFractionalHallCover A ≤ 1 / fractionalHallCover A (fiber A o) :=
        one_div_le_one_div_of_le hpos_fib hle_sup
      linarith
    · have hmax_val : minimaxFailureRate A (fiber A o_max) =
          1 - 1 / worstFiberFractionalHallCover A := by
        rw [hfib_feas (fiber A o_max) (hfiber_ne o_max ho_max_mem) (fun w _ => hW w)]
        have hchi_eq : worstFiberFractionalHallCover A = fractionalHallCover A (fiber A o_max) :=
          ho_max_eq
        rw [hchi_eq]
      rw [← hmax_val]
      exact Finset.le_sup' (f := fun o => minimaxFailureRate A (fiber A o)) ho_max_mem
  exact ⟨hfib_feas, hfib_infeas, hglob_infeas, hglob_worldwise⟩

/-- **Global Multi-Fiber Minimax Lift with Exported Worst-Fiber LP & Adversarial Prior Certificates:**
across all reachable public archive fibers of a nonempty finite `WorldwiseRepairable` arena `A`:
1. `1 ≤ worstFiberFractionalHallCover A ≤ worstFiberHallCover A h`.
2. `globalMinimaxFailureRate A = 1 - 1 / worstFiberFractionalHallCover A`.
3. There exists a worst reachable archive fiber `o ∈ reachableObs A` attaining
   `fractionalHallCover A (fiber A o) = worstFiberFractionalHallCover A`, carrying BOTH an
   `IsLeast` LP certificate AND a policy-independent global adversarial prior `p : FiniteLaw ℝ W`
   supported on `fiber A o` whose expected failure under EVERY randomized policy `π` is at least
   `globalMinimaxFailureRate A`.
4. Every observation-indexed randomized policy incurs worst-case failure at least
   `globalMinimaxFailureRate A`, and there exists an optimal observation-indexed policy attaining
   each fiber's minimax failure simultaneously across every reachable observation. -/
theorem global_hall_minimax {W O B R : Type}
    [Fintype W] [Nonempty W] [Fintype B] [Fintype R]
    [DecidableEq O] [DecidableEq B] [DecidableEq R]
    (A : RepairArena W O B R) (h : WorldwiseRepairable A) :
    let chi := worstFiberFractionalHallCover A
    let t := 1 - 1 / chi
    1 ≤ chi ∧
    chi ≤ (worstFiberHallCover A h : ℝ) ∧
    globalMinimaxFailureRate A = t ∧
    (∃ o ∈ reachableObs A,
      fractionalHallCover A (fiber A o) = chi ∧
      IsLeast (CostSet A (fiber A o)) chi ∧
      ∃ p : FiniteLaw ℝ W,
        (∀ w : W, w ∉ fiber A o → p.prob w = 0) ∧
        (∀ f : B → R, eventProb p (fun w => ValidAssignmentIn A w f) ≤ 1 / chi) ∧
        (∀ π : O → FiniteLaw ℝ (B → R),
          t ≤ expectation p (fun w => failure A (π (A.obs w)) w))) ∧
    (∀ π : O → FiniteLaw ℝ (B → R),
      (∀ w : W, 0 ≤ failure A (π (A.obs w)) w) ∧
      ∃ w : W, t ≤ failure A (π (A.obs w)) w) ∧
    (∃ π : O → FiniteLaw ℝ (B → R), ∀ w : W,
      failure A (π (A.obs w)) w ≤ 1 - 1 / fractionalHallCover A (fiber A (A.obs w)) ∧
      failure A (π (A.obs w)) w ≤ t) := by
  classical
  dsimp only
  have hreach_ne : (reachableObs A).Nonempty := reachableObs_nonempty A
  have hfiber_ne : ∀ o ∈ reachableObs A, (fiber A o).Nonempty := by
    intro o ho
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ho
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩
  obtain ⟨o_max, ho_max_mem, ho_max_eq⟩ :=
    Finset.exists_mem_eq_sup' hreach_ne (fun o => fractionalHallCover A (fiber A o))
  have hchi_eq : worstFiberFractionalHallCover A = fractionalHallCover A (fiber A o_max) :=
    ho_max_eq
  obtain ⟨hchi_ge_one, _, hmax_least, hmax_lower, _, ⟨p_fib, hp_fib⟩⟩ :=
    hall_minimax A (fiber A o_max) (hfiber_ne o_max ho_max_mem) (fun w _ => h w)
  have hchi_le_int : worstFiberFractionalHallCover A ≤ (worstFiberHallCover A h : ℝ) := by
    unfold worstFiberFractionalHallCover
    rw [Finset.sup'_le_iff]
    intro o ho
    have hle1 := (hall_minimax A (fiber A o) (hfiber_ne o ho) (fun w _ => h w)).2.1
    have hle2 : hallCoverNumber A (fiber A o) (fun w _ => h w) ≤ worstFiberHallCover A h :=
      Finset.le_sup (f := fun o' => hallCoverNumber A (fiber A o') (fun w _ => h w)) ho
    exact hle1.trans (by exact_mod_cast hle2)
  have hglob_rate : globalMinimaxFailureRate A = 1 - 1 / worstFiberFractionalHallCover A :=
    (minimaxFailureRate_honesty A).2.2.2 h
  let pGlob : FiniteLaw ℝ W :=
    { prob := fun w => if hw : w ∈ fiber A o_max then p_fib.prob ⟨w, hw⟩ else 0
      nonneg := fun w => by
        by_cases hw : w ∈ fiber A o_max
        · rw [dite_eq_left hw]; exact p_fib.nonneg ⟨w, hw⟩
        · rw [dite_eq_right hw]
      sum_one := by
        have hsub : (∑ w : W, if hw : w ∈ fiber A o_max then p_fib.prob ⟨w, hw⟩ else 0) =
            ∑ w ∈ fiber A o_max, if hw : w ∈ fiber A o_max then p_fib.prob ⟨w, hw⟩ else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ (fiber A o_max))]
          intro w _ hw
          exact dite_eq_right hw
        rw [hsub, ← Finset.sum_attach (fiber A o_max)]
        have hattach : (∑ w ∈ (fiber A o_max).attach,
            if hw : w.val ∈ fiber A o_max then p_fib.prob ⟨w.val, hw⟩ else 0) =
            ∑ w : ↥(fiber A o_max), p_fib.prob w := by
          apply Finset.sum_congr rfl
          intro w _
          rw [dite_eq_left w.property]
        rw [hattach]
        exact p_fib.sum_one }
  have hpGlob_supp : ∀ w : W, w ∉ fiber A o_max → pGlob.prob w = 0 := fun w hw =>
    dite_eq_right hw
  have hpGlob_succ : ∀ f : B → R,
      eventProb pGlob (fun w => ValidAssignmentIn A w f) ≤ 1 / worstFiberFractionalHallCover A := by
    intro f
    have heq_ev : eventProb pGlob (fun w => ValidAssignmentIn A w f) =
        eventProb p_fib (fun w => ValidAssignmentIn A w.val f) := by
      unfold eventProb
      have hsub : (∑ w : W, if ValidAssignmentIn A w f then pGlob.prob w else 0) =
          ∑ w ∈ fiber A o_max, if ValidAssignmentIn A w f then pGlob.prob w else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (fiber A o_max))]
        intro w _ hw
        simp [hpGlob_supp w hw]
      rw [hsub, ← Finset.sum_attach (fiber A o_max)]
      apply Finset.sum_congr rfl
      intro w _
      change (if ValidAssignmentIn A w.val f then
        (if hw : w.val ∈ fiber A o_max then p_fib.prob ⟨w.val, hw⟩ else 0) else 0) =
        if ValidAssignmentIn A w.val f then p_fib.prob w else 0
      rw [dite_eq_left w.property]
    rw [heq_ev, hchi_eq]
    exact hp_fib f
  have hpGlob_exp : ∀ π : O → FiniteLaw ℝ (B → R),
      1 - 1 / worstFiberFractionalHallCover A ≤
        expectation pGlob (fun w => failure A (π (A.obs w)) w) := by
    intro π
    have hconst_obs :
        expectation pGlob (fun w => failure A (π (A.obs w)) w) =
        expectation pGlob (fun w => failure A (π o_max) w) := by
      unfold expectation
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ fiber A o_max
      · have hobs : A.obs w = o_max := (Finset.mem_filter.mp hw).2
        dsimp only
        rw [hobs]
      · simp [hpGlob_supp w hw]
    rw [hconst_obs]
    have hsub_exp :
        expectation pGlob (fun w => failure A (π o_max) w) =
        1 - expectation pGlob (fun w => eventProb (π o_max) (fun f => ValidAssignmentIn A w f)) := by
      rw [expectation_congr (fun w => failure_eq_one_sub_success A (π o_max) w),
        expectation_sub, expectation_const]
    rw [hsub_exp]
    have havg_le :
        expectation pGlob (fun w => eventProb (π o_max) (fun f => ValidAssignmentIn A w f)) ≤
        1 / worstFiberFractionalHallCover A := by
      unfold expectation
      calc
        ∑ w : W, pGlob.prob w * eventProb (π o_max) (fun f => ValidAssignmentIn A w f)
          = ∑ w : W, ∑ f : B → R,
              if ValidAssignmentIn A w f then pGlob.prob w * (π o_max).prob f else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            unfold eventProb
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hv : ValidAssignmentIn A w f <;> simp [hv]
        _ = ∑ f : B → R, ∑ w : W,
              if ValidAssignmentIn A w f then pGlob.prob w * (π o_max).prob f else 0 :=
            Finset.sum_comm
        _ = ∑ f : B → R, eventProb pGlob (fun w => ValidAssignmentIn A w f) * (π o_max).prob f := by
            apply Finset.sum_congr rfl
            intro f _
            unfold eventProb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            by_cases hv : ValidAssignmentIn A w f <;> simp [hv]
        _ ≤ ∑ f : B → R, (1 / worstFiberFractionalHallCover A) * (π o_max).prob f := by
            apply Finset.sum_le_sum
            intro f _
            exact mul_le_mul_of_nonneg_right (hpGlob_succ f) ((π o_max).nonneg f)
        _ = 1 / worstFiberFractionalHallCover A := by
            rw [← Finset.mul_sum, (π o_max).sum_one, mul_one]
    linarith
  have hglobal_cert : ∃ o ∈ reachableObs A,
      fractionalHallCover A (fiber A o) = worstFiberFractionalHallCover A ∧
      IsLeast (CostSet A (fiber A o)) (worstFiberFractionalHallCover A) ∧
      ∃ p : FiniteLaw ℝ W,
        (∀ w : W, w ∉ fiber A o → p.prob w = 0) ∧
        (∀ f : B → R, eventProb p (fun w => ValidAssignmentIn A w f) ≤
          1 / worstFiberFractionalHallCover A) ∧
        (∀ π : O → FiniteLaw ℝ (B → R),
          1 - 1 / worstFiberFractionalHallCover A ≤
            expectation p (fun w => failure A (π (A.obs w)) w)) :=
    ⟨o_max, ho_max_mem, hchi_eq.symm, hchi_eq ▸ hmax_least,
      ⟨pGlob, hpGlob_supp, hpGlob_succ, hpGlob_exp⟩⟩
  have hglobal_lower : ∀ π : O → FiniteLaw ℝ (B → R),
      (∀ w : W, 0 ≤ failure A (π (A.obs w)) w) ∧
      ∃ w : W, 1 - 1 / worstFiberFractionalHallCover A ≤ failure A (π (A.obs w)) w := by
    intro π
    refine ⟨fun w => eventProb_nonneg (π (A.obs w)) _, ?_⟩
    obtain ⟨_, w, hw_fib, hfail⟩ := hmax_lower (π o_max)
    have hobs : A.obs w = o_max := (Finset.mem_filter.mp hw_fib).2
    refine ⟨w, ?_⟩
    rw [hchi_eq, hobs]
    exact hfail
  have hglobal_upper : ∃ π : O → FiniteLaw ℝ (B → R), ∀ w : W,
      failure A (π (A.obs w)) w ≤ 1 - 1 / fractionalHallCover A (fiber A (A.obs w)) ∧
      failure A (π (A.obs w)) w ≤ 1 - 1 / worstFiberFractionalHallCover A := by
    have hopt : ∀ o : ↥(reachableObs A), ∃ μ : FiniteLaw ℝ (B → R),
        ∀ w ∈ fiber A o.val, failure A μ w ≤ 1 - 1 / fractionalHallCover A (fiber A o.val) :=
      fun o => (hall_minimax A (fiber A o.val) (hfiber_ne o.val o.property) (fun w _ => h w)).2.2.2.2.1
    choose opt hopt_le using hopt
    let μ₀ : FiniteLaw ℝ (B → R) := opt ⟨o_max, ho_max_mem⟩
    let π : O → FiniteLaw ℝ (B → R) := fun o =>
      if ho : o ∈ reachableObs A then opt ⟨o, ho⟩ else μ₀
    refine ⟨π, fun w => ?_⟩
    have ho : A.obs w ∈ reachableObs A := Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
    have hwf : w ∈ fiber A (A.obs w) := Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
    have h1 : failure A (π (A.obs w)) w ≤ 1 - 1 / fractionalHallCover A (fiber A (A.obs w)) := by
      have hπ : π (A.obs w) = opt ⟨A.obs w, ho⟩ := dite_eq_left ho
      rw [hπ]
      exact hopt_le ⟨A.obs w, ho⟩ w hwf
    have hpos_fib : 0 < fractionalHallCover A (fiber A (A.obs w)) :=
      lt_of_lt_of_le zero_lt_one
        (hall_minimax A (fiber A (A.obs w)) (hfiber_ne (A.obs w) ho) (fun w' _ => h w')).1
    have hle_sup : fractionalHallCover A (fiber A (A.obs w)) ≤ worstFiberFractionalHallCover A :=
      Finset.le_sup' (f := fun o' => fractionalHallCover A (fiber A o')) ho
    have hrec_le : 1 / worstFiberFractionalHallCover A ≤
        1 / fractionalHallCover A (fiber A (A.obs w)) :=
      one_div_le_one_div_of_le hpos_fib hle_sup
    exact ⟨h1, by linarith⟩
  exact ⟨hchi_eq ▸ hchi_ge_one, hchi_le_int, hglob_rate, hglobal_cert, hglobal_lower, hglobal_upper⟩

/-! ## Section 4: Exact Characterization of the Subset-Eligibility Family `A(m, k)` -/

/-- Candidate worlds of `subsetArena m k`: all `k`-element subsets of `Fin m`. -/
abbrev World (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

/-- Single-bearer subset-eligibility repair arena `A(m, k)`: one public archive `()`, one named
bearer `()`, `m` slots `Fin m`, and candidate worlds ranging over all `k`-element subsets of
`Fin m`. -/
def subsetArena (m k : ℕ) : RepairArena (World m k) Unit Unit (Fin m) where
  obs _ := ()
  eligible w _ := w.val

/-- Every candidate world of `subsetArena m k` is individually Hall-feasible whenever `1 ≤ k`. -/
theorem subsetWorldwise (m k : ℕ) (hk : 1 ≤ k) :
    Worldwise (subsetArena m k) Finset.univ := by
  intro w _
  have hne : w.val.Nonempty := Finset.card_pos.mp (by rw [w.property]; omega)
  obtain ⟨r, hr⟩ := hne
  exact ⟨fun _ => r, Function.injective_of_subsingleton _, fun _ => hr⟩

/-- Uniform randomized slot-assignment policy on `Unit → Fin m`, assigning mass `1 / m` to each
of the `m` slots. -/
def uniformSubsetPolicy (m : ℕ) (hm : 0 < m) : FiniteLaw ℝ (Unit → Fin m) where
  prob _ := (1 : ℝ) / m
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_unit,
      Fintype.card_fin, pow_one, nsmul_eq_mul]
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hmR]

private theorem card_world_eq (m k : ℕ) : Fintype.card (World m k) = m.choose k := by
  have heq : World m k ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard k) :=
    { toFun := fun w => ⟨w.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, w.property⟩⟩
      invFun := fun s => ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Uniform adversarial world prior on `World m k`, assigning equal mass `1 / m.choose k` to
every `k`-element subset of `Fin m`. -/
def uniformWorldPrior (m k : ℕ) (hkm : k ≤ m) : FiniteLaw ℝ (World m k) where
  prob _ := (1 : ℝ) / (m.choose k : ℝ)
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, card_world_eq, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
    field_simp [hpos.ne']

private theorem validAssignmentIn_subsetArena_iff (m k : ℕ) (w : World m k) (f : Unit → Fin m) :
    ValidAssignmentIn (subsetArena m k) w f ↔ f () ∈ w.val := by
  unfold ValidAssignmentIn subsetArena
  constructor
  · intro hv
    exact hv.2 ()
  · intro hm
    exact ⟨Function.injective_of_subsingleton f, fun _ => hm⟩

/-- **Exact Characterization of the Subset-Eligibility Family `A(m, k)` (`1 ≤ k ≤ m`):**
1. `Fintype.card (World m k) = m.choose k`.
2. `hallCoverNumber (subsetArena m k) Finset.univ h = m - k + 1`.
3. `fractionalHallCover (subsetArena m k) Finset.univ = (m : ℝ) / k`.
4. `worstFiberDeficiency (subsetArena m k) = if k < m then 1 else 0`.
5. `uniformSubsetPolicy m hm` attains exact failure probability `1 - (k : ℝ) / m` in every world.
6. `uniformWorldPrior m k hkm` gives exact success probability `(k : ℝ) / m` for every
   deterministic assignment `f : Unit → Fin m`.
7. Every randomized assignment law `μ : FiniteLaw ℝ (Unit → Fin m)` fails with probability at
   least `1 - (k : ℝ) / m` in some world `w : World m k`. -/
theorem subsetArena_exact_characterization (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    let A := subsetArena m k
    let h := subsetWorldwise m k hk
    let hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkm)
    Fintype.card (World m k) = m.choose k ∧
    hallCoverNumber A Finset.univ h = m - k + 1 ∧
    fractionalHallCover A Finset.univ = (m : ℝ) / k ∧
    worstFiberDeficiency A = (if k < m then 1 else 0) ∧
    (∀ w : World m k, failure A (uniformSubsetPolicy m hm) w = 1 - (k : ℝ) / m) ∧
    (∀ f : Unit → Fin m,
      eventProb (uniformWorldPrior m k hkm) (fun w => ValidAssignmentIn A w f) = (k : ℝ) / m) ∧
    (∀ μ : FiniteLaw ℝ (Unit → Fin m), ∃ w : World m k, 1 - (k : ℝ) / m ≤ failure A μ w) := by
  classical
  dsimp only
  have hm : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (hk.trans hkm)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcardW : Fintype.card (World m k) = m.choose k := card_world_eq m k
  have hWne : (Finset.univ : Finset (World m k)).Nonempty := by
    have hpos : 0 < Fintype.card (World m k) := by
      rw [hcardW]
      exact Nat.choose_pos hkm
    exact Fintype.card_pos_iff.mp hpos |> fun ⟨w⟩ => ⟨w, Finset.mem_univ w⟩
  have : Nonempty (World m k) :=
    Fintype.card_pos_iff.mp (by rw [hcardW]; exact Nat.choose_pos hkm)
  -- 1. Integral Hall cover number = m - k + 1.
  have hcover_le : hallCoverNumber (subsetArena m k) Finset.univ (subsetWorldwise m k hk) ≤
      m - k + 1 := by
    rw [(hallCoverNumber_le_iff _ _ _ _).1]
    have hle_m : m - k + 1 ≤ (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, _, hTcard⟩ := Finset.exists_subset_card_eq hle_m
    let C : Finset (Unit ↪ Fin m) :=
      T.image (fun r => ⟨fun _ => r, Function.injective_of_subsingleton _⟩)
    refine ⟨C, Finset.card_image_le.trans_eq hTcard, ?_⟩
    intro w _
    have hndisj : ¬ Disjoint w.val T := by
      intro hdisj
      have hcard_union : (w.val ∪ T).card = m + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, w.property, hTcard]
        omega
      have hle_univ : (w.val ∪ T).card ≤ m :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      omega
    obtain ⟨r, hrw, hrT⟩ := Finset.not_disjoint_iff.mp hndisj
    refine ⟨⟨fun _ => r, Function.injective_of_subsingleton _⟩,
      Finset.mem_image.mpr ⟨r, hrT, rfl⟩, fun _ => hrw⟩
  have hcover_ge : m - k + 1 ≤
      hallCoverNumber (subsetArena m k) Finset.univ (subsetWorldwise m k hk) := by
    by_contra hlt
    have hle_sub : hallCoverNumber (subsetArena m k) Finset.univ (subsetWorldwise m k hk) ≤ m - k := by
      omega
    obtain ⟨C, hCcard, hCcov⟩ := (hallCoverNumber_le_iff _ _ _ _).1.mp hle_sub
    let T : Finset (Fin m) := C.image (fun e => e ())
    have hTle : T.card ≤ m - k := Finset.card_image_le.trans hCcard
    have hcompl_ge : k ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcompl_ge
    let w : World m k := ⟨s, hs_card⟩
    obtain ⟨e, heC, hsafe⟩ := hCcov w (Finset.mem_univ w)
    have h1 : e () ∈ T := Finset.mem_image.mpr ⟨e, heC, rfl⟩
    have h2 : e () ∉ T := (Finset.mem_sdiff.mp (hs_sub (hsafe ()))).2
    exact h2 h1
  have hcover_eq : hallCoverNumber (subsetArena m k) Finset.univ (subsetWorldwise m k hk) =
      m - k + 1 := le_antisymm hcover_le hcover_ge
  -- 2. Uniform randomized policy failure = 1 - k / m in every world.
  have hunif_pol : ∀ w : World m k,
      failure (subsetArena m k) (uniformSubsetPolicy m hm) w = 1 - (k : ℝ) / m := by
    intro w
    rw [failure_eq_one_sub_success]
    have hsucc : eventProb (uniformSubsetPolicy m hm)
        (fun f => ValidAssignmentIn (subsetArena m k) w f) = (k : ℝ) / m := by
      unfold eventProb uniformSubsetPolicy
      dsimp only
      let eFun : (Unit → Fin m) ≃ Fin m := Equiv.funUnique Unit (Fin m)
      rw [← Equiv.sum_comp eFun.symm]
      have hterm : ∀ r : Fin m,
          (if ValidAssignmentIn (subsetArena m k) w (eFun.symm r) then (1 : ℝ) / m else 0) =
          if r ∈ w.val then (1 : ℝ) / m else 0 := by
        intro r
        have hiff : ValidAssignmentIn (subsetArena m k) w (eFun.symm r) ↔ r ∈ w.val := by
          rw [validAssignmentIn_subsetArena_iff]
          rfl
        by_cases hr : r ∈ w.val
        · simp [hiff.mpr hr, hr]
        · simp [mt hiff.mp hr, hr]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, w.property,
        nsmul_eq_mul]
      ring
    rw [hsucc]
  -- 3. Uniform adversarial world prior success = k / m on every assignment.
  have hunif_prior : ∀ f : Unit → Fin m,
      eventProb (uniformWorldPrior m k hkm)
        (fun w => ValidAssignmentIn (subsetArena m k) w f) = (k : ℝ) / m := by
    intro f
    let r : Fin m := f ()
    unfold eventProb uniformWorldPrior
    dsimp only
    have hfilt : (Finset.univ.filter fun w : World m k => ValidAssignmentIn (subsetArena m k) w f).card =
        (m - 1).choose (k - 1) := by
      let S : Finset (World m k) :=
        Finset.univ.filter fun w : World m k => ValidAssignmentIn (subsetArena m k) w f
      let T : Finset (Finset (Fin m)) := (Finset.univ.erase r).powersetCard (k - 1)
      have heq : ↥S ≃ ↥T :=
        { toFun := fun w =>
            ⟨w.val.val.erase r, by
              have hr : r ∈ w.val.val :=
                (validAssignmentIn_subsetArena_iff m k w.val f).mp (Finset.mem_filter.mp w.property).2
              refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
              · intro x hx
                exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
              · rw [Finset.card_erase_of_mem hr, w.val.property]⟩
          invFun := fun t =>
            ⟨⟨insert r t.val, by
              have ht := Finset.mem_powersetCard.mp t.property
              have hr_not : r ∉ t.val := fun hr =>
                (Finset.mem_erase.mp (ht.1 hr)).1 rfl
              rw [Finset.card_insert_of_notMem hr_not, ht.2]
              omega⟩, by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [validAssignmentIn_subsetArena_iff]
              exact Finset.mem_insert_self r t.val⟩
          left_inv := fun w => by
            apply Subtype.ext
            apply Subtype.ext
            have hr : r ∈ w.val.val :=
              (validAssignmentIn_subsetArena_iff m k w.val f).mp (Finset.mem_filter.mp w.property).2
            exact Finset.insert_erase hr
          right_inv := fun t => by
            apply Subtype.ext
            have ht := Finset.mem_powersetCard.mp t.property
            have hr_not : r ∉ t.val := fun hr =>
              (Finset.mem_erase.mp (ht.1 hr)).1 rfl
            exact Finset.erase_insert hr_not }
      have hcardS : S.card = T.card := by
        simpa [Fintype.card_coe] using Fintype.card_congr heq
      rw [hcardS]
      simp only [T, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, hfilt, nsmul_eq_mul]
    have hchoose_id : m * (m - 1).choose (k - 1) = m.choose k * k := by
      have hnat := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      have hm1 : m - 1 + 1 = m := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hm1, hk1] at hnat
      exact hnat
    have hchoose_pos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
    have hcast : (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) = (m.choose k : ℝ) * (k : ℝ) := by
      exact_mod_cast hchoose_id
    field_simp [hchoose_pos.ne', hmR.ne']
    linarith
  -- 4. Fractional Hall cover = m / k (exact primal + uniform prior dual).
  have hfrac_least : IsLeast (CostSet (subsetArena m k) Finset.univ) ((m : ℝ) / k) := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun _ => (1 : ℝ) / k, fun _ => by positivity, ?_, ?_⟩
      · intro w _
        let eFun : (Unit → Fin m) ≃ Fin m := Equiv.funUnique Unit (Fin m)
        rw [← Equiv.sum_comp eFun.symm]
        have hterm : ∀ r : Fin m,
            (if ValidAssignmentIn (subsetArena m k) w (eFun.symm r) then (1 : ℝ) / k else 0) =
            if r ∈ w.val then (1 : ℝ) / k else 0 := by
          intro r
          have hiff : ValidAssignmentIn (subsetArena m k) w (eFun.symm r) ↔ r ∈ w.val := by
            rw [validAssignmentIn_subsetArena_iff]
            rfl
          by_cases hr : r ∈ w.val
          · simp [hiff.mpr hr, hr]
          · simp [mt hiff.mp hr, hr]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, w.property,
          nsmul_eq_mul]
        have h1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp [hkR.ne']
        linarith
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_unit,
          Fintype.card_fin, pow_one, nsmul_eq_mul]
        ring
    · rintro c ⟨a, ha0, hacov, rfl⟩
      let p := uniformWorldPrior m k hkm
      have h1 : (1 : ℝ) ≤ ((k : ℝ) / m) * ∑ f : Unit → Fin m, a f := by
        calc
          (1 : ℝ) = ∑ w : World m k, p.prob w * 1 := by simp [p.sum_one]
          _ ≤ ∑ w : World m k, p.prob w *
              (∑ f : Unit → Fin m, if ValidAssignmentIn (subsetArena m k) w f then a f else 0) := by
            apply Finset.sum_le_sum
            intro w _
            exact mul_le_mul_of_nonneg_left (hacov w (Finset.mem_univ w)) (p.nonneg w)
          _ = ∑ w : World m k, ∑ f : Unit → Fin m,
              if ValidAssignmentIn (subsetArena m k) w f then p.prob w * a f else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hv : ValidAssignmentIn (subsetArena m k) w f <;> simp [hv]
          _ = ∑ f : Unit → Fin m, ∑ w : World m k,
              if ValidAssignmentIn (subsetArena m k) w f then p.prob w * a f else 0 :=
            Finset.sum_comm
          _ = ∑ f : Unit → Fin m,
              eventProb p (fun w => ValidAssignmentIn (subsetArena m k) w f) * a f := by
            apply Finset.sum_congr rfl
            intro f _
            unfold eventProb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            by_cases hv : ValidAssignmentIn (subsetArena m k) w f <;> simp [hv]
          _ = ∑ f : Unit → Fin m, ((k : ℝ) / m) * a f := by
            apply Finset.sum_congr rfl
            intro f _
            rw [hunif_prior f]
          _ = ((k : ℝ) / m) * ∑ f : Unit → Fin m, a f := by rw [← Finset.mul_sum]
      have hkm_pos : (0 : ℝ) < (k : ℝ) / m := div_pos hkR hmR
      have hdiv : (1 : ℝ) / ((k : ℝ) / m) ≤ ∑ f : Unit → Fin m, a f :=
        (div_le_iff₀' hkm_pos).mpr h1
      simpa [one_div_div] using hdiv
  have hfrac_eq : fractionalHallCover (subsetArena m k) Finset.univ = (m : ℝ) / k :=
    hfrac_least.csInf_eq
  -- 5. Minimax lower bound for every randomized policy via uniform world prior.
  have hrand_lower : ∀ μ : FiniteLaw ℝ (Unit → Fin m),
      ∃ w : World m k, 1 - (k : ℝ) / m ≤ failure (subsetArena m k) μ w := by
    intro μ
    let p := uniformWorldPrior m k hkm
    by_contra hlt
    push Not at hlt
    have hsucc_gt : ∀ w : World m k,
        (k : ℝ) / m < eventProb μ (fun f => ValidAssignmentIn (subsetArena m k) w f) := by
      intro w
      have hfw := hlt w
      rw [failure_eq_one_sub_success] at hfw
      linarith
    obtain ⟨w₁, hw₁_pos⟩ := p.exists_pos
    have havg_gt : (k : ℝ) / m <
        ∑ w : World m k, p.prob w *
          eventProb μ (fun f => ValidAssignmentIn (subsetArena m k) w f) := by
      calc
        (k : ℝ) / m = ∑ w : World m k, p.prob w * ((k : ℝ) / m) := by
          rw [← Finset.sum_mul, p.sum_one, one_mul]
        _ < ∑ w : World m k, p.prob w *
            eventProb μ (fun f => ValidAssignmentIn (subsetArena m k) w f) := by
          apply Finset.sum_lt_sum
          · intro w _
            exact mul_le_mul_of_nonneg_left (hsucc_gt w).le (p.nonneg w)
          · exact ⟨w₁, Finset.mem_univ w₁, mul_lt_mul_of_pos_left (hsucc_gt w₁) hw₁_pos⟩
    have havg_eq : ∑ w : World m k, p.prob w *
        eventProb μ (fun f => ValidAssignmentIn (subsetArena m k) w f) = (k : ℝ) / m := by
      calc
        ∑ w : World m k, p.prob w *
            eventProb μ (fun f => ValidAssignmentIn (subsetArena m k) w f)
          = ∑ w : World m k, ∑ f : Unit → Fin m,
              if ValidAssignmentIn (subsetArena m k) w f then p.prob w * μ.prob f else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            unfold eventProb
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro f _
            by_cases hv : ValidAssignmentIn (subsetArena m k) w f <;> simp [hv]
        _ = ∑ f : Unit → Fin m, ∑ w : World m k,
              if ValidAssignmentIn (subsetArena m k) w f then p.prob w * μ.prob f else 0 :=
            Finset.sum_comm
        _ = ∑ f : Unit → Fin m,
              eventProb p (fun w => ValidAssignmentIn (subsetArena m k) w f) * μ.prob f := by
            apply Finset.sum_congr rfl
            intro f _
            unfold eventProb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro w _
            by_cases hv : ValidAssignmentIn (subsetArena m k) w f <;> simp [hv]
        _ = ∑ f : Unit → Fin m, ((k : ℝ) / m) * μ.prob f := by
            apply Finset.sum_congr rfl
            intro f _
            rw [hunif_prior f]
        _ = (k : ℝ) / m := by rw [← Finset.mul_sum, μ.sum_one, mul_one]
    linarith
  -- 6. Worst-fiber deficiency = if k < m then 1 else 0.
  have hdef_eq : worstFiberDeficiency (subsetArena m k) = if k < m then 1 else 0 := by
    have hreach : reachableObs (subsetArena m k) = {()} := by
      ext o
      cases o
      unfold reachableObs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      obtain ⟨w, _⟩ := hWne
      exact ⟨w, trivial⟩
    unfold worstFiberDeficiency
    rw [hreach, Finset.sup_singleton]
    unfold fiberDeficiency
    by_cases hlt : k < m
    · rw [ite_eq_left hlt]
      have hle1 : hallDeficiency (commonEligible (subsetArena m k) ()) ≤ 1 := by
        rw [hallDeficiency_le_iff]
        intro S
        unfold subsetDeficiency
        have hScard : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq Fintype.card_unit
        omega
      have hemp : commonEligible (subsetArena m k) () () = ∅ := by
        ext r
        unfold commonEligible
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_forall]
        have hcard_erase : k ≤ (Finset.univ.erase r).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard_erase
        refine ⟨⟨s, hs_card⟩, trivial, fun hr => (Finset.mem_erase.mp (hs_sub hr)).1 rfl⟩
      have hge1 : 1 ≤ hallDeficiency (commonEligible (subsetArena m k) ()) := by
        have h1 := subsetDeficiency_le_hallDeficiency (commonEligible (subsetArena m k) ()) {()}
        have hval : subsetDeficiency (commonEligible (subsetArena m k) ()) {()} = 1 := by
          unfold subsetDeficiency
          rw [Finset.singleton_biUnion, hemp, Finset.card_singleton, Finset.card_empty]
        rw [hval] at h1
        exact h1
      exact le_antisymm hle1 hge1
    · rw [ite_eq_right hlt]
      have hkeq : k = m := by omega
      rw [hallDeficiency_eq_zero_iff_feasible]
      refine ⟨fun _ => ⟨0, hm⟩, Function.injective_of_subsingleton _, fun _ => ?_⟩
      unfold commonEligible
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro w _
      have hw_univ : w.val = Finset.univ := Finset.eq_univ_of_card w.val (by
        rw [w.property, Fintype.card_fin, hkeq])
      change (⟨0, hm⟩ : Fin m) ∈ w.val
      rw [hw_univ]
      exact Finset.mem_univ _
  exact ⟨hcardW, hcover_eq, hfrac_eq, hdef_eq, hunif_pol, hunif_prior, hrand_lower⟩

/-! ## Section 5: Exponential Worldview-vs-Justice Separation and Three-World Bridge -/

private theorem two_pow_lt_choose_succ (k : ℕ) (hk : 3 ≤ k) :
    2 ^ k < (2 * k).choose (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (2 * (k + 1)).choose ((k + 1) + 1) =
        (2 * k + 1).choose (k + 1) + (2 * k + 1).choose (k + 2) := by
      simpa [Nat.mul_add, Nat.add_assoc] using Nat.choose_succ_succ (2 * k + 1) (k + 1)
    have h2 : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
      Nat.choose_succ_succ (2 * k) k
    have h3 : (2 * k + 1).choose (k + 2) = (2 * k).choose (k + 1) + (2 * k).choose (k + 2) :=
      Nat.choose_succ_succ (2 * k) (k + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- **Exponential Worldview-vs-Justice Separation (`A(2 * k, k + 1)`, `2 ≤ k`):**
on the single-bearer family `A := subsetArena (2 * k) (k + 1)`:
1. Worldview cardinality is `(2 * k).choose (k + 1)`.
2. Identifying the actual worldview takes `2` binary bits at `k = 2` and strictly more than `k`
   bits (at least `k + 1` bits, since `2 ^ k < (2 * k).choose (k + 1)`) for every `k ≥ 3`.
3. Exact worldview identification depth: an injective `d`-bit encoding (or adaptive tree) exists
   iff `Nat.clog 2 ((2 * k).choose (k + 1)) ≤ d`, attained by an explicit adaptive tree of depth
   `Nat.clog 2 ((2 * k).choose (k + 1))`.
4. Guaranteed named-bearer repair has `hallCoverNumber = k` and exact query depth `Nat.clog 2 k`
   (exponential `log log |W|` vs. `log |W|` separation), realized by an adaptive binary decision
   tree of depth `Nat.clog 2 k`.
5. Quantitative largest-fiber ambiguity: for EVERY adaptive binary query tree `t` of depth
   `d ≤ Nat.clog 2 k`, there exists a transcript fiber holding at least
   `((2 * k).choose (k + 1) + 2 ^ d - 1) / 2 ^ d` indistinguishable worlds, and for `k ≥ 3`
   strictly more than `2 ^ k / (2 * k)` worlds (in both `ℕ` and `ℝ`), while every `Nat.clog 2 k`-bit
   query leaves distinct candidate worlds unreadable from the refined archive
   (`no_readout_of_fiber_split`); individual non-maximal transcript fibers may still narrow further.
6. At zero queries, `worstFiberDeficiency A = 1`: deterministic repair fails with `0` spares and
   succeeds with `s` universally cleared common spares iff `1 ≤ s` (in particular, `1` common
   spare suffices at zero queries).
7. Strict integrality gap: `fractionalHallCover = (2 * k : ℝ) / (k + 1) < k`, with exact minimax
   randomized failure `((k : ℝ) - 1) / (2 * k)` attained uniformly by `uniformSubsetPolicy` and
   forced on every randomized assignment law. -/
theorem exponential_worldview_vs_justice_separation (k : ℕ) (hk : 2 ≤ k) :
    let A := subsetArena (2 * k) (k + 1)
    let h := subsetWorldwise (2 * k) (k + 1) (by omega)
    let hm : 0 < 2 * k := by omega
    Fintype.card (World (2 * k) (k + 1)) = (2 * k).choose (k + 1) ∧
    ((k = 2 → Nat.clog 2 (Fintype.card (World (2 * k) (k + 1))) = 2) ∧
     (3 ≤ k → 2 ^ k < (2 * k).choose (k + 1) ∧
       k + 1 ≤ Nat.clog 2 (Fintype.card (World (2 * k) (k + 1))))) ∧
    ((∀ d : ℕ, (∃ id : World (2 * k) (k + 1) → Fin d → Bool, Function.Injective id) ↔
        Nat.clog 2 ((2 * k).choose (k + 1)) ≤ d) ∧
     (∃ t : Questions (World (2 * k) (k + 1)) (Nat.clog 2 ((2 * k).choose (k + 1))),
        Function.Injective t.run)) ∧
    hallCoverNumber A Finset.univ h = k ∧
    (∀ d : ℕ, GlobalDepth A d ↔ Nat.clog 2 k ≤ d) ∧
    (∃ t : Questions (↥(Finset.univ : Finset (World (2 * k) (k + 1)))) (Nat.clog 2 k),
      PublicRepairPolicyExists ((onSet A Finset.univ).refineObs t.run)) ∧
    (∀ (d : ℕ), d ≤ Nat.clog 2 k → ∀ t : Questions (World (2 * k) (k + 1)) d,
      ∃ tr : Fin d → Bool,
        ((2 * k).choose (k + 1) + 2 ^ d - 1) / 2 ^ d ≤
          (Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card ∧
        (3 ≤ k →
          2 ^ k / (2 * k) <
            (Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card ∧
          (2 : ℝ) ^ k / (2 * k : ℝ) <
            ((Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card : ℝ))) ∧
    (∀ q : World (2 * k) (k + 1) → Fin (Nat.clog 2 k) → Bool,
      ∃ w₁ w₂ : World (2 * k) (k + 1), w₁ ≠ w₂ ∧
        (A.refineObs q).obs w₁ = (A.refineObs q).obs w₂ ∧
        ¬ ∃ read : Unit × (Fin (Nat.clog 2 k) → Bool) → Prop,
          ∀ w : World (2 * k) (k + 1), read ((A.refineObs q).obs w) ↔ w = w₁) ∧
    (worstFiberDeficiency A = 1 ∧
      ¬ PublicRepairPolicyExists A ∧
      PublicRepairPolicyExists (A.withCommonSpares 1) ∧
      (∀ s : ℕ, PublicRepairPolicyExists (A.withCommonSpares s) ↔ 1 ≤ s)) ∧
    (fractionalHallCover A Finset.univ = (2 * k : ℝ) / ((k : ℝ) + 1) ∧
      fractionalHallCover A Finset.univ < (hallCoverNumber A Finset.univ h : ℝ) ∧
      1 - 1 / fractionalHallCover A Finset.univ = ((k : ℝ) - 1) / (2 * k) ∧
      (∀ w : World (2 * k) (k + 1),
        failure A (uniformSubsetPolicy (2 * k) hm) w = ((k : ℝ) - 1) / (2 * k)) ∧
      (∀ μ : FiniteLaw ℝ (Unit → Fin (2 * k)),
        ∃ w : World (2 * k) (k + 1), ((k : ℝ) - 1) / (2 * k) ≤ failure A μ w)) := by
  dsimp only
  have hk1 : 1 ≤ k + 1 := by omega
  have hkm : k + 1 ≤ 2 * k := by omega
  have hlt_km : k + 1 < 2 * k := by omega
  obtain ⟨hcardW, hcov_raw, hfrac_raw, hdef_raw, hunif_raw, _, hlower_raw⟩ :=
    subsetArena_exact_characterization (2 * k) (k + 1) hk1 hkm
  have hWpos : 0 < Fintype.card (World (2 * k) (k + 1)) := by
    rw [hcardW]
    exact Nat.choose_pos hkm
  have : Nonempty (World (2 * k) (k + 1)) := Fintype.card_pos_iff.mp hWpos
  have hWne : (Finset.univ : Finset (World (2 * k) (k + 1))).Nonempty := Finset.univ_nonempty
  have hcov : hallCoverNumber (subsetArena (2 * k) (k + 1)) Finset.univ
      (subsetWorldwise (2 * k) (k + 1) hk1) = k := by
    rw [hcov_raw]
    omega
  have hdef : worstFiberDeficiency (subsetArena (2 * k) (k + 1)) = 1 := by
    rw [hdef_raw, ite_eq_left hlt_km]
  have hid_bounds :
      (k = 2 → Nat.clog 2 (Fintype.card (World (2 * k) (k + 1))) = 2) ∧
      (3 ≤ k → 2 ^ k < (2 * k).choose (k + 1) ∧
        k + 1 ≤ Nat.clog 2 (Fintype.card (World (2 * k) (k + 1)))) := by
    refine ⟨?_, ?_⟩
    · intro hk2
      subst hk2
      rw [hcardW]
      decide
    · intro hk3
      have hpow := two_pow_lt_choose_succ k hk3
      refine ⟨hpow, ?_⟩
      rw [hcardW]
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr hpow
  have hinj_depth :
      (∀ d : ℕ, (∃ id : World (2 * k) (k + 1) → Fin d → Bool, Function.Injective id) ↔
        Nat.clog 2 ((2 * k).choose (k + 1)) ≤ d) ∧
      (∃ t : Questions (World (2 * k) (k + 1)) (Nat.clog 2 ((2 * k).choose (k + 1))),
        Function.Injective t.run) := by
    refine ⟨fun d => ?_, ?_⟩
    · simpa [hcardW] using (finite_identification_depth_iff (X := World (2 * k) (k + 1)) d).1
    · have hiff := (finite_identification_depth_iff (X := World (2 * k) (k + 1))
        (Nat.clog 2 ((2 * k).choose (k + 1)))).2
      rw [hcardW] at hiff
      exact hiff.mpr le_rfl
  have hworst_cov :
      worstFiberHallCover (subsetArena (2 * k) (k + 1))
        (fun w => subsetWorldwise (2 * k) (k + 1) hk1 w (Finset.mem_univ w)) = k := by
    have hreach : reachableObs (subsetArena (2 * k) (k + 1)) = {()} := by
      ext o
      cases o
      unfold reachableObs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      obtain ⟨w⟩ := ‹Nonempty (World (2 * k) (k + 1))›
      exact ⟨w, trivial⟩
    have hfib : fiber (subsetArena (2 * k) (k + 1)) () = Finset.univ := by
      ext w
      simp [fiber, subsetArena]
    unfold worstFiberHallCover
    rw [hreach, Finset.sup_singleton]
    exact (hallCoverNumber_congr (subsetArena (2 * k) (k + 1)) hfib _ _).trans hcov
  have hglobal_d : ∀ d : ℕ, GlobalDepth (subsetArena (2 * k) (k + 1)) d ↔ Nat.clog 2 k ≤ d := by
    intro d
    rw [(global_depth_iff (subsetArena (2 * k) (k + 1))
      (fun w => subsetWorldwise (2 * k) (k + 1) hk1 w (Finset.mem_univ w)) d).2.1, hworst_cov]
  have htree : ∃ t : Questions (↥(Finset.univ : Finset (World (2 * k) (k + 1)))) (Nat.clog 2 k),
      PublicRepairPolicyExists ((onSet (subsetArena (2 * k) (k + 1)) Finset.univ).refineObs t.run) := by
    rw [(tree_depth_iff (subsetArena (2 * k) (k + 1)) Finset.univ hWne
      (subsetWorldwise (2 * k) (k + 1) hk1) (Nat.clog 2 k)).2, hcov]
  have hpow_clog_lt_two_mul : 2 ^ Nat.clog 2 k < 2 * k := by
    have hc_pos : 1 ≤ Nat.clog 2 k := by
      by_contra hlt
      have h0 : Nat.clog 2 k = 0 := by omega
      have hle1 : k ≤ 2 ^ 0 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (by omega)
      omega
    have hpred_lt : Nat.clog 2 k - 1 < Nat.clog 2 k := by omega
    have hpow_lt : 2 ^ (Nat.clog 2 k - 1) < k :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hpred_lt
    have hc_eq : Nat.clog 2 k = (Nat.clog 2 k - 1) + 1 := by omega
    rw [hc_eq, pow_succ]
    omega
  have hpigeon : ∀ (d : ℕ), d ≤ Nat.clog 2 k → ∀ t : Questions (World (2 * k) (k + 1)) d,
      ∃ tr : Fin d → Bool,
        ((2 * k).choose (k + 1) + 2 ^ d - 1) / 2 ^ d ≤
          (Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card ∧
        (3 ≤ k →
          2 ^ k / (2 * k) <
            (Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card ∧
          (2 : ℝ) ^ k / (2 * k : ℝ) <
            ((Finset.univ.filter fun w : World (2 * k) (k + 1) => t.run w = tr).card : ℝ)) := by
    intro d hd t
    let N : ℕ := (2 * k).choose (k + 1)
    let D : ℕ := 2 ^ d
    have hDpos : 0 < D := Nat.two_pow_pos d
    have hNpos : 0 < N := Nat.choose_pos hkm
    let fib : (Fin d → Bool) → Finset (World (2 * k) (k + 1)) :=
      fun tr => Finset.univ.filter fun w => t.run w = tr
    have hTne : (Finset.univ : Finset (Fin d → Bool)).Nonempty :=
      ⟨fun _ => false, Finset.mem_univ _⟩
    obtain ⟨tr_max, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d → Bool))
      (fun tr => (fib tr).card) hTne
    have hsum : ∑ tr : Fin d → Bool, (fib tr).card = N := by
      have hcard_eq := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (World (2 * k) (k + 1))))
        (t := (Finset.univ : Finset (Fin d → Bool)))
        (f := t.run) (fun _ _ => Finset.mem_univ _)
      rw [← hcard_eq, Finset.card_univ, hcardW]
    have hle_mul : N ≤ D * (fib tr_max).card := by
      calc
        N = ∑ tr : Fin d → Bool, (fib tr).card := hsum.symm
        _ ≤ ∑ _tr : Fin d → Bool, (fib tr_max).card :=
          Finset.sum_le_sum fun tr _ => hmax tr (Finset.mem_univ tr)
        _ = D * (fib tr_max).card := by simp [D]
    have hceil : (N + D - 1) / D ≤ (fib tr_max).card := by
      have h1 : N + D - 1 ≤ D * (fib tr_max).card + (D - 1) := by omega
      have hdiv_le : (N + D - 1) / D ≤ (D * (fib tr_max).card + (D - 1)) / D :=
        Nat.div_le_div_right h1
      have hdiv_eq : (D * (fib tr_max).card + (D - 1)) / D = (fib tr_max).card := by
        rw [Nat.mul_add_div hDpos, Nat.div_eq_of_lt (by omega : D - 1 < D), Nat.add_zero]
      exact hdiv_le.trans_eq hdiv_eq
    refine ⟨tr_max, hceil, ?_⟩
    intro hk3
    have hD_lt : D < 2 * k :=
      (Nat.pow_le_pow_right (by norm_num) hd).trans_lt hpow_clog_lt_two_mul
    have hpow_lt_N : 2 ^ k < N := two_pow_lt_choose_succ k hk3
    have hcard_pos : 0 < (fib tr_max).card := by
      by_contra h0
      have hzeq : (fib tr_max).card = 0 := by omega
      rw [hzeq, Nat.mul_zero] at hle_mul
      omega
    have hstrict_nat : 2 ^ k < (2 * k) * (fib tr_max).card :=
      lt_trans (hpow_lt_N.trans_le hle_mul) (Nat.mul_lt_mul_of_pos_right hD_lt hcard_pos)
    have hnat_div : 2 ^ k / (2 * k) < (fib tr_max).card := by
      have hmul_le : (2 ^ k / (2 * k)) * (2 * k) ≤ 2 ^ k := Nat.div_mul_le_self (2 ^ k) (2 * k)
      have hmul_lt : (2 ^ k / (2 * k)) * (2 * k) < (fib tr_max).card * (2 * k) := by
        linarith
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hreal_div : (2 : ℝ) ^ k / (2 * k : ℝ) < ((fib tr_max).card : ℝ) := by
      have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
      rw [div_lt_iff₀ h2k_pos]
      have hcast : ((2 ^ k : ℕ) : ℝ) < (((2 * k) * (fib tr_max).card : ℕ) : ℝ) := by
        exact_mod_cast hstrict_nat
      push_cast at hcast
      linarith
    exact ⟨hnat_div, hreal_div⟩
  have hpow_clog_lt : 2 ^ Nat.clog 2 k < (2 * k).choose (k + 1) := by
    by_cases hk2 : k = 2
    · subst hk2
      decide
    · have hk3 : 3 ≤ k := by omega
      have hclog_le : Nat.clog 2 k ≤ k :=
        (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr Nat.lt_two_pow_self.le
      exact (Nat.pow_le_pow_right (by norm_num) hclog_le).trans_lt (two_pow_lt_choose_succ k hk3)
  have hhinge_open : ∀ q : World (2 * k) (k + 1) → Fin (Nat.clog 2 k) → Bool,
      ∃ w₁ w₂ : World (2 * k) (k + 1), w₁ ≠ w₂ ∧
        ((subsetArena (2 * k) (k + 1)).refineObs q).obs w₁ =
          ((subsetArena (2 * k) (k + 1)).refineObs q).obs w₂ ∧
        ¬ ∃ read : Unit × (Fin (Nat.clog 2 k) → Bool) → Prop,
          ∀ w : World (2 * k) (k + 1),
            read (((subsetArena (2 * k) (k + 1)).refineObs q).obs w) ↔ w = w₁ := by
    intro q
    have hlt_card : Fintype.card (Unit × (Fin (Nat.clog 2 k) → Bool)) <
        Fintype.card (World (2 * k) (k + 1)) := by
      simpa [hcardW] using hpow_clog_lt
    obtain ⟨w₁, w₂, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt ((subsetArena (2 * k) (k + 1)).refineObs q).obs hlt_card
    refine ⟨w₁, w₂, hne, heq, ?_⟩
    exact no_readout_of_fiber_split
      (observe := ((subsetArena (2 * k) (k + 1)).refineObs q).obs)
      (P := fun w => w = w₁) heq rfl hne.symm
  have hspares : worstFiberDeficiency (subsetArena (2 * k) (k + 1)) = 1 ∧
      ¬ PublicRepairPolicyExists (subsetArena (2 * k) (k + 1)) ∧
      PublicRepairPolicyExists ((subsetArena (2 * k) (k + 1)).withCommonSpares 1) ∧
      (∀ s : ℕ, PublicRepairPolicyExists ((subsetArena (2 * k) (k + 1)).withCommonSpares s) ↔ 1 ≤ s) := by
    have hiff : ∀ s : ℕ,
        PublicRepairPolicyExists ((subsetArena (2 * k) (k + 1)).withCommonSpares s) ↔ 1 ≤ s := by
      intro s
      rw [(common_spares_suffice_iff_worst_fiber_deficiency (subsetArena (2 * k) (k + 1)) s).1, hdef]
    have hno0 : ¬ PublicRepairPolicyExists (subsetArena (2 * k) (k + 1)) := by
      intro hpol
      have h0 := (robust_public_repair_iff_fiber_hall (subsetArena (2 * k) (k + 1))).2.2.mp hpol
      rw [hdef] at h0
      exact Nat.one_ne_zero h0
    exact ⟨hdef, hno0, (hiff 1).mpr le_rfl, hiff⟩
  have hkR_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hfrac : fractionalHallCover (subsetArena (2 * k) (k + 1)) Finset.univ =
      (2 * k : ℝ) / ((k : ℝ) + 1) := by
    rw [hfrac_raw]
    push_cast
    rfl
  have hgap : fractionalHallCover (subsetArena (2 * k) (k + 1)) Finset.univ <
      (hallCoverNumber (subsetArena (2 * k) (k + 1)) Finset.univ
        (subsetWorldwise (2 * k) (k + 1) hk1) : ℝ) := by
    rw [hfrac, hcov]
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (k : ℝ) + 1)]
    nlinarith
  have hfail_val : 1 - 1 / fractionalHallCover (subsetArena (2 * k) (k + 1)) Finset.univ =
      ((k : ℝ) - 1) / (2 * k) := by
    rw [hfrac]
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have hk1ne : (k : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hk0, hk1ne]
    ring
  have hsub_eq : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = ((k : ℝ) - 1) / (2 * k) := by
    push_cast
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    field_simp [hk0]
    ring
  have hunif : ∀ w : World (2 * k) (k + 1),
      failure (subsetArena (2 * k) (k + 1)) (uniformSubsetPolicy (2 * k) (by omega)) w =
        ((k : ℝ) - 1) / (2 * k) := by
    intro w
    rw [hunif_raw w, hsub_eq]
  have hlower : ∀ μ : FiniteLaw ℝ (Unit → Fin (2 * k)),
      ∃ w : World (2 * k) (k + 1),
        ((k : ℝ) - 1) / (2 * k) ≤ failure (subsetArena (2 * k) (k + 1)) μ w := by
    intro μ
    obtain ⟨w, hw⟩ := hlower_raw μ
    exact ⟨w, hsub_eq ▸ hw⟩
  exact ⟨hcardW, hid_bounds, hinj_depth, hcov, hglobal_d, htree, hpigeon, hhinge_open, hspares,
    hfrac, hgap, hfail_val, hunif, hlower⟩

/-- Inverse map sending each 2-element subset of `Fin 3` to its unique omitted element. -/
private def threeWorldInv (s : World 3 2) : Fin 3 :=
  if (0 : Fin 3) ∉ s.val then 0
  else if (1 : Fin 3) ∉ s.val then 1
  else 2

/-- Explicit equivalence between the 3 candidate worlds `Fin 3` of `threeWorldRepairArena` and
`World 3 2` (mapping each world `w` to the 2-element set of ordinary slots available to
bearer `1`). -/
def threeWorldEquiv : Fin 3 ≃ World 3 2 where
  toFun w := ⟨Finset.univ.erase w, by
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]⟩
  invFun := threeWorldInv
  left_inv w := by
    fin_cases w <;> decide
  right_inv s := by
    apply Subtype.ext
    have h012 : ∀ t : Finset (Fin 3), t.card = 2 →
        Finset.univ.erase (if (0 : Fin 3) ∉ t then 0 else if (1 : Fin 3) ∉ t then 1 else 2) = t := by
      decide
    exact h012 s.val s.property

/-- Canonical lift embedding the 3 ordinary slots `r : Fin 3` into `threeWorldRepairArena`'s
`Fin 2 → Fin 4` assignments (placing bearer `0` on reserved slot `3` and bearer `1` on
`r.castSucc`). -/
def slotLift (r : Fin 3) : Fin 2 → Fin 4 :=
  slotAssign r.castSucc

/-- **Exact Assignment Bridge (`threeWorldRepairArena` to `subsetArena 3 2`):**
a slot assignment `f : Fin 2 → Fin 4` is valid in world `w : Fin 3` of `threeWorldRepairArena`
iff `f = slotLift r` for some ordinary slot `r ∈ (threeWorldEquiv w).val`. -/
theorem threeWorld_valid_iff (w : Fin 3) (f : Fin 2 → Fin 4) :
    ValidAssignmentIn threeWorldRepairArena w f ↔
      ∃ r : Fin 3, f = slotLift r ∧ r ∈ (threeWorldEquiv w).val := by
  constructor
  · intro hv
    have hf0 : f 0 = 3 := by
      have hm := hv.2 0
      simpa [threeWorldRepairArena] using hm
    have hf1 := hv.2 1
    simp only [threeWorldRepairArena, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
      Finset.mem_filter] at hf1
    have hlt3 : (f 1).val < 3 := by
      have hm := hf1.1
      generalize f 1 = x at hm
      fin_cases x <;> simp at hm ⊢
    let r : Fin 3 := ⟨(f 1).val, hlt3⟩
    refine ⟨r, ?_, ?_⟩
    · funext b
      fin_cases b
      · simpa [slotLift, slotAssign] using hf0
      · apply Fin.ext
        simp [slotLift, slotAssign, r]
    · simp only [threeWorldEquiv, Equiv.coe_fn_mk, Finset.mem_erase, Finset.mem_univ, and_true]
      intro hrw
      exact hf1.2 (congrArg Fin.val hrw)
  · rintro ⟨r, rfl, hr⟩
    have hr_ne : r ≠ w := (Finset.mem_erase.mp hr).1
    have hval_ne : r.val ≠ w.val := fun h => hr_ne (Fin.ext h)
    refine ⟨?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso
        have h3 : (3 : Fin 4) = r.castSucc := by simpa [slotLift, slotAssign] using hab
        fin_cases r <;> simp at h3
      · exfalso
        have h3 : r.castSucc = (3 : Fin 4) := by simpa [slotLift, slotAssign] using hab
        fin_cases r <;> simp at h3
      · rfl
    · intro b
      fin_cases b
      · simp [threeWorldRepairArena, slotLift, slotAssign]
      · change r.castSucc ∈ ({0, 1, 2} : Finset (Fin 4)).filter fun x => x.val ≠ w.val
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · fin_cases r <;> decide
        · simpa using hval_ne

/-- **Surviving-Column Bridge Between `threeWorldRepairArena` and `subsetArena 3 2`:**
establishes an exact correspondence on worlds (`threeWorldEquiv`) and on the `3` surviving
valid-assignment columns (out of the `16` raw functions `Fin 2 → Fin 4`, of which only `3`
succeed in any world after fixing bearer `0` to reserved slot `3`), while preserving cover
numbers (`hallCoverNumber = 2`, `fractionalHallCover = 3 / 2`), `worstFiberDeficiency = 1`,
exact query depth `1` bit, and minimax failure `1 / 3` across ALL randomized policies
`FiniteLaw ℝ (Fin 2 → Fin 4)` of `threeWorldRepairArena`. -/
theorem threeWorld_subsetArena_bridge :
    let h3 : Worldwise threeWorldRepairArena Finset.univ := fun w _ =>
      (three_world_sharp_witness_and_unresolved_hinge_redress.1 w).1
    let hsub : Worldwise (subsetArena 3 2) Finset.univ := subsetWorldwise 3 2 (by omega)
    Fintype.card (Fin 2 → Fin 4) = 16 ∧
    (Finset.univ.filter fun f : Fin 2 → Fin 4 =>
      ∃ w : Fin 3, ValidAssignmentIn threeWorldRepairArena w f).card = 3 ∧
    hallCoverNumber threeWorldRepairArena Finset.univ h3 = 2 ∧
    hallCoverNumber threeWorldRepairArena Finset.univ h3 =
      hallCoverNumber (subsetArena 3 2) Finset.univ hsub ∧
    fractionalHallCover threeWorldRepairArena Finset.univ = 3 / 2 ∧
    fractionalHallCover threeWorldRepairArena Finset.univ =
      fractionalHallCover (subsetArena 3 2) Finset.univ ∧
    1 - 1 / fractionalHallCover threeWorldRepairArena Finset.univ = 1 / 3 ∧
    worstFiberDeficiency threeWorldRepairArena = worstFiberDeficiency (subsetArena 3 2) ∧
    (∀ w : Fin 3, failure threeWorldRepairArena uniformThreeSlotLaw w =
      failProb uniformThreeSlotLaw w) ∧
    (∀ w : Fin 3, failure threeWorldRepairArena uniformThreeSlotLaw w = 1 / 3) ∧
    (∀ μ : FiniteLaw ℝ (Fin 2 → Fin 4),
      ∃ w : Fin 3, (1 / 3 : ℝ) ≤ failure threeWorldRepairArena μ w) ∧
    GlobalDepth threeWorldRepairArena 1 ∧
    ¬ GlobalDepth threeWorldRepairArena 0 := by
  classical
  dsimp only
  obtain ⟨hw_feas, _, ⟨hno_pol, hdef3⟩, hfail_lower, hfail_unif, _, _⟩ :=
    three_world_sharp_witness_and_unresolved_hinge_redress
  obtain ⟨_, hsub_cov, hsub_frac, hsub_def, _, _, _⟩ :=
    subsetArena_exact_characterization 3 2 (by omega) (by omega)
  let h3 : Worldwise threeWorldRepairArena Finset.univ := fun w _ => (hw_feas w).1
  have hslot_inj : ∀ r : Fin 3, Function.Injective (slotLift r) := by
    intro r a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      have h3eq : (3 : Fin 4) = r.castSucc := by simpa [slotLift, slotAssign] using hab
      fin_cases r <;> simp at h3eq
    · exfalso
      have h3eq : r.castSucc = (3 : Fin 4) := by simpa [slotLift, slotAssign] using hab
      fin_cases r <;> simp at h3eq
    · rfl
  have hcov3_le : hallCoverNumber threeWorldRepairArena Finset.univ h3 ≤ 2 := by
    rw [(hallCoverNumber_le_iff _ _ _ _).1]
    let e0 : Fin 2 ↪ Fin 4 := ⟨slotLift 0, hslot_inj 0⟩
    let e1 : Fin 2 ↪ Fin 4 := ⟨slotLift 1, hslot_inj 1⟩
    refine ⟨{e0, e1}, Finset.card_le_two, ?_⟩
    intro w _
    fin_cases w
    · refine ⟨e1, Finset.mem_insert_of_mem (Finset.mem_singleton_self e1), ?_⟩
      exact ((threeWorld_valid_iff 0 (slotLift 1)).mpr ⟨1, rfl, by decide⟩).2
    · refine ⟨e0, Finset.mem_insert_self e0 {e1}, ?_⟩
      exact ((threeWorld_valid_iff 1 (slotLift 0)).mpr ⟨0, rfl, by decide⟩).2
    · refine ⟨e0, Finset.mem_insert_self e0 {e1}, ?_⟩
      exact ((threeWorld_valid_iff 2 (slotLift 0)).mpr ⟨0, rfl, by decide⟩).2
  have hcov3_ge : 2 ≤ hallCoverNumber threeWorldRepairArena Finset.univ h3 := by
    by_contra hlt
    have hle1 : hallCoverNumber threeWorldRepairArena Finset.univ h3 ≤ 1 := by omega
    obtain ⟨C, hCcard, hCcov⟩ := (hallCoverNumber_le_iff _ _ _ _).1.mp hle1
    have hCne : C.Nonempty := by
      obtain ⟨e, heC, _⟩ := hCcov 0 (Finset.mem_univ 0)
      exact ⟨e, heC⟩
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hCcard (Finset.one_le_card.mpr hCne))
    apply hno_pol
    refine ⟨⟨fun _ => e, fun _ => e.injective, fun w b => ?_⟩⟩
    obtain ⟨e', he', hsafe⟩ := hCcov w (Finset.mem_univ w)
    rw [Finset.mem_singleton.mp he'] at hsafe
    exact hsafe b
  have hcov3 : hallCoverNumber threeWorldRepairArena Finset.univ h3 = 2 :=
    le_antisymm hcov3_le hcov3_ge
  have hlift_inj : Function.Injective slotLift := by
    intro r₁ r₂ h
    have h1 := congrFun h 1
    simp only [slotLift, slotAssign, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false] at h1
    exact Fin.castSucc_injective 3 h1
  obtain ⟨hchi3_ge1, _, hchi3_least, _, ⟨μ_opt, hμ_opt⟩, _⟩ :=
    hall_minimax threeWorldRepairArena Finset.univ Finset.univ_nonempty h3
  have hfrac3_le : fractionalHallCover threeWorldRepairArena Finset.univ ≤ 3 / 2 := by
    let S : Finset (Fin 2 → Fin 4) := Finset.univ.image slotLift
    have hmem_cost : (3 / 2 : ℝ) ∈ CostSet threeWorldRepairArena Finset.univ := by
      refine ⟨fun f => if f ∈ S then (1 / 2 : ℝ) else 0, ?_, ?_, ?_⟩
      · intro f
        by_cases hf : f ∈ S <;> simp [hf]
      · intro w _
        have hrew : (∑ f : Fin 2 → Fin 4,
            if ValidAssignmentIn threeWorldRepairArena w f then
              (if f ∈ S then (1 / 2 : ℝ) else 0) else 0) =
            ∑ r : Fin 3, if r ∈ (threeWorldEquiv w).val then (1 / 2 : ℝ) else 0 := by
          have hsub_sum :
              (∑ f : Fin 2 → Fin 4,
                if ValidAssignmentIn threeWorldRepairArena w f then
                  (if f ∈ S then (1 / 2 : ℝ) else 0) else 0) =
              ∑ f ∈ S, if ValidAssignmentIn threeWorldRepairArena w f then (1 / 2 : ℝ) else 0 := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · apply Finset.sum_congr rfl
              intro f hf
              simp [hf]
            · intro f _ hf
              simp [hf]
          rw [hsub_sum]
          change (∑ f ∈ Finset.univ.image slotLift,
              if ValidAssignmentIn threeWorldRepairArena w f then (1 / 2 : ℝ) else 0) = _
          rw [Finset.sum_image (fun a _ b _ hab => hlift_inj hab)]
          apply Finset.sum_congr rfl
          intro r _
          have hiff : ValidAssignmentIn threeWorldRepairArena w (slotLift r) ↔
              r ∈ (threeWorldEquiv w).val := by
            rw [threeWorld_valid_iff]
            constructor
            · rintro ⟨r', hr'eq, hr'mem⟩
              rw [hlift_inj hr'eq]
              exact hr'mem
            · intro hr
              exact ⟨r, rfl, hr⟩
          by_cases hr : r ∈ (threeWorldEquiv w).val
          · simp [hiff.mpr hr, hr]
          · simp [mt hiff.mp hr, hr]
        rw [hrew, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          (threeWorldEquiv w).property, nsmul_eq_mul]
        norm_num
      · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
        have hScard : S.card = 3 := by
          change (Finset.univ.image slotLift).card = 3
          rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fin]
        rw [hScard, nsmul_eq_mul]
        norm_num
    exact hchi3_least.2 hmem_cost
  have hfrac3_ge : (3 / 2 : ℝ) ≤ fractionalHallCover threeWorldRepairArena Finset.univ := by
    obtain ⟨w, hw_ge⟩ := (hfail_lower μ_opt).2
    have hle := hμ_opt w (Finset.mem_univ w)
    have hfail_eq : failure threeWorldRepairArena μ_opt w = failProb μ_opt w := rfl
    rw [hfail_eq] at hle
    have hrec_le : 1 / fractionalHallCover threeWorldRepairArena Finset.univ ≤ 2 / 3 := by linarith
    have hpos : 0 < fractionalHallCover threeWorldRepairArena Finset.univ := by linarith
    have hmul := (div_le_iff₀ hpos).mp hrec_le
    linarith
  have hfrac3 : fractionalHallCover threeWorldRepairArena Finset.univ = 3 / 2 :=
    le_antisymm hfrac3_le hfrac3_ge
  have hworst3 :
      worstFiberHallCover threeWorldRepairArena (fun w => (hw_feas w).1) = 2 := by
    have hreach : reachableObs threeWorldRepairArena = {()} := by
      ext o
      cases o
      unfold reachableObs
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true]
      exact ⟨0, trivial⟩
    have hfib : fiber threeWorldRepairArena () = Finset.univ := by
      ext w
      simp [fiber, threeWorldRepairArena]
    unfold worstFiberHallCover
    rw [hreach, Finset.sup_singleton]
    exact (hallCoverNumber_congr threeWorldRepairArena hfib _ _).trans hcov3
  have hd1 : GlobalDepth threeWorldRepairArena 1 := by
    rw [(global_depth_iff threeWorldRepairArena (fun w => (hw_feas w).1) 1).1, hworst3]
    norm_num
  have hnd0 : ¬ GlobalDepth threeWorldRepairArena 0 := by
    rw [(global_depth_iff threeWorldRepairArena (fun w => (hw_feas w).1) 0).1, hworst3]
    omega
  have hraw16 : Fintype.card (Fin 2 → Fin 4) = 16 := by decide
  have hsurv3 : (Finset.univ.filter fun f : Fin 2 → Fin 4 =>
      ∃ w : Fin 3, ValidAssignmentIn threeWorldRepairArena w f).card = 3 := by
    have heq_img : (Finset.univ.filter fun f : Fin 2 → Fin 4 =>
        ∃ w : Fin 3, ValidAssignmentIn threeWorldRepairArena w f) =
        Finset.univ.image slotLift := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨w, hv⟩
        obtain ⟨r, rfl, _⟩ := (threeWorld_valid_iff w f).mp hv
        exact ⟨r, rfl⟩
      · rintro ⟨r, rfl⟩
        have hw : ∃ w : Fin 3, r ∈ (threeWorldEquiv w).val := by
          fin_cases r
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        obtain ⟨w, hwr⟩ := hw
        exact ⟨w, (threeWorld_valid_iff w (slotLift r)).mpr ⟨r, rfl, hwr⟩⟩
    rw [heq_img, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hraw16, hsurv3, hcov3, ?_, hfrac3, ?_, ?_, ?_, fun _ => rfl, hfail_unif,
    fun μ => (hfail_lower μ).2, hd1, hnd0⟩
  · rw [hcov3, hsub_cov]
  · rw [hfrac3, hsub_frac]
    norm_num
  · rw [hfrac3]
    norm_num
  · rw [hdef3, hsub_def]
    decide

/-! ## Section 6: Transfer Atlas, Monomorphic Master, Constructive Witness, and Audit Gate -/

/-- Six verified direct-pruned cross-layer transfers spanning all four `TransferKind` modes. -/
def wave15HallCoverInquiryTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W15HCI.HALLSET" .r4_regulatoryTarget .r8_moralObligation
      ``hallFeasible_iff_hall ``hallFeasibleSet_iff_hallCondition .shapes
      ["Treating worldwise feasibility as sufficient for a shared deterministic repair embedding"]
      "A finite world subset admits a uniform repair embedding iff its intersected eligibility satisfies Hall's marriage condition."
      "Which concrete matching embedding is chosen inside a Hall-feasible subset."
      "Any finite subset S of candidate worlds in a finite RepairArena."
  , ConstraintTransfer.ofNames "XFER.W15HCI.DEPTH" .r4_regulatoryTarget .r8_moralObligation
      ``robust_public_repair_iff_fiber_hall ``global_depth_iff .forbids
      ["Restoring fiber-uniform public repair with fewer than Nat.clog 2 (worstFiberHallCover A h) binary query bits"]
      "Adaptive binary decision trees of depth d restore deterministic repair iff worstFiberHallCover A h <= 2 ^ d."
      "Which concrete adaptive question schedule attains the minimum depth."
      "Any nonempty finite worldwise-feasible RepairArena."
  , ConstraintTransfer.ofNames "XFER.W15HCI.MINIMAX" .informationalQuantumSubstrate .r8_moralObligation
      ``FiniteLaw.exists_pos ``hall_minimax .prices
      ["Lowering worst-case randomized repair failure below 1 - 1 / fractionalHallCover A F"]
      "Sion minimax equates worst-case randomized failure to 1 - 1 / fractionalHallCover A F with an attaining saddle policy and adversarial world prior."
      "Which optimal mixed strategy is selected when the saddle set is non-unique."
      "Any nonempty worldwise-feasible fiber F of a finite RepairArena."
  , ConstraintTransfer.ofNames "XFER.W15HCI.SUBSET" .r4_regulatoryTarget .r8_moralObligation
      ``hallDeficiency_le_iff ``subsetArena_exact_characterization .prices
      ["Covering all k-subsets of m slots with fewer than m - k + 1 embeddings or achieving randomized failure below 1 - k / m"]
      "In A(m, k), integral cover is m - k + 1, fractional cover is m / k, deficiency is 1 when k < m, and uniform policy matches uniform prior at failure 1 - k / m."
      "Which specific (m - k + 1)-slot dictionary is deployed."
      "Subset-eligibility repair arenas A(m, k) with 1 <= k <= m."
  , ConstraintTransfer.ofNames "XFER.W15HCI.SEPARATION" .layer0Ground .r9_ultimateTelos
      ``no_readout_of_fiber_split ``exponential_worldview_vs_justice_separation .leavesOpen
      ["Claiming guaranteed named-bearer repair requires identifying the full hidden worldview"]
      "In A(2k, k + 1) (k >= 2), exact worldview identification depth is Nat.clog 2 ((2k).choose (k + 1)) (>= k + 1 bits for k >= 3; 2 bits at k = 2), whereas guaranteed repair takes Nat.clog 2 k query bits or 1 common spare at zero queries; every adaptive tree of depth d <= Nat.clog 2 k leaves some transcript fiber with >= ((2k).choose (k + 1) + 2^d - 1) / 2^d worlds (> 2^k / (2k) for k >= 3), making distinct worlds unreadable via no_readout_of_fiber_split."
      "Which worldview inside a maximal transcript fiber is actual (while individual non-maximal transcript fibers may still narrow further)."
      "Exponential separation family A(2k, k + 1) for k >= 2."
  , ConstraintTransfer.ofNames "XFER.W15HCI.BRIDGE" .r8_moralObligation .r9_ultimateTelos
      ``three_world_sharp_witness_and_unresolved_hinge_redress ``threeWorld_subsetArena_bridge .shapes
      ["Treating W14-2's three-world witness as an isolated ad-hoc example outside the general cover and minimax theory"]
      "W14-2's threeWorldRepairArena corresponds exactly to subsetArena 3 2 on worlds and on the 3 surviving valid-assignment columns (out of 16 raw Fin 2 -> Fin 4 functions, 4 of which satisfy f 0 = 3 and 3 of which succeed in at least one world), preserving hallCoverNumber = 2, fractionalHallCover = 3 / 2, worstFiberDeficiency = 1, 1-bit query depth, and minimax failure 1 / 3 across all randomized policies."
      "On the false branch of W14-2's 1-bit repair query (leaving worlds 1 and 2; the true branch identifies world 0), which of those two worlds is actual, and how the 13 always-invalid raw columns are weighted."
      "W14-2's threeWorldRepairArena bridged to A(3, 2) via threeWorldEquiv and slotLift." ]

/-- Catalog certification for the six cross-layer transfers in this module. -/
theorem wave15_hall_cover_inquiry_catalog_verified :
    ConstraintTransfer.CatalogOk "XFER.W15HCI." 6 wave15HallCoverInquiryTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Auto-generated Lean recursor and simplifier congruence lemmas bundled separately from the
core mathematical theorems so `masterCoverExempt := []` remains empty. -/
private def Wave15AutoGeneratedCongrLemmas : Prop :=
  type_of% @Questions.brecOn.eq.{0} ∧
  type_of% @DDF.Foundations.FiniteProbabilityAndTilting.eventProb.congr_simp.{0, 0} ∧
  type_of% @DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress.worstFiberDeficiency.congr_simp ∧
  type_of% @fiber.congr_simp ∧
  type_of% @hallCoverNumber.congr_simp ∧
  type_of% @worstFiberHallCover.congr_simp ∧
  type_of% @failure.congr_simp ∧
  type_of% @fractionalHallCover.congr_simp ∧
  type_of% @worstFiberFractionalHallCover.congr_simp ∧
  type_of% @globalMinimaxFailureRate.congr_simp

/-- Bundled universe-monomorphic proposition covering all 14 core arena theorems and 1 transfer-catalog
certificate of this Hall-cover inquiry and minimax module, plus auto-generated congruence lemmas
kept clearly separated at the end. -/
def Wave15HallCoverInquiryResults : Prop :=
  -- Core proved arena theorems (14) plus transfer-catalog certificate (1)
  type_of% @hallFeasibleSet_iff_hallCondition ∧
  type_of% @hallCoverNumber_le_iff ∧
  type_of% @tree_depth_iff ∧
  type_of% @global_depth_iff ∧
  type_of% @finite_identification_depth_iff ∧
  type_of% @costSet_eq_feasibleSetCostSet ∧
  type_of% @hall_minimax ∧
  type_of% @minimaxFailureRate_honesty ∧
  type_of% @global_hall_minimax ∧
  type_of% subsetWorldwise ∧
  type_of% subsetArena_exact_characterization ∧
  type_of% exponential_worldview_vs_justice_separation ∧
  type_of% threeWorld_valid_iff ∧
  type_of% threeWorld_subsetArena_bridge ∧
  type_of% wave15_hall_cover_inquiry_catalog_verified ∧
  -- Auto-generated Lean compiler/simplifier lemmas (separated from mathematical count)
  Wave15AutoGeneratedCongrLemmas

/-- Universe-monomorphic master theorem uniting per-fiber Hall cover numbers, exact adaptive
binary decision-tree query depth, general Sion minimax pricing, infeasible-fiber honesty, the
`subsetArena m k` exact family, exponential worldview-vs-justice separation, and the
`threeWorldRepairArena` surviving-column bridge. -/
theorem wave15_hall_cover_inquiry_and_minimax_master :
    Wave15HallCoverInquiryResults :=
  ⟨@hallFeasibleSet_iff_hallCondition,
   @hallCoverNumber_le_iff,
   @tree_depth_iff,
   @global_depth_iff,
   @finite_identification_depth_iff,
   @costSet_eq_feasibleSetCostSet,
   @hall_minimax,
   @minimaxFailureRate_honesty,
   @global_hall_minimax,
   subsetWorldwise,
   subsetArena_exact_characterization,
   exponential_worldview_vs_justice_separation,
   threeWorld_valid_iff,
   threeWorld_subsetArena_bridge,
   wave15_hall_cover_inquiry_catalog_verified,
   ⟨@Questions.brecOn.eq.{0},
    @DDF.Foundations.FiniteProbabilityAndTilting.eventProb.congr_simp.{0, 0},
    @DDF.UnifiedReality.JusticeAndInstitutions.RecognitionAndRobustBearerRedress.worstFiberDeficiency.congr_simp,
    @fiber.congr_simp,
    @hallCoverNumber.congr_simp,
    @worstFiberHallCover.congr_simp,
    @failure.congr_simp,
    @fractionalHallCover.congr_simp,
    @worstFiberFractionalHallCover.congr_simp,
    @globalMinimaxFailureRate.congr_simp⟩⟩

#ddf_witness wave15_hall_cover_inquiry_and_minimax_master :
    Fintype.card (World 6 4) = 15 ∧
    2 ^ 3 < (2 * 3).choose (3 + 1) ∧
    4 ≤ Nat.clog 2 (Fintype.card (World 6 4)) ∧
    hallCoverNumber (subsetArena 6 4) Finset.univ (subsetWorldwise 6 4 (by omega)) = 3 ∧
    GlobalDepth (subsetArena 6 4) 2 ∧
    ¬ GlobalDepth (subsetArena 6 4) 1 ∧
    worstFiberDeficiency (subsetArena 6 4) = 1 ∧
    PublicRepairPolicyExists ((subsetArena 6 4).withCommonSpares 1) ∧
    fractionalHallCover (subsetArena 6 4) Finset.univ = 3 / 2 ∧
    1 - 1 / fractionalHallCover (subsetArena 6 4) Finset.univ = 1 / 3 ∧
    Fintype.card (Fin 2 → Fin 4) = 16 ∧
    (Finset.univ.filter fun f : Fin 2 → Fin 4 =>
      ∃ w : Fin 3, ValidAssignmentIn threeWorldRepairArena w f).card = 3 ∧
    fractionalHallCover threeWorldRepairArena Finset.univ = 3 / 2 ∧
    (∀ w : Fin 3, failure threeWorldRepairArena uniformThreeSlotLaw w = 1 / 3) ∧
    GlobalDepth threeWorldRepairArena 1 ∧
    ¬ GlobalDepth threeWorldRepairArena 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsep, _, hbridge, _, _⟩ :=
    wave15_hall_cover_inquiry_and_minimax_master
  obtain ⟨hcard6, ⟨_, hpow3⟩, _, hcov6, hgd6, _, _, _, ⟨hdef6, _, hsp6, _⟩,
      ⟨hfrac6, _, hfail6, _, _⟩⟩ := hsep 3 (by omega)
  obtain ⟨hpow3_lt, hclog3⟩ := hpow3 (by omega)
  obtain ⟨hraw16, hsurv3, _, _, hfrac3, _, _, _, _, hunif3, _, hd1_3, hnd0_3⟩ := hbridge
  refine ⟨by rw [hcard6]; decide, hpow3_lt, hclog3, hcov6, ?_, ?_, hdef6, hsp6, ?_, ?_,
    hraw16, hsurv3, hfrac3, hunif3, hd1_3, hnd0_3⟩
  · exact (hgd6 2).mpr (by decide)
  · intro h1
    exact absurd ((hgd6 1).mp h1) (by decide)
  · rw [hfrac6]; norm_num
  · rw [hfail6]; norm_num

private def wave15HallCoverInquiryCouplings : List (Lean.Name × Lean.Name) :=
  [ (``hallFeasible_iff_hall, ``tree_depth_iff)
  , (``robust_public_repair_iff_fiber_hall, ``tree_depth_iff)
  , (``hallFeasible_iff_hall, ``global_depth_iff)
  , (``eventProb_le_one, ``hall_minimax)
  , (``expectation_congr, ``global_hall_minimax)
  , (``expectation_sub, ``global_hall_minimax)
  , (``hallDeficiency_eq_zero_iff_feasible, ``subsetArena_exact_characterization)
  , (``subsetDeficiency_le_hallDeficiency, ``subsetArena_exact_characterization)
  , (``common_spares_suffice_iff_worst_fiber_deficiency, ``exponential_worldview_vs_justice_separation)
  , (``robust_public_repair_iff_fiber_hall, ``exponential_worldview_vs_justice_separation) ]

end

end DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax

open DDF.UnifiedReality.JusticeAndInstitutions.HallCoverInquiryAndMinimax in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
#ddf_audit_frontier_module
  ({ label := "Hall-Feasible Cover Inquiry, Exact Sion Minimax, and Worldview-vs-Justice Separation Frontier"
     master := some ``wave15_hall_cover_inquiry_and_minimax_master
     bridgeIdPrefix := "XFER.W15HCI."
     expectedTransferCount := some 6
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     extraCouplings := wave15HallCoverInquiryCouplings } : ModuleAuditConfig).withTransfers
       wave15HallCoverInquiryTransfers
