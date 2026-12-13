/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
import DDF.Kernel.LogicEngine
import DDF.Hinges.CreatorVsCommissionedAgentHinge
import DDF.Foundations.InformationAndCoding
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.Reality.TypedBridgeConstitution
import DDF.Meta.KernelHygieneAndVacuityAudit

/-!
# Symmetric, Prefix-Free, Scope-Sensitive MDL Complexity for Hinge 3

Within **systems theology**, this module upgrades
Hinge 3 specification-clause pricing from a flat 3-bit toggle to an exact, 100% symmetric,
prefix-free, Kraft-valid scope-sensitive MDL specification grammar, audited across BOTH
an ordered-hierarchy prefix code AND an unordered named-subset / named-passage injective
code.

## For Mathematical & Formal-Methods Researchers

- **Parametric & Complete Prefix-Free Clause Grammars (`ScopeClauseToken`, `NamedScopeSpec`):**
  Constructs two fully symmetric prefix-free binary grammars applied identically to Creator
  and Commissioned-Agent hypotheses: an ordered-hierarchy grammar (`canonicalScopeWordMap` and
  `swappedRuleBoundaryWordMap`, both hitting exact Kraft sum `= 1`) and an injective named-subset
  / named-passage encoder (`NamedScopeSpec`, `Finset (Fin 3)` and nonempty `Finset (Fin 8)`),
  proving exact prefix round-trip decoding, global prefix-freeness, Kraft validity, and exact
  signed bit-length differences without duplicate double-charging.
- **Exact Dyadic Tipping Thresholds & Live 154-Dossier Compiler Agreement:** Connects directly
  to `CreatorVsCommissionedAgentHinge.signedOdds_eq` on `ℝ` and `LogicEngine.evalHinge3` on `ℚ`,
  proving `exact_integer_tipping_threshold` (`2^m < BF < 2^(m + 1)` flips sharply at
  `Δ = m + 1`), verifying direct equalities with live `compileProfileFromReadings` across all
  10 compiler-supported rows (plus double-charge and same-passage conflict rejection gates),
  and reporting all three 6-witness broad calibrations transparently under monotone copy-star
  aggregation.

## For Systems Theologians & Biblical Scholars

- **Systems-Theology Architecture:** Implements Rule 4 (Symmetric Accounting and Anti-Free-Lunch)
  and Rule 3 (Strict Stage 1 Philology Isolation) with mathematical precision: neither the
  Creator hypothesis nor the Commissioned-Agent rival receives an arbitrary penalty or a free
  explanatory patch; expanding a hypothesis to absorb additional boundary exceptions pays
  exact prefix-free bits symmetrically on either side.
- **Scriptural Resonances (Structural & Theological):** Offered strictly as structural and
  theological resonance rather than deductive exegesis from ZFC, demanding symmetric,
  non-arbitrary standards across multiple independent witnesses resonates with Deuteronomy 19:15
  (weighing independent witnesses equitably), Acts 17:11 (transparent Berean verification),
  Luke 1:1-4 (disciplined custody of testimony), and 1 Corinthians 15:3-8 (early multi-stream
  confessional anchoring).
- **Epistemic Boundary:** The kernel verifies exact Kraft coding bounds, dyadic tipping
  thresholds, and symmetric flip openness (`creator_and_agent_symmetric_flip_openness`),
  making code-dependence and boundary assumptions completely visible rather than hiding them.

## Architectural Summary (Addressing Scope, Identity, Calibration, and Admissibility)

In `DDF.Kernel.LogicEngine`, `computeSymmetricHinge3ExtraBits` prices a hypothesis clause
as a flat 3-bit toggle (`12` bits without a clause, `15` bits with a clause). Under that
flat toggle, the Commissioned-Agent cultic-exception clause pays the exact same `3` bits
whether it absorbs `2` worship witnesses (`Rev 5`, `Pliny`) or all `6` worship witnesses
(`Rev 5`, `Pliny`, `Polycarp`, `Alexamenos`, `Kefar Othnay`, `Melito`), leaving Cell 4
(instrumental creation + 4-saying raw dependence + flat Agent cultic exception at `Δ = -3`)
at `~0.2090 : 1` and crossing `1 : 1` only once all three ordered exclusion boundaries are
priced (`Δ = -6`, `~1.6717 : 1`).

Rather than imposing an asymmetric penalty on the Commissioned Agent, this module builds
two complementary, 100% symmetric prefix-free binary grammars applied identically to BOTH
hypotheses:

1. **Section 1A: Parametric & Complete Ordered-Hierarchy Prefix Grammar (`ScopeClauseToken`)**
   - Parameterizes symmetric coding over ANY prefix-free word map
     `W : SymmetricScopeWordMap` with equal Creator/Agent base lengths, proving:
     - automatic Kraft validity (`≤ 1`) from `W.prefixFree` (ruling out impossible tuples
       such as `(c_rule, c_excl, c_patch) = (1, 1, 1)`),
     - exact parametric global-rule vs. ad-hoc crossover (`c_rule + b * c_excl < k * c_patch`)
       for every positive patch count `0 < k` (identifying `k = 0` explicitly with `base`),
     - exact signed boundary difference `(W.cExcl : Int) * ((b_C : Int) - (b_A : Int))`,
       with strict boundary sensitivity requiring `0 < W.cExcl`.
   - Instantiates the canonical 7-token complete binary tree (`canonicalScopeWordMap`,
     exact Kraft sum `1/2 + 1/8 + 1/8 + 1/16 + 1/16 + 1/16 + 1/16 = 1`, `c_rule = 3`,
     `c_excl = 1`, `c_patch = 3`, `L_core = 12`) AND a swapped complete tree
     (`swappedRuleBoundaryWordMap`, `c_rule = 1`, `c_excl = 3`, `c_patch = 3`, exact
     Kraft sum `= 1`) to exhibit code-dependence transparently while preserving exact
     symmetry.
   - In the canonical ordered-hierarchy model, the 1-bit `exclBoundaryClause` token prices
     **advancing one step along a fixed, publicly agreed canonical hierarchy** of three
     boundary categories on each side (`n : Fin 4`, prefix `0..3`), proved strictly
     injective via exact prefix decoding `decodeScopeTokensPrefix (encodeScopeSpec s ++ rest) = some (s, rest)`.
   - Proves global whole-specification prefix-freeness (`wholeSpec_prefixFree`) and backward
     compatibility with `Hinge3EmpiricalAndMDLCalibration.mdlCodebook` at `b = 0` and `b_A = 3`.

2. **Section 1B: Injective Named-Subset & Named-Passage Encoder (`NamedScopeSpec`)**
   - Preserves EVERY individual boundary identity (`Finset (Fin 3)`, mapped bijectively to
     the 3 registered Creator qualification categories and 3 registered Agent exclusion
     categories) AND EVERY individual patched passage identity (`Finset (Fin 8)` with
     `Nonempty`, `0 < k`), preventing collisions between distinct singletons (e.g.,
     `{excludeSupremeAngels}` vs. `{excludeHumanMartyrs}`) and preventing duplicate
     double-charging (`Finset` deduplication).
   - Proves exact prefix-free round-trip decoding
     `decodeNamedPrefix (encodeNamedScopeSpec x ++ rest) = some (x, rest)`, global
     prefix-freeness (`namedScopeSpec_prefixFree`), exact lengths (`base = 12`,
     `globalRule = 15 + 3 * bounds.card`, `adHocPatches = 12 + 4 * passages.card`), and
     symmetric difference `3 * ((B_C.card : Int) - (B_A.card : Int))`.

3. **Section 2: Exact Tipping Points Across All 11 Hinge 3 Cells, Three 6-Witness Broad
   Calibrations, Live Compiler Equalities, and Fixed-BF Sensitivity Analysis**
   - Bridges directly into `CreatorVsCommissionedAgentHinge.signedOdds_eq` on `ℝ` and
     `LogicEngine.hinge3PosteriorOdds` / `LogicEngine.evalHinge3` on `ℚ`.
   - Proves `cell_favors_creator_iff_net_bits_lt` and `exact_integer_tipping_threshold`:
     whenever `2^m < BF < 2^(m + 1)`, posterior odds favor Creator iff `Δ ≤ m` and flip
     sharply to `.commissionedAgentFavored` at `Δ ≥ m + 1`.
   - Clearly separates **live 154-dossier compiler-admissible evaluations**
     (`live_compiler_agreement_and_admissibility_gates`, proving direct equalities to
     `compileProfileFromReadings` on all 10 compiler-supported rows AND verifying the
     double-charge and same-passage conflict rejection gates!) from **fixed-BF parametric
     sensitivity curves** (`scopeCellProfile BF Δ`, varying `Δ : ℤ` on a fixed BF).
   - Reports ALL THREE 6-witness broad calibrations transparently under the monotone
     copy-star aggregator:
     - `bfCell4Worship6BroadCompiler` (`~6,256.75 : 1`, `m = 12`, directly equal to the live
       154-dossier compiler BF where Rev 5 + Pliny broaden to `13/4` and Polycarp,
       Alexamenos, Kefar Othnay, and Melito stay `13`),
     - `bfCell4Worship6BroadCulticOnly` (`~103.40 : 1`, `m = 6`, holding Melito fixed at `13`
       while broadening all 5 cultic witnesses to `13/4`, isolating pure cultic breadth),
     - `bfCell4Worship6BroadFull` (`~34.47 : 1`, `m = 5`, broadening all 5 cultic witnesses
       to `13/4` AND moving Melito to `13/3`).
   - Distinguishes cleanly between:
     - the **registered 3-boundary ordered Creator catalog** (`n : Fin 4`, max `Δ = 6` vs.
       Agent base: Cell 3 `m = 6`, Cell 1 `m = 11`, and Baseline Cell 1 + Worship `m = 18`
       all remain `.creatorFavored` across the entire registered ordered catalog!),
     - **unrestricted-count extrapolations** (`b_C = 4` -> `Δ = 7` flips Cell 3;
       `b_C = 16` -> `Δ = 19` flips Baseline Cell 1 + Worship), and
     - the **unordered named-subset encoding** (`c_excl_named = 3` bits per distinct named
       boundary: `2` distinct registered Creator qualifications give `Δ = 9 > 6` flipping
       Cell 3, and `3` distinct registered qualifications give `Δ = 12 > 11` flipping
       Cell 1, while Baseline Cell 1 + 2-Witness Worship `m = 18` stays `.creatorFavored`
       at `Δ = 12`).

4. **Section 3: Verified Transfer Atlas (`6` `ConstraintTransfer`s), Master Theorem & Audits**
   - Six `"XFER.W8MDL."` transfers covering `.forbids`, `.prices`, `.shapes`, and `.leavesOpen`.
   - Monomorphic master theorem `wave8_scope_sensitive_mdl_hinge3_master` (`levelParams = []`).
   - `#ddf_check_nonvacuous` on all headline theorems and end-of-file `run_cmd` checking
     standard foundational dependencies `{propext, Classical.choice, Quot.sound}`,
     `levelParams = []`, and strict `.thmInfo`-only `v.value.getUsedConstants` reachability.
-/

namespace DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3

open DDF.Foundations.InformationAndCoding
open DDF.Interop.AlgorithmicInformationAndMDL
open DDF.Kernel.Hinge3EmpiricalAndMDLCalibration
open DDF.Kernel.ReadingBridge
open DDF.Kernel
open DDF.Hinges.CreatorVsCommissionedAgentHinge
open DDF.Reality.TypedBridgeConstitution
open DDF.Reality.CanonicalPurposeTower (CanonicalNode)
open DDF.Meta.KernelHygieneAndVacuityAudit

/-! ## Section 1A: Parametric & Complete Ordered-Hierarchy Prefix Grammar (`ScopeClauseToken`) -/

/-- Hypothesis side selector for symmetric MDL specification encoding. -/
inductive Hinge3Side where
  | creator
  | commissionedAgent
  deriving DecidableEq, Repr, Inhabited

/-- Candidate monotheistic exclusion-boundary categories on the Commissioned-Agent side
when permitting cultic `proskynesis`/`latreia` to an exalted mediator while demarcating
monotheistic worship boundaries:
- `excludeSupremeAngels`: Revelation 19:10 and 22:8-9 (`τῷ θεῷ προσκύνησον`) inside the
  same apocalypse as Revelation 5:13.
- `excludeHumanMartyrs`: Martyrdom of Polycarp 17.3 (`προσκυνοῦμεν` vs. `ἀγαπῶμεν`).
- `excludeEarthlySovereigns`: Pliny Ep. 10.96.5-7 (refusal of imperial sacrifice paired
  with `Christo quasi deo` hymns). -/
inductive AgentExclusionBoundary where
  | excludeSupremeAngels
  | excludeHumanMartyrs
  | excludeEarthlySovereigns
  deriving DecidableEq, Repr, Inhabited

/-- Candidate qualification-boundary categories on the Creator two-natures side when
demarcating incarnate human limitations inside divine identity:
- `nonConfusionNonDivision`: Chalcedonian non-confusion and non-division of natures.
- `economicMissionOrder`: distinction between eternal equality and economic sending.
- `finiteHumanEpistemicScope`: bounded human consciousness within incarnate life. -/
inductive CreatorQualificationBoundary where
  | nonConfusionNonDivision
  | economicMissionOrder
  | finiteHumanEpistemicScope
  deriving DecidableEq, Repr, Inhabited

/-- Fixed public canonical ordering of the 3 registered Agent exclusion boundaries. -/
def canonicalAgentHierarchy : List AgentExclusionBoundary :=
  [.excludeSupremeAngels, .excludeHumanMartyrs, .excludeEarthlySovereigns]

/-- Fixed public canonical ordering of the 3 registered Creator qualification boundaries. -/
def canonicalCreatorHierarchy : List CreatorQualificationBoundary :=
  [.nonConfusionNonDivision, .economicMissionOrder, .finiteHumanEpistemicScope]

/-- Canonical prefix of length `n : Fin 4` along the fixed Agent exclusion hierarchy. -/
def canonicalAgentPrefix (n : Fin 4) : List AgentExclusionBoundary :=
  canonicalAgentHierarchy.take n.val

/-- Canonical prefix of length `n : Fin 4` along the fixed Creator qualification hierarchy. -/
def canonicalCreatorPrefix (n : Fin 4) : List CreatorQualificationBoundary :=
  canonicalCreatorHierarchy.take n.val

/-- Bijective canonical index `Fin 3` for each registered Agent exclusion boundary. -/
def agentBoundaryId : AgentExclusionBoundary → Fin 3
  | .excludeSupremeAngels => 0
  | .excludeHumanMartyrs => 1
  | .excludeEarthlySovereigns => 2

/-- Bijective canonical index `Fin 3` for each registered Creator qualification boundary. -/
def creatorBoundaryId : CreatorQualificationBoundary → Fin 3
  | .nonConfusionNonDivision => 0
  | .economicMissionOrder => 1
  | .finiteHumanEpistemicScope => 2

/-- Seven-token binary grammar encoding BOTH Creator and Commissioned-Agent specifications
symmetrically:
- `exclBoundaryClause`: one step along the fixed canonical exclusion/qualification hierarchy.
- `globalRule`: one unified global rule shared symmetrically by both hypotheses.
- `adHocPatch`: one per-passage ad hoc patch step.
- `coreMonotheism`: shared monotheism core (divine ground, created order, unshared boundary).
- `endOfSpec`: self-delimiting end-of-specification terminator guaranteeing global
  whole-specification prefix-freeness and exact prefix decoding.
- `baseCreatorIdentity`: Creator hypostatic identity base sort.
- `baseAgentIdentity`: Commissioned-Agent delegated envoy base sort. -/
inductive ScopeClauseToken where
  | exclBoundaryClause
  | globalRule
  | adHocPatch
  | coreMonotheism
  | endOfSpec
  | baseCreatorIdentity
  | baseAgentIdentity
  deriving DecidableEq, Repr, Inhabited

/-- Canonical enumeration of all 7 tokens in `ScopeClauseToken`. -/
def allScopeClauseTokens : List ScopeClauseToken :=
  [ .exclBoundaryClause
  , .globalRule
  , .adHocPatch
  , .coreMonotheism
  , .endOfSpec
  , .baseCreatorIdentity
  , .baseAgentIdentity
  ]

/-- Base identity token for each hypothesis side. -/
def sideBaseToken : Hinge3Side → ScopeClauseToken
  | .creator => .baseCreatorIdentity
  | .commissionedAgent => .baseAgentIdentity

/-- Minimal base specification (shared monotheism core + side identity + terminator). -/
def baseScopeSpec (side : Hinge3Side) : List ScopeClauseToken :=
  [.coreMonotheism, sideBaseToken side, .endOfSpec]

/-- Unified global-rule specification advancing `b` steps along the fixed public hierarchy. -/
def globalRuleScopeSpec (side : Hinge3Side) (b : Nat) : List ScopeClauseToken :=
  [.coreMonotheism, sideBaseToken side, .globalRule] ++
    List.replicate b .exclBoundaryClause ++ [.endOfSpec]

/-- Per-passage ad hoc patch specification covering `k` passages (`k = 0` coincides with
`baseScopeSpec`; a distinct ad hoc patch mode requires `0 < k`). -/
def adHocPatchScopeSpec (side : Hinge3Side) (k : Nat) : List ScopeClauseToken :=
  [.coreMonotheism, sideBaseToken side] ++
    List.replicate k .adHocPatch ++ [.endOfSpec]

/-- Zero ad-hoc patches coincides definitionally with the base specification; every positive
patch count `0 < k` yields a strictly distinct token list. -/
theorem adHocPatchScopeSpec_zero_eq_base_and_pos_ne (side : Hinge3Side) :
    adHocPatchScopeSpec side 0 = baseScopeSpec side ∧
    (∀ k : Nat, 0 < k → adHocPatchScopeSpec side k ≠ baseScopeSpec side) := by
  refine ⟨rfl, fun k hk heq => ?_⟩
  have hlen := congrArg List.length heq
  simp [adHocPatchScopeSpec, baseScopeSpec] at hlen
  omega

/-- Creator base specification without a two-natures clause. -/
def creatorBaseSpec : List ScopeClauseToken := baseScopeSpec .creator

/-- Agent base specification under strict monotheism without a cultic exception. -/
def agentBaseSpec : List ScopeClauseToken := baseScopeSpec .commissionedAgent

/-- Creator ordered-hierarchy specification with unified two-natures rule plus `b_C`
boundary-qualification steps. -/
def creatorScopeSpec (b_C : Nat) : List ScopeClauseToken :=
  globalRuleScopeSpec .creator b_C

/-- Agent ordered-hierarchy specification with unified cultic-exception rule plus `b_A`
monotheistic exclusion-boundary steps. -/
def agentScopeSpec (b_A : Nat) : List ScopeClauseToken :=
  globalRuleScopeSpec .commissionedAgent b_A

/-- Registered 3-boundary ordered-hierarchy Creator specification restricted to canonical
prefixes `n : Fin 4` (`0..3` steps along `canonicalCreatorHierarchy`). -/
def creatorRegisteredOrderedSpec (n : Fin 4) : List ScopeClauseToken :=
  creatorScopeSpec (canonicalCreatorPrefix n).length

/-- Registered 3-boundary ordered-hierarchy Agent specification restricted to canonical
prefixes `n : Fin 4` (`0..3` steps along `canonicalAgentHierarchy`). -/
def agentRegisteredOrderedSpec (n : Fin 4) : List ScopeClauseToken :=
  agentScopeSpec (canonicalAgentPrefix n).length

/-- Any prefix-free binary word map over `ScopeClauseToken` whose Creator and Agent base
identity tokens share equal bit length (enforcing structural symmetry by construction). -/
structure SymmetricScopeWordMap where
  word : ScopeClauseToken → List Bool
  prefixFree : IsPrefixFree (allScopeClauseTokens.map word)
  base_symm : (word .baseCreatorIdentity).length = (word .baseAgentIdentity).length

/-- Codebook induced by a `SymmetricScopeWordMap`. -/
def SymmetricScopeWordMap.codebook (W : SymmetricScopeWordMap) : List (List Bool) :=
  allScopeClauseTokens.map W.word

/-- Token lengths exposed by a `SymmetricScopeWordMap`. -/
def SymmetricScopeWordMap.cRule (W : SymmetricScopeWordMap) : Nat := (W.word .globalRule).length
def SymmetricScopeWordMap.cExcl (W : SymmetricScopeWordMap) : Nat := (W.word .exclBoundaryClause).length
def SymmetricScopeWordMap.cPatch (W : SymmetricScopeWordMap) : Nat := (W.word .adHocPatch).length
def SymmetricScopeWordMap.cCore (W : SymmetricScopeWordMap) : Nat :=
  (W.word .coreMonotheism).length + (W.word .baseCreatorIdentity).length + (W.word .endOfSpec).length

/-- Bit length of a `ScopeClauseToken` specification under an arbitrary `SymmetricScopeWordMap`. -/
def specBitsWith (W : SymmetricScopeWordMap) (spec : List ScopeClauseToken) : Nat :=
  (spec.flatMap W.word).length

/-- Signed bit difference `specBitsWith W creatorSpec - specBitsWith W agentSpec`. -/
def extraBitsWith (W : SymmetricScopeWordMap) (creatorSpec agentSpec : List ScopeClauseToken) : Int :=
  (specBitsWith W creatorSpec : Int) - (specBitsWith W agentSpec : Int)

private theorem specBitsWith_append (W : SymmetricScopeWordMap) (u v : List ScopeClauseToken) :
    specBitsWith W (u ++ v) = specBitsWith W u + specBitsWith W v := by
  simp [specBitsWith, List.flatMap_append, List.length_append]

private theorem specBitsWith_replicate (W : SymmetricScopeWordMap) (n : Nat) (t : ScopeClauseToken) :
    specBitsWith W (List.replicate n t) = n * (W.word t).length := by
  induction n with
  | zero => simp [specBitsWith]
  | succ n ih =>
    rw [List.replicate_succ]
    change (W.word t ++ (List.replicate n t).flatMap W.word).length = _
    rw [List.length_append]
    change (W.word t).length + specBitsWith W (List.replicate n t) = _
    rw [ih, Nat.succ_mul]
    omega

/-- **Parametric Symmetric Prefix-Code Laws (`parametric_symmetric_prefix_code_laws`)**:
Holds for EVERY `W : SymmetricScopeWordMap` (automatically respecting Kraft's inequality,
ruling out impossible length tuples such as `(c_rule, c_excl, c_patch) = (1, 1, 1)`!):
1. The codebook Kraft sum is `≤ 1`.
2. Exact bit lengths for base (`W.cCore`), global rule (`W.cCore + W.cRule + b * W.cExcl`),
   and ad hoc patch list (`W.cCore + k * W.cPatch`) are identical on both sides.
3. Exact crossover for every positive patch count `0 < k`:
   `specBitsWith W (globalRuleScopeSpec side b) < specBitsWith W (adHocPatchScopeSpec side k) ↔ W.cRule + b * W.cExcl < k * W.cPatch`.
4. Exact signed boundary difference over `ℤ`:
   `extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A) = (W.cExcl : Int) * ((b_C : Int) - (b_A : Int))`.
5. Strict boundary sensitivity requires `0 < W.cExcl`: whenever `0 < W.cExcl`,
   `b_A < b_C ↔ 0 < extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A)` and
   `b_C < b_A ↔ extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A) < 0`.
6. One-sided mirror charges:
   `extraBitsWith W (creatorScopeSpec b_C) agentBaseSpec = (W.cRule : Int) + (W.cExcl : Int) * (b_C : Int)` and
   `extraBitsWith W creatorBaseSpec (agentScopeSpec b_A) = -((W.cRule : Int) + (W.cExcl : Int) * (b_A : Int))`. -/
theorem parametric_symmetric_prefix_code_laws (W : SymmetricScopeWordMap)
    (side : Hinge3Side) (b b_C b_A k : Nat) :
    (W.codebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum ≤ 1 ∧
    specBitsWith W (baseScopeSpec side) = W.cCore ∧
    specBitsWith W (globalRuleScopeSpec side b) = W.cCore + W.cRule + b * W.cExcl ∧
    specBitsWith W (adHocPatchScopeSpec side k) = W.cCore + k * W.cPatch ∧
    (0 < k →
      (specBitsWith W (globalRuleScopeSpec side b) < specBitsWith W (adHocPatchScopeSpec side k) ↔
        W.cRule + b * W.cExcl < k * W.cPatch)) ∧
    extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A) =
      (W.cExcl : Int) * ((b_C : Int) - (b_A : Int)) ∧
    (0 < W.cExcl →
      (b_A < b_C ↔ 0 < extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A)) ∧
      (b_C < b_A ↔ extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A) < 0)) ∧
    extraBitsWith W (creatorScopeSpec b_C) agentBaseSpec =
      (W.cRule : Int) + (W.cExcl : Int) * (b_C : Int) ∧
    extraBitsWith W creatorBaseSpec (agentScopeSpec b_A) =
      -((W.cRule : Int) + (W.cExcl : Int) * (b_A : Int)) := by
  have hkraft : (W.codebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum ≤ 1 :=
    kraft_inequality W.prefixFree
  have hsideLen : ∀ s : Hinge3Side, (W.word (sideBaseToken s)).length = (W.word .baseCreatorIdentity).length := by
    intro s; cases s
    · rfl
    · exact W.base_symm.symm
  have hbase : ∀ s : Hinge3Side, specBitsWith W (baseScopeSpec s) = W.cCore := by
    intro s
    simp [specBitsWith, baseScopeSpec, SymmetricScopeWordMap.cCore, hsideLen s, Nat.add_assoc]
  have hglob : ∀ (s : Hinge3Side) (m : Nat),
      specBitsWith W (globalRuleScopeSpec s m) = W.cCore + W.cRule + m * W.cExcl := by
    intro s m
    unfold globalRuleScopeSpec
    rw [specBitsWith_append, specBitsWith_append, specBitsWith_replicate]
    simp only [specBitsWith, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      SymmetricScopeWordMap.cCore, SymmetricScopeWordMap.cRule, SymmetricScopeWordMap.cExcl, hsideLen s]
    omega
  have hadhoc : ∀ (s : Hinge3Side) (m : Nat),
      specBitsWith W (adHocPatchScopeSpec s m) = W.cCore + m * W.cPatch := by
    intro s m
    unfold adHocPatchScopeSpec
    rw [specBitsWith_append, specBitsWith_append, specBitsWith_replicate]
    simp only [specBitsWith, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      SymmetricScopeWordMap.cCore, SymmetricScopeWordMap.cPatch, hsideLen s]
    omega
  have hdiff : extraBitsWith W (creatorScopeSpec b_C) (agentScopeSpec b_A) =
      (W.cExcl : Int) * ((b_C : Int) - (b_A : Int)) := by
    unfold extraBitsWith creatorScopeSpec agentScopeSpec
    rw [hglob .creator b_C, hglob .commissionedAgent b_A]
    push_cast
    ring
  refine ⟨hkraft, hbase side, hglob side b, hadhoc side k, ?_, hdiff, ?_, ?_, ?_⟩
  · intro _
    rw [hglob side b, hadhoc side k]
    omega
  · intro hpos
    rw [hdiff]
    have hposZ : (0 : Int) < (W.cExcl : Int) := Nat.cast_pos.mpr hpos
    constructor
    · constructor
      · intro hlt
        exact mul_pos hposZ (by omega)
      · intro hmul
        have hsub : (0 : Int) < (b_C : Int) - (b_A : Int) :=
          pos_of_mul_pos_right hmul (le_of_lt hposZ)
        omega
    · constructor
      · intro hlt
        exact mul_neg_of_pos_of_neg hposZ (by omega)
      · intro hmul
        have hsub : (b_C : Int) - (b_A : Int) < 0 := by
          by_contra hge
          have hnn : (0 : Int) ≤ (W.cExcl : Int) * ((b_C : Int) - (b_A : Int)) :=
            mul_nonneg (le_of_lt hposZ) (by omega)
          omega
        omega
  · unfold extraBitsWith creatorScopeSpec agentBaseSpec
    rw [hglob .creator b_C, hbase .commissionedAgent]
    push_cast
    ring
  · unfold extraBitsWith creatorBaseSpec agentScopeSpec
    rw [hbase .creator, hglob .commissionedAgent b_A]
    push_cast
    ring

/-- **Kraft Impossibility of `(c_rule, c_excl, c_patch) = (1, 1, 1)`**:
Directly illustrates why parameterizing over `SymmetricScopeWordMap` is non-vacuous and
rules out unachievable length triples by Kraft's inequality (`1/2 + 1/2 + 1/2 = 3/2 > 1`). -/
theorem no_symmetric_wordMap_all_one_bit :
    ¬ ∃ W : SymmetricScopeWordMap, W.cRule = 1 ∧ W.cExcl = 1 ∧ W.cPatch = 1 := by
  rintro ⟨W, hR, hE, hP⟩
  have hkraft : (W.codebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum ≤ 1 :=
    kraft_inequality W.prefixFree
  simp only [SymmetricScopeWordMap.codebook, allScopeClauseTokens, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at hkraft
  have hE' : (W.word .exclBoundaryClause).length = 1 := hE
  have hR' : (W.word .globalRule).length = 1 := hR
  have hP' : (W.word .adHocPatch).length = 1 := hP
  rw [hE', hR', hP'] at hkraft
  have hnn1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (W.word .coreMonotheism).length := by positivity
  have hnn2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (W.word .endOfSpec).length := by positivity
  have hnn3 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (W.word .baseCreatorIdentity).length := by positivity
  have hnn4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (W.word .baseAgentIdentity).length := by positivity
  linarith

/-- Complete binary tree codeword map for `ScopeClauseToken` (exact Kraft sum `= 1`):
`1`, `000`, `001`, `0100`, `0101`, `0110`, `0111`.
Assigns `c_excl = 1` bit to advancing one step along the fixed canonical hierarchy,
`c_rule = 3` bits to a unified global rule, `c_patch = 3` bits to a per-passage patch,
and `L_core = 12` bits to each base specification. -/
def scopeTokenWord : ScopeClauseToken → List Bool
  | .exclBoundaryClause => [true]
  | .globalRule => [false, false, false]
  | .adHocPatch => [false, false, true]
  | .coreMonotheism => [false, true, false, false]
  | .endOfSpec => [false, true, false, true]
  | .baseCreatorIdentity => [false, true, true, false]
  | .baseAgentIdentity => [false, true, true, true]

/-- Alternative complete symmetric word map swapping `exclBoundaryClause` (3 bits) and
`globalRule` (1 bit), explicitly demonstrating code-dependence (`c_rule = 1, c_excl = 3`,
exact Kraft sum `= 1`) while preserving exact `3 * (b_C - b_A)` symmetry! -/
def swappedTokenWord : ScopeClauseToken → List Bool
  | .globalRule => [true]
  | .exclBoundaryClause => [false, false, false]
  | .adHocPatch => [false, false, true]
  | .coreMonotheism => [false, true, false, false]
  | .endOfSpec => [false, true, false, true]
  | .baseCreatorIdentity => [false, true, true, false]
  | .baseAgentIdentity => [false, true, true, true]

/-- Canonical `SymmetricScopeWordMap` (`c_rule = 3, c_excl = 1, c_patch = 3, c_core = 12`). -/
def canonicalScopeWordMap : SymmetricScopeWordMap where
  word := scopeTokenWord
  prefixFree := by unfold IsPrefixFree; decide
  base_symm := rfl

/-- Swapped `SymmetricScopeWordMap` (`c_rule = 1, c_excl = 3, c_patch = 3, c_core = 12`,
exact Kraft sum `= 1`), exhibiting code-dependent slopes while keeping zero bias. -/
def swappedRuleBoundaryWordMap : SymmetricScopeWordMap where
  word := swappedTokenWord
  prefixFree := by unfold IsPrefixFree; decide
  base_symm := rfl

/-- Binary codebook induced by `scopeTokenWord` over `allScopeClauseTokens`. -/
def scopeClauseCodebook : List (List Bool) :=
  canonicalScopeWordMap.codebook

/-- Exact canonical token lengths (`c_excl = 1`, `c_rule = 3`, `c_patch = 3`, `L_core = 12`). -/
def cRuleBits : Nat := canonicalScopeWordMap.cRule
def cExclBits : Nat := canonicalScopeWordMap.cExcl
def cPatchBits : Nat := canonicalScopeWordMap.cPatch
def coreSpecBits : Nat := canonicalScopeWordMap.cCore

/-- Every token in `ScopeClauseToken` is covered by `allScopeClauseTokens`, distinct tokens
have incomparable codewords (`¬ u <+: v`), and both canonical and swapped complete word
maps attain exact Kraft sum `= 1`. -/
theorem scopeToken_coverage_and_prefixIncomparable :
    (∀ t : ScopeClauseToken, t ∈ allScopeClauseTokens) ∧
    (∀ t₁ t₂ : ScopeClauseToken, t₁ ≠ t₂ → ¬ (scopeTokenWord t₁ <+: scopeTokenWord t₂)) ∧
    cRuleBits = 3 ∧ cExclBits = 1 ∧ cPatchBits = 3 ∧ coreSpecBits = 12 ∧
    (swappedRuleBoundaryWordMap.codebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 ∧
    (∀ b_C b_A : Nat,
      extraBitsWith swappedRuleBoundaryWordMap (creatorScopeSpec b_C) (agentScopeSpec b_A) =
        3 * ((b_C : Int) - (b_A : Int))) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro t; cases t <;> decide
  · intro t₁ t₂ hne; cases t₁ <;> cases t₂ <;> first | exact (hne rfl).elim | decide
  · exact le_antisymm (kraft_inequality swappedRuleBoundaryWordMap.prefixFree) (by
      norm_num [SymmetricScopeWordMap.codebook, swappedRuleBoundaryWordMap,
        allScopeClauseTokens, swappedTokenWord])
  · intro b_C b_A
    simpa [SymmetricScopeWordMap.cExcl, swappedRuleBoundaryWordMap, swappedTokenWord] using
      (parametric_symmetric_prefix_code_laws swappedRuleBoundaryWordMap .creator 0 b_C b_A 1).2.2.2.2.2.1

/-- Predicate certifying a well-formed self-delimiting token specification: `endOfSpec`
appears solely as the final token (`spec = body ++ [.endOfSpec]` with `.endOfSpec ∉ body`). -/
def IsSelfDelimitingSpec (spec : List ScopeClauseToken) : Prop :=
  ∃ body : List ScopeClauseToken, .endOfSpec ∉ body ∧ spec = body ++ [.endOfSpec]

/-- Encode a token specification into its raw binary bitstream by concatenating `scopeTokenWord`. -/
def encodeScopeSpec (spec : List ScopeClauseToken) : List Bool :=
  spec.flatMap scopeTokenWord

/-- Exact bit length of a `ScopeClauseToken` specification under `canonicalScopeWordMap`. -/
def scopeSpecBits (spec : List ScopeClauseToken) : Nat :=
  specBitsWith canonicalScopeWordMap spec

/-- Symmetric signed bit difference `scopeSpecBits creatorSpec - scopeSpecBits agentSpec`. -/
def scopeExtraBits (creatorSpec agentSpec : List ScopeClauseToken) : Int :=
  extraBitsWith canonicalScopeWordMap creatorSpec agentSpec

/-- Exact one-token prefix decoder for `scopeTokenWord`. -/
def decodeOneScopeToken : List Bool → Option (ScopeClauseToken × List Bool)
  | true :: rest => some (.exclBoundaryClause, rest)
  | false :: false :: false :: rest => some (.globalRule, rest)
  | false :: false :: true :: rest => some (.adHocPatch, rest)
  | false :: true :: false :: false :: rest => some (.coreMonotheism, rest)
  | false :: true :: false :: true :: rest => some (.endOfSpec, rest)
  | false :: true :: true :: false :: rest => some (.baseCreatorIdentity, rest)
  | false :: true :: true :: true :: rest => some (.baseAgentIdentity, rest)
  | _ => none

private theorem decodeOneScopeToken_word (t : ScopeClauseToken) (rest : List Bool) :
    decodeOneScopeToken (scopeTokenWord t ++ rest) = some (t, rest) := by
  cases t <;> rfl

/-- Exact prefix-free decoder for self-delimiting `ScopeClauseToken` bitstreams (stops
uniquely at `.endOfSpec`, returning `(tokens, remainingBits)`). -/
def decodeScopeTokensPrefixAux : Nat → List Bool → Option (List ScopeClauseToken × List Bool)
  | 0, _ => none
  | fuel + 1, bs =>
    match decodeOneScopeToken bs with
    | none => none
    | some (.endOfSpec, rest) => some ([.endOfSpec], rest)
    | some (t, rest) =>
      match decodeScopeTokensPrefixAux fuel rest with
      | none => none
      | some (ts, rem) => some (t :: ts, rem)

/-- Prefix decoder for self-delimiting token specifications. -/
def decodeScopeTokensPrefix (bs : List Bool) : Option (List ScopeClauseToken × List Bool) :=
  decodeScopeTokensPrefixAux (bs.length + 1) bs

/-- Complete bitstream decoder for self-delimiting token specifications (requires zero
trailing bits). -/
def decodeScopeSpec (bs : List Bool) : Option (List ScopeClauseToken) :=
  match decodeScopeTokensPrefix bs with
  | some (ts, []) => some ts
  | _ => none

private theorem decodeScopeTokensPrefixAux_body (body : List ScopeClauseToken)
    (hno : ScopeClauseToken.endOfSpec ∉ body) (rest : List Bool) :
    ∀ fuel, body.length < fuel →
      decodeScopeTokensPrefixAux fuel (encodeScopeSpec (body ++ [.endOfSpec]) ++ rest) =
        some (body ++ [.endOfSpec], rest) := by
  induction body with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [List.nil_append, encodeScopeSpec, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, decodeScopeTokensPrefixAux, decodeOneScopeToken_word]
  | cons t ts ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have ht : t ≠ ScopeClauseToken.endOfSpec := fun h => hno (h ▸ List.mem_cons_self)
      have hts : ScopeClauseToken.endOfSpec ∉ ts := fun h => hno (List.mem_cons_of_mem t h)
      have hlen : ts.length < fuel' := by simp at hfuel; omega
      simp only [List.cons_append, encodeScopeSpec, List.flatMap_cons, List.append_assoc,
        decodeScopeTokensPrefixAux, decodeOneScopeToken_word]
      cases htEq : t with
      | endOfSpec => exact (ht htEq).elim
      | exclBoundaryClause | globalRule | adHocPatch | coreMonotheism | baseCreatorIdentity | baseAgentIdentity =>
        have hih := ih hts fuel' hlen
        simp only [encodeScopeSpec] at hih
        rw [hih]

/-- **Exact Round-Trip Decoding of Every Self-Delimiting Token Specification**:
For every self-delimiting `s` and every trailing bitstream `rest`, `decodeScopeTokensPrefix`
recovers `(s, rest)` uniquely, and `decodeScopeSpec (encodeScopeSpec s) = some s`. -/
theorem decodeScopeSpec_encodeScopeSpec {s : List ScopeClauseToken}
    (hs : IsSelfDelimitingSpec s) (rest : List Bool) :
    decodeScopeTokensPrefix (encodeScopeSpec s ++ rest) = some (s, rest) ∧
    decodeScopeSpec (encodeScopeSpec s) = some s := by
  rcases hs with ⟨body, hno, rfl⟩
  have hlen_body : body.length ≤ (encodeScopeSpec (body ++ [.endOfSpec])).length := by
    have hstep : ∀ xs : List ScopeClauseToken, xs.length ≤ (xs.flatMap scopeTokenWord).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have hx : 1 ≤ (scopeTokenWord x).length := by cases x <;> decide
        simp only [List.length_cons, List.flatMap_cons, List.length_append]
        omega
    have h1 := hstep (body ++ [ScopeClauseToken.endOfSpec])
    simp only [List.length_append, List.length_singleton] at h1
    change body.length ≤ ((body ++ [ScopeClauseToken.endOfSpec]).flatMap scopeTokenWord).length
    omega
  have h1 : decodeScopeTokensPrefix (encodeScopeSpec (body ++ [.endOfSpec]) ++ rest) =
      some (body ++ [.endOfSpec], rest) := by
    unfold decodeScopeTokensPrefix
    apply decodeScopeTokensPrefixAux_body body hno rest
    rw [List.length_append]
    omega
  refine ⟨h1, ?_⟩
  have h0 : decodeScopeTokensPrefix (encodeScopeSpec (body ++ [.endOfSpec])) =
      some (body ++ [.endOfSpec], []) := by
    have := decodeScopeTokensPrefixAux_body body hno []
      ((encodeScopeSpec (body ++ [.endOfSpec])).length + 1) (by omega)
    simpa [decodeScopeTokensPrefix] using this
  simp [decodeScopeSpec, h0]

private theorem prefix_of_append_prefix_append {α : Type*} {a b c d : List α}
    (h : a ++ c <+: b ++ d) : a <+: b ∨ b <+: a := by
  induction a generalizing b with
  | nil => exact Or.inl (List.nil_prefix)
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (List.nil_prefix)
    | cons y ys =>
      rcases h with ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, htail⟩
      rcases ih ⟨t, htail⟩ with h1 | h2
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)

/-- Strengthened one-direction prefix lemma (no `endOfSpec ∉ u` hypothesis required: the
empty-right-body case follows directly from codeword length `≥ 5 > 4`!). -/
private theorem flatMap_scopeTokenWord_prefix_eq :
    ∀ {u v : List ScopeClauseToken},
      ScopeClauseToken.endOfSpec ∉ v →
      encodeScopeSpec (u ++ [.endOfSpec]) <+: encodeScopeSpec (v ++ [.endOfSpec]) →
      u = v
  | [], [], _, _ => rfl
  | [], b :: v', hv, hpre => by
    have hb : b ≠ ScopeClauseToken.endOfSpec := fun heq => hv (heq ▸ List.mem_cons_self)
    simp only [encodeScopeSpec, List.nil_append, List.cons_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at hpre
    have hpre' : scopeTokenWord .endOfSpec ++ [] <+:
        scopeTokenWord b ++ (v' ++ [ScopeClauseToken.endOfSpec]).flatMap scopeTokenWord := by
      simpa using hpre
    rcases prefix_of_append_prefix_append hpre' with h1 | h2
    · exact ((scopeToken_coverage_and_prefixIncomparable.2.1 .endOfSpec b hb.symm) h1).elim
    · exact ((scopeToken_coverage_and_prefixIncomparable.2.1 b .endOfSpec hb) h2).elim
  | a :: u', [], _, hpre => by
    have hle := List.IsPrefix.length_le hpre
    have ha : 1 ≤ (scopeTokenWord a).length := by cases a <;> decide
    have hend : (scopeTokenWord .endOfSpec).length = 4 := rfl
    simp only [encodeScopeSpec, List.nil_append, List.cons_append, List.flatMap_cons,
      List.flatMap_append, List.flatMap_nil, List.append_nil, List.length_append] at hle
    omega
  | a :: u', b :: v', hv, hpre => by
    simp only [encodeScopeSpec, List.cons_append, List.flatMap_cons] at hpre
    have hab : a = b := by
      by_contra hne
      rcases prefix_of_append_prefix_append hpre with h1 | h2
      · exact (scopeToken_coverage_and_prefixIncomparable.2.1 a b hne) h1
      · exact (scopeToken_coverage_and_prefixIncomparable.2.1 b a (Ne.symm hne)) h2
    subst hab
    have htail : encodeScopeSpec (u' ++ [.endOfSpec]) <+: encodeScopeSpec (v' ++ [.endOfSpec]) :=
      (List.prefix_append_right_inj (scopeTokenWord a)).mp hpre
    have hv' : ScopeClauseToken.endOfSpec ∉ v' := fun h => hv (List.mem_cons_of_mem a h)
    rw [flatMap_scopeTokenWord_prefix_eq hv' htail]

/-- **Whole-Specification Global Prefix-Freeness Theorem**:
For ANY two distinct self-delimiting specifications `s₁ ≠ s₂` in the infinite
`ScopeClauseToken` grammar, neither encoded bitstream is a prefix of the other. -/
theorem wholeSpec_prefixFree {s₁ s₂ : List ScopeClauseToken}
    (h₁ : IsSelfDelimitingSpec s₁) (h₂ : IsSelfDelimitingSpec s₂) (hne : s₁ ≠ s₂) :
    ¬ (encodeScopeSpec s₁ <+: encodeScopeSpec s₂) ∧
    ¬ (encodeScopeSpec s₂ <+: encodeScopeSpec s₁) := by
  rcases h₁ with ⟨u, hu, rfl⟩
  rcases h₂ with ⟨v, hv, rfl⟩
  refine ⟨fun h => hne ?_, fun h => hne ?_⟩
  · rw [flatMap_scopeTokenWord_prefix_eq hv h]
  · rw [flatMap_scopeTokenWord_prefix_eq hu h]

/-- Every base, global-rule, and ad-hoc patch specification is self-delimiting. -/
theorem scopeSpecs_selfDelimiting (side : Hinge3Side) (b k : Nat) :
    IsSelfDelimitingSpec (baseScopeSpec side) ∧
    IsSelfDelimitingSpec (globalRuleScopeSpec side b) ∧
    IsSelfDelimitingSpec (adHocPatchScopeSpec side k) := by
  refine ⟨⟨[.coreMonotheism, sideBaseToken side], ?_, rfl⟩,
          ⟨[.coreMonotheism, sideBaseToken side, .globalRule] ++ List.replicate b .exclBoundaryClause, ?_, rfl⟩,
          ⟨[.coreMonotheism, sideBaseToken side] ++ List.replicate k .adHocPatch, ?_, rfl⟩⟩
  · cases side <;> simp [sideBaseToken]
  · intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at h
    cases side <;> simp [sideBaseToken] at h
  · intro h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at h
    cases side <;> simp [sideBaseToken] at h

/-- **Strict Injectivity of Ordered-Hierarchy Prefixes (`Fin 4`)**:
Advancing `n : Fin 4` positions along the fixed public hierarchy produces distinct
bitstrings and exact round-trip decoding on BOTH sides. -/
theorem registeredOrderedSpec_injective_and_decodable :
    (∀ n₁ n₂ : Fin 4,
      encodeScopeSpec (creatorRegisteredOrderedSpec n₁) =
        encodeScopeSpec (creatorRegisteredOrderedSpec n₂) → n₁ = n₂) ∧
    (∀ n₁ n₂ : Fin 4,
      encodeScopeSpec (agentRegisteredOrderedSpec n₁) =
        encodeScopeSpec (agentRegisteredOrderedSpec n₂) → n₁ = n₂) ∧
    (∀ n : Fin 4,
      decodeScopeSpec (encodeScopeSpec (creatorRegisteredOrderedSpec n)) =
        some (creatorRegisteredOrderedSpec n) ∧
      decodeScopeSpec (encodeScopeSpec (agentRegisteredOrderedSpec n)) =
        some (agentRegisteredOrderedSpec n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n₁ n₂ heq
    fin_cases n₁ <;> fin_cases n₂ <;> first | rfl | (exfalso; revert heq; decide)
  · intro n₁ n₂ heq
    fin_cases n₁ <;> fin_cases n₂ <;> first | rfl | (exfalso; revert heq; decide)
  · intro n
    exact ⟨(decodeScopeSpec_encodeScopeSpec (scopeSpecs_selfDelimiting .creator _ 0).2.1 []).2,
           (decodeScopeSpec_encodeScopeSpec (scopeSpecs_selfDelimiting .commissionedAgent _ 0).2.1 []).2⟩

/-- **Exact Codebook Prefix-Freeness, Exact Kraft Sum `= 1`, and Whole-Spec Kraft Validity**:
1. The 7-token codebook `scopeClauseCodebook` is `IsPrefixFree`, has exact Kraft sum `= 1`,
   and induces a normalized `IsProbabilityOn` coding prior.
2. Any finite deduplicated list `specs` of self-delimiting specifications from the infinite
   grammar encodes to a prefix-free binary codebook whose Kraft sum is `≤ 1`. -/
theorem scopeClause_codebook_and_wholeSpec_kraft_valid :
    IsPrefixFree scopeClauseCodebook ∧
    (scopeClauseCodebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 ∧
    IsProbabilityOn scopeClauseCodebook.toFinset (fun w => codingPrior w.length) ∧
    (∀ specs : List (List ScopeClauseToken),
      specs.Nodup →
      (∀ s ∈ specs, IsSelfDelimitingSpec s) →
      IsPrefixFree (specs.map encodeScopeSpec) ∧
      ((specs.map encodeScopeSpec).map (fun w => (1 / 2 : ℝ) ^ w.length)).sum ≤ 1) := by
  have hfree : IsPrefixFree scopeClauseCodebook := canonicalScopeWordMap.prefixFree
  have hkraftEq : (scopeClauseCodebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 :=
    le_antisymm (kraft_inequality hfree) (by
      norm_num [scopeClauseCodebook, SymmetricScopeWordMap.codebook, canonicalScopeWordMap,
        allScopeClauseTokens, scopeTokenWord])
  have hprob : IsProbabilityOn scopeClauseCodebook.toFinset (fun w => codingPrior w.length) :=
    (codingPrior_isProbabilityOn_iff hfree.nodup).2 hkraftEq
  refine ⟨hfree, hkraftEq, hprob, ?_⟩
  intro specs hnodup hsd
  have hpf : IsPrefixFree (specs.map encodeScopeSpec) := by
    unfold IsPrefixFree
    rw [List.pairwise_map]
    induction specs with
    | nil => exact List.Pairwise.nil
    | cons s rest ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.pairwise_cons]
      refine ⟨fun s' hs' => ?_, ih hnodup.2 (fun x hx => hsd x (List.mem_cons_of_mem s hx))⟩
      have hne : s ≠ s' := fun heq => hnodup.1 (heq ▸ hs')
      exact wholeSpec_prefixFree (hsd s List.mem_cons_self)
        (hsd s' (List.mem_cons_of_mem s hs')) hne
  exact ⟨hpf, kraft_inequality hpf⟩

/-- Exact canonical bit-length formulas for base (`12`), global-rule (`15 + b`), and
ad-hoc patch (`12 + 3 * k`) specifications, identical for both sides. -/
theorem scopeSpecBits_exact (side : Hinge3Side) (b k : Nat) :
    scopeSpecBits (baseScopeSpec side) = 12 ∧
    scopeSpecBits (globalRuleScopeSpec side b) = 15 + b ∧
    scopeSpecBits (adHocPatchScopeSpec side k) = 12 + 3 * k := by
  have hp := parametric_symmetric_prefix_code_laws canonicalScopeWordMap side b 0 0 k
  refine ⟨hp.2.1, ?_, ?_⟩
  · simpa [scopeSpecBits, SymmetricScopeWordMap.cCore, SymmetricScopeWordMap.cRule,
      SymmetricScopeWordMap.cExcl, canonicalScopeWordMap, scopeTokenWord] using hp.2.2.1
  · have h := hp.2.2.2.1
    change scopeSpecBits (adHocPatchScopeSpec side k) = 12 + k * 3 at h
    omega

/-- **Exact Global-Rule vs. Ad-Hoc Crossover Theorem**:
1. Parametric prefix-code form for ANY valid `W : SymmetricScopeWordMap` and `0 < k`:
   `specBitsWith W (globalRuleScopeSpec side b) < specBitsWith W (adHocPatchScopeSpec side k) ↔ W.cRule + b * W.cExcl < k * W.cPatch`.
2. Canonical `ScopeClauseToken` instantiation (`L_core = 12, c_rule = 3, c_excl = 1, c_patch = 3`). -/
theorem global_rule_beats_adhoc_iff (W : SymmetricScopeWordMap) (side : Hinge3Side)
    (b k : Nat) (hk : 0 < k) :
    (specBitsWith W (globalRuleScopeSpec side b) < specBitsWith W (adHocPatchScopeSpec side k) ↔
      W.cRule + b * W.cExcl < k * W.cPatch) ∧
    (scopeSpecBits (globalRuleScopeSpec side b) < scopeSpecBits (adHocPatchScopeSpec side k) ↔
      cRuleBits + b * cExclBits < k * cPatchBits) :=
  ⟨(parametric_symmetric_prefix_code_laws W side b 0 0 k).2.2.2.2.1 hk,
   (parametric_symmetric_prefix_code_laws canonicalScopeWordMap side b 0 0 k).2.2.2.2.1 hk⟩

/-- **Anti-Bias Symmetry Theorem (`symmetric_boundary_cancellation`)**:
Specialization of `parametric_symmetric_prefix_code_laws` to `canonicalScopeWordMap`
(`c_excl = 1 > 0`, `c_rule = 3`, equal base costs `12`):
1. Both sides' global-rule specifications differ solely by `b_C - b_A` bits (zero bias).
2. Whenever `b_C = b_A`, `scopeExtraBits = 0`.
3. Whenever `b_A < b_C`, `0 < scopeExtraBits` (tilts strictly against Creator).
4. Whenever `b_C < b_A`, `scopeExtraBits < 0` (tilts strictly against Agent).
5. One-sided clauses are exact mirror negatives: `3 + b_C` vs. `-(3 + b_A)`. -/
theorem symmetric_boundary_cancellation (b_C b_A : Nat) :
    scopeExtraBits (creatorScopeSpec b_C) (agentScopeSpec b_A) = (b_C : Int) - (b_A : Int) ∧
    (b_C = b_A → scopeExtraBits (creatorScopeSpec b_C) (agentScopeSpec b_A) = 0) ∧
    (b_A < b_C → 0 < scopeExtraBits (creatorScopeSpec b_C) (agentScopeSpec b_A)) ∧
    (b_C < b_A → scopeExtraBits (creatorScopeSpec b_C) (agentScopeSpec b_A) < 0) ∧
    scopeExtraBits (creatorScopeSpec b_C) agentBaseSpec = 3 + (b_C : Int) ∧
    scopeExtraBits creatorBaseSpec (agentScopeSpec b_A) = -(3 + (b_A : Int)) := by
  have hp := parametric_symmetric_prefix_code_laws canonicalScopeWordMap .creator 0 b_C b_A 1
  have hexcl : canonicalScopeWordMap.cExcl = 1 := rfl
  have hrule : canonicalScopeWordMap.cRule = 3 := rfl
  have hdiff : scopeExtraBits (creatorScopeSpec b_C) (agentScopeSpec b_A) = (b_C : Int) - (b_A : Int) := by
    simpa [scopeExtraBits, hexcl] using hp.2.2.2.2.2.1
  have hstrict := hp.2.2.2.2.2.2.1 (by omega)
  refine ⟨hdiff, fun h => by rw [hdiff, h]; omega,
    fun h => hstrict.1.mp h, fun h => hstrict.2.mp h, ?_, ?_⟩
  · simpa [scopeExtraBits, hrule, hexcl] using hp.2.2.2.2.2.2.2.1
  · simpa [scopeExtraBits, hrule, hexcl] using hp.2.2.2.2.2.2.2.2

/-! ## Section 1B: Injective Named-Subset & Named-Passage Prefix-Free Encoder (`NamedScopeSpec`) -/

/-- Canonical named-identity specification preserving EVERY distinct boundary identifier
(`Finset (Fin 3)`, duplicate-free!) and EVERY distinct patched passage identifier
(`Finset (Fin 8)` with `Nonempty`, requiring `0 < k` and duplicate-free!):
- `base side`: minimal base theory (`12` bits).
- `globalRule side bounds`: unified global rule plus a duplicate-free subset `bounds` of
  the 3 registered named boundaries (`15 + 3 * bounds.card` bits; each distinct named
  boundary carries its own 2-bit identifier plus 1 continuation bit).
- `adHocPatches side passages hne`: nonempty duplicate-free subset of named patched
  passages (`12 + 4 * passages.card` bits; each distinct named passage carries its own
  3-bit identifier plus 1 continuation bit). -/
inductive NamedScopeSpec where
  | base (side : Hinge3Side)
  | globalRule (side : Hinge3Side) (bounds : Finset (Fin 3))
  | adHocPatches (side : Hinge3Side) (passages : Finset (Fin 8)) (hne : passages.Nonempty)
  deriving DecidableEq

/-- Exact 2-bit encoding of `Fin 3` (`00, 01, 10`). -/
def fin3Bits : Fin 3 → List Bool
  | ⟨0, _⟩ => [false, false]
  | ⟨1, _⟩ => [false, true]
  | ⟨2, _⟩ => [true, false]

/-- Exact 2-bit prefix decoder for `Fin 3`. -/
def decodeFin3Prefix : List Bool → Option (Fin 3 × List Bool)
  | false :: false :: rest => some (0, rest)
  | false :: true :: rest => some (1, rest)
  | true :: false :: rest => some (2, rest)
  | _ => none

/-- Exact 3-bit encoding of `Fin 8` (`000` through `111`). -/
def fin8Bits (i : Fin 8) : List Bool :=
  [i.val / 4 == 1, (i.val / 2) % 2 == 1, i.val % 2 == 1]

/-- Exact 3-bit prefix decoder for `Fin 8`. -/
def decodeFin8Prefix : List Bool → Option (Fin 8 × List Bool)
  | b2 :: b1 :: b0 :: rest =>
    let n := (if b2 then 4 else 0) + (if b1 then 2 else 0) + (if b0 then 1 else 0)
    if h : n < 8 then some (⟨n, h⟩, rest) else none
  | _ => none

private theorem decodeFin3Prefix_bits (i : Fin 3) (rest : List Bool) :
    decodeFin3Prefix (fin3Bits i ++ rest) = some (i, rest) := by
  fin_cases i <;> rfl

private theorem decodeFin8Prefix_bits (i : Fin 8) (rest : List Bool) :
    decodeFin8Prefix (fin8Bits i ++ rest) = some (i, rest) := by
  fin_cases i <;> rfl

/-- Prefix-free encoding of a sorted list of `Fin 3` boundary IDs:
`1 + 3 * l.length` bits (`true` + 2-bit ID per entry, terminated by `false`). -/
def encodeFin3List : List (Fin 3) → List Bool
  | [] => [false]
  | i :: rest => true :: (fin3Bits i ++ encodeFin3List rest)

/-- Prefix decoder for `encodeFin3List`. -/
def decodeFin3ListAux : Nat → List Bool → Option (List (Fin 3) × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
    match decodeFin3Prefix rest with
    | none => none
    | some (i, rest') =>
      match decodeFin3ListAux fuel rest' with
      | none => none
      | some (is, rem) => some (i :: is, rem)
  | _ + 1, [] => none

/-- Prefix-free encoding of a NONEMPTY sorted list of `Fin 8` passage IDs:
`4 * (1 + rest.length)` bits (3-bit ID + continuation flag `true`/`false` per entry). -/
def encodeFin8Nonempty : Fin 8 → List (Fin 8) → List Bool
  | i, [] => fin8Bits i ++ [false]
  | i, j :: rest => fin8Bits i ++ (true :: encodeFin8Nonempty j rest)

/-- Prefix decoder for `encodeFin8Nonempty`. -/
def decodeFin8NonemptyAux : Nat → List Bool → Option (List (Fin 8) × List Bool)
  | 0, _ => none
  | fuel + 1, bs =>
    match decodeFin8Prefix bs with
    | none => none
    | some (i, false :: rest) => some ([i], rest)
    | some (i, true :: rest) =>
      match decodeFin8NonemptyAux fuel rest with
      | none => none
      | some (is, rem) => some (i :: is, rem)
    | some (_, []) => none

/-- Shared 9-bit monotheism core prefix + 1-bit hypothesis-side header (`10` bits total,
identical length on both Creator and Agent sides). -/
def namedSideHeader (side : Hinge3Side) : List Bool :=
  List.replicate 9 false ++ [match side with | .creator => false | .commissionedAgent => true]

/-- Non-dependent wrapper encoding a sorted list of `Fin 8` passage IDs (used on nonempty
lists inside `encodeNamedScopeSpec`). -/
def encodeFin8List : List (Fin 8) → List Bool
  | [] => []
  | i :: rest => encodeFin8Nonempty i rest

/-- Canonical prefix-free binary encoding of `NamedScopeSpec` preserving every boundary
and passage identity injectively:
- `base`: `10 + 2 = 12` bits
- `globalRule side bounds`: `10 + 4 + (1 + 3 * bounds.card) = 15 + 3 * bounds.card` bits
- `adHocPatches side passages hne`: `10 + 2 + 4 * passages.card = 12 + 4 * passages.card` bits. -/
def encodeNamedScopeSpec : NamedScopeSpec → List Bool
  | .base side => namedSideHeader side ++ [false, false]
  | .globalRule side bounds =>
    namedSideHeader side ++ [true, false, false, false] ++
      encodeFin3List (bounds.sort (· ≤ ·))
  | .adHocPatches side passages _ =>
    namedSideHeader side ++ [false, true] ++ encodeFin8List (passages.sort (· ≤ ·))

/-- Exact bit length of a `NamedScopeSpec`. -/
def namedSpecBits (x : NamedScopeSpec) : Nat := (encodeNamedScopeSpec x).length

/-- Exact signed bit difference between two `NamedScopeSpec`s. -/
def namedExtraBits (creatorSpec agentSpec : NamedScopeSpec) : Int :=
  (namedSpecBits creatorSpec : Int) - (namedSpecBits agentSpec : Int)

/-- Prefix decoder recovering `(x, rest)` uniquely from `encodeNamedScopeSpec x ++ rest`. -/
def decodeNamedPrefix (bs : List Bool) : Option (NamedScopeSpec × List Bool) :=
  match bs.take 9, bs.drop 9 with
  | [false, false, false, false, false, false, false, false, false], sideBit :: modeRest =>
    let side : Hinge3Side := if sideBit then .commissionedAgent else .creator
    match modeRest with
    | false :: false :: rem => some (.base side, rem)
    | true :: false :: false :: false :: rem =>
      match decodeFin3ListAux (rem.length + 1) rem with
      | some (is, tail) => some (.globalRule side is.toFinset, tail)
      | none => none
    | false :: true :: rem =>
      match decodeFin8NonemptyAux (rem.length + 1) rem with
      | some (i :: is, tail) =>
        some (.adHocPatches side (i :: is).toFinset ⟨i, by simp⟩, tail)
      | _ => none
    | _ => none
  | _, _ => none

/-- Full bitstream decoder for `NamedScopeSpec` (requires zero trailing bits). -/
def decodeNamedScopeSpec (bs : List Bool) : Option NamedScopeSpec :=
  match decodeNamedPrefix bs with
  | some (x, []) => some x
  | _ => none

private theorem encodeFin3List_length (l : List (Fin 3)) :
    (encodeFin3List l).length = 1 + 3 * l.length := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
    have hi : (fin3Bits i).length = 2 := by fin_cases i <;> rfl
    simp only [encodeFin3List, List.length_cons, List.length_append, hi, ih]
    omega

private theorem encodeFin8Nonempty_length (i : Fin 8) (rest : List (Fin 8)) :
    (encodeFin8Nonempty i rest).length = 4 * (rest.length + 1) := by
  induction rest generalizing i with
  | nil =>
    have hi : (fin8Bits i).length = 3 := by fin_cases i <;> rfl
    simp [encodeFin8Nonempty, hi]
  | cons j tail ih =>
    have hi : (fin8Bits i).length = 3 := by fin_cases i <;> rfl
    simp only [encodeFin8Nonempty, List.length_append, List.length_cons, hi, ih j]
    omega

private theorem decodeFin3ListAux_encode (l : List (Fin 3)) (rest : List Bool) :
    ∀ fuel, l.length < fuel →
      decodeFin3ListAux fuel (encodeFin3List l ++ rest) = some (l, rest) := by
  induction l with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' => rfl
  | cons i is ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlen : is.length < fuel' := by simp at hfuel; omega
      simp only [encodeFin3List, List.cons_append, List.append_assoc, decodeFin3ListAux,
        decodeFin3Prefix_bits, ih fuel' hlen]

private theorem decodeFin8NonemptyAux_encode (i : Fin 8) (is : List (Fin 8)) (rest : List Bool) :
    ∀ fuel, is.length < fuel →
      decodeFin8NonemptyAux fuel (encodeFin8Nonempty i is ++ rest) = some (i :: is, rest) := by
  induction is generalizing i with
  | nil =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [encodeFin8Nonempty, List.append_assoc, List.cons_append, List.nil_append,
        decodeFin8NonemptyAux, decodeFin8Prefix_bits]
  | cons j js ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hlen : js.length < fuel' := by simp at hfuel; omega
      simp only [encodeFin8Nonempty, List.append_assoc, List.cons_append,
        decodeFin8NonemptyAux, decodeFin8Prefix_bits, ih j fuel' hlen]

/-- **Exact Injective Prefix Decoding & Global Prefix-Freeness of `NamedScopeSpec`**:
1. For every `x : NamedScopeSpec` and trailing bits `rest`, `decodeNamedPrefix` recovers
   `(x, rest)` identically, and `decodeNamedScopeSpec (encodeNamedScopeSpec x) = some x`.
2. Any two distinct `NamedScopeSpec` values `x₁ ≠ x₂` have prefix-incomparable bitstrings
   (hence every finite duplicate-free list of named specifications satisfies Kraft `≤ 1`).
3. Distinct singleton named boundaries (`{excludeSupremeAngels}` vs. `{excludeHumanMartyrs}`)
   produce strictly distinct bitstrings, and repeating a boundary inside a `Finset` never
   double-charges. -/
theorem namedScopeSpec_injective_decoding_and_prefixFree :
    (∀ (x : NamedScopeSpec) (rest : List Bool),
      decodeNamedPrefix (encodeNamedScopeSpec x ++ rest) = some (x, rest) ∧
      decodeNamedScopeSpec (encodeNamedScopeSpec x) = some x) ∧
    (∀ x₁ x₂ : NamedScopeSpec, x₁ ≠ x₂ →
      ¬ (encodeNamedScopeSpec x₁ <+: encodeNamedScopeSpec x₂)) ∧
    encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeSupremeAngels}) ≠
      encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeHumanMartyrs}) ∧
    encodeNamedScopeSpec (.globalRule .commissionedAgent
        {agentBoundaryId .excludeSupremeAngels, agentBoundaryId .excludeSupremeAngels}) =
      encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeSupremeAngels}) ∧
    encodeNamedScopeSpec (.adHocPatches .commissionedAgent {0} ⟨0, by simp⟩) ≠
      encodeNamedScopeSpec (.adHocPatches .commissionedAgent {1} ⟨1, by simp⟩) := by
  have hdec : ∀ (x : NamedScopeSpec) (rest : List Bool),
      decodeNamedPrefix (encodeNamedScopeSpec x ++ rest) = some (x, rest) := by
    intro x rest
    cases x with
    | base side =>
      cases side <;> rfl
    | globalRule side bounds =>
      have hlen : (bounds.sort (· ≤ ·)).length <
          (encodeFin3List (bounds.sort (· ≤ ·))).length + rest.length + 1 := by
        rw [encodeFin3List_length]
        omega
      have hfin : (bounds.sort (· ≤ ·)).toFinset = bounds := by
        ext a; simp
      have hbody := decodeFin3ListAux_encode (bounds.sort (· ≤ ·)) rest
        ((encodeFin3List (bounds.sort (· ≤ ·))).length + rest.length + 1) hlen
      cases side <;>
        simp [encodeNamedScopeSpec, namedSideHeader, decodeNamedPrefix, hbody, hfin]
    | adHocPatches side passages hne =>
      cases hsort : passages.sort (· ≤ ·) with
      | nil =>
        rcases hne with ⟨a, ha⟩
        have hmem : a ∈ passages.sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr ha
        rw [hsort] at hmem
        exact (List.not_mem_nil hmem).elim
      | cons i is =>
        have hlen : is.length < (encodeFin8Nonempty i is).length + rest.length + 1 := by
          rw [encodeFin8Nonempty_length]
          omega
        have hfin : insert i is.toFinset = passages := by
          ext a
          have hm : a ∈ passages.sort (· ≤ ·) ↔ a ∈ passages := Finset.mem_sort (r := (· ≤ ·))
          rw [← hm, hsort]
          simp
        have hbody := decodeFin8NonemptyAux_encode i is rest
          ((encodeFin8Nonempty i is).length + rest.length + 1) hlen
        cases side <;>
          simp [encodeNamedScopeSpec, namedSideHeader, encodeFin8List, hsort, decodeNamedPrefix,
            hbody, hfin]
  have hpref : ∀ x₁ x₂ : NamedScopeSpec, x₁ ≠ x₂ →
      ¬ (encodeNamedScopeSpec x₁ <+: encodeNamedScopeSpec x₂) := by
    intro x₁ x₂ hne hpre
    rcases hpre with ⟨rest, hrest⟩
    have h1 := hdec x₁ rest
    have h2 := hdec x₂ []
    rw [hrest] at h1
    rw [List.append_nil] at h2
    rw [h1] at h2
    injection h2 with hp
    exact hne (congrArg Prod.fst hp)
  have hneq1 :
      encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeSupremeAngels}) ≠
        encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeHumanMartyrs}) := by
    intro heq
    have hne : NamedScopeSpec.globalRule .commissionedAgent {agentBoundaryId .excludeSupremeAngels} ≠
        NamedScopeSpec.globalRule .commissionedAgent {agentBoundaryId .excludeHumanMartyrs} := by
      intro h
      injection h with _ hset
      exact (by decide : ({agentBoundaryId .excludeSupremeAngels} : Finset (Fin 3)) ≠
        {agentBoundaryId .excludeHumanMartyrs}) hset
    exact hpref _ _ hne ⟨[], by simp [heq]⟩
  have hdup :
      encodeNamedScopeSpec (.globalRule .commissionedAgent
          {agentBoundaryId .excludeSupremeAngels, agentBoundaryId .excludeSupremeAngels}) =
        encodeNamedScopeSpec (.globalRule .commissionedAgent {agentBoundaryId .excludeSupremeAngels}) := by
    have hset : ({agentBoundaryId .excludeSupremeAngels, agentBoundaryId .excludeSupremeAngels} : Finset (Fin 3)) =
        {agentBoundaryId .excludeSupremeAngels} := by decide
    rw [hset]
  have hneq2 :
      encodeNamedScopeSpec (.adHocPatches .commissionedAgent {0} ⟨0, by simp⟩) ≠
        encodeNamedScopeSpec (.adHocPatches .commissionedAgent {1} ⟨1, by simp⟩) := by
    intro heq
    have hne : NamedScopeSpec.adHocPatches .commissionedAgent {0} ⟨0, by simp⟩ ≠
        NamedScopeSpec.adHocPatches .commissionedAgent {1} ⟨1, by simp⟩ := by
      intro h
      injection h with _ hset
      exact (by decide : ({0} : Finset (Fin 8)) ≠ {1}) hset
    exact hpref _ _ hne ⟨[], by simp [heq]⟩
  refine ⟨fun x rest => ⟨hdec x rest, by
      have h0 := hdec x []
      simp only [List.append_nil] at h0
      simp [decodeNamedScopeSpec, h0]⟩, hpref, hneq1, hdup, hneq2⟩

/-- Exact bit lengths, crossover, and symmetric signed bit differences for `NamedScopeSpec`:
- `namedSpecBits (.base side) = 12`
- `namedSpecBits (.globalRule side B) = 15 + 3 * B.card`
- `namedSpecBits (.adHocPatches side P hne) = 12 + 4 * P.card`
- `namedExtraBits (.globalRule .creator B_C) (.globalRule .commissionedAgent B_A) = 3 * (B_C.card - B_A.card)`
- Global rule strictly beats `P.card` distinct named ad-hoc patches iff `3 + 3 * B.card < 4 * P.card`. -/
theorem namedScopeSpec_lengths_and_symmetry (side : Hinge3Side)
    (B B_C B_A : Finset (Fin 3)) (P : Finset (Fin 8)) (hne : P.Nonempty) :
    namedSpecBits (.base side) = 12 ∧
    namedSpecBits (.globalRule side B) = 15 + 3 * B.card ∧
    namedSpecBits (.adHocPatches side P hne) = 12 + 4 * P.card ∧
    (namedSpecBits (.globalRule side B) < namedSpecBits (.adHocPatches side P hne) ↔
      3 + 3 * B.card < 4 * P.card) ∧
    namedExtraBits (.globalRule .creator B_C) (.globalRule .commissionedAgent B_A) =
      3 * ((B_C.card : Int) - (B_A.card : Int)) ∧
    namedExtraBits (.globalRule .creator B_C) (.base .commissionedAgent) =
      3 + 3 * (B_C.card : Int) ∧
    namedExtraBits (.base .creator) (.globalRule .commissionedAgent B_A) =
      -(3 + 3 * (B_A.card : Int)) := by
  have hbase : ∀ s : Hinge3Side, namedSpecBits (.base s) = 12 := by
    intro s; cases s <;> decide
  have hglob : ∀ (s : Hinge3Side) (S : Finset (Fin 3)),
      namedSpecBits (.globalRule s S) = 15 + 3 * S.card := by
    intro s S
    have hcard : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (r := (· ≤ ·))
    have hhdr : (namedSideHeader s).length = 10 := by cases s <;> decide
    unfold namedSpecBits encodeNamedScopeSpec
    simp only [List.length_append, hhdr, encodeFin3List_length, hcard, List.length_cons,
      List.length_nil]
    omega
  have hadhoc : namedSpecBits (.adHocPatches side P hne) = 12 + 4 * P.card := by
    have hhdr : (namedSideHeader side).length = 10 := by cases side <;> decide
    unfold namedSpecBits encodeNamedScopeSpec
    simp only [List.length_append, hhdr]
    cases hsort : P.sort (· ≤ ·) with
    | nil =>
      rcases hne with ⟨a, ha⟩
      have hmem : a ∈ P.sort (· ≤ ·) := (Finset.mem_sort (r := (· ≤ ·))).mpr ha
      rw [hsort] at hmem
      exact (List.not_mem_nil hmem).elim
    | cons i is =>
      have hcard : is.length + 1 = P.card := by
        have hlen : (P.sort (· ≤ ·)).length = P.card := Finset.length_sort (r := (· ≤ ·))
        rw [hsort] at hlen
        simpa using hlen
      simp only [encodeFin8List, encodeFin8Nonempty_length, hcard, List.length_cons, List.length_nil]
  refine ⟨hbase side, hglob side B, hadhoc, ?_, ?_, ?_, ?_⟩
  · rw [hglob side B, hadhoc]; omega
  · unfold namedExtraBits
    rw [hglob .creator B_C, hglob .commissionedAgent B_A]
    push_cast; ring
  · unfold namedExtraBits
    rw [hglob .creator B_C, hbase .commissionedAgent]
    push_cast; ring
  · unfold namedExtraBits
    rw [hbase .creator, hglob .commissionedAgent B_A]
    push_cast; ring

/-- **Exact Backward-Compatibility & Symmetric Generalization of `mdlCodebook`**:
Links directly to `Hinge3EmpiricalAndMDLCalibration.mdlCodebook_prefixFree_and_kraft_exact`,
showing that the flat 8-token `mdlCodebook` bit lengths `[12, 15, 12, 15, 18]` and signed
bit differences `[3, 0, -3, 0]` match our ordered-hierarchy grammar at `b = 0` (and
3-step Agent `b_A = 3`, where the old 18-bit spec paid for a super-angelic sort while the
new 18-bit spec advances all three canonical exclusion-boundary steps), while preserving
exact zero-bias cancellation at every equal boundary count `b`. -/
theorem scopeGrammar_extends_flat_mdlCodebook_symmetrically :
    IsPrefixFree mdlCodebook ∧
    (mdlCodebook.map (fun w => (1 / 2 : ℝ) ^ w.length)).sum = 1 ∧
    [creatorBaseSpec, creatorScopeSpec 0, agentBaseSpec, agentScopeSpec 0,
      agentRegisteredOrderedSpec ⟨3, by decide⟩].map scopeSpecBits =
    [specCreatorSimple, specCreatorTwoNatures, specAgentStrictMonotheism,
      specAgentCulticExceptionMinimal, specAgentSuperAngelicCulticException].map specBits ∧
    scopeExtraBits (creatorScopeSpec 0) agentBaseSpec =
      mdlExtraBits_creatorTwoNatures_vs_agentStrict ∧
    scopeExtraBits (creatorScopeSpec 0) (agentScopeSpec 0) =
      mdlExtraBits_creatorTwoNatures_vs_agentCulticExceptionMinimal ∧
    scopeExtraBits (creatorScopeSpec 0) (agentRegisteredOrderedSpec ⟨3, by decide⟩) =
      mdlExtraBits_creatorTwoNatures_vs_agentSuperAngelicCulticException ∧
    scopeExtraBits creatorBaseSpec agentBaseSpec =
      mdlExtraBits_creatorSimple_vs_agentStrict ∧
    (∀ b : Nat, scopeExtraBits (creatorScopeSpec b) (agentScopeSpec b) = 0) := by
  have hflat := mdlCodebook_prefixFree_and_kraft_exact
  have hsym0 := symmetric_boundary_cancellation 0 0
  have hsym03 := symmetric_boundary_cancellation 0 3
  refine ⟨hflat.1, hflat.2.1, ?_, ?_, ?_, ?_, ?_,
    fun b => (symmetric_boundary_cancellation b b).2.1 rfl⟩
  · rw [hflat.2.2.2.1]
    decide
  · rw [hflat.2.2.2.2.1, hsym0.2.2.2.2.1]
    rfl
  · rw [hflat.2.2.2.2.2.1, hsym0.2.1 rfl]
  · rw [hflat.2.2.2.2.2.2.1]
    simpa [agentRegisteredOrderedSpec, canonicalAgentPrefix, canonicalAgentHierarchy] using hsym03.1
  · rw [hflat.2.2.2.2.2.2.2]
    decide

/-- **Scope-Invariance vs. Boundary-Sensitivity Theorem**:
1. Once `k ≥ 2` homogeneous passages are governed by a global rule (`b = 0`), adding
   further passages of the same class costs `0` extra rule bits (strictly beating `k`
   ad-hoc patches for every `k ≥ 2`).
2. Advancing `b₂` additional positions along the fixed hierarchy adds `b₂ * cExclBits` bits.
3. Both in the ordered-hierarchy model (`c_excl = 1`, `c_patch = 3`) AND in the injective
   named-subset / named-passage model (`c_excl_named = 3`, `c_patch_named = 4`):
   - Creator's 3 limitation passages (`Mark 13:32`, `Matt 24:36`, `John 14:28`) are beaten
     strictly by a global two-natures rule with `0`, `1`, or `2` boundaries,
   - Agent's 6 worship witnesses (`Rev 5`, `Pliny`, `Polycarp`, `Alexamenos`,
     `Kefar Othnay`, `Melito`) are beaten strictly by a global cultic-exception rule even
     after paying all 3 distinct monotheistic exclusion boundaries (`18 < 30` ordered;
     `24 < 36` named!).
4. Live `LogicEngine.computeSymmetricHinge3ExtraBits` returns `-3` for both the 2-witness
   and 6-witness Agent cultic-exception lists (confirming why flat pricing is `O(1)` across
   homogeneous witnesses while omitting exclusion-boundary complexity). -/
theorem scope_invariance_vs_boundary_sensitivity :
    (∀ side k, 2 ≤ k →
      scopeSpecBits (globalRuleScopeSpec side 0) < scopeSpecBits (adHocPatchScopeSpec side k)) ∧
    (∀ side b₁ b₂,
      scopeSpecBits (globalRuleScopeSpec side (b₁ + b₂)) =
        scopeSpecBits (globalRuleScopeSpec side b₁) + b₂ * cExclBits) ∧
    scopeSpecBits (creatorRegisteredOrderedSpec ⟨0, by decide⟩) <
      scopeSpecBits (adHocPatchScopeSpec .creator 3) ∧
    scopeSpecBits (creatorRegisteredOrderedSpec ⟨1, by decide⟩) <
      scopeSpecBits (adHocPatchScopeSpec .creator 3) ∧
    scopeSpecBits (agentRegisteredOrderedSpec ⟨3, by decide⟩) <
      scopeSpecBits (adHocPatchScopeSpec .commissionedAgent 6) ∧
    namedSpecBits (.globalRule .commissionedAgent (Finset.univ : Finset (Fin 3))) <
      namedSpecBits (.adHocPatches .commissionedAgent {0, 1, 2, 3, 4, 5} ⟨0, by simp⟩) ∧
    computeSymmetricHinge3ExtraBits
      ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION"] = -3 ∧
    computeSymmetricHinge3ExtraBits
      ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION",
       "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION", "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION",
       "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION", "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"] = -3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro side k hk
    exact (global_rule_beats_adhoc_iff canonicalScopeWordMap side 0 k (by omega)).2.mpr (by
      change 3 + 0 * 1 < k * 3
      omega)
  · intro side b₁ b₂
    rw [(scopeSpecBits_exact side (b₁ + b₂) 0).2.1, (scopeSpecBits_exact side b₁ 0).2.1]
    change 15 + (b₁ + b₂) = 15 + b₁ + b₂ * 1
    omega
  · exact (global_rule_beats_adhoc_iff canonicalScopeWordMap .creator 0 3 (by decide)).2.mpr (by decide)
  · exact (global_rule_beats_adhoc_iff canonicalScopeWordMap .creator 1 3 (by decide)).2.mpr (by decide)
  · exact (global_rule_beats_adhoc_iff canonicalScopeWordMap .commissionedAgent 3 6 (by decide)).2.mpr
      (by decide)
  · have hns := namedScopeSpec_lengths_and_symmetry .commissionedAgent
      (Finset.univ : Finset (Fin 3)) ∅ ∅ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) ⟨0, by simp⟩
    exact hns.2.2.2.1.mpr (by decide)

/-! ## Section 2: Exact Tipping-Point Characterization Across All 11 Hinge 3 Cells -/

/-- Package two `ScopeClauseToken` specifications into `CreatorVsCommissionedAgentHinge.SignedCodeLengths`. -/
def scopeSignedCodeLengths (creatorSpec agentSpec : List ScopeClauseToken) : SignedCodeLengths where
  creatorBits := scopeSpecBits creatorSpec
  agentBits := scopeSpecBits agentSpec

/-- **Exact Real-Valued Signed-Odds Crossover (`scope_signedOdds_crossover_iff`)**:
Directly connects our prefix-free `ScopeClauseToken` grammar to
`CreatorVsCommissionedAgentHinge.signedOdds_eq` on `ℝ`, proving that posterior odds equal
`BF_total * 2^(-Δ)` where `Δ = scopeExtraBits sC sA` and cross `1` precisely where
`BF_total` crosses `2^Δ`. -/
theorem scope_signedOdds_crossover_iff {ι : Type*} (I : Inquiry ι) (D : Dossier ι)
    (sC sA : List ScopeClauseToken) :
    let L := scopeSignedCodeLengths sC sA
    let BF := BF_cosmo I * BF_miracle I * prerogativeBF I D
    let Δ := scopeExtraBits sC sA
    signedOdds I L D = BF * (2 : ℝ) ^ (-Δ) ∧
    (1 < signedOdds I L D ↔ (2 : ℝ) ^ Δ < BF) ∧
    (signedOdds I L D = 1 ↔ BF = (2 : ℝ) ^ Δ) ∧
    (signedOdds I L D < 1 ↔ BF < (2 : ℝ) ^ Δ) := by
  dsimp only
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (scopeExtraBits sC sA) := zpow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (scopeSpecBits sA) / (2 : ℝ) ^ (scopeSpecBits sC) =
      (2 : ℝ) ^ (-scopeExtraBits sC sA) := by
    have hneg : -scopeExtraBits sC sA = (scopeSpecBits sA : ℤ) - (scopeSpecBits sC : ℤ) := by
      unfold scopeExtraBits extraBitsWith scopeSpecBits
      omega
    rw [hneg, zpow_sub₀ h2ne, zpow_natCast, zpow_natCast]
  have hodds : signedOdds I (scopeSignedCodeLengths sC sA) D =
      (BF_cosmo I * BF_miracle I * prerogativeBF I D) * (2 : ℝ) ^ (-scopeExtraBits sC sA) := by
    rw [signedOdds_eq]
    change BF_cosmo I * BF_miracle I * prerogativeBF I D * (2 : ℝ) ^ (scopeSpecBits sA) /
        (2 : ℝ) ^ (scopeSpecBits sC) = _
    rw [mul_div_assoc, hpow]
  have hdiv : (BF_cosmo I * BF_miracle I * prerogativeBF I D) * (2 : ℝ) ^ (-scopeExtraBits sC sA) =
      (BF_cosmo I * BF_miracle I * prerogativeBF I D) / (2 : ℝ) ^ (scopeExtraBits sC sA) := by
    rw [zpow_neg, div_eq_mul_inv]
  refine ⟨hodds, ?_, ?_, ?_⟩
  · rw [hodds, hdiv, one_lt_div h2pos]
  · rw [hodds, hdiv, div_eq_one_iff_eq h2pos.ne']
  · rw [hodds, hdiv, div_lt_one h2pos]

/-- **Exact Rational Bit-Difference Crossover Theorem (`cell_favors_creator_iff_net_bits_lt`)**:
For any rational prerogative Bayes factor `BF` on `ℚ` and any signed net bit charge
`Δ = creatorBits - agentBits : ℤ`, posterior odds `BF * signedTwoPow (-Δ)` strictly exceed
`1` iff `2^Δ < BF`, tie at `2^Δ = BF`, and favor the Commissioned Agent iff `BF < 2^Δ`. -/
theorem cell_favors_creator_iff_net_bits_lt (BF : Rat) (Δ : Int) :
    (1 < BF * signedTwoPow (-Δ) ↔ (2 : Rat) ^ Δ < BF) ∧
    (BF * signedTwoPow (-Δ) = 1 ↔ BF = (2 : Rat) ^ Δ) ∧
    (BF * signedTwoPow (-Δ) < 1 ↔ BF < (2 : Rat) ^ Δ) := by
  have hpos : (0 : Rat) < (2 : Rat) ^ Δ := zpow_pos (by norm_num) Δ
  have hrew : BF * signedTwoPow (-Δ) = BF / (2 : Rat) ^ Δ := by
    unfold signedTwoPow
    rw [zpow_neg, div_eq_mul_inv]
  rw [hrew]
  exact ⟨one_lt_div hpos, div_eq_one_iff_eq hpos.ne', div_lt_one hpos⟩

/-- **Fixed-BF Parametric Sensitivity Profile**:
Constructs a neutral-background `InterpretationProfile` with held-fixed prerogative Bayes
factor `BF` and arbitrary net signed bit charge `Δ : ℤ` for parametric sensitivity curves
over `LogicEngine.evalHinge3`. NOTE: This is a **fixed-BF sensitivity evaluator** (holding
`activeReadings := []`); compiler-admissible reading dossiers are verified separately by
`live_compiler_agreement_and_admissibility_gates` through `compileProfileFromReadings`. -/
def scopeCellProfile (BF : Rat) (Δ : Int) : InterpretationProfile :=
  { neutralCalibrationBase with
    hinge3CosmoBF := 1
    hinge3MiracleBF := 1
    hinge3PrerogativeBF := BF
    hinge3ExtraBits := Δ }

/-- Posterior odds of `scopeCellProfile BF Δ` equal `BF * signedTwoPow (-Δ)`. -/
theorem hinge3PosteriorOdds_scopeCellProfile (BF : Rat) (Δ : Int) :
    hinge3PosteriorOdds (scopeCellProfile BF Δ) = BF * signedTwoPow (-Δ) := by
  simp [hinge3PosteriorOdds, scopeCellProfile]

/-- **Exact Integer Floor/Ceiling Tipping Theorem (`exact_integer_tipping_threshold`)**:
Whenever a rational Bayes factor `BF` satisfies the strict dyadic bracket
`2^m < BF < 2^(m + 1)` for an integer `m : ℤ`, then for EVERY signed net bit difference
`Δ : ℤ`:
1. Posterior odds strictly favor the Creator iff `Δ ≤ m`,
2. Posterior odds strictly favor the Commissioned Agent iff `m + 1 ≤ Δ`,
3. Under fixed-BF sensitivity evaluation (`evalHinge3 (scopeCellProfile BF Δ)`), status is
   `.creatorFavored` for every `Δ ≤ m` and flips sharply to `.commissionedAgentFavored`
   for every `Δ ≥ m + 1`. -/
theorem exact_integer_tipping_threshold {BF : Rat} {m : Int}
    (hlo : (2 : Rat) ^ m < BF) (hhi : BF < (2 : Rat) ^ (m + 1)) (Δ : Int) :
    (1 < BF * signedTwoPow (-Δ) ↔ Δ ≤ m) ∧
    (BF * signedTwoPow (-Δ) < 1 ↔ m + 1 ≤ Δ) ∧
    (Δ ≤ m → (evalHinge3 (scopeCellProfile BF Δ)).status = .creatorFavored) ∧
    (m + 1 ≤ Δ → (evalHinge3 (scopeCellProfile BF Δ)).status = .commissionedAgentFavored) := by
  have hBF : 0 < BF := lt_trans (zpow_pos (by norm_num) m) hlo
  have hcross := cell_favors_creator_iff_net_bits_lt BF Δ
  have h1 : (2 : Rat) ^ Δ < BF ↔ Δ ≤ m := by
    constructor
    · intro hlt
      by_contra hnot
      have hge : m + 1 ≤ Δ := by omega
      have hpow : (2 : Rat) ^ (m + 1) ≤ (2 : Rat) ^ Δ :=
        zpow_le_zpow_right₀ (by norm_num) hge
      linarith
    · intro hle
      have hpow : (2 : Rat) ^ Δ ≤ (2 : Rat) ^ m :=
        zpow_le_zpow_right₀ (by norm_num) hle
      exact lt_of_le_of_lt hpow hlo
  have h2 : BF < (2 : Rat) ^ Δ ↔ m + 1 ≤ Δ := by
    constructor
    · intro hlt
      by_contra hnot
      have hle : Δ ≤ m := by omega
      have hpow : (2 : Rat) ^ Δ ≤ (2 : Rat) ^ m :=
        zpow_le_zpow_right₀ (by norm_num) hle
      linarith
    · intro hge
      have hpow : (2 : Rat) ^ (m + 1) ≤ (2 : Rat) ^ Δ :=
        zpow_le_zpow_right₀ (by norm_num) hge
      exact lt_of_lt_of_le hhi hpow
  have hGt : 1 < BF * signedTwoPow (-Δ) ↔ Δ ≤ m := hcross.1.trans h1
  have hLt : BF * signedTwoPow (-Δ) < 1 ↔ m + 1 ≤ Δ := hcross.2.2.trans h2
  have hBFNotLe : ¬ (BF ≤ 0) := not_le.mpr hBF
  have h1NotLe : ¬ ((1 : Rat) ≤ 0) := by norm_num
  have hguard : ¬ (((scopeCellProfile BF Δ).hinge3CosmoBF ≤ 0 ||
      (scopeCellProfile BF Δ).hinge3MiracleBF ≤ 0 ||
      (scopeCellProfile BF Δ).hinge3PrerogativeBF ≤ 0) = true) := by
    simp [scopeCellProfile, hBFNotLe, h1NotLe]
  refine ⟨hGt, hLt, ?_, ?_⟩
  · intro hle
    have hodds : 1 < hinge3PosteriorOdds (scopeCellProfile BF Δ) := by
      rw [hinge3PosteriorOdds_scopeCellProfile]
      exact hGt.mpr hle
    unfold evalHinge3
    rw [ite_eq_right hguard, ite_eq_left hodds]
    rfl
  · intro hge
    have hodds : hinge3PosteriorOdds (scopeCellProfile BF Δ) < 1 := by
      rw [hinge3PosteriorOdds_scopeCellProfile]
      exact hLt.mpr hge
    have hnotGt : ¬ (1 < hinge3PosteriorOdds (scopeCellProfile BF Δ)) := not_lt.mpr hodds.le
    have hne : hinge3PosteriorOdds (scopeCellProfile BF Δ) ≠ 1 := hodds.ne
    unfold evalHinge3
    rw [ite_eq_right hguard, ite_eq_right hnotGt, ite_eq_right hne]
    rfl

/-! ### Exact Rational Bayes Factors Across All 11 Hinge 3 Cells (Including All Three 6-Witness Broad Modes) -/

/-- Order-preserving deduplication mirroring `LogicEngine.weightedHinge3ProjectionsOf`. -/
private def dedupList (xs : List String) : List String :=
  xs.foldl (init := []) fun acc x => if acc.contains x then acc else acc ++ [x]

/-- Extract deduplicated weighted Hinge 3 prerogative-evidence projections directly from
`DDF.Kernel.ReadingBridge.projectEntries` and `LogicEngine.isWeightedHinge3Projection`. -/
def activeWeightedHinge3Projs (rids : List String) : List PrimaryReadingProjection :=
  (dedupList rids).flatMap fun rid =>
    (projectEntries rid).filter isWeightedHinge3Projection

/-- Pure cultic-breadth 6-witness reweighting: downgrades `Col 1`, `John 1`, `Heb 1` to
instrumental creation (`13/3`), broadens ALL FIVE `.corporateCulticLatreia` worship
witnesses (`Rev 5`, `Pliny`, `Polycarp`, `Alexamenos`, `Kefar Othnay`) to Segal-Boyarin
`13/4`, and HOLDS `Melito` FIXED at its registered `.soleCosmicCreator` (`13`) to isolate
pure cultic breadth cleanly. -/
def reweightBroadSixCulticOnly (pr : PrimaryReadingProjection) : PrimaryReadingProjection :=
  if pr.sourceReadingId == "R.ER.COL1.CREATOR_SUPREMACY" ||
     pr.sourceReadingId == "R.GA.JOHN1.CREATOR_LOGOS" ||
     pr.sourceReadingId == "R.ER.HEB1.ONTOLOGICAL_RADIANCE" then
    { pr with likelihoodFactor := empiricalClassLR .instrumentalCreationAgency }
  else if pr.sourceReadingId == "R.ER.REV5.JOINT_COSMIC_WORSHIP" ||
          pr.sourceReadingId == "R.HIS.PLINY.DIVINE_WORSHIP" ||
          pr.sourceReadingId == "R.HISC.POLYCARP.WORSHIP_BOUNDARY" ||
          pr.sourceReadingId == "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS" ||
          pr.sourceReadingId == "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS" then
    { pr with likelihoodFactor := empiricalClassLR_segalBoyarin .corporateCulticLatreia }
  else reweightHinge3Projection .instrumentalAndBroadCult pr

/-- Maximal broad + instrumental 6-witness stress-test reweighting: broadens all 5 cultic
witnesses to `13/4` AND also moves `Melito` (alongside `Col 1`, `John 1`, `Heb 1`) from
`.soleCosmicCreator` (`13`) to `.instrumentalCreationAgency` (`13/3`). -/
def reweightBroadSixFull (pr : PrimaryReadingProjection) : PrimaryReadingProjection :=
  if pr.sourceReadingId == "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY" then
    { pr with likelihoodFactor := empiricalClassLR .instrumentalCreationAgency }
  else reweightBroadSixCulticOnly pr

/-- Canonical reading lists matching `LogicEngine`'s four-cell table plus the full 6-witness
early Christian worship dossier (`Rev 5`, `Pliny`, `Polycarp`, `Alexamenos`, `Kefar Othnay`,
`Melito`). -/
def h3CreationBase : List String :=
  ["R.ER.COL1.CREATOR_SUPREMACY", "R.GA.JOHN1.CREATOR_LOGOS", "R.ER.HEB1.ONTOLOGICAL_RADIANCE"]

def h3KenoticReadings : List String :=
  ["R.SYN.MARK.13.32.KENOSIS", "R.SYN.MATT.24.36.KENOSIS", "R.JA.JOHN14.ECONOMIC_SUBORDINATION"]

def h3DepReadings : List String :=
  ["R.SYN.MARK.13.32.AGENT", "R.SYN.MATT.24.36.AGENT",
   "R.GA.MATT28.18.CONFERRED_MESSIANIC_RULE", "R.JA.JOHN14.ONTOLOGICAL_SUBORDINATION"]

def h3Worship2Ext : List String :=
  ["R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.HIS.PLINY.DIVINE_WORSHIP"]

def h3Worship6Ext : List String :=
  ["R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.HIS.PLINY.DIVINE_WORSHIP",
   "R.HISC.POLYCARP.WORSHIP_BOUNDARY", "R.HISX.ALEXAMENOS.HOSTILE_DIVINE_WORSHIP_WITNESS",
   "R.HISX.KEFAR.OTHNAY.DEDICATORY_DIVINE_ADDRESS", "R.HISC.MELITO.PRENICENE_CREATOR_LITURGY"]

def h3AgentCultic6Ext : List String :=
  ["R.ER.REV5.AGENT_CULTIC_EXCEPTION", "R.HIS.PLINY.AGENT_CULTIC_EXCEPTION",
   "R.HISC.POLYCARP.AGENT_CULTIC_EXCEPTION", "R.HISX.ALEXAMENOS.AGENT_CULTIC_EXCEPTION",
   "R.HISX.KEFAR.OTHNAY.AGENT_CULTIC_EXCEPTION", "R.HISC.MELITO.AGENT_CULTIC_EXCEPTION"]

/-- Cell 1 (Sole Creator + Kenotic, no worship): raw BF `~2,168.84`, `m = 11`
(`~271.11 : 1` at `Δ = +3`). -/
def bfCell1 : Rat :=
  aggregateHinge3PrerogativeBF (activeWeightedHinge3Projs (h3CreationBase ++ h3KenoticReadings))

/-- Baseline Cell 1 + 2-Witness Worship (`Rev 5`, `Pliny`): raw BF `~361,835.94`, `m = 18`
(`~45,229.49 : 1` at `Δ = +3`). -/
def bfCell1Worship2 : Rat :=
  aggregateHinge3PrerogativeBF
    (activeWeightedHinge3Projs (h3CreationBase ++ h3KenoticReadings ++ h3Worship2Ext))

/-- Cell 2 (Sole Creator + 4-Saying Raw Dependence, including `Matt 28:18`): raw BF `~0.7012`,
`m = -1`. -/
def bfCell2 : Rat :=
  aggregateHinge3PrerogativeBF (activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings))

/-- Cell 3 (Instrumental + Kenotic): raw BF `~80.50`, `m = 6` (`~10.06 : 1` at `Δ = +3`). -/
def bfCell3 : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3KenoticReadings)).map
      (reweightHinge3Projection .instrumentalCreation))

/-- Cell 4 (Instrumental + 4-Saying Raw Dependence): raw BF `~0.0261`, `m = -6`. -/
def bfCell4 : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings)).map
      (reweightHinge3Projection .instrumentalCreation))

/-- Cell 4 + 2-Witness Narrow Worship: raw BF `~4.36`, `m = 2`. -/
def bfCell4Worship2Narrow : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship2Ext)).map
      (reweightHinge3Projection .instrumentalCreation))

/-- Cell 4 + 2-Witness Segal-Boyarin Broad Worship: raw BF `~0.2732`, `m = -2`. -/
def bfCell4Worship2Broad : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship2Ext)).map
      (reweightHinge3Projection .instrumentalAndBroadCult))

/-- Cell 4 + 6-Witness Narrow Worship: raw BF `~99,933.83`, `m = 16`. -/
def bfCell4Worship6Narrow : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship6Ext)).map
      (reweightHinge3Projection .instrumentalCreation))

/-- Cell 4 + 6-Witness Broad (Live Compiler Mode `.instrumentalAndBroadCult`, broadening
`Rev 5` + `Pliny` to `13/4` while leaving `Polycarp`, `Alexamenos`, `Kefar Othnay`, and
`Melito` at `13`): raw BF `~6,256.75`, `m = 12`. -/
def bfCell4Worship6BroadCompiler : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship6Ext)).map
      (reweightHinge3Projection .instrumentalAndBroadCult))

/-- Cell 4 + 6-Witness Broad (Pure Cultic-Breadth Mode: broadens ALL FIVE corporate cultic
witnesses to `13/4` while holding `Melito` fixed at `13`): raw BF `~103.40`, `m = 6`. -/
def bfCell4Worship6BroadCulticOnly : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship6Ext)).map
      reweightBroadSixCulticOnly)

/-- Cell 4 + 6-Witness Broad (Maximal Stress-Test Mode: broadens all 5 cultic witnesses to
`13/4` AND also moves `Melito` to `13/3`): raw BF `~34.47`, `m = 5`. -/
def bfCell4Worship6BroadFull : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3Worship6Ext)).map
      reweightBroadSixFull)

/-- Cell 4 with all 6 Agent cultic-exception clause readings (carries zero weighted worship
projections, leaving the raw prerogative BF identically equal to `bfCell4`). -/
def bfCell4AgentClause6 : Rat :=
  aggregateHinge3PrerogativeBF
    ((activeWeightedHinge3Projs (h3CreationBase ++ h3DepReadings ++ h3AgentCultic6Ext)).map
      (reweightHinge3Projection .instrumentalCreation))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
/-- **Exact Dyadic Brackets Across All Eleven Hinge 3 Cells**:
Certifies in Lean's kernel the exact integer power-of-two enclosure `2^m < BF < 2^(m + 1)`
under the monotone copy-star aggregator across all 4 base cells, shipped Baseline Cell 1 +
2-Witness Worship, both 2-witness Cell 4 worship extensions, 6-witness narrow worship, AND
ALL THREE 6-witness broad calibrations (`bfCell4Worship6BroadCompiler` `~6,256.75` `m = 12`,
`bfCell4Worship6BroadCulticOnly` `~103.40` `m = 6`, `bfCell4Worship6BroadFull` `~34.47`
`m = 5`), plus invariance of `bfCell4` under `h3AgentCultic6Ext`. -/
theorem all_cells_exact_dyadic_brackets :
    ((2 : Rat) ^ (11 : Int) < bfCell1 ∧ bfCell1 < (2 : Rat) ^ (12 : Int)) ∧
    ((2 : Rat) ^ (18 : Int) < bfCell1Worship2 ∧ bfCell1Worship2 < (2 : Rat) ^ (19 : Int)) ∧
    ((2 : Rat) ^ (-1 : Int) < bfCell2 ∧ bfCell2 < (2 : Rat) ^ (0 : Int)) ∧
    ((2 : Rat) ^ (6 : Int) < bfCell3 ∧ bfCell3 < (2 : Rat) ^ (7 : Int)) ∧
    ((2 : Rat) ^ (-6 : Int) < bfCell4 ∧ bfCell4 < (2 : Rat) ^ (-5 : Int)) ∧
    ((2 : Rat) ^ (2 : Int) < bfCell4Worship2Narrow ∧ bfCell4Worship2Narrow < (2 : Rat) ^ (3 : Int)) ∧
    ((2 : Rat) ^ (-2 : Int) < bfCell4Worship2Broad ∧ bfCell4Worship2Broad < (2 : Rat) ^ (-1 : Int)) ∧
    ((2 : Rat) ^ (16 : Int) < bfCell4Worship6Narrow ∧ bfCell4Worship6Narrow < (2 : Rat) ^ (17 : Int)) ∧
    ((2 : Rat) ^ (12 : Int) < bfCell4Worship6BroadCompiler ∧ bfCell4Worship6BroadCompiler < (2 : Rat) ^ (13 : Int)) ∧
    ((2 : Rat) ^ (6 : Int) < bfCell4Worship6BroadCulticOnly ∧ bfCell4Worship6BroadCulticOnly < (2 : Rat) ^ (7 : Int)) ∧
    ((2 : Rat) ^ (5 : Int) < bfCell4Worship6BroadFull ∧ bfCell4Worship6BroadFull < (2 : Rat) ^ (6 : Int)) ∧
    bfCell4AgentClause6 = bfCell4 ∧
    (45229 < bfCell1Worship2 * signedTwoPow (-3) ∧ bfCell1Worship2 * signedTwoPow (-3) < 45230) ∧
    (10 < bfCell3 * signedTwoPow (-3) ∧ bfCell3 * signedTwoPow (-3) < 11) ∧
    (99933 < bfCell4Worship6Narrow ∧ bfCell4Worship6Narrow < 99934) ∧
    (6256 < bfCell4Worship6BroadCompiler ∧ bfCell4Worship6BroadCompiler < 6257) ∧
    (103 < bfCell4Worship6BroadCulticOnly ∧ bfCell4Worship6BroadCulticOnly < 104) ∧
    (34 < bfCell4Worship6BroadFull ∧ bfCell4Worship6BroadFull < 35) := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Helper verifying that a live 154-dossier `compileProfileFromReadings` run succeeds with
the exact expected `(extraBits, prerogativeBF, verdictStatus)`. -/
def compilesToHinge3 (mode : Hinge3CalibrationMode) (readings : List String)
    (expectedBits : Int) (expectedBF : Rat) (expectedStatus : VerdictStatus) : Bool :=
  match compileProfileFromReadings "w8_audit" "" readings standardPhilologyDossiers
      neutralCalibrationBase mode true with
  | .ok p =>
    p.hinge3ExtraBits == expectedBits &&
    decide (p.hinge3PrerogativeBF = expectedBF) &&
    (evalHinge3 p).status == expectedStatus
  | .error _ => false

/-- Helper verifying that a reading list is rejected by the live 154-dossier compiler
(for instance, double-charge or same-passage conflict). -/
def compilerRejectsHinge3 (mode : Hinge3CalibrationMode) (readings : List String) : Bool :=
  match compileProfileFromReadings "w8_reject" "" readings standardPhilologyDossiers
      neutralCalibrationBase mode true with
  | .ok _ => false
  | .error _ => true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
/-- **Direct Live 154-Dossier Compiler Agreement & Reading-Admissibility Gates**:
Directly verifies against `LogicEngine.compileProfileFromReadings` (with all 154
`standardPhilologyDossiers` and `requireContestedHinge3 := true`) under the monotone
copy-star aggregator that:
1. All 10 compiler-supported rows reproduce our exact local rational BFs (`bfCell1`,
   `bfCell1Worship2`, `bfCell2`, `bfCell3`, `bfCell4`, `bfCell4Worship2Narrow`,
   `bfCell4Worship2Broad`, `bfCell4Worship6Narrow`, `bfCell4Worship6BroadCompiler`, and
   Cell 4 + 6 Agent cultic exceptions at `Δ = -3`) and exact compiled statuses.
2. Adding a Creator incarnation clause (`R.HIS.NICAEA.HELLENISTIC_ESCALATION`) to the raw
   dependence dossier (`h3DepReadings`) is REJECTED by the double-charge guard.
3. Combining a positive worship witness (`R.ER.REV5.JOINT_COSMIC_WORSHIP`) with its
   corresponding Agent cultic exception (`R.ER.REV5.AGENT_CULTIC_EXCEPTION`) is REJECTED
   by the same-passage conflict guard.
This cleanly separates compiler-admissible dossier evaluations from fixed-BF parametric
sensitivity curves (`scopeCellProfile BF Δ`). -/
theorem live_compiler_agreement_and_admissibility_gates :
    compilesToHinge3 .standard (h3CreationBase ++ h3KenoticReadings) 3 bfCell1 .creatorFavored = true ∧
    compilesToHinge3 .standard (h3CreationBase ++ h3KenoticReadings ++ h3Worship2Ext) 3 bfCell1Worship2 .creatorFavored = true ∧
    compilesToHinge3 .standard ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings) 0 bfCell2 .commissionedAgentFavored = true ∧
    compilesToHinge3 .instrumentalCreation (h3CreationBase ++ h3KenoticReadings) 3 bfCell3 .creatorFavored = true ∧
    compilesToHinge3 .instrumentalCreation ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings) 0 bfCell4 .commissionedAgentFavored = true ∧
    compilesToHinge3 .instrumentalCreation ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings ++ h3Worship2Ext) 0 bfCell4Worship2Narrow .creatorFavored = true ∧
    compilesToHinge3 .instrumentalAndBroadCult ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings ++ h3Worship2Ext) 0 bfCell4Worship2Broad .commissionedAgentFavored = true ∧
    compilesToHinge3 .instrumentalCreation ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings ++ h3Worship6Ext) 0 bfCell4Worship6Narrow .creatorFavored = true ∧
    compilesToHinge3 .instrumentalAndBroadCult ("R.PREM.H3.NEUTRAL_BITS" :: h3CreationBase ++ h3DepReadings ++ h3Worship6Ext) 0 bfCell4Worship6BroadCompiler .creatorFavored = true ∧
    compilesToHinge3 .instrumentalCreation (h3CreationBase ++ h3DepReadings ++ h3AgentCultic6Ext) (-3) bfCell4 .commissionedAgentFavored = true ∧
    compilerRejectsHinge3 .instrumentalCreation ("R.HIS.NICAEA.HELLENISTIC_ESCALATION" :: h3CreationBase ++ h3DepReadings) = true ∧
    compilerRejectsHinge3 .instrumentalCreation (h3CreationBase ++ h3DepReadings ++
      ["R.ER.REV5.JOINT_COSMIC_WORSHIP", "R.ER.REV5.AGENT_CULTIC_EXCEPTION"]) = true := by
  repeat' apply And.intro
  all_goals decide +kernel

/-- Exact Cell 4 Agent-clause ordered-hierarchy boundary-ladder multiplication law:
for every `b_A : Nat`, charging the Agent `3 + b_A` bits against `creatorBaseSpec`
(`Δ = -3 - b_A`) multiplies the flat `b_A = 0` Cell 4 odds (`bfCell4 * 8 ≈ 0.2090`)
by `2^b_A`. -/
theorem cell4_agent_boundary_ladder_formula (b_A : Nat) :
    hinge3PosteriorOdds
      (scopeCellProfile bfCell4 (scopeExtraBits creatorBaseSpec (agentScopeSpec b_A))) =
    (bfCell4 * 8) * (2 : Rat) ^ b_A := by
  rw [hinge3PosteriorOdds_scopeCellProfile, (symmetric_boundary_cancellation 0 b_A).2.2.2.2.2]
  unfold signedTwoPow
  have hneg : -(-(3 + (b_A : Int))) = (3 : Int) + (b_A : Int) := by omega
  rw [hneg, zpow_add₀ (by norm_num : (2 : Rat) ≠ 0), zpow_natCast]
  norm_num
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
/-- **Cell 4 Boundary Ladder & Complete Eleven-Cell Tipping-Point Theorem**:
Combines `exact_integer_tipping_threshold`, `all_cells_exact_dyadic_brackets`,
`cell4_agent_boundary_ladder_formula`, and published four-cell rational constants under
the monotone copy-star aggregator to establish:
1. Exact integer bit-difference crossover `1 < BF * 2^(-Δ) ↔ Δ ≤ m` across ALL 11 cells:
   - Cell 1 (`m = 11`), Baseline Cell 1 + Worship (`m = 18`), Cell 2 (`m = -1`), Cell 3
     (`m = 6`), Cell 4 (`m = -6`),
   - Cell 4 + 2-Witness Narrow (`m = 2`), Cell 4 + 2-Witness Broad (`m = -2`),
   - Cell 4 + 6-Witness Narrow (`m = 16`, `~99,933.83 : 1`),
   - ALL THREE 6-witness broad calibrations:
     - `bfCell4Worship6BroadCompiler` (`m = 12`, `~6,256.75 : 1`),
     - `bfCell4Worship6BroadCulticOnly` (`m = 6`, `~103.40 : 1`, holding Melito fixed at `13`),
     - `bfCell4Worship6BroadFull` (`m = 5`, `~34.47 : 1`, moving Melito to `13/3`),
     including the exact `Δ = 7` divergence between compiler broad (`.creatorFavored`) and
     all-five-broadened cultic/full modes (`.commissionedAgentFavored`) AND the `Δ = 6`
     divergence between cultic-only broad (`.creatorFavored`) and full broad
     (`.commissionedAgentFavored`), while ALL THREE lift broad Cell 4 from `< 1 : 1`
     (at 2 witnesses) to `> 34 : 1` (at 6 witnesses)!
2. Exact Cell 4 + Agent Cultic Exception ordered-hierarchy boundary ladder (`n : Fin 4`):
   - `n = 0` (`Δ = -3`, flat unguarded): `1/5 < odds < 21/100` (`~0.2090 : 1`, `.commissionedAgentFavored`),
   - `n = 1` (`Δ = -4`, excludes supreme angels, Rev 19:10 / 22:8-9): `41/100 < odds < 42/100` (`~0.4179 : 1`, `.commissionedAgentFavored`),
   - `n = 2` (`Δ = -5`, also excludes human martyrs, Polycarp 17.3): `83/100 < odds < 84/100` (`~0.8358 : 1`, `.commissionedAgentFavored`),
   - `n = 3` (`Δ = -6`, also excludes earthly sovereigns, Pliny Ep. 10.96.5-7): `16/10 < odds < 17/10` (`~1.6717 : 1`, `.creatorFavored`).
3. Agreement with the published rational constants of `LogicEngine`'s four-cell table
   (with live 154-dossier compilation equality proved separately in
   `live_compiler_agreement_and_admissibility_gates`). -/
theorem cell4_boundary_ladder_and_all_cell_tipping_points :
    (∀ Δ : Int, 1 < bfCell1 * signedTwoPow (-Δ) ↔ Δ ≤ 11) ∧
    (∀ Δ : Int, 1 < bfCell1Worship2 * signedTwoPow (-Δ) ↔ Δ ≤ 18) ∧
    (∀ Δ : Int, 1 < bfCell2 * signedTwoPow (-Δ) ↔ Δ ≤ -1) ∧
    (∀ Δ : Int, 1 < bfCell3 * signedTwoPow (-Δ) ↔ Δ ≤ 6) ∧
    (∀ Δ : Int, 1 < bfCell4 * signedTwoPow (-Δ) ↔ Δ ≤ -6) ∧
    (∀ Δ : Int, 1 < bfCell4Worship2Narrow * signedTwoPow (-Δ) ↔ Δ ≤ 2) ∧
    (∀ Δ : Int, 1 < bfCell4Worship2Broad * signedTwoPow (-Δ) ↔ Δ ≤ -2) ∧
    (∀ Δ : Int, 1 < bfCell4Worship6Narrow * signedTwoPow (-Δ) ↔ Δ ≤ 16) ∧
    (∀ Δ : Int, 1 < bfCell4Worship6BroadCompiler * signedTwoPow (-Δ) ↔ Δ ≤ 12) ∧
    (∀ Δ : Int, 1 < bfCell4Worship6BroadCulticOnly * signedTwoPow (-Δ) ↔ Δ ≤ 6) ∧
    (∀ Δ : Int, 1 < bfCell4Worship6BroadFull * signedTwoPow (-Δ) ↔ Δ ≤ 5) ∧
    (let ladder (n : Fin 4) :=
      hinge3PosteriorOdds
        (scopeCellProfile bfCell4 (scopeExtraBits creatorBaseSpec (agentRegisteredOrderedSpec n)))
     (1 / 5 < ladder ⟨0, by decide⟩ ∧ ladder ⟨0, by decide⟩ < 21 / 100) ∧
     (41 / 100 < ladder ⟨1, by decide⟩ ∧ ladder ⟨1, by decide⟩ < 42 / 100) ∧
     (83 / 100 < ladder ⟨2, by decide⟩ ∧ ladder ⟨2, by decide⟩ < 84 / 100) ∧
     (16 / 10 < ladder ⟨3, by decide⟩ ∧ ladder ⟨3, by decide⟩ < 17 / 10) ∧
     (∀ n : Fin 4, n.val < 3 → (evalHinge3 (scopeCellProfile bfCell4
       (scopeExtraBits creatorBaseSpec (agentRegisteredOrderedSpec n)))).status =
         .commissionedAgentFavored) ∧
     (evalHinge3 (scopeCellProfile bfCell4
       (scopeExtraBits creatorBaseSpec (agentRegisteredOrderedSpec ⟨3, by decide⟩)))).status =
         .creatorFavored) ∧
    (bfCell4Worship2Broad < 1 ∧
     1 < bfCell4Worship6BroadCompiler ∧
     1 < bfCell4Worship6BroadCulticOnly ∧
     1 < bfCell4Worship6BroadFull ∧
     (evalHinge3 (scopeCellProfile bfCell4Worship6BroadCompiler 7)).status = .creatorFavored ∧
     (evalHinge3 (scopeCellProfile bfCell4Worship6BroadCulticOnly 7)).status = .commissionedAgentFavored ∧
     (evalHinge3 (scopeCellProfile bfCell4Worship6BroadFull 7)).status = .commissionedAgentFavored ∧
     (evalHinge3 (scopeCellProfile bfCell4Worship6BroadCulticOnly 6)).status = .creatorFavored ∧
     (evalHinge3 (scopeCellProfile bfCell4Worship6BroadFull 6)).status = .commissionedAgentFavored) ∧
    (bfCell1 = 11835037966631504328920610519605617329517 /
       5456851398244521523024822075325102500 ∧
     bfCell2 = 277000212036737429929451439 / 395028471534156734847900250 ∧
     bfCell3 * signedTwoPow (-3) =
       17079235049633289427621838520588340113277 /
         1697299058909975974521640658309119881600 ∧
     bfCell4 = 36973194213542662788910161 / 1415499036121247581789312157) := by
  have hb := all_cells_exact_dyadic_brackets
  have hcell4_b0 : 1 / 5 < bfCell4 * 8 ∧ bfCell4 * 8 < 21 / 100 := by decide +kernel
  have hcell4_b1 : 41 / 100 < (bfCell4 * 8) * (2 : Rat) ^ 1 ∧ (bfCell4 * 8) * (2 : Rat) ^ 1 < 42 / 100 := by
    decide +kernel
  have hcell4_b2 : 83 / 100 < (bfCell4 * 8) * (2 : Rat) ^ 2 ∧ (bfCell4 * 8) * (2 : Rat) ^ 2 < 84 / 100 := by
    decide +kernel
  have hcell4_b3 : 16 / 10 < (bfCell4 * 8) * (2 : Rat) ^ 3 ∧ (bfCell4 * 8) * (2 : Rat) ^ 3 < 17 / 10 := by
    decide +kernel
  have hexact4 :
      bfCell1 = 11835037966631504328920610519605617329517 /
        5456851398244521523024822075325102500 ∧
      bfCell2 = 277000212036737429929451439 / 395028471534156734847900250 ∧
      bfCell3 * signedTwoPow (-3) =
        17079235049633289427621838520588340113277 /
          1697299058909975974521640658309119881600 ∧
      bfCell4 = 36973194213542662788910161 / 1415499036121247581789312157 := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hCell1 := hb.1
  have hCell1W2 := hb.2.1
  have hCell2 := hb.2.2.1
  have hCell3 := hb.2.2.2.1
  have hCell4 := hb.2.2.2.2.1
  have hCell4W2N := hb.2.2.2.2.2.1
  have hCell4W2B := hb.2.2.2.2.2.2.1
  have hCell4W6N := hb.2.2.2.2.2.2.2.1
  have hCell4W6BC := hb.2.2.2.2.2.2.2.2.1
  have hCell4W6BCO := hb.2.2.2.2.2.2.2.2.2.1
  have hCell4W6BF := hb.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨
    fun Δ => (exact_integer_tipping_threshold hCell1.1 hCell1.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell1W2.1 hCell1W2.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell2.1 hCell2.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell3.1 hCell3.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4.1 hCell4.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W2N.1 hCell4W2N.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W2B.1 hCell4W2B.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W6N.1 hCell4W6N.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W6BC.1 hCell4W6BC.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W6BCO.1 hCell4W6BCO.2 Δ).1,
    fun Δ => (exact_integer_tipping_threshold hCell4W6BF.1 hCell4W6BF.2 Δ).1,
    ?_,
    ⟨lt_trans hCell4W2B.2 (by norm_num : (2 : Rat) ^ (-1 : Int) < 1),
     lt_trans (by norm_num : (1 : Rat) < (2 : Rat) ^ (12 : Int)) hCell4W6BC.1,
     lt_trans (by norm_num : (1 : Rat) < (2 : Rat) ^ (6 : Int)) hCell4W6BCO.1,
     lt_trans (by norm_num : (1 : Rat) < (2 : Rat) ^ (5 : Int)) hCell4W6BF.1,
     (exact_integer_tipping_threshold hCell4W6BC.1 hCell4W6BC.2 7).2.2.1 (by omega),
     (exact_integer_tipping_threshold hCell4W6BCO.1 hCell4W6BCO.2 7).2.2.2 (by omega),
     (exact_integer_tipping_threshold hCell4W6BF.1 hCell4W6BF.2 7).2.2.2 (by omega),
     (exact_integer_tipping_threshold hCell4W6BCO.1 hCell4W6BCO.2 6).2.2.1 (by omega),
     (exact_integer_tipping_threshold hCell4W6BF.1 hCell4W6BF.2 6).2.2.2 (by omega)⟩,
    hexact4⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [agentRegisteredOrderedSpec, canonicalAgentPrefix, canonicalAgentHierarchy,
      cell4_agent_boundary_ladder_formula 0] using hcell4_b0
  · simpa [agentRegisteredOrderedSpec, canonicalAgentPrefix, canonicalAgentHierarchy,
      cell4_agent_boundary_ladder_formula 1] using hcell4_b1
  · simpa [agentRegisteredOrderedSpec, canonicalAgentPrefix, canonicalAgentHierarchy,
      cell4_agent_boundary_ladder_formula 2] using hcell4_b2
  · simpa [agentRegisteredOrderedSpec, canonicalAgentPrefix, canonicalAgentHierarchy,
      cell4_agent_boundary_ladder_formula 3] using hcell4_b3
  · intro n hn
    have hlen : (canonicalAgentPrefix n).length ≤ 2 := by
      fin_cases n <;> simp_all [canonicalAgentPrefix, canonicalAgentHierarchy]
    have hge : (-5 : Int) ≤ scopeExtraBits creatorBaseSpec (agentRegisteredOrderedSpec n) := by
      unfold agentRegisteredOrderedSpec
      rw [(symmetric_boundary_cancellation 0 (canonicalAgentPrefix n).length).2.2.2.2.2]
      omega
    exact (exact_integer_tipping_threshold hCell4.1 hCell4.2 _).2.2.2 hge
  · have hle : scopeExtraBits creatorBaseSpec (agentRegisteredOrderedSpec ⟨3, by decide⟩) ≤ -6 := by
      unfold agentRegisteredOrderedSpec
      rw [(symmetric_boundary_cancellation 0 (canonicalAgentPrefix ⟨3, by decide⟩).length).2.2.2.2.2]
      decide
    exact (exact_integer_tipping_threshold hCell4.1 hCell4.2 _).2.2.1 hle

/-- **Symmetric Two-Sided Openness, Registered Catalog Bounds, Extrapolations, and Named-Subset Flips
(`creator_and_agent_symmetric_flip_openness`)**:
All fixed-BF evaluations below are parametric fixed-BF sensitivity analyses over
`scopeCellProfile BF Δ` (separate from compiler reading-admissibility verified in
`live_compiler_agreement_and_admissibility_gates`):
1. **Equal boundary parity (`b_C = b_A = b`):** for EVERY `b : Nat` and EVERY rational `BF`,
   the coding-prior multiplier collapses identically to `1`. Both plain Cell 4 (`m = -6`)
   AND Cell 4 + 2-Witness Broad (`m = -2`) remain `.commissionedAgentFavored` at every
   equal boundary count `b`.
2. **Registered 3-boundary ordered Creator catalog (`n : Fin 4`, `c_excl = 1`, max `Δ = 6`):**
   Across EVERY canonical prefix `n : Fin 4` of the 3 registered Creator qualifications
   against Agent base, Cell 3 (`m = 6`), Cell 1 (`m = 11`), AND Baseline Cell 1 + Worship
   (`m = 18`) remain `.creatorFavored`!
3. **Unrestricted-count extrapolations beyond the 3 registered ordered steps (`b_C : Nat`):**
   Cell 3 remains `.creatorFavored` at `b_C = 3` (`Δ = 6`) and flips sharply to
   `.commissionedAgentFavored` at `b_C = 4` (`Δ = 7`); Baseline Cell 1 + Worship remains
   `.creatorFavored` at `b_C = 15` (`Δ = 18`) and flips sharply to `.commissionedAgentFavored`
   at `b_C = 16` (`Δ = 19`).
4. **Registered unordered named-subset encoding (`NamedScopeSpec`, `c_excl_named = 3` bits
   per distinct named boundary):**
   Within the EXACT SAME 3 registered Creator qualifications, paying `2` distinct named
   boundaries (`Δ = 9 > 6`) flips Cell 3 to `.commissionedAgentFavored`, and paying all `3`
   distinct named boundaries (`Δ = 12 > 11`) flips Cell 1 to `.commissionedAgentFavored`
   (while Baseline Cell 1 + 2-Witness Worship `m = 18` stays `.creatorFavored` at `Δ = 12`).
5. **Cell 4 sharp transition (`Δ = -5` vs. `Δ = -6`):**
   Cell 4 remains `.commissionedAgentFavored` at `Δ = -5` and flips to `.creatorFavored`
   at `Δ = -6`. -/
theorem creator_and_agent_symmetric_flip_openness :
    -- 1. Universal equal-boundary parity & both Agent-favored cells (Cell 4 and Cell 4 + 2-witness broad).
    (∀ (BF : Rat) (b : Nat),
      hinge3PosteriorOdds
        (scopeCellProfile BF (scopeExtraBits (creatorScopeSpec b) (agentScopeSpec b))) = BF) ∧
    (∀ b : Nat,
      (evalHinge3 (scopeCellProfile bfCell4
        (scopeExtraBits (creatorScopeSpec b) (agentScopeSpec b)))).status =
          .commissionedAgentFavored ∧
      (evalHinge3 (scopeCellProfile bfCell4Worship2Broad
        (scopeExtraBits (creatorScopeSpec b) (agentScopeSpec b)))).status =
          .commissionedAgentFavored) ∧
    -- 2. Registered 3-boundary ordered Creator catalog (`n : Fin 4`, max Δ = 6): NO flip on Cell 3, Cell 1, or Baseline+Worship.
    (∀ n : Fin 4,
      scopeExtraBits (creatorRegisteredOrderedSpec n) agentBaseSpec ≤ 6 ∧
      (evalHinge3 (scopeCellProfile bfCell3
        (scopeExtraBits (creatorRegisteredOrderedSpec n) agentBaseSpec))).status = .creatorFavored ∧
      (evalHinge3 (scopeCellProfile bfCell1
        (scopeExtraBits (creatorRegisteredOrderedSpec n) agentBaseSpec))).status = .creatorFavored ∧
      (evalHinge3 (scopeCellProfile bfCell1Worship2
        (scopeExtraBits (creatorRegisteredOrderedSpec n) agentBaseSpec))).status = .creatorFavored) ∧
    -- 3. Unrestricted-count extrapolations (`b_C = 4` flips Cell 3; `b_C = 16` flips Baseline+Worship).
    ((evalHinge3 (scopeCellProfile bfCell3
        (scopeExtraBits (creatorScopeSpec 3) agentBaseSpec))).status = .creatorFavored ∧
     (evalHinge3 (scopeCellProfile bfCell3
        (scopeExtraBits (creatorScopeSpec 4) agentBaseSpec))).status = .commissionedAgentFavored) ∧
    ((evalHinge3 (scopeCellProfile bfCell1Worship2
        (scopeExtraBits (creatorScopeSpec 15) agentBaseSpec))).status = .creatorFavored ∧
     (evalHinge3 (scopeCellProfile bfCell1Worship2
        (scopeExtraBits (creatorScopeSpec 16) agentBaseSpec))).status = .commissionedAgentFavored) ∧
    -- 4. Unordered named-subset flips WITHIN the 3 registered Creator qualifications (`c_excl_named = 3`).
    (let twoNamed : Finset (Fin 3) :=
      {creatorBoundaryId .nonConfusionNonDivision, creatorBoundaryId .economicMissionOrder}
     let threeNamed : Finset (Fin 3) := Finset.univ
     (evalHinge3 (scopeCellProfile bfCell3
        (namedExtraBits (.globalRule .creator twoNamed) (.base .commissionedAgent)))).status =
          .commissionedAgentFavored ∧
     (evalHinge3 (scopeCellProfile bfCell1
        (namedExtraBits (.globalRule .creator threeNamed) (.base .commissionedAgent)))).status =
          .commissionedAgentFavored ∧
     (evalHinge3 (scopeCellProfile bfCell1Worship2
        (namedExtraBits (.globalRule .creator threeNamed) (.base .commissionedAgent)))).status =
          .creatorFavored) ∧
    -- 5. Sharp Cell 4 transition (`Δ = -5` Agent vs. `Δ = -6` Creator).
    ((evalHinge3 (scopeCellProfile bfCell4 (-5))).status = .commissionedAgentFavored ∧
     (evalHinge3 (scopeCellProfile bfCell4 (-6))).status = .creatorFavored) := by
  have hb := all_cells_exact_dyadic_brackets
  have hCell1 := hb.1
  have hCell1W2 := hb.2.1
  have hCell3 := hb.2.2.2.1
  have hCell4 := hb.2.2.2.2.1
  have hCell4W2B := hb.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro BF b
    rw [hinge3PosteriorOdds_scopeCellProfile, (symmetric_boundary_cancellation b b).2.1 rfl]
    simp [signedTwoPow]
  · intro b
    have hzero : scopeExtraBits (creatorScopeSpec b) (agentScopeSpec b) = 0 :=
      (symmetric_boundary_cancellation b b).2.1 rfl
    rw [hzero]
    exact ⟨(exact_integer_tipping_threshold hCell4.1 hCell4.2 0).2.2.2 (by omega),
           (exact_integer_tipping_threshold hCell4W2B.1 hCell4W2B.2 0).2.2.2 (by omega)⟩
  · intro n
    have hlen : (canonicalCreatorPrefix n).length ≤ 3 := by
      fin_cases n <;> decide
    have hle6 : scopeExtraBits (creatorRegisteredOrderedSpec n) agentBaseSpec ≤ 6 := by
      unfold creatorRegisteredOrderedSpec
      rw [(symmetric_boundary_cancellation (canonicalCreatorPrefix n).length 0).2.2.2.2.1]
      omega
    exact ⟨hle6,
      (exact_integer_tipping_threshold hCell3.1 hCell3.2 _).2.2.1 hle6,
      (exact_integer_tipping_threshold hCell1.1 hCell1.2 _).2.2.1 (by omega),
      (exact_integer_tipping_threshold hCell1W2.1 hCell1W2.2 _).2.2.1 (by omega)⟩
  · have h6 : scopeExtraBits (creatorScopeSpec 3) agentBaseSpec = 6 :=
      (symmetric_boundary_cancellation 3 0).2.2.2.2.1
    rw [h6]
    exact (exact_integer_tipping_threshold hCell3.1 hCell3.2 6).2.2.1 (by omega)
  · have h7 : scopeExtraBits (creatorScopeSpec 4) agentBaseSpec = 7 :=
      (symmetric_boundary_cancellation 4 0).2.2.2.2.1
    rw [h7]
    exact (exact_integer_tipping_threshold hCell3.1 hCell3.2 7).2.2.2 (by omega)
  · have h18 : scopeExtraBits (creatorScopeSpec 15) agentBaseSpec = 18 :=
      (symmetric_boundary_cancellation 15 0).2.2.2.2.1
    rw [h18]
    exact (exact_integer_tipping_threshold hCell1W2.1 hCell1W2.2 18).2.2.1 (by omega)
  · have h19 : scopeExtraBits (creatorScopeSpec 16) agentBaseSpec = 19 :=
      (symmetric_boundary_cancellation 16 0).2.2.2.2.1
    rw [h19]
    exact (exact_integer_tipping_threshold hCell1W2.1 hCell1W2.2 19).2.2.2 (by omega)
  · have h9 : namedExtraBits (.globalRule .creator
        {creatorBoundaryId .nonConfusionNonDivision, creatorBoundaryId .economicMissionOrder})
        (.base .commissionedAgent) = 9 := by
      have hns := namedScopeSpec_lengths_and_symmetry .creator ∅
        {creatorBoundaryId .nonConfusionNonDivision, creatorBoundaryId .economicMissionOrder} ∅
        {0} ⟨0, by simp⟩
      rw [hns.2.2.2.2.2.1]
      decide
    rw [h9]
    exact (exact_integer_tipping_threshold hCell3.1 hCell3.2 9).2.2.2 (by omega)
  · have h12 : namedExtraBits (.globalRule .creator (Finset.univ : Finset (Fin 3)))
        (.base .commissionedAgent) = 12 := by
      have hns := namedScopeSpec_lengths_and_symmetry .creator ∅
        (Finset.univ : Finset (Fin 3)) ∅ {0} ⟨0, by simp⟩
      rw [hns.2.2.2.2.2.1]
      decide
    rw [h12]
    exact (exact_integer_tipping_threshold hCell1.1 hCell1.2 12).2.2.2 (by omega)
  · have h12 : namedExtraBits (.globalRule .creator (Finset.univ : Finset (Fin 3)))
        (.base .commissionedAgent) = 12 := by
      have hns := namedScopeSpec_lengths_and_symmetry .creator ∅
        (Finset.univ : Finset (Fin 3)) ∅ {0} ⟨0, by simp⟩
      rw [hns.2.2.2.2.2.1]
      decide
    rw [h12]
    exact (exact_integer_tipping_threshold hCell1W2.1 hCell1W2.2 12).2.2.1 (by omega)
  · exact (exact_integer_tipping_threshold hCell4.1 hCell4.2 (-5)).2.2.2 (by omega)
  · exact (exact_integer_tipping_threshold hCell4.1 hCell4.2 (-6)).2.2.1 (by omega)

/-! ## Section 3: Verified Transfer Atlas (`6` `ConstraintTransfer`s), Master Theorem & Audits -/

#ddf_witness wholeSpec_prefixFree :
    ¬ (encodeScopeSpec (creatorScopeSpec 0) <+: encodeScopeSpec (creatorScopeSpec 1)) ∧
    ¬ (encodeScopeSpec (creatorScopeSpec 1) <+: encodeScopeSpec (creatorScopeSpec 0)) :=
  wholeSpec_prefixFree (scopeSpecs_selfDelimiting .creator 0 0).2.1
    (scopeSpecs_selfDelimiting .creator 1 0).2.1 (by decide)

#ddf_witness exact_integer_tipping_threshold :
    (1 < bfCell4 * signedTwoPow (-(-6)) ↔ (-6 : Int) ≤ -6) ∧
    (evalHinge3 (scopeCellProfile bfCell4 (-6))).status = .creatorFavored ∧
    (evalHinge3 (scopeCellProfile bfCell4 (-5))).status = .commissionedAgentFavored := by
  have hb := all_cells_exact_dyadic_brackets
  exact ⟨(exact_integer_tipping_threshold hb.2.2.2.2.1.1 hb.2.2.2.2.1.2 (-6)).1,
    (exact_integer_tipping_threshold hb.2.2.2.2.1.1 hb.2.2.2.2.1.2 (-6)).2.2.1 (by omega),
    (exact_integer_tipping_threshold hb.2.2.2.2.1.1 hb.2.2.2.2.1.2 (-5)).2.2.2 (by omega)⟩

/-- Helper constructing a verified cross-layer `ConstraintTransfer` entry. -/
private def w8mdlTransfer (id : String) (source target : CanonicalNode)
    (law result : Lean.Name) (kind : TransferKind)
    (eliminates : List String) (pricesOrShapes leavesOpen regime : String) :
    ConstraintTransfer :=
  ⟨id, source, target, law.toString, result.toString, kind,
    eliminates, pricesOrShapes, leavesOpen, regime⟩

/-- Six verified cross-layer constraint transfers prefixed `"XFER.W8MDL."`, covering all four
`TransferKind` constructors (`.forbids`, `.prices`, `.shapes`, `.leavesOpen`) with strict
`.thmInfo`-only proof-body reachability from `targetConsequenceName` to `sourceLawName`. -/
def wave8ScopeSensitiveMDLHinge3Transfers : List ConstraintTransfer :=
  [ w8mdlTransfer "XFER.W8MDL.WHOLE_PREFIX_FREE" .informationalQuantumSubstrate .r9_ultimateTelos
      ``DDF.Interop.AlgorithmicInformationAndMDL.kraft_inequality
      ``scopeClause_codebook_and_wholeSpec_kraft_valid .forbids
      ["Unpriced or Kraft-violating variable-length clause extensions in Hinge 3 MDL accounting"]
      "The 7-token ScopeClauseToken codebook attains exact Kraft sum 1, every deduplicated list of self-delimiting whole specifications is prefix-free with Kraft sum <= 1, and impossible tuples like (1,1,1) are ruled out."
      "Alternative universal prefix-free grammars that allocate different base lengths to core vs. boundary tokens (such as swappedRuleBoundaryWordMap)."
      "Prefix-free binary MDL specification grammars over finite token alphabets with self-delimiting stop tokens."
  , w8mdlTransfer "XFER.W8MDL.GLOBAL_VS_ADHOC" .informationalQuantumSubstrate .r8_moralObligation
      ``DDF.Interop.AlgorithmicInformationAndMDL.kraft_inequality
      ``scope_invariance_vs_boundary_sensitivity .prices
      ["Treating O(1) homogeneous witness coverage and distinct-category exclusion boundaries as identical pricing operations"]
      "For any SymmetricScopeWordMap and positive patch count 0 < k, a unified global rule with b exclusion steps beats k patches iff c_rule + b * c_excl < k * c_patch, mirrored in the injective NamedScopeSpec model (3 + 3 * |B| < 4 * |P|)."
      "How many distinct exclusion categories a given historical corpus empirically motivates."
      "Parametric prefix-free symmetric MDL coding plus injective named-subset / named-passage encoding."
  , w8mdlTransfer "XFER.W8MDL.SYMMETRIC_PARITY" .informationalQuantumSubstrate .r9_ultimateTelos
      ``DDF.Kernel.Hinge3EmpiricalAndMDLCalibration.mdlCodebook_prefixFree_and_kraft_exact
      ``scopeGrammar_extends_flat_mdlCodebook_symmetrically .shapes
      ["Asymmetric or rigged MDL bit penalties that privilege either Creator or Commissioned Agent at equal boundary counts"]
      "Recovers all five flat mdlCodebook lengths [12, 15, 12, 15, 18] and signed bit differences [3, 0, -3, 0] while enforcing exact cancellation (scopeExtraBits = 0) whenever b_C = b_A."
      "Whether Creator two-natures qualification and Agent cultic exclusion require equal or unequal boundary counts in a given theological model."
      "Symmetric Creator vs. Commissioned-Agent specification coding over shared monotheism core."
  , w8mdlTransfer "XFER.W8MDL.SIGNED_CROSSOVER" .informationalQuantumSubstrate .r9_ultimateTelos
      ``DDF.Hinges.CreatorVsCommissionedAgentHinge.signedOdds_eq
      ``scope_signedOdds_crossover_iff .prices
      ["Separating prefix-free specification complexity from exact Bayesian posterior odds crossover"]
      "Under SignedCodeLengths induced by ScopeClauseToken, real posterior odds equal BF_total * 2^(-Delta) and cross 1 exactly where BF_total crosses 2^Delta."
      "Empirical calibration of BF_cosmo, BF_miracle, and prerogativeBF."
      "Real-valued Hinge 3 Bayesian model comparison with symmetric coding priors."
  , w8mdlTransfer "XFER.W8MDL.CELL4_BOUNDARY_LADDER" .r2_causalRole .r9_ultimateTelos
      ``DDF.Interop.AlgorithmicInformationAndMDL.kraft_inequality
      ``cell4_boundary_ladder_and_all_cell_tipping_points .shapes
      ["Leaving the Cell 4 boundary ladder or the three 6-witness broad calibrations unanalyzed across exact integer bit thresholds"]
      "Certifies exact integer tipping thresholds m across all eleven Hinge 3 cells under monotone copy-star aggregation (including compiler broad ~6256.75 m=12, pure cultic-only broad ~103.40 m=6, and maximal stress broad ~34.47 m=5) and the Cell 4 ordered-hierarchy boundary ladder n = 0..3 (~0.2090 -> ~0.4179 -> ~0.8358 Agent-favored -> ~1.6717:1 Creator-favored at n = 3)."
      "Alternative historical-critical priors outside the registered Laplace and Segal-Boyarin mediator matrices."
      "Monotone copy-star rational Hinge 3 Bayes factors from DDF.Kernel.LogicEngine across 2- and 6-witness worship extensions."
  , w8mdlTransfer "XFER.W8MDL.OPEN_BOUNDARY_FLIP" .r8_moralObligation .r9_ultimateTelos
      ``DDF.Interop.AlgorithmicInformationAndMDL.kraft_inequality
      ``creator_and_agent_symmetric_flip_openness .leavesOpen
      ["Claiming that scope-sensitive MDL coding predetermines a Creator verdict across all boundary encodings and counts"]
      "Distinguishes fixed-BF equal-boundary Agent verdicts (plain Cell 4 and 2-witness broad), non-flip across the 3-step ordered Creator catalog (max Delta = 6), unrestricted extrapolations (b_C = 4 on Cell 3, b_C = 16 on Baseline+Worship), and in-catalog named-subset flips (2 named boundaries flipping Cell 3 and 3 named boundaries flipping Cell 1 at c_excl_named = 3)."
      "Which boundary-coding convention (ordered public hierarchy vs. unordered named subset) and boundary count best formalizes competing ontologies."
      "Fixed-BF sensitivity analysis paired with live 154-dossier compiler admissibility verification."
  ]

/-- Structural metadata verification for `wave8ScopeSensitiveMDLHinge3Transfers`: unique IDs,
exact length `6`, `"XFER.W8MDL."` prefix conformance, and coverage of all four `TransferKind`s. -/
theorem wave8ScopeSensitiveMDLHinge3Transfers_verified :
    (wave8ScopeSensitiveMDLHinge3Transfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave8ScopeSensitiveMDLHinge3Transfers.length = 6 ∧
    (∀ t ∈ wave8ScopeSensitiveMDLHinge3Transfers,
      t.bridgeId.toList.take 11 = "XFER.W8MDL.".toList) ∧
    ∀ k : TransferKind,
      (wave8ScopeSensitiveMDLHinge3Transfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro k
  cases k <;> decide

/-- **Monomorphic Master Theorem (`levelParams = []`)**:
Unites the parametric symmetric prefix-code laws, Kraft impossibility of `(1,1,1)`,
canonical and swapped complete word maps, exact round-trip decoding and whole-spec
prefix-freeness, injective named-subset / named-passage encoding (`NamedScopeSpec`),
backward compatibility with `mdlCodebook`, scope-invariance vs. boundary-sensitivity,
real and rational signed-odds crossovers, all 11 cell dyadic brackets (including all three
6-witness broad modes), live 154-dossier compiler agreement and admissibility gates, the
Cell 4 boundary ladder, symmetric two-sided openness (ordered catalog, extrapolations, and
named-subset flips), and the six-entry `"XFER.W8MDL."` transfer catalog. -/
theorem wave8_scope_sensitive_mdl_hinge3_master :
    (type_of% @adHocPatchScopeSpec_zero_eq_base_and_pos_ne) ∧
    (type_of% @parametric_symmetric_prefix_code_laws) ∧
    (type_of% @no_symmetric_wordMap_all_one_bit) ∧
    (type_of% @scopeToken_coverage_and_prefixIncomparable) ∧
    (type_of% @decodeScopeSpec_encodeScopeSpec) ∧
    (type_of% @wholeSpec_prefixFree) ∧
    (type_of% @scopeSpecs_selfDelimiting) ∧
    (type_of% @registeredOrderedSpec_injective_and_decodable) ∧
    (type_of% @scopeClause_codebook_and_wholeSpec_kraft_valid) ∧
    (type_of% @scopeSpecBits_exact) ∧
    (type_of% @global_rule_beats_adhoc_iff) ∧
    (type_of% @symmetric_boundary_cancellation) ∧
    (type_of% @namedScopeSpec_injective_decoding_and_prefixFree) ∧
    (type_of% @namedScopeSpec_lengths_and_symmetry) ∧
    (type_of% @scopeGrammar_extends_flat_mdlCodebook_symmetrically) ∧
    (type_of% @scope_invariance_vs_boundary_sensitivity) ∧
    (type_of% @scope_signedOdds_crossover_iff.{0}) ∧
    (type_of% @cell_favors_creator_iff_net_bits_lt) ∧
    (type_of% @exact_integer_tipping_threshold) ∧
    (type_of% @all_cells_exact_dyadic_brackets) ∧
    (type_of% @live_compiler_agreement_and_admissibility_gates) ∧
    (type_of% @cell4_agent_boundary_ladder_formula) ∧
    (type_of% @cell4_boundary_ladder_and_all_cell_tipping_points) ∧
    (type_of% @creator_and_agent_symmetric_flip_openness) ∧
    (type_of% @wave8ScopeSensitiveMDLHinge3Transfers_verified) :=
  ⟨@adHocPatchScopeSpec_zero_eq_base_and_pos_ne,
   @parametric_symmetric_prefix_code_laws,
   @no_symmetric_wordMap_all_one_bit,
   @scopeToken_coverage_and_prefixIncomparable,
   @decodeScopeSpec_encodeScopeSpec,
   @wholeSpec_prefixFree,
   @scopeSpecs_selfDelimiting,
   @registeredOrderedSpec_injective_and_decodable,
   @scopeClause_codebook_and_wholeSpec_kraft_valid,
   @scopeSpecBits_exact,
   @global_rule_beats_adhoc_iff,
   @symmetric_boundary_cancellation,
   @namedScopeSpec_injective_decoding_and_prefixFree,
   @namedScopeSpec_lengths_and_symmetry,
   @scopeGrammar_extends_flat_mdlCodebook_symmetrically,
   @scope_invariance_vs_boundary_sensitivity,
   @scope_signedOdds_crossover_iff.{0},
   @cell_favors_creator_iff_net_bits_lt,
   @exact_integer_tipping_threshold,
   @all_cells_exact_dyadic_brackets,
   @live_compiler_agreement_and_admissibility_gates,
   @cell4_agent_boundary_ladder_formula,
   @cell4_boundary_ladder_and_all_cell_tipping_points,
   @creator_and_agent_symmetric_flip_openness,
   @wave8ScopeSensitiveMDLHinge3Transfers_verified⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Scope-Sensitive MDL Complexity for Hinge 3"
  master := some ``wave8_scope_sensitive_mdl_hinge3_master
  auditNonVacuous := true
  checkAllLocalStructures := true
  transfers := AuditTransfer.ofList wave8ScopeSensitiveMDLHinge3Transfers
  reachabilityMode := .transitiveDdfThmPruned
  requireImportedSources := true
  requireAllFourKinds := true
  expectedTransferCount := some 6
}

end DDF.UnifiedReality.HingesAndCalibration.ScopeSensitiveMDLHinge3
