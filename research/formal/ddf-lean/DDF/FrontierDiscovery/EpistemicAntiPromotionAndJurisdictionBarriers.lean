import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Basic
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic
import DDF.Epistemology
import DDF.Foundations.OrderAndLattices
import DDF.Kernel.PhilologyLattice

/-!
# Epistemic Anti-Promotion, Multi-Axis Jurisdiction Barriers, and AND-OR Hypergraph Retraction Conservation

This standalone mathematical module unifies three order-theoretic, morphism-theoretic,
and hypergraph-theoretic formalizations governing typed epistemic claims:

1. **Part I: Epistemic Anti-Promotion Under Lossy Compression**
   - Defines three orthogonal epistemic orders: `InferenceStatus` (5-element linear order
     from `contradicted` to `entailed`), `EpistemicRole` (5-element linear order from
     `speculativeHeuristic` to `sourceEstablished`), and `Confidence` (the rational unit
     interval `[0, 1]` in `ℚ`), forming the product bounded distributive lattice
     `ClaimGrade := InferenceStatus × EpistemicRole × Confidence`.
   - Proves `claimGrade_not_total_and_non_collapsible`: high confidence never compensates
     for `underdetermined` inference status or `authorialJudgment` provenance, and no
     order-embedding exists from `ClaimGrade` into any linearly ordered scalar scale `L`.
   - Defines `AdmissibleCompression` as a monotone grade summary factoring soundly through
     a deflationary premise-context coarsening (`coarsen p ≤ p`), including Galois quotient
     coarsening (`quotientCoarsen_galois`), composition closure, and a concrete computable
     witness (`dropInferenceCompression`).
   - Proves `lossy_compression_cannot_promote_grade`: every admissible lossy compression
     satisfies `c.compress g ≤ g` componentwise and can never promote `underdetermined`
     to `entailed` or `authorialJudgment` to `sourceEstablished`.

2. **Part II: Five-Axis Layer Disentanglement, Seven-Tier Relation Hierarchy, and
   Eight-Jurisdiction Authority-Laundering Barrier**
   - Factors typed claims across five orthogonal axes:
     `LayerCoord := Jurisdiction × Scale × Channel × ReceiverDimension × AuthorityRole`
     (with `6000` distinct coordinates and proved per-axis independence).
   - Formalizes the 7-tier cross-field relation hierarchy `RelationTier` orthogonal to
     5-tier `EmpiricalMaturity`, plus the 8-jurisdiction matrix (`Jurisdiction`) and
     5 explicit typed bridge mechanisms (`BridgeKind`).
   - Defines an inductive typed authority-transfer system `DerivesAuthority` with
     path-chain extraction (`derivesAuthority_extract_chain`) and proves
     `maximal_maturity_convergence_yields_no_authority_transfer` (and a general cut
     barrier `no_authority_transfer_across_unbridged_cut`): even maximal empirical
     maturity paired with structural convergence or formal isomorphism yields zero
     derivable authority transfer across an unwitnessed jurisdiction boundary.
   - Proves `bridge_composition_weakest_link` (composite bridges track minimum relation
     tier, minimum maturity, and the union of bridge assumptions without dropping any
     assumption) and `epistemic_vs_ontological_order_inversion` (exact separation of the
     epistemic order of discovery from the ontological order of grounding).

3. **Part III: Five-Layer Formal Verification Stratification and AND-OR Hypergraph
   Retraction Conservation**
   - Formalizes the 5-layer formal verification hierarchy (`VerificationLayer`) with
     constructive mathematical `FormalArtifact` countermodels proving
     `verification_layers_strictly_separated`: passing layers `1..k` yields zero guarantee
     of layer `k+1` (and for every strict pair `k < m`).
   - Formalizes finite AND-OR dependency hypergraphs (`AndOrHypergraph V`) with support
     hyperedges (`premises : Finset V`, `conclusion : V`), inductive derivability
     (`Derivable`), Knaster-Tarski least-fixed-point closure (`lfpClosure`), and explicit
     derivation trees (`DerivTree`), proving exact equivalence among all three.
   - Proves `retraction_monotone`, `essential_premise_retraction_invalidates_cone`,
     `alternative_or_path_preserves_support`, `and_or_retraction_dichotomy`,
     `retract_hitting_set_invalidates_claim`, a concrete finite witness on `Fin 5`, and
     a cross-link to philological Galois restriction (`philological_pruning_monotone_retraction`).

4. **Part IV: Unified Synthesis**
   - Combines Parts I, II, and III into `epistemic_jurisdiction_retraction_synthesis`.
-/

namespace DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers

open DDF.Foundations.OrderAndLattices
  (FinRanked InteriorOp not_exists_order_representation_linearOrder_of_incomparable)

universe u v w

/-!
================================================================================
## Part I: Epistemic Anti-Promotion Under Lossy Compression
================================================================================
-/

section PartI_EpistemicAntiPromotion

/-- Five-level linear order of logical and evidential inference status. -/
inductive InferenceStatus : Type where
  | contradicted
  | underdetermined
  | compatible
  | supported
  | entailed
  deriving Repr

namespace InferenceStatus

/-- Canonical rank embedding `InferenceStatus` into `ℕ`. -/
def rank : InferenceStatus → ℕ
  | .contradicted => 0
  | .underdetermined => 1
  | .compatible => 2
  | .supported => 3
  | .entailed => 4

/-- Canonical finite-rank witness connecting `InferenceStatus` to `Fin 5`. -/
def finRanked : FinRanked InferenceStatus 5 :=
  FinRanked.ofRank (n := 5) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .contradicted | 1 => .underdetermined | 2 => .compatible
      | 3 => .supported | _ => .entailed)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder InferenceStatus := finRanked.toLinearOrder

theorem le_iff (a b : InferenceStatus) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : InferenceStatus) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder InferenceStatus := finRanked.toBoundedOrder (by decide)

/-- Explicit equivalence between `InferenceStatus` and `Fin 5`. -/
def equivFin : InferenceStatus ≃ Fin 5 := finRanked.toFin

instance : Fintype InferenceStatus := finRanked.toFintype

theorem card_eq : Fintype.card InferenceStatus = 5 := finRanked.card_eq_of_fintype

theorem strict_chain :
    InferenceStatus.contradicted < InferenceStatus.underdetermined ∧
    InferenceStatus.underdetermined < InferenceStatus.compatible ∧
    InferenceStatus.compatible < InferenceStatus.supported ∧
    InferenceStatus.supported < InferenceStatus.entailed := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lt_iff, rank]

end InferenceStatus

/-- Five-level linear order of epistemic provenance and warrant role. -/
inductive EpistemicRole : Type where
  | speculativeHeuristic
  | authorialJudgment
  | crossDomainBridge
  | empiricalCalibration
  | sourceEstablished
  deriving Repr

namespace EpistemicRole

/-- Canonical rank embedding `EpistemicRole` into `ℕ`. -/
def rank : EpistemicRole → ℕ
  | .speculativeHeuristic => 0
  | .authorialJudgment => 1
  | .crossDomainBridge => 2
  | .empiricalCalibration => 3
  | .sourceEstablished => 4

/-- Canonical finite-rank witness connecting `EpistemicRole` to `Fin 5`. -/
def finRanked : FinRanked EpistemicRole 5 :=
  FinRanked.ofRank (n := 5) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .speculativeHeuristic | 1 => .authorialJudgment | 2 => .crossDomainBridge
      | 3 => .empiricalCalibration | _ => .sourceEstablished)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder EpistemicRole := finRanked.toLinearOrder

theorem le_iff (a b : EpistemicRole) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : EpistemicRole) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder EpistemicRole := finRanked.toBoundedOrder (by decide)

/-- Explicit equivalence between `EpistemicRole` and `Fin 5`. -/
def equivFin : EpistemicRole ≃ Fin 5 := finRanked.toFin

instance : Fintype EpistemicRole := finRanked.toFintype

theorem card_eq : Fintype.card EpistemicRole = 5 := finRanked.card_eq_of_fintype

theorem strict_chain :
    EpistemicRole.speculativeHeuristic < EpistemicRole.authorialJudgment ∧
    EpistemicRole.authorialJudgment < EpistemicRole.crossDomainBridge ∧
    EpistemicRole.crossDomainBridge < EpistemicRole.empiricalCalibration ∧
    EpistemicRole.empiricalCalibration < EpistemicRole.sourceEstablished := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lt_iff, rank]

/-- Injective embedding of `DDF.Epistemology.WarrantOrigin` into the linearly ordered
`EpistemicRole` scale, placing `authorialJudgment` strictly below `sourceEstablished`. -/
def ofWarrantOrigin : DDF.Epistemology.WarrantOrigin → EpistemicRole
  | .unknown => .speculativeHeuristic
  | .authorialJudgment => .authorialJudgment
  | .ddfInference => .crossDomainBridge
  | .sourceEstablished => .sourceEstablished

theorem ofWarrantOrigin_injective : Function.Injective ofWarrantOrigin := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (simp [ofWarrantOrigin] at h)

theorem ofWarrantOrigin_authorial_lt_source :
    ofWarrantOrigin .authorialJudgment < ofWarrantOrigin .sourceEstablished := by
  simp [ofWarrantOrigin, lt_iff, rank]

end EpistemicRole

/-- Exact rational confidence level in the closed unit interval `[0, 1]`. -/
@[ext]
structure Confidence : Type where
  val : ℚ
  zero_le : 0 ≤ val
  le_one : val ≤ 1

namespace Confidence

theorem val_injective : Function.Injective val := by
  intro a b h
  exact Confidence.ext h

instance : LinearOrder Confidence :=
  LinearOrder.lift' val val_injective

theorem le_iff (a b : Confidence) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

theorem lt_iff (a b : Confidence) : a < b ↔ a.val < b.val := Iff.rfl

/-- Minimal confidence `0`. -/
def zero : Confidence := ⟨0, le_rfl, by norm_num⟩

/-- Midpoint confidence `1 / 2`. -/
def half : Confidence := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Maximal confidence `1`. -/
def one : Confidence := ⟨1, by norm_num, le_rfl⟩

instance : BoundedOrder Confidence where
  bot := zero
  top := one
  bot_le a := a.zero_le
  le_top a := a.le_one

theorem zero_lt_half_lt_one : zero < half ∧ half < one := by
  constructor
  · rw [lt_iff]; norm_num [zero, half]
  · rw [lt_iff]; norm_num [half, one]

end Confidence

/-- Three-coordinate epistemic grade equipped with the product partial order and
bounded distributive lattice structure on `InferenceStatus × EpistemicRole × Confidence`. -/
abbrev ClaimGrade : Type := InferenceStatus × EpistemicRole × Confidence

namespace ClaimGrade

/-- Inference status coordinate of a `ClaimGrade`. -/
def status (g : ClaimGrade) : InferenceStatus := g.1

/-- Provenance role coordinate of a `ClaimGrade`. -/
def role (g : ClaimGrade) : EpistemicRole := g.2.1

/-- Calibrated confidence coordinate of a `ClaimGrade`. -/
def conf (g : ClaimGrade) : Confidence := g.2.2

theorem le_iff (g₁ g₂ : ClaimGrade) :
    g₁ ≤ g₂ ↔ g₁.1 ≤ g₂.1 ∧ g₁.2.1 ≤ g₂.2.1 ∧ g₁.2.2 ≤ g₂.2.2 :=
  Iff.rfl

end ClaimGrade

/-- No order-preserving and order-reflecting scalar collapse exists from `ClaimGrade` into
any linearly ordered type `L`. -/
theorem claimGrade_not_embeddable_in_linearOrder (L : Type u) [LinearOrder L] :
    ¬ ∃ φ : ClaimGrade → L, ∀ g₁ g₂ : ClaimGrade, g₁ ≤ g₂ ↔ φ g₁ ≤ φ g₂ := by
  let gUndetHiConf : ClaimGrade := (.underdetermined, .sourceEstablished, Confidence.one)
  let gEntLoConf : ClaimGrade := (.entailed, .sourceEstablished, Confidence.zero)
  have h1a : ¬ gUndetHiConf ≤ gEntLoConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨_, _, hconf⟩
    rw [Confidence.le_iff] at hconf
    dsimp only [gUndetHiConf, gEntLoConf, Confidence.one, Confidence.zero] at hconf
    norm_num at hconf
  have h1b : ¬ gEntLoConf ≤ gUndetHiConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨hstat, _, _⟩
    rw [InferenceStatus.le_iff] at hstat
    dsimp only [gEntLoConf, gUndetHiConf] at hstat
    simp [InferenceStatus.rank] at hstat
  exact not_exists_order_representation_linearOrder_of_incomparable ⟨h1a, h1b⟩

/-- **Non-Comparability and Non-Collapsibility Theorem for `ClaimGrade`.**
The product partial order `InferenceStatus × EpistemicRole × Confidence` is strictly
non-total across all three coordinate pairs:
1. Maximal confidence `1` never dominates or compensates for `underdetermined` inference
   status relative to `entailed` with confidence `0`.
2. Maximal confidence `1` never dominates or compensates for `authorialJudgment`
   provenance relative to `sourceEstablished` with confidence `0`.
3. `sourceEstablished` provenance never dominates `entailed` inference status when
   status is `underdetermined` and provenance is `authorialJudgment`.
4. For every linearly ordered scalar type `L`, no map `φ : ClaimGrade → L` can both
   preserve and reflect the product order (`∀ g₁ g₂, g₁ ≤ g₂ ↔ φ g₁ ≤ φ g₂`).
5. Every map `φ : ClaimGrade → L` into a linear order forces an artificial comparison
   between the incomparable pair `(underdetermined, sourceEstablished, 1)` and
   `(entailed, sourceEstablished, 0)`. -/
theorem claimGrade_not_total_and_non_collapsible :
    let gUndetHiConf : ClaimGrade := (.underdetermined, .sourceEstablished, Confidence.one)
    let gEntLoConf : ClaimGrade := (.entailed, .sourceEstablished, Confidence.zero)
    let gAuthHiConf : ClaimGrade := (.entailed, .authorialJudgment, Confidence.one)
    let gUndetSrc : ClaimGrade := (.underdetermined, .sourceEstablished, Confidence.half)
    let gEntAuth : ClaimGrade := (.entailed, .authorialJudgment, Confidence.half)
    (¬ gUndetHiConf ≤ gEntLoConf ∧ ¬ gEntLoConf ≤ gUndetHiConf) ∧
    (¬ gAuthHiConf ≤ gEntLoConf ∧ ¬ gEntLoConf ≤ gAuthHiConf) ∧
    (¬ gUndetSrc ≤ gEntAuth ∧ ¬ gEntAuth ≤ gUndetSrc) ∧
    (∀ (L : Type u) [LinearOrder L],
      ¬ ∃ φ : ClaimGrade → L, ∀ g₁ g₂ : ClaimGrade, g₁ ≤ g₂ ↔ φ g₁ ≤ φ g₂) ∧
    (∀ (L : Type u) [LinearOrder L] (φ : ClaimGrade → L),
      φ gUndetHiConf ≤ φ gEntLoConf ∨ φ gEntLoConf ≤ φ gUndetHiConf) := by
  intro gUndetHiConf gEntLoConf gAuthHiConf gUndetSrc gEntAuth
  have h1a : ¬ gUndetHiConf ≤ gEntLoConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨_, _, hconf⟩
    rw [Confidence.le_iff] at hconf
    dsimp only [gUndetHiConf, gEntLoConf, Confidence.one, Confidence.zero] at hconf
    norm_num at hconf
  have h1b : ¬ gEntLoConf ≤ gUndetHiConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨hstat, _, _⟩
    rw [InferenceStatus.le_iff] at hstat
    dsimp only [gEntLoConf, gUndetHiConf] at hstat
    simp [InferenceStatus.rank] at hstat
  have h2a : ¬ gAuthHiConf ≤ gEntLoConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨_, _, hconf⟩
    rw [Confidence.le_iff] at hconf
    dsimp only [gAuthHiConf, gEntLoConf, Confidence.one, Confidence.zero] at hconf
    norm_num at hconf
  have h2b : ¬ gEntLoConf ≤ gAuthHiConf := by
    rw [ClaimGrade.le_iff]
    rintro ⟨_, hrole, _⟩
    rw [EpistemicRole.le_iff] at hrole
    dsimp only [gEntLoConf, gAuthHiConf] at hrole
    simp [EpistemicRole.rank] at hrole
  have h3a : ¬ gUndetSrc ≤ gEntAuth := by
    rw [ClaimGrade.le_iff]
    rintro ⟨_, hrole, _⟩
    rw [EpistemicRole.le_iff] at hrole
    dsimp only [gUndetSrc, gEntAuth] at hrole
    simp [EpistemicRole.rank] at hrole
  have h3b : ¬ gEntAuth ≤ gUndetSrc := by
    rw [ClaimGrade.le_iff]
    rintro ⟨hstat, _, _⟩
    rw [InferenceStatus.le_iff] at hstat
    dsimp only [gEntAuth, gUndetSrc] at hstat
    simp [InferenceStatus.rank] at hstat
  refine ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩,
    fun L _ => claimGrade_not_embeddable_in_linearOrder L,
    fun L _ φ => le_total (φ gUndetHiConf) (φ gEntLoConf)⟩

/-- Every weighted linear score over `ℚ` fails to reflect the `ClaimGrade` partial order:
it always introduces a spurious comparison between incomparable grades, and whenever the
confidence weight exceeds a single status step (`wStatus < wConf`), raising confidence from
`0` to `1` strictly outscores a drop from `compatible` to `underdetermined`. -/
theorem weighted_score_forces_spurious_comparison (wStatus wRole wConf : ℚ) :
    let score : ClaimGrade → ℚ := fun g =>
      wStatus * (g.1.rank : ℚ) + wRole * (g.2.1.rank : ℚ) + wConf * g.2.2.val
    (¬ ∀ g₁ g₂ : ClaimGrade, g₁ ≤ g₂ ↔ score g₁ ≤ score g₂) ∧
    (wStatus < wConf →
      score (.compatible, .authorialJudgment, Confidence.zero) <
        score (.underdetermined, .authorialJudgment, Confidence.one)) := by
  intro score
  refine ⟨?_, ?_⟩
  · intro h
    exact claimGrade_not_embeddable_in_linearOrder ℚ ⟨score, h⟩
  · intro hw
    dsimp only [score, InferenceStatus.rank, EpistemicRole.rank, Confidence.zero, Confidence.one]
    norm_num
    linarith

/-- An admissible lossy compression morphism over an ordered premise-context space
`(Prem, ≤)` (such as finite premise sets `Finset P` or general premise sets `Set P`
ordered by inclusion `⊆`).

The grade summary map `compress : ClaimGrade → ClaimGrade` is admissible when:
1. `eval : Prem → ClaimGrade` is a monotone epistemic evaluator realizing all grades
   (`eval_surj`),
2. `coarsen : Prem → Prem` is a monotone, deflationary (`coarsen p ≤ p`) premise-set
   coarsening that may drop or blur premises without fabricating new ones,
3. `compress` is monotone on `ClaimGrade` (`compress_mono`), and
4. `compress` is sound relative to `coarsen`: for every premise context `p`,
   `compress (eval p) ≤ eval (coarsen p)`. -/
structure AdmissibleCompression (Prem : Type u) [PartialOrder Prem] where
  eval : Prem → ClaimGrade
  eval_mono : Monotone eval
  eval_surj : Function.Surjective eval
  coarsen : Prem → Prem
  coarsen_mono : Monotone coarsen
  coarsen_le : ∀ p, coarsen p ≤ p
  compress : ClaimGrade → ClaimGrade
  compress_mono : Monotone compress
  sound_factor : ∀ p, compress (eval p) ≤ eval (coarsen p)

/-- **Epistemic Anti-Promotion Theorem Under Lossy Compression.**
For every admissible lossy compression `c` over any ordered premise space `Prem` and
every claim grade `g : ClaimGrade`:
1. `c.compress g ≤ g` (equivalently componentwise across inference status, provenance
   role, and calibrated confidence);
2. If `g.1 = .underdetermined`, then `(c.compress g).1 ≤ .underdetermined` and in
   particular `(c.compress g).1 ≠ .entailed` (hence reaching none of `.compatible`,
   `.supported`, or `.entailed`);
3. If `g.2.1 = .authorialJudgment`, then `(c.compress g).2.1 ≤ .authorialJudgment` and in
   particular `(c.compress g).2.1 ≠ .sourceEstablished`. -/
theorem lossy_compression_cannot_promote_grade {Prem : Type u} [PartialOrder Prem]
    (c : AdmissibleCompression Prem) (g : ClaimGrade) :
    c.compress g ≤ g ∧
    ((c.compress g).1 ≤ g.1 ∧ (c.compress g).2.1 ≤ g.2.1 ∧ (c.compress g).2.2 ≤ g.2.2) ∧
    (g.1 = .underdetermined →
      (c.compress g).1 ≤ .underdetermined ∧ (c.compress g).1 ≠ .entailed) ∧
    (g.2.1 = .authorialJudgment →
      (c.compress g).2.1 ≤ .authorialJudgment ∧ (c.compress g).2.1 ≠ .sourceEstablished) := by
  obtain ⟨p, hp⟩ := c.eval_surj g
  have hle : c.compress g ≤ g := by
    rw [← hp]
    exact (c.sound_factor p).trans (c.eval_mono (c.coarsen_le p))
  have hcomp : (c.compress g).1 ≤ g.1 ∧ (c.compress g).2.1 ≤ g.2.1 ∧ (c.compress g).2.2 ≤ g.2.2 :=
    (ClaimGrade.le_iff _ _).mp hle
  refine ⟨hle, hcomp, ?_, ?_⟩
  · intro hstat
    have hle' : (c.compress g).1 ≤ .underdetermined := hstat ▸ hcomp.1
    refine ⟨hle', ?_⟩
    intro hent
    rw [hent, InferenceStatus.le_iff] at hle'
    simp [InferenceStatus.rank] at hle'
  · intro hrole
    have hle' : (c.compress g).2.1 ≤ .authorialJudgment := hrole ▸ hcomp.2.1
    refine ⟨hle', ?_⟩
    intro hsrc
    rw [hsrc, EpistemicRole.le_iff] at hle'
    simp [EpistemicRole.rank] at hle'

/-- Composition of two admissible lossy compressions sharing an evaluator yields an
admissible lossy compression, so iterated summarization never promotes any grade. -/
def AdmissibleCompression.comp {Prem : Type u} [PartialOrder Prem]
    (c₂ c₁ : AdmissibleCompression Prem) (heval : c₂.eval = c₁.eval) :
    AdmissibleCompression Prem where
  eval := c₁.eval
  eval_mono := c₁.eval_mono
  eval_surj := c₁.eval_surj
  coarsen := c₂.coarsen ∘ c₁.coarsen
  coarsen_mono := c₂.coarsen_mono.comp c₁.coarsen_mono
  coarsen_le p := (c₂.coarsen_le (c₁.coarsen p)).trans (c₁.coarsen_le p)
  compress := c₂.compress ∘ c₁.compress
  compress_mono := c₂.compress_mono.comp c₁.compress_mono
  sound_factor p := by
    change c₂.compress (c₁.compress (c₁.eval p)) ≤ c₁.eval (c₂.coarsen (c₁.coarsen p))
    have h1 : c₂.compress (c₁.compress (c₁.eval p)) ≤ c₂.compress (c₁.eval (c₁.coarsen p)) :=
      c₂.compress_mono (c₁.sound_factor p)
    have h2 : c₂.compress (c₁.eval (c₁.coarsen p)) ≤ c₁.eval (c₂.coarsen (c₁.coarsen p)) := by
      rw [← heval]
      exact c₂.sound_factor (c₁.coarsen p)
    exact h1.trans h2

/-- Universal image (right adjoint to preimage) along a quotient map `q : X → Q`. -/
def quotientUnivImage {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) : Set Q :=
  {z | ∀ x, q x = z → x ∈ S}

/-- Quotient coarsening operator on state subsets `Set X`: retains only those states `x`
whose entire `q`-equivalence class lies inside `S`. -/
def quotientCoarsen {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) : Set X :=
  q ⁻¹' quotientUnivImage q S

/-- Exact Galois connection `q⁻¹ ⊣ ∀_q` generating `quotientCoarsen q` as its interior operator. -/
theorem quotientCoarsen_galois {X : Type u} {Q : Type v} (q : X → Q) :
    GaloisConnection (fun T : Set Q => q ⁻¹' T) (quotientUnivImage q) := by
  intro T S
  constructor
  · intro h z hz x hxz
    exact h (by change q x ∈ T; rwa [hxz])
  · intro h x hx
    exact h hx x rfl

/-- `quotientCoarsen q` is a monotone, deflationary, idempotent interior operator on `Set X`. -/
theorem quotientCoarsen_interior {X : Type u} {Q : Type v} (q : X → Q) :
    Monotone (quotientCoarsen q) ∧
    (∀ S : Set X, quotientCoarsen q S ⊆ S) ∧
    (∀ S : Set X, quotientCoarsen q (quotientCoarsen q S) = quotientCoarsen q S) :=
  let op := InteriorOp.ofGalois (quotientCoarsen_galois q)
  ⟨op.mono, op.deflationary, op.idem⟩

/-- Any monotone grade summary factoring soundly through an `OrderAndLattices.InteriorOp`
constructs an `AdmissibleCompression Prem` and obeys anti-promotion via
`InteriorOp.anti_promotion_of_sound_factor`. -/
def AdmissibleCompression.ofInteriorOp {Prem : Type u} [PartialOrder Prem]
    (op : InteriorOp Prem)
    (eval : Prem → ClaimGrade) (heval_mono : Monotone eval)
    (heval_surj : Function.Surjective eval)
    (compress : ClaimGrade → ClaimGrade) (hcomp_mono : Monotone compress)
    (hsound : ∀ p, compress (eval p) ≤ eval (op.toFun p)) :
    AdmissibleCompression Prem where
  eval := eval
  eval_mono := heval_mono
  eval_surj := heval_surj
  coarsen := op.toFun
  coarsen_mono := op.mono
  coarsen_le := op.deflationary
  compress := compress
  compress_mono := hcomp_mono
  sound_factor := hsound

theorem AdmissibleCompression.ofInteriorOp_anti_promotion {Prem : Type u} [PartialOrder Prem]
    (op : InteriorOp Prem)
    (eval : Prem → ClaimGrade) (heval_mono : Monotone eval)
    (compress : ClaimGrade → ClaimGrade)
    (hsound : ∀ p, compress (eval p) ≤ eval (op.toFun p)) (p : Prem) :
    compress (eval p) ≤ eval p :=
  op.anti_promotion_of_sound_factor eval heval_mono compress hsound p

/-- Any monotone grade summary factoring soundly through quotient state coarsening
`quotientCoarsen q` constructs an `AdmissibleCompression (Set X)` and obeys anti-promotion. -/
def AdmissibleCompression.ofQuotient {X : Type u} {Q : Type v} (q : X → Q)
    (eval : Set X → ClaimGrade) (heval_mono : Monotone eval)
    (heval_surj : Function.Surjective eval)
    (compress : ClaimGrade → ClaimGrade) (hcomp_mono : Monotone compress)
    (hsound : ∀ S, compress (eval S) ≤ eval (quotientCoarsen q S)) :
    AdmissibleCompression (Set X) :=
  AdmissibleCompression.ofInteriorOp (InteriorOp.ofGalois (quotientCoarsen_galois q))
    eval heval_mono heval_surj compress hcomp_mono hsound

/-- Cross-link to `DDF.Kernel.PhilologyLattice`: original-language philological pruning
`admissibleRestrict O` is a monotone deflationary coarsening, so any grade summary factoring
soundly through it forms an `AdmissibleCompression (Set R)` and can never promote grades. -/
def AdmissibleCompression.ofPhilologyOracle {R : Type u}
    (O : DDF.Kernel.PhilologyLattice.PhilologyOracle R)
    (eval : Set R → ClaimGrade) (heval_mono : Monotone eval)
    (heval_surj : Function.Surjective eval)
    (compress : ClaimGrade → ClaimGrade) (hcomp_mono : Monotone compress)
    (hsound : ∀ S, compress (eval S) ≤ eval (DDF.Kernel.PhilologyLattice.admissibleRestrict O S)) :
    AdmissibleCompression (Set R) :=
  let h := DDF.Kernel.PhilologyLattice.admissibleRestrict_interior O
  AdmissibleCompression.ofInteriorOp
    ⟨DDF.Kernel.PhilologyLattice.admissibleRestrict O, h.1, h.2.1, h.2.2⟩
    eval heval_mono heval_surj compress hcomp_mono hsound

/-- Atomic tagged premises realizing all three coordinates of `ClaimGrade`. -/
abbrev AtomPremise : Type := InferenceStatus ⊕ EpistemicRole ⊕ Confidence

/-- Extract inference-status support from an atomic premise. -/
def atomStatus : AtomPremise → InferenceStatus
  | .inl s => s
  | _ => ⊥

/-- Extract provenance-role support from an atomic premise. -/
def atomRole : AtomPremise → EpistemicRole
  | .inr (.inl r) => r
  | _ => ⊥

/-- Extract confidence support from an atomic premise. -/
def atomConf : AtomPremise → Confidence
  | .inr (.inr q) => q
  | _ => ⊥

/-- Exact computable monotone evaluator on finite sets of atomic premises. -/
def evalAtoms (S : Finset AtomPremise) : ClaimGrade :=
  (S.sup atomStatus, S.sup atomRole, S.sup atomConf)

theorem evalAtoms_mono : Monotone evalAtoms := by
  intro S₁ S₂ hS
  rw [ClaimGrade.le_iff]
  exact ⟨Finset.sup_mono hS, Finset.sup_mono hS, Finset.sup_mono hS⟩

theorem evalAtoms_surj : Function.Surjective evalAtoms := by
  rintro ⟨s, r, q⟩
  let S : Finset AtomPremise := {.inl s, .inr (.inl r), .inr (.inr q)}
  refine ⟨S, ?_⟩
  have hs : S.sup atomStatus = s := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact le_rfl
      · exact bot_le
      · exact bot_le
    · exact Finset.le_sup (f := atomStatus) (by simp [S] : Sum.inl s ∈ S)
  have hr : S.sup atomRole = r := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact bot_le
      · exact le_rfl
      · exact bot_le
    · exact Finset.le_sup (f := atomRole) (by simp [S] : Sum.inr (Sum.inl r) ∈ S)
  have hq : S.sup atomConf = q := by
    apply le_antisymm
    · refine Finset.sup_le fun p hp => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact bot_le
      · exact bot_le
      · exact le_rfl
    · exact Finset.le_sup (f := atomConf) (by simp [S] : Sum.inr (Sum.inr q) ∈ S)
  change (S.sup atomStatus, S.sup atomRole, S.sup atomConf) = (s, r, q)
  rw [hs, hr, hq]

/-- Boolean predicate retaining provenance-role and confidence atoms while dropping
inference-status atoms. -/
def keepNonInference : AtomPremise → Bool
  | .inl _ => false
  | .inr _ => true

/-- Lossy premise filter that strips all inference-status atoms while keeping role and
confidence atoms intact. -/
def coarsenDropInference (S : Finset AtomPremise) : Finset AtomPremise :=
  S.filter fun p => keepNonInference p = true

/-- Concrete non-trivial witness proving `AdmissibleCompression` is inhabited and can
strictly drop grades while never promoting any coordinate. -/
def dropInferenceCompression : AdmissibleCompression (Finset AtomPremise) where
  eval := evalAtoms
  eval_mono := evalAtoms_mono
  eval_surj := evalAtoms_surj
  coarsen := coarsenDropInference
  coarsen_mono := by
    intro S₁ S₂ hS p hp
    rcases Finset.mem_filter.mp hp with ⟨hp₁, hpred⟩
    exact Finset.mem_filter.mpr ⟨hS hp₁, hpred⟩
  coarsen_le S _ hp := (Finset.mem_filter.mp hp).1
  compress g := (⊥, g.2.1, g.2.2)
  compress_mono := by
    intro g₁ g₂ hg
    rw [ClaimGrade.le_iff] at hg ⊢
    exact ⟨bot_le, hg.2.1, hg.2.2⟩
  sound_factor S := by
    rw [ClaimGrade.le_iff]
    refine ⟨bot_le, ?_, ?_⟩
    · refine Finset.sup_le fun p hp => ?_
      cases p with
      | inl _ => exact bot_le
      | inr x =>
        cases x with
        | inl r =>
          have hmem : Sum.inr (Sum.inl r) ∈ coarsenDropInference S :=
            Finset.mem_filter.mpr ⟨hp, rfl⟩
          exact Finset.le_sup (f := atomRole) hmem
        | inr _ => exact bot_le
    · refine Finset.sup_le fun p hp => ?_
      cases p with
      | inl _ => exact bot_le
      | inr x =>
        cases x with
        | inl _ => exact bot_le
        | inr q =>
          have hmem : Sum.inr (Sum.inr q) ∈ coarsenDropInference S :=
            Finset.mem_filter.mpr ⟨hp, rfl⟩
          exact Finset.le_sup (f := atomConf) hmem

theorem dropInferenceCompression_strictly_degrades_top :
    dropInferenceCompression.compress (⊤ : ClaimGrade) < (⊤ : ClaimGrade) := by
  refine lt_of_le_of_ne (lossy_compression_cannot_promote_grade dropInferenceCompression ⊤).1 ?_
  intro h
  have h1 := congrArg Prod.fst h
  change InferenceStatus.contradicted = InferenceStatus.entailed at h1
  cases h1

/-- Range-scoped admissible lossy compression morphism over an ordered premise-context space
`(Prem, ≤)`, identical to `AdmissibleCompression` except that the global surjectivity
requirement `eval_surj` is dropped. Anti-promotion then holds on every realizable grade
`g ∈ Set.range eval` without requiring `eval` to hit unreachable grades. -/
structure RangeAdmissibleCompression (Prem : Type u) [PartialOrder Prem] where
  eval : Prem → ClaimGrade
  eval_mono : Monotone eval
  coarsen : Prem → Prem
  coarsen_mono : Monotone coarsen
  coarsen_le : ∀ p, coarsen p ≤ p
  compress : ClaimGrade → ClaimGrade
  compress_mono : Monotone compress
  sound_factor : ∀ p, compress (eval p) ≤ eval (coarsen p)

/-- Every globally surjective `AdmissibleCompression` forgets `eval_surj` to yield a
`RangeAdmissibleCompression`. -/
def AdmissibleCompression.toRange {Prem : Type u} [PartialOrder Prem]
    (c : AdmissibleCompression Prem) : RangeAdmissibleCompression Prem where
  eval := c.eval
  eval_mono := c.eval_mono
  coarsen := c.coarsen
  coarsen_mono := c.coarsen_mono
  coarsen_le := c.coarsen_le
  compress := c.compress
  compress_mono := c.compress_mono
  sound_factor := c.sound_factor

/-- **Range-Scoped Epistemic Anti-Promotion Theorem (No `eval_surj` Required).**
For every `RangeAdmissibleCompression Prem` and every realizable claim grade
`g ∈ Set.range c.eval`:
1. `c.compress g ≤ g` (componentwise across inference status, provenance role, and confidence);
2. If `g.1 = .underdetermined`, then `(c.compress g).1 ≤ .underdetermined` and
   `(c.compress g).1 ≠ .entailed`;
3. If `g.2.1 = .authorialJudgment`, then `(c.compress g).2.1 ≤ .authorialJudgment` and
   `(c.compress g).2.1 ≠ .sourceEstablished`. -/
theorem range_lossy_compression_cannot_promote_grade {Prem : Type u} [PartialOrder Prem]
    (c : RangeAdmissibleCompression Prem) {g : ClaimGrade} (hg : g ∈ Set.range c.eval) :
    c.compress g ≤ g ∧
    ((c.compress g).1 ≤ g.1 ∧ (c.compress g).2.1 ≤ g.2.1 ∧ (c.compress g).2.2 ≤ g.2.2) ∧
    (g.1 = .underdetermined →
      (c.compress g).1 ≤ .underdetermined ∧ (c.compress g).1 ≠ .entailed) ∧
    (g.2.1 = .authorialJudgment →
      (c.compress g).2.1 ≤ .authorialJudgment ∧ (c.compress g).2.1 ≠ .sourceEstablished) := by
  obtain ⟨p, hp⟩ := hg
  have hle : c.compress g ≤ g := by
    rw [← hp]
    exact (c.sound_factor p).trans (c.eval_mono (c.coarsen_le p))
  have hcomp : (c.compress g).1 ≤ g.1 ∧ (c.compress g).2.1 ≤ g.2.1 ∧ (c.compress g).2.2 ≤ g.2.2 :=
    (ClaimGrade.le_iff _ _).mp hle
  refine ⟨hle, hcomp, ?_, ?_⟩
  · intro hstat
    have hle' : (c.compress g).1 ≤ .underdetermined := hstat ▸ hcomp.1
    refine ⟨hle', ?_⟩
    intro hent
    rw [hent, InferenceStatus.le_iff] at hle'
    simp [InferenceStatus.rank] at hle'
  · intro hrole
    have hle' : (c.compress g).2.1 ≤ .authorialJudgment := hrole ▸ hcomp.2.1
    refine ⟨hle', ?_⟩
    intro hsrc
    rw [hsrc, EpistemicRole.le_iff] at hle'
    simp [EpistemicRole.rank] at hle'

/-- Existential image (left adjoint to preimage) along a quotient map `q : X → Q`. -/
def quotientExistImage {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) : Set Q :=
  {z | ∃ x ∈ S, q x = z}

/-- Dual Pawlak upper approximation on state subsets `Set X`: includes every state `x` whose
`q`-equivalence class intersects `S`. -/
def quotientUpperApprox {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) : Set X :=
  q ⁻¹' quotientExistImage q S

/-- Exact Galois connection `∃_q ⊣ q⁻¹` generating `quotientUpperApprox q` as its closure
operator, dual to `quotientCoarsen_galois` (`q⁻¹ ⊣ ∀_q`). -/
theorem quotientUpperApprox_galois {X : Type u} {Q : Type v} (q : X → Q) :
    GaloisConnection (quotientExistImage q) (fun T : Set Q => q ⁻¹' T) := by
  intro S T
  constructor
  · intro h x hx
    exact h ⟨x, hx, rfl⟩
  · rintro h z ⟨x, hx, rfl⟩
    exact h hx

/-- `quotientUpperApprox q` is a monotone, inflationary, idempotent closure operator on `Set X`. -/
theorem quotientUpperApprox_closure {X : Type u} {Q : Type v} (q : X → Q) :
    Monotone (quotientUpperApprox q) ∧
    (∀ S : Set X, S ⊆ quotientUpperApprox q S) ∧
    (∀ S : Set X, quotientUpperApprox q (quotientUpperApprox q S) = quotientUpperApprox q S) := by
  have hg := quotientUpperApprox_galois q
  refine ⟨hg.monotone_u.comp hg.monotone_l, fun S => hg.le_u_l S, fun S => ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    exact ⟨z, hz, hzy.trans hyx⟩
  · exact hg.le_u_l (quotientUpperApprox q S)

/-- **Pawlak Rough-Set Sandwich Theorem:** Every subset `S ⊆ X` is sandwiched between its
deflationary lower approximation `quotientCoarsen q S` (`q⁻¹ ∘ ∀_q`) and its inflationary
upper approximation `quotientUpperApprox q S` (`q⁻¹ ∘ ∃_q`). -/
theorem pawlak_rough_sandwich {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) :
    quotientCoarsen q S ⊆ S ∧ S ⊆ quotientUpperApprox q S :=
  ⟨(quotientCoarsen_interior q).2.1 S, (quotientUpperApprox_closure q).2.1 S⟩

/-- Pawlak rough boundary of `S` under quotient map `q`: states whose `q`-fiber intersects `S`
without being wholly contained in `S`. -/
def roughBoundary {X : Type u} {Q : Type v} (q : X → Q) (S : Set X) : Set X :=
  quotientUpperApprox q S \ quotientCoarsen q S

open Classical in
/-- **Existential Summarization Inflation Counterexample:**
Replacing deflationary lower-approximation coarsening (`quotientCoarsen`, `q⁻¹ ∘ ∀_q`) with
inflationary existential upper-approximation summarization (`quotientUpperApprox`, `q⁻¹ ∘ ∃_q`)
breaks anti-promotion. On the finite two-state space `Bool` collapsed to `Unit`, the subset
`S = {false}` has a nonempty `roughBoundary`, monotone evaluator `eval`, and monotone summary
`summarize` factoring identically through `quotientUpperApprox q`, yet `summarize (eval S)`
strictly promotes `.underdetermined` to `.entailed` (and `.authorialJudgment` to
`.sourceEstablished`). -/
theorem existential_summarization_inflates_grade_on_rough_boundary :
    let q : Bool → Unit := fun _ => ()
    let S : Set Bool := {false}
    let eval : Set Bool → ClaimGrade := fun T =>
      if true ∈ T then (.entailed, .sourceEstablished, Confidence.one)
      else if false ∈ T then (.underdetermined, .authorialJudgment, Confidence.half)
      else (.contradicted, .speculativeHeuristic, Confidence.zero)
    let summarize : ClaimGrade → ClaimGrade := fun g =>
      match g.1 with
      | .contradicted => (.contradicted, .speculativeHeuristic, Confidence.zero)
      | _ => (.entailed, .sourceEstablished, Confidence.one)
    Monotone eval ∧
    Monotone summarize ∧
    (∀ T : Set Bool, summarize (eval T) = eval (quotientUpperApprox q T)) ∧
    (roughBoundary q S).Nonempty ∧
    true ∈ roughBoundary q S ∧
    (eval S).1 = .underdetermined ∧
    (eval (quotientUpperApprox q S)).1 = .entailed ∧
    (summarize (eval S)).1 = .entailed ∧
    eval S < summarize (eval S) ∧
    eval (quotientCoarsen q S) ≤ eval S := by
  intro q S eval summarize
  have hbot_le :
      ((.contradicted, .speculativeHeuristic, Confidence.zero) : ClaimGrade) ≤
        (.underdetermined, .authorialJudgment, Confidence.half) := by
    rw [ClaimGrade.le_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [InferenceStatus.le_iff, InferenceStatus.rank]
    · simp [EpistemicRole.le_iff, EpistemicRole.rank]
    · rw [Confidence.le_iff]; norm_num [Confidence.zero, Confidence.half]
  have hmid_le :
      ((.underdetermined, .authorialJudgment, Confidence.half) : ClaimGrade) ≤
        (.entailed, .sourceEstablished, Confidence.one) := by
    rw [ClaimGrade.le_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [InferenceStatus.le_iff, InferenceStatus.rank]
    · simp [EpistemicRole.le_iff, EpistemicRole.rank]
    · rw [Confidence.le_iff]; norm_num [Confidence.half, Confidence.one]
  have heval_mono : Monotone eval := by
    intro T₁ T₂ hT
    dsimp only [eval]
    by_cases ht1 : true ∈ T₁
    · simp [ht1, hT ht1]
    · by_cases hf1 : false ∈ T₁
      · by_cases ht2 : true ∈ T₂
        · simp [ht1, hf1, ht2]; exact hmid_le
        · simp [ht1, hf1, ht2, hT hf1]
      · by_cases ht2 : true ∈ T₂
        · simp [ht1, hf1, ht2]; exact hbot_le.trans hmid_le
        · by_cases hf2 : false ∈ T₂
          · simp [ht1, hf1, ht2, hf2]; exact hbot_le
          · simp [ht1, hf1, ht2, hf2]
  have hsum_mono : Monotone summarize := by
    intro g₁ g₂ hg
    have h1 : g₁.1 ≤ g₂.1 := ((ClaimGrade.le_iff _ _).mp hg).1
    cases h1g : g₁.1 <;> cases h2g : g₂.1 <;> simp only [summarize, h1g, h2g]
    all_goals first
      | exact le_rfl
      | exact hbot_le.trans hmid_le
      | (rw [h1g, h2g, InferenceStatus.le_iff] at h1; simp [InferenceStatus.rank] at h1)
  have hfactor : ∀ T : Set Bool, summarize (eval T) = eval (quotientUpperApprox q T) := by
    intro T
    by_cases ht : true ∈ T
    · have htu : true ∈ quotientUpperApprox q T := ⟨true, ht, rfl⟩
      simp [eval, summarize, ht, htu]
    · by_cases hf : false ∈ T
      · have htu : true ∈ quotientUpperApprox q T := ⟨false, hf, rfl⟩
        simp [eval, summarize, ht, hf, htu]
      · have htu : true ∉ quotientUpperApprox q T := by
          rintro ⟨x, hx, _⟩
          cases x
          · exact hf hx
          · exact ht hx
        have hfu : false ∉ quotientUpperApprox q T := by
          rintro ⟨x, hx, _⟩
          cases x
          · exact hf hx
          · exact ht hx
        simp [eval, summarize, ht, hf, htu, hfu]
  have htrue_upper : true ∈ quotientUpperApprox q S := ⟨false, Set.mem_singleton false, rfl⟩
  have htrue_not_lower : true ∉ quotientCoarsen q S := by
    intro h
    have hmem : true ∈ S := h true rfl
    simp [S] at hmem
  have htrue_bd : true ∈ roughBoundary q S := ⟨htrue_upper, htrue_not_lower⟩
  have hevalS : eval S = (.underdetermined, .authorialJudgment, Confidence.half) := by
    have ht : true ∉ S := by simp [S]
    have hf : false ∈ S := Set.mem_singleton false
    simp [eval, ht, hf]
  have hevalU : eval (quotientUpperApprox q S) = (.entailed, .sourceEstablished, Confidence.one) := by
    simp [eval, htrue_upper]
  have hsumS : summarize (eval S) = (.entailed, .sourceEstablished, Confidence.one) := by
    rw [hevalS]
  have hstrict : eval S < summarize (eval S) := by
    rw [hsumS, hevalS]
    refine lt_of_le_of_ne hmid_le ?_
    intro heq
    have h1 := congrArg Prod.fst heq
    cases h1
  refine ⟨heval_mono, hsum_mono, hfactor, ⟨true, htrue_bd⟩, htrue_bd,
    by rw [hevalS], by rw [hevalU], by rw [hsumS], hstrict,
    heval_mono (pawlak_rough_sandwich q S).1⟩

end PartI_EpistemicAntiPromotion

/-!
================================================================================
## Part II: Five-Axis Layer Disentanglement, Seven-Tier Relation Hierarchy, and
   Eight-Jurisdiction Authority-Laundering Barrier
================================================================================
-/

section PartII_JurisdictionBarriers

/-- Eight distinct epistemic and institutional jurisdictions forming the domain axis
of typed claims and the eight-jurisdiction authority matrix. -/
inductive Jurisdiction : Type where
  | formalLogic
  | mathematicalPhysics
  | empiricalBiology
  | cognitiveBehavioral
  | historicalPhilology
  | legalSafeguarding
  | normativeEthics
  | theologicalCommitment
  deriving DecidableEq, Repr

namespace Jurisdiction

def finRanked : FinRanked Jurisdiction 8 :=
  FinRanked.ofRank (α := Jurisdiction) (n := 8)
    (fun
      | .formalLogic => 0 | .mathematicalPhysics => 1 | .empiricalBiology => 2
      | .cognitiveBehavioral => 3 | .historicalPhilology => 4 | .legalSafeguarding => 5
      | .normativeEthics => 6 | .theologicalCommitment => 7)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .formalLogic | 1 => .mathematicalPhysics | 2 => .empiricalBiology
      | 3 => .cognitiveBehavioral | 4 => .historicalPhilology | 5 => .legalSafeguarding
      | 6 => .normativeEthics | _ => .theologicalCommitment)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- Explicit equivalence between `Jurisdiction` and `Fin 8`. -/
def equivFin : Jurisdiction ≃ Fin 8 := finRanked.toFin

instance : Fintype Jurisdiction := finRanked.toFintype

theorem card_eq : Fintype.card Jurisdiction = 8 := finRanked.card_eq_of_fintype

end Jurisdiction

/-- Scale axis of a typed claim coordinate. -/
inductive Scale : Type where
  | microPhysical
  | cellularOrganismal
  | cognitivePersonal
  | institutionalSocial
  | cosmologicalUniversal
  deriving DecidableEq, Repr

namespace Scale

def finRanked : FinRanked Scale 5 :=
  FinRanked.ofRank (α := Scale) (n := 5)
    (fun
      | .microPhysical => 0 | .cellularOrganismal => 1 | .cognitivePersonal => 2
      | .institutionalSocial => 3 | .cosmologicalUniversal => 4)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .microPhysical | 1 => .cellularOrganismal | 2 => .cognitivePersonal
      | 3 => .institutionalSocial | _ => .cosmologicalUniversal)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

def equivFin : Scale ≃ Fin 5 := finRanked.toFin

instance : Fintype Scale := finRanked.toFintype

theorem card_eq : Fintype.card Scale = 5 := finRanked.card_eq_of_fintype

end Scale

/-- Evidential and representational channel axis of a typed claim coordinate. -/
inductive Channel : Type where
  | formalSymbolic
  | empiricalMeasurement
  | textualDocumentary
  | behavioralObservational
  | normativeProcedural
  deriving DecidableEq, Repr

namespace Channel

def finRanked : FinRanked Channel 5 :=
  FinRanked.ofRank (α := Channel) (n := 5)
    (fun
      | .formalSymbolic => 0 | .empiricalMeasurement => 1 | .textualDocumentary => 2
      | .behavioralObservational => 3 | .normativeProcedural => 4)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .formalSymbolic | 1 => .empiricalMeasurement | 2 => .textualDocumentary
      | 3 => .behavioralObservational | _ => .normativeProcedural)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

def equivFin : Channel ≃ Fin 5 := finRanked.toFin

instance : Fintype Channel := finRanked.toFintype

theorem card_eq : Fintype.card Channel = 5 := finRanked.card_eq_of_fintype

end Channel

/-- Receiver dimension axis of a typed claim coordinate. -/
inductive ReceiverDimension : Type where
  | syntacticDecoder
  | predictiveModeler
  | embodiedAgent
  | moralSubject
  | institutionalAdjudicator
  deriving DecidableEq, Repr

namespace ReceiverDimension

def finRanked : FinRanked ReceiverDimension 5 :=
  FinRanked.ofRank (α := ReceiverDimension) (n := 5)
    (fun
      | .syntacticDecoder => 0 | .predictiveModeler => 1 | .embodiedAgent => 2
      | .moralSubject => 3 | .institutionalAdjudicator => 4)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .syntacticDecoder | 1 => .predictiveModeler | 2 => .embodiedAgent
      | 3 => .moralSubject | _ => .institutionalAdjudicator)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

def equivFin : ReceiverDimension ≃ Fin 5 := finRanked.toFin

instance : Fintype ReceiverDimension := finRanked.toFintype

theorem card_eq : Fintype.card ReceiverDimension = 5 := finRanked.card_eq_of_fintype

end ReceiverDimension

/-- Authority role axis of a typed claim coordinate. -/
inductive AuthorityRole : Type where
  | descriptiveModel
  | explanatoryHypothesis
  | evidentialConstraint
  | proceduralSafeguard
  | normativeObligation
  | confessionalBinding
  deriving DecidableEq, Repr

namespace AuthorityRole

def finRanked : FinRanked AuthorityRole 6 :=
  FinRanked.ofRank (α := AuthorityRole) (n := 6)
    (fun
      | .descriptiveModel => 0 | .explanatoryHypothesis => 1 | .evidentialConstraint => 2
      | .proceduralSafeguard => 3 | .normativeObligation => 4 | .confessionalBinding => 5)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .descriptiveModel | 1 => .explanatoryHypothesis | 2 => .evidentialConstraint
      | 3 => .proceduralSafeguard | 4 => .normativeObligation | _ => .confessionalBinding)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

def equivFin : AuthorityRole ≃ Fin 6 := finRanked.toFin

instance : Fintype AuthorityRole := finRanked.toFintype

theorem card_eq : Fintype.card AuthorityRole = 6 := finRanked.card_eq_of_fintype

end AuthorityRole

/-- Five-axis factored claim coordinate disentangling overloaded layer terminology into
`Domain (Jurisdiction) × Scale × Channel × ReceiverDimension × AuthorityRole`. -/
@[ext]
structure LayerCoord : Type where
  domain : Jurisdiction
  scale : Scale
  channel : Channel
  receiver : ReceiverDimension
  role : AuthorityRole
  deriving DecidableEq, Repr

namespace LayerCoord

/-- Exact product equivalence factoring `LayerCoord` into five orthogonal axes. -/
def equivProd :
    LayerCoord ≃ Jurisdiction × Scale × Channel × ReceiverDimension × AuthorityRole where
  toFun c := (c.domain, c.scale, c.channel, c.receiver, c.role)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance : Fintype LayerCoord :=
  Fintype.ofEquiv _ equivProd.symm

theorem card_eq : Fintype.card LayerCoord = 6000 := by
  rw [Fintype.card_congr equivProd,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Jurisdiction.card_eq, Scale.card_eq, Channel.card_eq,
      ReceiverDimension.card_eq, AuthorityRole.card_eq]

/-- **Five-Axis Independence Theorem.**
Changing any single axis while holding the other four fixed strictly changes `LayerCoord`. -/
theorem five_axes_independent (c : LayerCoord) :
    (∀ d', d' ≠ c.domain → ({ c with domain := d' } : LayerCoord) ≠ c) ∧
    (∀ s', s' ≠ c.scale → ({ c with scale := s' } : LayerCoord) ≠ c) ∧
    (∀ ch', ch' ≠ c.channel → ({ c with channel := ch' } : LayerCoord) ≠ c) ∧
    (∀ r', r' ≠ c.receiver → ({ c with receiver := r' } : LayerCoord) ≠ c) ∧
    (∀ ro', ro' ≠ c.role → ({ c with role := ro' } : LayerCoord) ≠ c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d' hne heq; exact hne (congrArg LayerCoord.domain heq)
  · intro s' hne heq; exact hne (congrArg LayerCoord.scale heq)
  · intro ch' hne heq; exact hne (congrArg LayerCoord.channel heq)
  · intro r' hne heq; exact hne (congrArg LayerCoord.receiver heq)
  · intro ro' hne heq; exact hne (congrArg LayerCoord.role heq)

/-- Every four-axis projection dropping any single axis of `LayerCoord` fails to be
injective, because each axis carries at least two distinct values. -/
theorem forget_any_axis_not_injective :
    (¬ Function.Injective (fun c : LayerCoord => (c.scale, c.channel, c.receiver, c.role))) ∧
    (¬ Function.Injective (fun c : LayerCoord => (c.domain, c.channel, c.receiver, c.role))) ∧
    (¬ Function.Injective (fun c : LayerCoord => (c.domain, c.scale, c.receiver, c.role))) ∧
    (¬ Function.Injective (fun c : LayerCoord => (c.domain, c.scale, c.channel, c.role))) ∧
    (¬ Function.Injective (fun c : LayerCoord => (c.domain, c.scale, c.channel, c.receiver))) := by
  let base : LayerCoord :=
    ⟨.formalLogic, .microPhysical, .formalSymbolic, .syntacticDecoder, .descriptiveModel⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hinj
    have heq : base = { base with domain := .mathematicalPhysics } := hinj rfl
    have hdom := congrArg LayerCoord.domain heq
    cases hdom
  · intro hinj
    have heq : base = { base with scale := .cellularOrganismal } := hinj rfl
    have hsc := congrArg LayerCoord.scale heq
    cases hsc
  · intro hinj
    have heq : base = { base with channel := .empiricalMeasurement } := hinj rfl
    have hch := congrArg LayerCoord.channel heq
    cases hch
  · intro hinj
    have heq : base = { base with receiver := .predictiveModeler } := hinj rfl
    have hrec := congrArg LayerCoord.receiver heq
    cases hrec
  · intro hinj
    have heq : base = { base with role := .explanatoryHypothesis } := hinj rfl
    have hrol := congrArg LayerCoord.role heq
    cases hrol

end LayerCoord

/-- Seven-tier cross-field relation hierarchy from weak lexical similarity to exact
formal isomorphism. -/
inductive RelationTier : Type where
  | vocabularyResonance
  | surfaceMetaphor
  | analogy
  | constraintCompatibility
  | structuralConsonance
  | structuralConvergence
  | formalIsomorphism
  deriving Repr

namespace RelationTier

def rank : RelationTier → ℕ
  | .vocabularyResonance => 0
  | .surfaceMetaphor => 1
  | .analogy => 2
  | .constraintCompatibility => 3
  | .structuralConsonance => 4
  | .structuralConvergence => 5
  | .formalIsomorphism => 6

def finRanked : FinRanked RelationTier 7 :=
  FinRanked.ofRank (n := 7) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .vocabularyResonance | 1 => .surfaceMetaphor | 2 => .analogy
      | 3 => .constraintCompatibility | 4 => .structuralConsonance
      | 5 => .structuralConvergence | _ => .formalIsomorphism)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder RelationTier := finRanked.toLinearOrder

theorem le_iff (a b : RelationTier) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : RelationTier) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder RelationTier := finRanked.toBoundedOrder (by decide)

def equivFin : RelationTier ≃ Fin 7 := finRanked.toFin

instance : Fintype RelationTier := finRanked.toFintype

theorem card_eq : Fintype.card RelationTier = 7 := finRanked.card_eq_of_fintype

theorem strict_chain :
    RelationTier.vocabularyResonance < RelationTier.surfaceMetaphor ∧
    RelationTier.surfaceMetaphor < RelationTier.analogy ∧
    RelationTier.analogy < RelationTier.constraintCompatibility ∧
    RelationTier.constraintCompatibility < RelationTier.structuralConsonance ∧
    RelationTier.structuralConsonance < RelationTier.structuralConvergence ∧
    RelationTier.structuralConvergence < RelationTier.formalIsomorphism := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [lt_iff, rank]

end RelationTier

/-- Five-tier empirical maturity scale orthogonal to `RelationTier`. -/
inductive EmpiricalMaturity : Type where
  | speculative
  | exploratory
  | corroborated
  | replicated
  | lawlike
  deriving Repr

namespace EmpiricalMaturity

def rank : EmpiricalMaturity → ℕ
  | .speculative => 0
  | .exploratory => 1
  | .corroborated => 2
  | .replicated => 3
  | .lawlike => 4

def finRanked : FinRanked EmpiricalMaturity 5 :=
  FinRanked.ofRank (n := 5) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .speculative | 1 => .exploratory | 2 => .corroborated
      | 3 => .replicated | _ => .lawlike)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder EmpiricalMaturity := finRanked.toLinearOrder

theorem le_iff (a b : EmpiricalMaturity) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : EmpiricalMaturity) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder EmpiricalMaturity := finRanked.toBoundedOrder (by decide)

def equivFin : EmpiricalMaturity ≃ Fin 5 := finRanked.toFin

instance : Fintype EmpiricalMaturity := finRanked.toFintype

theorem card_eq : Fintype.card EmpiricalMaturity = 5 := finRanked.card_eq_of_fintype

theorem strict_chain :
    EmpiricalMaturity.speculative < EmpiricalMaturity.exploratory ∧
    EmpiricalMaturity.exploratory < EmpiricalMaturity.corroborated ∧
    EmpiricalMaturity.corroborated < EmpiricalMaturity.replicated ∧
    EmpiricalMaturity.replicated < EmpiricalMaturity.lawlike := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lt_iff, rank]

end EmpiricalMaturity

/-- Product partial order pairing cross-field relation tier with empirical maturity. -/
abbrev BridgeProfile : Type := RelationTier × EmpiricalMaturity

/-- `RelationTier` and `EmpiricalMaturity` are strictly orthogonal: maximal formal
isomorphism with speculative maturity is incomparable to maximal lawlike maturity with
mere vocabulary resonance, and no linear order embeds `BridgeProfile`. -/
theorem relationTier_orthogonal_to_empiricalMaturity :
    let pIsoSpec : BridgeProfile := (.formalIsomorphism, .speculative)
    let pVocLaw : BridgeProfile := (.vocabularyResonance, .lawlike)
    (¬ pIsoSpec ≤ pVocLaw ∧ ¬ pVocLaw ≤ pIsoSpec) ∧
    (∀ (L : Type u) [LinearOrder L],
      ¬ ∃ φ : BridgeProfile → L, ∀ p₁ p₂ : BridgeProfile, p₁ ≤ p₂ ↔ φ p₁ ≤ φ p₂) := by
  intro pIsoSpec pVocLaw
  have h1 : ¬ pIsoSpec ≤ pVocLaw := by
    rw [Prod.le_def]
    rintro ⟨ht, _⟩
    rw [RelationTier.le_iff] at ht
    dsimp only [pIsoSpec, pVocLaw] at ht
    simp [RelationTier.rank] at ht
  have h2 : ¬ pVocLaw ≤ pIsoSpec := by
    rw [Prod.le_def]
    rintro ⟨_, hm⟩
    rw [EmpiricalMaturity.le_iff] at hm
    dsimp only [pVocLaw, pIsoSpec] at hm
    simp [EmpiricalMaturity.rank] at hm
  exact ⟨⟨h1, h2⟩, fun L _ =>
    not_exists_order_representation_linearOrder_of_incomparable ⟨h1, h2⟩⟩

/-- Five explicit typed bridge mechanisms governing cross-jurisdiction inference. -/
inductive BridgeKind : Type where
  | causal
  | constitutive
  | historical
  | normative
  | telic
  deriving DecidableEq, Repr

namespace BridgeKind

def finRanked : FinRanked BridgeKind 5 :=
  FinRanked.ofRank (α := BridgeKind) (n := 5)
    (fun
      | .causal => 0 | .constitutive => 1 | .historical => 2
      | .normative => 3 | .telic => 4)
    (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .causal | 1 => .constitutive | 2 => .historical
      | 3 => .normative | _ => .telic)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

def equivFin : BridgeKind ≃ Fin 5 := finRanked.toFin

instance : Fintype BridgeKind := finRanked.toFintype

theorem card_eq : Fintype.card BridgeKind = 5 := finRanked.card_eq_of_fintype

end BridgeKind

/-- An authority site pairs a jurisdiction with an authority role `(d, role)`. -/
abbrev AuthoritySite : Type := Jurisdiction × AuthorityRole

/-- An explicit typed bridge witness authorizing a transfer from `src` to `dst` under
mechanism `kind`, relation tier `tier`, empirical maturity `maturity`, and finite
assumption set `assumptions`. -/
structure TypedBridgeWitness (Assump : Type u) : Type u where
  src : AuthoritySite
  dst : AuthoritySite
  kind : BridgeKind
  tier : RelationTier
  maturity : EmpiricalMaturity
  assumptions : Finset Assump

/-- Ambient unbridged structural observation between two sites recording a relation tier
and empirical maturity without supplying an explicit typed bridge witness. -/
structure UnbridgedObservation : Type where
  src : AuthoritySite
  dst : AuthoritySite
  tier : RelationTier
  maturity : EmpiricalMaturity

/-- Inductive judgment `DerivesAuthority W s₁ s₂ t m A`: an authority transfer from site
`s₁` to site `s₂` at relation tier `t`, empirical maturity `m`, and accumulated bridge
assumptions `A` is derivable strictly from identity within the same site, explicit typed
bridge witnesses in `W`, weakest-link composition, and monotone weakening. Unbridged
observations do not appear as constructors and cannot manufacture authority transfers. -/
inductive DerivesAuthority {Assump : Type u} [DecidableEq Assump]
    (W : Set (TypedBridgeWitness Assump)) :
    AuthoritySite → AuthoritySite → RelationTier → EmpiricalMaturity → Finset Assump → Prop
  | refl (s : AuthoritySite) :
      DerivesAuthority W s s ⊤ ⊤ ∅
  | witness {b : TypedBridgeWitness Assump} (hb : b ∈ W) :
      DerivesAuthority W b.src b.dst b.tier b.maturity b.assumptions
  | comp {s₁ s₂ s₃ : AuthoritySite} {t₁ t₂ : RelationTier} {m₁ m₂ : EmpiricalMaturity}
      {A₁ A₂ : Finset Assump}
      (h₁ : DerivesAuthority W s₁ s₂ t₁ m₁ A₁)
      (h₂ : DerivesAuthority W s₂ s₃ t₂ m₂ A₂) :
      DerivesAuthority W s₁ s₃ (min t₁ t₂) (min m₁ m₂) (A₁ ∪ A₂)
  | weaken {s₁ s₂ : AuthoritySite} {t t' : RelationTier} {m m' : EmpiricalMaturity}
      {A A' : Finset Assump}
      (h : DerivesAuthority W s₁ s₂ t m A)
      (ht : t' ≤ t) (hm : m' ≤ m) (hA : A ⊆ A') :
      DerivesAuthority W s₁ s₂ t' m' A'

/-- Directed chain of explicit typed bridge witnesses from `s₁` to `s₂` in `W`. -/
inductive BridgeChain {Assump : Type u} (W : Set (TypedBridgeWitness Assump)) :
    AuthoritySite → AuthoritySite → List (TypedBridgeWitness Assump) → Prop
  | nil (s : AuthoritySite) :
      BridgeChain W s s []
  | cons {b : TypedBridgeWitness Assump} {s₃ : AuthoritySite}
      {L : List (TypedBridgeWitness Assump)}
      (hb : b ∈ W) (hrest : BridgeChain W b.dst s₃ L) :
      BridgeChain W b.src s₃ (b :: L)

theorem BridgeChain.append {Assump : Type u} {W : Set (TypedBridgeWitness Assump)}
    {s₁ s₂ s₃ : AuthoritySite} {L₁ L₂ : List (TypedBridgeWitness Assump)}
    (h₁ : BridgeChain W s₁ s₂ L₁) (h₂ : BridgeChain W s₂ s₃ L₂) :
    BridgeChain W s₁ s₃ (L₁ ++ L₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hb _ ih => exact BridgeChain.cons hb (ih h₂)

theorem BridgeChain.nonempty_of_ne {Assump : Type u} {W : Set (TypedBridgeWitness Assump)}
    {s₁ s₂ : AuthoritySite} {L : List (TypedBridgeWitness Assump)}
    (h : BridgeChain W s₁ s₂ L) (hne : s₁ ≠ s₂) : L ≠ [] := by
  cases h with
  | nil _ => exact (hne rfl).elim
  | cons _ _ => exact List.cons_ne_nil _ _

theorem BridgeChain.crosses_cut {Assump : Type u} {W : Set (TypedBridgeWitness Assump)}
    {s₁ s₂ : AuthoritySite} {L : List (TypedBridgeWitness Assump)}
    (h : BridgeChain W s₁ s₂ L) (S : Set AuthoritySite)
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∉ S) :
    ∃ b ∈ L, b ∈ W ∧ b.src ∈ S ∧ b.dst ∉ S := by
  induction h with
  | nil _ => exact (hs₂ hs₁).elim
  | @cons b _ _ hb _ ih =>
    by_cases hdst : b.dst ∈ S
    · obtain ⟨b', hb'L, hb'W, hsrc', hdst'⟩ := ih hdst hs₂
      exact ⟨b', List.mem_cons.mpr (Or.inr hb'L), hb'W, hsrc', hdst'⟩
    · exact ⟨b, List.mem_cons.mpr (Or.inl rfl), hb, hs₁, hdst⟩

/-- **Chain Extraction and Weakest-Link Bound Theorem.**
Every derivable authority transfer `DerivesAuthority W s₁ s₂ t m A` factors through an
explicit witness chain `L` in `W` from `s₁` to `s₂` such that for every witness `b ∈ L`:
- the derived tier `t` cannot exceed `b.tier`,
- the derived maturity `m` cannot exceed `b.maturity`, and
- every bridge assumption of `b` is preserved in `A` (`b.assumptions ⊆ A`). -/
theorem derivesAuthority_extract_chain {Assump : Type u} [DecidableEq Assump]
    {W : Set (TypedBridgeWitness Assump)} {s₁ s₂ : AuthoritySite}
    {t : RelationTier} {m : EmpiricalMaturity} {A : Finset Assump}
    (h : DerivesAuthority W s₁ s₂ t m A) :
    ∃ L : List (TypedBridgeWitness Assump),
      BridgeChain W s₁ s₂ L ∧
      (∀ b ∈ L, b ∈ W ∧ t ≤ b.tier ∧ m ≤ b.maturity ∧ b.assumptions ⊆ A) := by
  induction h with
  | refl s =>
    exact ⟨[], BridgeChain.nil s, fun _ hb => by cases hb⟩
  | @witness b hb =>
    refine ⟨[b], BridgeChain.cons hb (BridgeChain.nil b.dst), fun b' hb' => ?_⟩
    simp only [List.mem_singleton] at hb'
    subst hb'
    exact ⟨hb, le_rfl, le_rfl, Finset.Subset.refl _⟩
  | comp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨L₁, hC₁, hB₁⟩
    rcases ih₂ with ⟨L₂, hC₂, hB₂⟩
    refine ⟨L₁ ++ L₂, hC₁.append hC₂, fun b hb => ?_⟩
    rcases List.mem_append.mp hb with hb₁ | hb₂
    · rcases hB₁ b hb₁ with ⟨hW, ht, hm, hA⟩
      exact ⟨hW, (min_le_left _ _).trans ht, (min_le_left _ _).trans hm,
        Finset.Subset.trans hA Finset.subset_union_left⟩
    · rcases hB₂ b hb₂ with ⟨hW, ht, hm, hA⟩
      exact ⟨hW, (min_le_right _ _).trans ht, (min_le_right _ _).trans hm,
        Finset.Subset.trans hA Finset.subset_union_right⟩
  | weaken _ ht hm hA ih =>
    rcases ih with ⟨L, hC, hB⟩
    refine ⟨L, hC, fun b hb => ?_⟩
    rcases hB b hb with ⟨hW, ht', hm', hA'⟩
    exact ⟨hW, ht.trans ht', hm.trans hm', Finset.Subset.trans hA' hA⟩

/-- **General Cut-Barrier Theorem Against Authority Laundering.**
If a partition `S : Set AuthoritySite` separates `s₁ ∈ S` from `s₂ ∉ S` and no explicit
typed bridge witness in `W` crosses from `S` to `Sᶜ`, then zero authority transfer from
`s₁` to `s₂` is derivable at any tier, maturity, or assumption set. -/
theorem no_authority_transfer_across_unbridged_cut {Assump : Type u} [DecidableEq Assump]
    (W : Set (TypedBridgeWitness Assump)) (S : Set AuthoritySite)
    (s₁ s₂ : AuthoritySite) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∉ S)
    (hcut : ∀ b ∈ W, b.src ∈ S → b.dst ∈ S) :
    ¬ ∃ (t : RelationTier) (m : EmpiricalMaturity) (A : Finset Assump),
      DerivesAuthority W s₁ s₂ t m A := by
  rintro ⟨_, _, _, hder⟩
  obtain ⟨_, hC, _⟩ := derivesAuthority_extract_chain hder
  obtain ⟨b, _, hbW, hsrc, hdst⟩ := hC.crosses_cut S hs₁ hs₂
  exact hdst (hcut b hbW hsrc)

/-- **No Unwitnessed Authority Laundering Theorem.**
For any two distinct authority sites `(d₁, role₁) ≠ (d₂, role₂)` (in particular any two
distinct jurisdictions `d₁ ≠ d₂`), even an ambient unbridged observation attaining maximal
empirical maturity (`EmpiricalMaturity.lawlike = ⊤`) paired with `structuralConvergence` or
maximal `formalIsomorphism` (`⊤`) yields ZERO derivable authority morphism from
`(d₁, role₁)` to `(d₂, role₂)` whenever no explicit typed bridge witness leaves `(d₁, role₁)`
(or more generally whenever `W` is empty or contains no witness crossing a separating cut). -/
theorem maximal_maturity_convergence_yields_no_authority_transfer
    {Assump : Type u} [DecidableEq Assump]
    (d₁ d₂ : Jurisdiction) (role₁ role₂ : AuthorityRole)
    (hne : (d₁, role₁) ≠ (d₂, role₂))
    (W : Set (TypedBridgeWitness Assump))
    (hnoExit : ∀ b ∈ W, b.src = (d₁, role₁) → b.dst = (d₁, role₁)) :
    (∃ obsConv obsIso : UnbridgedObservation,
      obsConv.src = (d₁, role₁) ∧ obsConv.dst = (d₂, role₂) ∧
      obsConv.tier = .structuralConvergence ∧ obsConv.maturity = .lawlike ∧
      obsIso.src = (d₁, role₁) ∧ obsIso.dst = (d₂, role₂) ∧
      obsIso.tier = .formalIsomorphism ∧ obsIso.maturity = .lawlike) ∧
    (¬ ∃ (t : RelationTier) (m : EmpiricalMaturity) (A : Finset Assump),
      DerivesAuthority W (d₁, role₁) (d₂, role₂) t m A) := by
  refine ⟨⟨⟨(d₁, role₁), (d₂, role₂), .structuralConvergence, .lawlike⟩,
    ⟨(d₁, role₁), (d₂, role₂), .formalIsomorphism, .lawlike⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  apply no_authority_transfer_across_unbridged_cut W {(d₁, role₁)} (d₁, role₁) (d₂, role₂)
  · exact Set.mem_singleton (d₁, role₁)
  · intro hmem
    exact hne (Set.mem_singleton_iff.mp hmem).symm
  · intro b hbW hsrc
    exact Set.mem_singleton_iff.mpr (hnoExit b hbW (Set.mem_singleton_iff.mp hsrc))

/-- Concrete jurisdiction-separation corollary: maximal lawlike physics convergence cannot
launder normative ethics authority when no explicit typed bridge witness crosses out of
`mathematicalPhysics`. -/
theorem physics_convergence_cannot_launder_normative_ethics
    {Assump : Type u} [DecidableEq Assump]
    (W : Set (TypedBridgeWitness Assump))
    (hphysClosed : ∀ b ∈ W, b.src.1 = .mathematicalPhysics → b.dst.1 = .mathematicalPhysics) :
    ¬ ∃ (t : RelationTier) (m : EmpiricalMaturity) (A : Finset Assump),
      DerivesAuthority W
        (.mathematicalPhysics, .descriptiveModel)
        (.normativeEthics, .normativeObligation) t m A := by
  apply no_authority_transfer_across_unbridged_cut W
    {s | s.1 = .mathematicalPhysics}
    (.mathematicalPhysics, .descriptiveModel)
    (.normativeEthics, .normativeObligation)
  · rfl
  · intro h; cases h
  · intro b hbW hsrc
    exact hphysClosed b hbW hsrc

/-- **Weakest-Link Bridge Composition and Assumption Conservation Theorem.**
Composing two valid authority transfers yields a valid authority transfer whose tier is
the minimum of the two tiers, whose maturity is the minimum of the two maturities, and
whose assumption set is the union (conjunction) of both assumption sets. Moreover, every
derivation from `s₁` to `s₃` factors through a chain `L` in `W` (non-empty whenever
`s₁ ≠ s₃`) such that each witness `b ∈ L` bounds `t ≤ b.tier` and `m ≤ b.maturity` and
retains every assumption in `b.assumptions ⊆ A` (no assumption laundering). -/
theorem bridge_composition_weakest_link {Assump : Type u} [DecidableEq Assump]
    {W : Set (TypedBridgeWitness Assump)}
    {s₁ s₂ s₃ : AuthoritySite}
    {t₁ t₂ : RelationTier} {m₁ m₂ : EmpiricalMaturity}
    {A₁ A₂ : Finset Assump}
    (h₁ : DerivesAuthority W s₁ s₂ t₁ m₁ A₁)
    (h₂ : DerivesAuthority W s₂ s₃ t₂ m₂ A₂) :
    DerivesAuthority W s₁ s₃ (min t₁ t₂) (min m₁ m₂) (A₁ ∪ A₂) ∧
    (min t₁ t₂ ≤ t₁ ∧ min t₁ t₂ ≤ t₂) ∧
    (min m₁ m₂ ≤ m₁ ∧ min m₁ m₂ ≤ m₂) ∧
    (A₁ ⊆ A₁ ∪ A₂ ∧ A₂ ⊆ A₁ ∪ A₂) ∧
    (∀ (t : RelationTier) (m : EmpiricalMaturity) (A : Finset Assump),
      DerivesAuthority W s₁ s₃ t m A →
      ∃ L : List (TypedBridgeWitness Assump),
        BridgeChain W s₁ s₃ L ∧
        (s₁ ≠ s₃ → L ≠ []) ∧
        (∀ b ∈ L, t ≤ b.tier ∧ m ≤ b.maturity ∧ b.assumptions ⊆ A)) := by
  refine ⟨DerivesAuthority.comp h₁ h₂,
    ⟨min_le_left _ _, min_le_right _ _⟩,
    ⟨min_le_left _ _, min_le_right _ _⟩,
    ⟨Finset.subset_union_left, Finset.subset_union_right⟩, ?_⟩
  intro _ _ _ hder
  obtain ⟨L, hC, hB⟩ := derivesAuthority_extract_chain hder
  exact ⟨L, hC, fun hne => hC.nonempty_of_ne hne,
    fun b hb => let ⟨_, ht, hm, hA⟩ := hB b hb; ⟨ht, hm, hA⟩⟩

/-- Dual-order structure separating the epistemic order of discovery (`epistemicLe`) from
the ontological order of grounding (`ontologicalLe`) on the same carrier type `E`. -/
structure DualOrderFrame (E : Type u) where
  epistemicLe : E → E → Prop
  epistemic_refl : ∀ x, epistemicLe x x
  epistemic_trans : ∀ x y z, epistemicLe x y → epistemicLe y z → epistemicLe x z
  epistemic_antisymm : ∀ x y, epistemicLe x y → epistemicLe y x → x = y
  ontologicalLe : E → E → Prop
  ontological_refl : ∀ x, ontologicalLe x x
  ontological_trans : ∀ x y z, ontologicalLe x y → ontologicalLe y z → ontologicalLe x z
  ontological_antisymm : ∀ x y, ontologicalLe x y → ontologicalLe y x → x = y

/-- Strict epistemic precedence (`x` discovered strictly prior to `y`). -/
def DualOrderFrame.epistemicLt {E : Type u} (F : DualOrderFrame E) (x y : E) : Prop :=
  F.epistemicLe x y ∧ ¬ F.epistemicLe y x

/-- Strict ontological grounding precedence (`x` ontologically grounds `y`). -/
def DualOrderFrame.ontologicalLt {E : Type u} (F : DualOrderFrame E) (x y : E) : Prop :=
  F.ontologicalLe x y ∧ ¬ F.ontologicalLe y x

/-- Concrete 4-stratum dual-order frame over `Fin 4` where the order of observational
discovery (`0 < 1 < 2 < 3`: behavioral observation, biological organism, physical law,
foundational ground) is the exact order reversal of ontological grounding (`3 < 2 < 1 < 0`). -/
def canonicalDiscoveryVsGroundingFrame : DualOrderFrame (Fin 4) where
  epistemicLe x y := x.val ≤ y.val
  epistemic_refl _ := Nat.le_refl _
  epistemic_trans _ _ _ := Nat.le_trans
  epistemic_antisymm _ _ h1 h2 := Fin.ext (Nat.le_antisymm h1 h2)
  ontologicalLe x y := y.val ≤ x.val
  ontological_refl _ := Nat.le_refl _
  ontological_trans _ _ _ h1 h2 := Nat.le_trans h2 h1
  ontological_antisymm _ _ h1 h2 := Fin.ext (Nat.le_antisymm h2 h1)

/-- **Epistemic vs. Ontological Order Inversion Theorem.**
1. In `canonicalDiscoveryVsGroundingFrame`, the strict epistemic order of discovery and
   the strict ontological order of grounding are exact reversals (`epistemicLt x y ↔
   ontologicalLt y x`), so `0` is discovered strictly prior to `3` while `3` ontologically
   grounds `0`.
2. In ANY `DualOrderFrame E`, identifying `epistemicLe` with `ontologicalLe` whenever two
   elements exhibit strict order inversion (`epistemicLt a b ∧ ontologicalLt b a`) is
   logically inconsistent (forces `a = b`, contradicting strictness).
3. An explicit typed causal bridge witness deriving authority from an observationally
   prior site (`cognitiveBehavioral`) to a physical-law site (`mathematicalPhysics`) is
   jointly consistent with strict order inversion between the corresponding strata
   (`epistemicLt 0 2` and `ontologicalLt 2 0`) in `canonicalDiscoveryVsGroundingFrame`. -/
theorem epistemic_vs_ontological_order_inversion :
    (∀ x y : Fin 4,
      canonicalDiscoveryVsGroundingFrame.epistemicLt x y ↔
      canonicalDiscoveryVsGroundingFrame.ontologicalLt y x) ∧
    (canonicalDiscoveryVsGroundingFrame.epistemicLt 0 3 ∧
      canonicalDiscoveryVsGroundingFrame.ontologicalLt 3 0) ∧
    (∀ (E : Type u) (F : DualOrderFrame E) (a b : E),
      F.epistemicLt a b → F.ontologicalLt b a →
      ¬ (∀ x y, F.epistemicLe x y ↔ F.ontologicalLe x y)) ∧
    (∃ (W : Set (TypedBridgeWitness Unit)),
      let sObs : AuthoritySite := (.cognitiveBehavioral, .evidentialConstraint)
      let sLaw : AuthoritySite := (.mathematicalPhysics, .descriptiveModel)
      DerivesAuthority W sObs sLaw .structuralConvergence .lawlike ∅ ∧
      canonicalDiscoveryVsGroundingFrame.epistemicLt 0 2 ∧
      canonicalDiscoveryVsGroundingFrame.ontologicalLt 2 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
  · refine ⟨⟨show (0 : Fin 4).val ≤ (3 : Fin 4).val by decide,
        show ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val by decide⟩,
      ⟨show (0 : Fin 4).val ≤ (3 : Fin 4).val by decide,
        show ¬ (3 : Fin 4).val ≤ (0 : Fin 4).val by decide⟩⟩
  · intro _ F a b hep hont hident
    have hab : F.ontologicalLe a b := (hident a b).mp hep.1
    exact hont.2 hab
  · let sObs : AuthoritySite := (.cognitiveBehavioral, .evidentialConstraint)
    let sLaw : AuthoritySite := (.mathematicalPhysics, .descriptiveModel)
    let b : TypedBridgeWitness Unit := ⟨sObs, sLaw, .causal, .structuralConvergence, .lawlike, ∅⟩
    refine ⟨{b}, DerivesAuthority.witness (Set.mem_singleton b),
      ⟨show (0 : Fin 4).val ≤ (2 : Fin 4).val by decide,
        show ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val by decide⟩,
      ⟨show (0 : Fin 4).val ≤ (2 : Fin 4).val by decide,
        show ¬ (2 : Fin 4).val ≤ (0 : Fin 4).val by decide⟩⟩

end PartII_JurisdictionBarriers

/-!
================================================================================
## Part III: Five-Layer Formal Verification Stratification and AND-OR Hypergraph
   Retraction Conservation
================================================================================
-/

section PartIII_VerificationAndHypergraphRetraction

/-- Five-layer formal verification stratification ordering syntactic well-formedness,
type-checked conditional proof, semantic specification binding, empirical calibration fit,
and institutional safeguard deployment. -/
inductive VerificationLayer : Type where
  | syntacticWellFormedness
  | typeCheckedProof
  | semanticSpecBinding
  | empiricalCalibrationFit
  | institutionalSafeguardDeployment
  deriving Repr

namespace VerificationLayer

def rank : VerificationLayer → ℕ
  | .syntacticWellFormedness => 0
  | .typeCheckedProof => 1
  | .semanticSpecBinding => 2
  | .empiricalCalibrationFit => 3
  | .institutionalSafeguardDeployment => 4

def finRanked : FinRanked VerificationLayer 5 :=
  FinRanked.ofRank (n := 5) rank (fun a => by cases a <;> decide)
    (fun i => match i.val with
      | 0 => .syntacticWellFormedness | 1 => .typeCheckedProof | 2 => .semanticSpecBinding
      | 3 => .empiricalCalibrationFit | _ => .institutionalSafeguardDeployment)
    (fun a => by cases a <;> rfl)
    (fun i => by fin_cases i <;> rfl)

theorem rank_injective : Function.Injective rank := finRanked.rank_injective

instance : LinearOrder VerificationLayer := finRanked.toLinearOrder

theorem le_iff (a b : VerificationLayer) : a ≤ b ↔ a.rank ≤ b.rank := finRanked.le_iff a b

theorem lt_iff (a b : VerificationLayer) : a < b ↔ a.rank < b.rank := finRanked.lt_iff a b

instance : BoundedOrder VerificationLayer := finRanked.toBoundedOrder (by decide)

def equivFin : VerificationLayer ≃ Fin 5 := finRanked.toFin

instance : Fintype VerificationLayer := finRanked.toFintype

theorem card_eq : Fintype.card VerificationLayer = 5 := finRanked.card_eq_of_fintype

theorem strict_chain :
    VerificationLayer.syntacticWellFormedness < VerificationLayer.typeCheckedProof ∧
    VerificationLayer.typeCheckedProof < VerificationLayer.semanticSpecBinding ∧
    VerificationLayer.semanticSpecBinding < VerificationLayer.empiricalCalibrationFit ∧
    VerificationLayer.empiricalCalibrationFit <
      VerificationLayer.institutionalSafeguardDeployment := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lt_iff, rank]

end VerificationLayer

/-- Concrete formal verification artifact carrying explicit mathematical witnesses at
each of the five verification layers:
- Layer 1: non-empty well-formed token sequence `tokens`,
- Layer 2: conditional formal deduction `formalPremise → formalConclusion`,
- Layer 3: faithful semantic binding `(formalPremise ↔ specPremise) ∧ (formalConclusion ↔ specConclusion)`,
- Layer 4: empirical calibration fit `specPremise ∧ 0 < tol ∧ |pred - obs| ≤ tol`,
- Layer 5: operational safeguard coverage `∀ s : Fin 2, hazard s → covered s`. -/
structure FormalArtifact : Type where
  tokens : List Bool
  formalPremise : Prop
  formalConclusion : Prop
  specPremise : Prop
  specConclusion : Prop
  pred : ℚ
  obs : ℚ
  tol : ℚ
  hazard : Fin 2 → Prop
  covered : Fin 2 → Prop

/-- Exact mathematical pass condition for `FormalArtifact` at verification layer `L`. -/
def FormalArtifact.PassesLayer (a : FormalArtifact) : VerificationLayer → Prop
  | .syntacticWellFormedness => a.tokens ≠ []
  | .typeCheckedProof => a.formalPremise → a.formalConclusion
  | .semanticSpecBinding =>
      (a.formalPremise ↔ a.specPremise) ∧ (a.formalConclusion ↔ a.specConclusion)
  | .empiricalCalibrationFit =>
      a.specPremise ∧ 0 < a.tol ∧ |a.pred - a.obs| ≤ a.tol
  | .institutionalSafeguardDeployment =>
      ∀ s : Fin 2, a.hazard s → a.covered s

/-- Cumulative pass predicate: artifact `a` passes every verification layer up to `k`. -/
def FormalArtifact.PassesUpTo (a : FormalArtifact) (k : VerificationLayer) : Prop :=
  ∀ j : VerificationLayer, j ≤ k → a.PassesLayer j

/-- Countermodel passing Layer 1 only (`tokens = [true]`, invalid deduction `True → False`). -/
def artifactPass1FailHigher : FormalArtifact where
  tokens := [true]
  formalPremise := True
  formalConclusion := False
  specPremise := False
  specConclusion := False
  pred := 1
  obs := 0
  tol := 1 / 10
  hazard := fun _ => True
  covered := fun _ => False

/-- Countermodel passing Layers 1..2 only (vacuously valid `False → False`, misaligned
with intended specification `specPremise = True`, `specConclusion = False`). -/
def artifactPass2FailHigher : FormalArtifact where
  tokens := [true]
  formalPremise := False
  formalConclusion := False
  specPremise := True
  specConclusion := False
  pred := 1
  obs := 0
  tol := 1 / 10
  hazard := fun _ => True
  covered := fun _ => False

/-- Countermodel passing Layers 1..3 only (valid deduction faithfully bound to `True → True`,
but empirical prediction `1` misses observation `0` outside tolerance `1 / 10`). -/
def artifactPass3FailHigher : FormalArtifact where
  tokens := [true]
  formalPremise := True
  formalConclusion := True
  specPremise := True
  specConclusion := True
  pred := 1
  obs := 0
  tol := 1 / 10
  hazard := fun _ => True
  covered := fun _ => False

/-- Countermodel passing Layers 1..4 only (valid, faithfully bound, empirically calibrated
at `1/2 = 1/2`, yet leaving operational hazard scenario `0` uncovered in deployment). -/
def artifactPass4Fail5 : FormalArtifact where
  tokens := [true]
  formalPremise := True
  formalConclusion := True
  specPremise := True
  specConclusion := True
  pred := 1 / 2
  obs := 1 / 2
  tol := 1 / 10
  hazard := fun _ => True
  covered := fun _ => False

/-- Full witness passing all five verification layers simultaneously. -/
def artifactPassAll5 : FormalArtifact where
  tokens := [true]
  formalPremise := True
  formalConclusion := True
  specPremise := True
  specConclusion := True
  pred := 1 / 2
  obs := 1 / 2
  tol := 1 / 10
  hazard := fun _ => True
  covered := fun _ => True

private theorem abs_one_not_le_tenth : ¬ |(1 : ℚ) - 0| ≤ 1 / 10 := by
  rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1)]
  norm_num

private theorem abs_half_sub_half_le_tenth : |(1 / 2 : ℚ) - 1 / 2| ≤ 1 / 10 := by
  rw [sub_self, abs_of_nonneg (le_rfl : (0 : ℚ) ≤ 0)]
  norm_num

/-- **Strict Five-Layer Verification Separation Theorem.**
1. For every strict pair of verification layers `k < m`, there exists a constructive
   `FormalArtifact` passing every layer `j ≤ k` while failing layer `m`.
2. In particular, passing layers `1..k` never entails layer `k+1`; together with
   `artifactPassAll5`, passing layers `1..k` is consistent with both passing and failing
   every higher layer `m > k`.
3. Passing all five layers is simultaneously satisfiable (`artifactPassAll5`), and at Layer 2
   conditional validity still does not entail external soundness (cross-linked directly to
   `DDF.Epistemology.validity_does_not_entail_soundness`). -/
theorem verification_layers_strictly_separated :
    (∀ k m : VerificationLayer, k < m →
      ∃ a : FormalArtifact, a.PassesUpTo k ∧ ¬ a.PassesLayer m) ∧
    (artifactPassAll5.PassesUpTo .institutionalSafeguardDeployment) ∧
    (∃ (Premises Conclusion : Prop),
      (Premises → Conclusion) ∧ ¬ Premises ∧ ¬ Conclusion) := by
  refine ⟨?_, ?_, DDF.Epistemology.validity_does_not_entail_soundness⟩
  · intro k m hkm
    cases k with
    | syntacticWellFormedness =>
      refine ⟨artifactPass1FailHigher, ?_, ?_⟩
      · intro j hj
        cases j with
        | syntacticWellFormedness => exact List.cons_ne_nil true []
        | typeCheckedProof | semanticSpecBinding | empiricalCalibrationFit
        | institutionalSafeguardDeployment =>
          rw [VerificationLayer.le_iff] at hj
          simp [VerificationLayer.rank] at hj
      · cases m with
        | syntacticWellFormedness =>
          rw [VerificationLayer.lt_iff] at hkm
          simp [VerificationLayer.rank] at hkm
        | typeCheckedProof => exact fun h => h trivial
        | semanticSpecBinding => exact fun h => h.1.mp trivial
        | empiricalCalibrationFit => exact fun h => h.1
        | institutionalSafeguardDeployment => exact fun h => h 0 trivial
    | typeCheckedProof =>
      refine ⟨artifactPass2FailHigher, ?_, ?_⟩
      · intro j hj
        cases j with
        | syntacticWellFormedness => exact List.cons_ne_nil true []
        | typeCheckedProof => exact id
        | semanticSpecBinding | empiricalCalibrationFit
        | institutionalSafeguardDeployment =>
          rw [VerificationLayer.le_iff] at hj
          simp [VerificationLayer.rank] at hj
      · cases m with
        | syntacticWellFormedness | typeCheckedProof =>
          rw [VerificationLayer.lt_iff] at hkm
          simp [VerificationLayer.rank] at hkm
        | semanticSpecBinding => exact fun h => h.1.mpr trivial
        | empiricalCalibrationFit => exact fun h => abs_one_not_le_tenth h.2.2
        | institutionalSafeguardDeployment => exact fun h => h 0 trivial
    | semanticSpecBinding =>
      refine ⟨artifactPass3FailHigher, ?_, ?_⟩
      · intro j hj
        cases j with
        | syntacticWellFormedness => exact List.cons_ne_nil true []
        | typeCheckedProof => exact id
        | semanticSpecBinding => exact ⟨Iff.rfl, Iff.rfl⟩
        | empiricalCalibrationFit | institutionalSafeguardDeployment =>
          rw [VerificationLayer.le_iff] at hj
          simp [VerificationLayer.rank] at hj
      · cases m with
        | syntacticWellFormedness | typeCheckedProof | semanticSpecBinding =>
          rw [VerificationLayer.lt_iff] at hkm
          simp [VerificationLayer.rank] at hkm
        | empiricalCalibrationFit => exact fun h => abs_one_not_le_tenth h.2.2
        | institutionalSafeguardDeployment => exact fun h => h 0 trivial
    | empiricalCalibrationFit =>
      refine ⟨artifactPass4Fail5, ?_, ?_⟩
      · intro j hj
        cases j with
        | syntacticWellFormedness => exact List.cons_ne_nil true []
        | typeCheckedProof => exact id
        | semanticSpecBinding => exact ⟨Iff.rfl, Iff.rfl⟩
        | empiricalCalibrationFit =>
          exact ⟨trivial, show (0 : ℚ) < 1 / 10 by norm_num, abs_half_sub_half_le_tenth⟩
        | institutionalSafeguardDeployment =>
          rw [VerificationLayer.le_iff] at hj
          simp [VerificationLayer.rank] at hj
      · cases m with
        | syntacticWellFormedness | typeCheckedProof | semanticSpecBinding
        | empiricalCalibrationFit =>
          rw [VerificationLayer.lt_iff] at hkm
          simp [VerificationLayer.rank] at hkm
        | institutionalSafeguardDeployment => exact fun h => h 0 trivial
    | institutionalSafeguardDeployment =>
      cases m <;> (rw [VerificationLayer.lt_iff] at hkm; simp [VerificationLayer.rank] at hkm)
  · intro j _
    cases j with
    | syntacticWellFormedness => exact List.cons_ne_nil true []
    | typeCheckedProof => exact id
    | semanticSpecBinding => exact ⟨Iff.rfl, Iff.rfl⟩
    | empiricalCalibrationFit =>
      exact ⟨trivial, show (0 : ℚ) < 1 / 10 by norm_num, abs_half_sub_half_le_tenth⟩
    | institutionalSafeguardDeployment => exact fun _ _ => trivial

/-! ### Finite AND-OR Dependency Hypergraphs and Retraction Conservation -/

/-- Directed AND-support hyperedge: all claims in `premises` jointly support `conclusion`.
Multiple hyperedges sharing the same `conclusion` represent independent OR-alternatives. -/
@[ext]
structure Hyperedge (V : Type u) : Type u where
  premises : Finset V
  conclusion : V

instance {V : Type u} [DecidableEq V] : DecidableEq (Hyperedge V) :=
  fun e₁ e₂ =>
    decidable_of_iff (e₁.premises = e₂.premises ∧ e₁.conclusion = e₂.conclusion)
      ⟨fun ⟨h₁, h₂⟩ => Hyperedge.ext h₁ h₂, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-- Finite AND-OR dependency hypergraph over claim vertices `V`. -/
structure AndOrHypergraph (V : Type u) : Type u where
  edges : Finset (Hyperedge V)

/-- Inductive derivability of claim `c` from active axiom set `A` in hypergraph `H`. -/
inductive Derivable {V : Type u} (H : AndOrHypergraph V) (A : Set V) : V → Prop
  | axiom_base {c : V} (hc : c ∈ A) : Derivable H A c
  | hyperedge {e : Hyperedge V} (he : e ∈ H.edges)
      (hprem : ∀ w ∈ e.premises, Derivable H A w) : Derivable H A e.conclusion

/-- The inductive derivable closure of active axiom set `A` in hypergraph `H`. -/
def derivableClosure {V : Type u} (H : AndOrHypergraph V) (A : Set V) : Set V :=
  {c | Derivable H A c}

/-- Canonical embedding of a finite `AndOrHypergraph V` into the general support-family
hypergraph `DDF.Foundations.OrderAndLattices.AndOrHypergraph V`. -/
def AndOrHypergraph.toSupportHypergraph {V : Type u} (H : AndOrHypergraph V) :
    DDF.Foundations.OrderAndLattices.AndOrHypergraph V where
  supports c := {S : Set V | ∃ e ∈ H.edges, e.conclusion = c ∧ (e.premises : Set V) = S}

/-- Exact equivalence between local finite-hyperedge derivability and
`OrderAndLattices.Derivable` on `H.toSupportHypergraph`. -/
theorem derivable_iff_supportHypergraph {V : Type u} (H : AndOrHypergraph V)
    (A : Set V) (c : V) :
    Derivable H A c ↔
      DDF.Foundations.OrderAndLattices.Derivable H.toSupportHypergraph A c := by
  constructor
  · intro h
    induction h with
    | axiom_base hc => exact DDF.Foundations.OrderAndLattices.Derivable.base hc
    | @hyperedge e he _ ih =>
      exact DDF.Foundations.OrderAndLattices.Derivable.step
        ⟨e, he, rfl, rfl⟩ (fun u hu => ih u hu)
  · intro h
    induction h with
    | base hc => exact Derivable.axiom_base hc
    | @step v S hS _ ih =>
      change ∃ e ∈ H.edges, e.conclusion = v ∧ (e.premises : Set V) = S at hS
      rcases hS with ⟨e, he, rfl, rfl⟩
      exact Derivable.hyperedge he (fun w hw => ih w hw)

/-- Exact set identity identifying `derivableClosure H A` with
`OrderAndLattices.derivableClosure H.toSupportHypergraph A`. -/
theorem derivableClosure_eq_supportHypergraph {V : Type u} (H : AndOrHypergraph V) (A : Set V) :
    derivableClosure H A =
      DDF.Foundations.OrderAndLattices.derivableClosure H.toSupportHypergraph A :=
  Set.ext (derivable_iff_supportHypergraph H A)

/-- Monotone one-step immediate-consequence operator on `Set V` for hypergraph `H`
and active axiom set `A`. -/
def stepOp {V : Type u} (H : AndOrHypergraph V) (A : Set V) : Set V →o Set V where
  toFun S := A ∪ {c | ∃ e ∈ H.edges, e.conclusion = c ∧ ∀ w ∈ e.premises, w ∈ S}
  monotone' _ _ hS _ hc := by
    rcases hc with hcA | ⟨e, he, rfl, hprem⟩
    · exact Or.inl hcA
    · exact Or.inr ⟨e, he, rfl, fun w hw => hS (hprem w hw)⟩

/-- Knaster-Tarski least-fixed-point derivable closure of `A` in hypergraph `H`. -/
def lfpClosure {V : Type u} (H : AndOrHypergraph V) (A : Set V) : Set V :=
  (stepOp H A).lfp

/-- Exact equivalence between inductive derivability and the Knaster-Tarski least fixed
point of the one-step hyperedge consequence operator. -/
theorem derivableClosure_eq_lfpClosure {V : Type u} (H : AndOrHypergraph V) (A : Set V) :
    derivableClosure H A = lfpClosure H A := by
  apply Set.Subset.antisymm
  · intro c hc
    induction hc with
    | axiom_base hcA =>
      rw [lfpClosure, ← (stepOp H A).map_lfp]
      exact Or.inl hcA
    | @hyperedge e he _ ih =>
      rw [lfpClosure, ← (stepOp H A).map_lfp]
      exact Or.inr ⟨e, he, rfl, ih⟩
  · apply (stepOp H A).lfp_le
    intro c hc
    rcases hc with hcA | ⟨e, he, rfl, hprem⟩
    · exact Derivable.axiom_base hcA
    · exact Derivable.hyperedge he hprem

/-- Explicit finite AND-OR derivation tree in hypergraph `H` concluding claim `c`.
Each leaf cites an atomic axiom; each internal node applies an AND-hyperedge `e ∈ H.edges`
with recursively supplied subtrees for every premise of `e`. -/
inductive DerivTree {V : Type u} (H : AndOrHypergraph V) : V → Type u
  | leaf (c : V) : DerivTree H c
  | node (e : Hyperedge V) (he : e ∈ H.edges)
      (children : ∀ w : V, w ∈ e.premises → DerivTree H w) : DerivTree H e.conclusion

/-- `t.uses p` holds iff premise `p` appears as an axiom leaf somewhere in derivation tree `t`. -/
def DerivTree.uses {V : Type u} {H : AndOrHypergraph V} :
    ∀ {c : V}, DerivTree H c → V → Prop
  | _, .leaf c, p => c = p
  | _, .node _ _ children, p => ∃ w, ∃ hw, (children w hw).uses p

/-- A derivation tree `t` is valid from active axiom set `A` iff every axiom leaf used by
`t` belongs to `A`. -/
def DerivTree.ValidFrom {V : Type u} {H : AndOrHypergraph V} (A : Set V)
    {c : V} (t : DerivTree H c) : Prop :=
  ∀ p, t.uses p → p ∈ A

/-- Soundness of explicit derivation trees: any tree valid from `A` witnesses `Derivable H A c`. -/
theorem DerivTree.derivable_of_validFrom {V : Type u} {H : AndOrHypergraph V} {A : Set V}
    {c : V} (t : DerivTree H c) (h : t.ValidFrom A) : Derivable H A c := by
  induction t with
  | leaf x =>
    exact Derivable.axiom_base (h x rfl)
  | node _ he _ ih =>
    exact Derivable.hyperedge he fun w hw =>
      ih w hw fun p hp => h p ⟨w, hw, hp⟩

/-- Completeness of explicit derivation trees: every derivable claim admits a valid finite
AND-OR derivation tree from `A`. -/
theorem exists_derivTree_of_derivable {V : Type u} {H : AndOrHypergraph V} {A : Set V} {c : V}
    (h : Derivable H A c) : ∃ t : DerivTree H c, t.ValidFrom A := by
  induction h with
  | @axiom_base x hc =>
    refine ⟨DerivTree.leaf x, fun p hp => ?_⟩
    dsimp only [DerivTree.uses] at hp
    exact hp ▸ hc
  | @hyperedge e he _ ih =>
    refine ⟨DerivTree.node e he (fun w hw => Classical.choose (ih w hw)), ?_⟩
    intro p hp
    dsimp only [DerivTree.uses] at hp
    rcases hp with ⟨w, hw, hpw⟩
    exact Classical.choose_spec (ih w hw) p hpw

/-- Exact characterization of derivability in terms of explicit finite derivation trees. -/
theorem derivable_iff_exists_derivTree {V : Type u} (H : AndOrHypergraph V) (A : Set V) (c : V) :
    c ∈ derivableClosure H A ↔ ∃ t : DerivTree H c, t.ValidFrom A :=
  ⟨exists_derivTree_of_derivable, fun ⟨t, ht⟩ => t.derivable_of_validFrom ht⟩

theorem DerivTree.validFrom_diff_singleton_iff {V : Type u} {H : AndOrHypergraph V}
    {A : Set V} {c p : V} (t : DerivTree H c) :
    t.ValidFrom (A \ {p}) ↔ t.ValidFrom A ∧ ¬ t.uses p := by
  constructor
  · intro h
    refine ⟨fun q hq => (h q hq).1, fun hp => (h p hp).2 (Set.mem_singleton p)⟩
  · rintro ⟨hA, hnotp⟩ q hq
    refine ⟨hA q hq, ?_⟩
    intro hqp
    exact hnotp (Set.mem_singleton_iff.mp hqp ▸ hq)

theorem DerivTree.validFrom_diff_set_iff {V : Type u} {H : AndOrHypergraph V}
    {A R : Set V} {c : V} (t : DerivTree H c) :
    t.ValidFrom (A \ R) ↔ t.ValidFrom A ∧ ∀ p ∈ R, ¬ t.uses p := by
  constructor
  · intro h
    exact ⟨fun q hq => (h q hq).1, fun p hpR huse => (h p huse).2 hpR⟩
  · rintro ⟨hA, hdisj⟩ q hq
    exact ⟨hA q hq, fun hqR => hdisj q hqR hq⟩

/-- **Retraction Monotonicity and Closure Operator Theorem.**
1. Retracting an axiom set `A' ⊆ A` monotonically shrinks `derivableClosure H A' ⊆ derivableClosure H A`
   (and identically `lfpClosure H A' ⊆ lfpClosure H A`).
2. `derivableClosure H` is extensive (`A ⊆ derivableClosure H A`) and idempotent
   (`derivableClosure H (derivableClosure H A) = derivableClosure H A`). -/
theorem retraction_monotone {V : Type u} (H : AndOrHypergraph V) :
    (∀ A' A : Set V, A' ⊆ A → derivableClosure H A' ⊆ derivableClosure H A) ∧
    (∀ A' A : Set V, A' ⊆ A → lfpClosure H A' ⊆ lfpClosure H A) ∧
    (∀ A : Set V, A ⊆ derivableClosure H A) ∧
    (∀ A : Set V, derivableClosure H (derivableClosure H A) = derivableClosure H A) := by
  have hmono : ∀ A' A : Set V, A' ⊆ A → derivableClosure H A' ⊆ derivableClosure H A := by
    intro A' A hsub
    rw [derivableClosure_eq_supportHypergraph, derivableClosure_eq_supportHypergraph]
    exact DDF.Foundations.OrderAndLattices.derivableClosure_mono H.toSupportHypergraph hsub
  refine ⟨hmono, ?_, ?_, ?_⟩
  · intro A' A hsub
    rw [← derivableClosure_eq_lfpClosure, ← derivableClosure_eq_lfpClosure]
    exact hmono A' A hsub
  · intro A
    rw [derivableClosure_eq_supportHypergraph]
    exact DDF.Foundations.OrderAndLattices.subset_derivableClosure H.toSupportHypergraph A
  · intro A
    simp_rw [derivableClosure_eq_supportHypergraph]
    exact DDF.Foundations.OrderAndLattices.derivableClosure_idem H.toSupportHypergraph A

/-- Exact hitting-set retraction duality delegated directly to
`OrderAndLattices.not_derivable_diff_iff_isHittingSet` via `toSupportHypergraph`. -/
theorem not_derivable_diff_iff_isHittingSet {V : Type u}
    (H : AndOrHypergraph V) (A R : Set V) (c : V) :
    c ∉ derivableClosure H (A \ R) ↔
      DDF.Foundations.OrderAndLattices.IsHittingSet
        (DDF.Foundations.OrderAndLattices.derivLeafSupports H.toSupportHypergraph A c) R := by
  rw [derivableClosure_eq_supportHypergraph]
  exact DDF.Foundations.OrderAndLattices.not_derivable_diff_iff_isHittingSet
    H.toSupportHypergraph A R c

/-- **Multi-Premise Hitting-Set Retraction Conservation Theorem.**
Retracting an arbitrary subset of premises `R : Set V` invalidates claim `c` if and only
if `R` is a hitting set intersecting the leaf support of every valid derivation tree of `c`. -/
theorem retract_hitting_set_invalidates_claim {V : Type u}
    (H : AndOrHypergraph V) (A R : Set V) (c : V) :
    c ∉ derivableClosure H (A \ R) ↔
      ∀ t : DerivTree H c, t.ValidFrom A → ∃ p ∈ R, t.uses p := by
  let ℱ : Set (Set V) := {S | ∃ t : DerivTree H c, t.ValidFrom A ∧ S = {p | t.uses p}}
  have hhit : DDF.Foundations.OrderAndLattices.IsHittingSet ℱ R ↔
      ∀ t : DerivTree H c, t.ValidFrom A → ∃ p ∈ R, t.uses p := by
    constructor
    · intro h t htA
      obtain ⟨p, hpU, hpR⟩ := h {p | t.uses p} ⟨t, htA, rfl⟩
      exact ⟨p, hpR, hpU⟩
    · intro h S hSF
      change ∃ t : DerivTree H c, t.ValidFrom A ∧ S = {p | t.uses p} at hSF
      rcases hSF with ⟨t, htA, rfl⟩
      obtain ⟨p, hpR, hpU⟩ := h t htA
      exact ⟨p, hpU, hpR⟩
  rw [← hhit, DDF.Foundations.OrderAndLattices.isHittingSet_iff_no_surviving_support,
    derivable_iff_exists_derivTree]
  constructor
  · rintro hno ⟨S, hSF, hsub⟩
    change ∃ t : DerivTree H c, t.ValidFrom A ∧ S = {p | t.uses p} at hSF
    rcases hSF with ⟨t, htA, rfl⟩
    exact hno ⟨t, (t.validFrom_diff_set_iff).mpr ⟨htA, fun p hpR hpU => hsub hpU hpR⟩⟩
  · rintro hno ⟨t, htDiff⟩
    rcases (t.validFrom_diff_set_iff).mp htDiff with ⟨htA, hdisj⟩
    exact hno ⟨{p | t.uses p}, ⟨t, htA, rfl⟩, fun p hpU hpR => hdisj p hpR hpU⟩

/-- `p` is an essential premise (AND-cut) for claim `c` under active axioms `A` iff every
valid derivation tree for `c` from `A` uses `p` as an axiom leaf. -/
def EssentialPremise {V : Type u} (H : AndOrHypergraph V) (A : Set V) (c p : V) : Prop :=
  ∀ t : DerivTree H c, t.ValidFrom A → t.uses p

/-- The dependent cone of premise `p` under `A`: every claim whose every valid derivation
tree from `A` requires `p`. -/
def DependentCone {V : Type u} (H : AndOrHypergraph V) (A : Set V) (p : V) : Set V :=
  {c | EssentialPremise H A c p}

/-- `c` has an independent OR-hyperpath disjoint from `p` under `A` iff there exists at
least one valid derivation tree for `c` from `A` that never uses `p`. -/
def HasIndependentPath {V : Type u} (H : AndOrHypergraph V) (A : Set V) (c p : V) : Prop :=
  ∃ t : DerivTree H c, t.ValidFrom A ∧ ¬ t.uses p

/-- **Essential Premise Retraction Conservation Theorem.**
1. A claim `c` drops out of `derivableClosure H (A \ {p})` if and only if `p` is an
   essential premise (AND-cut) for `c` under `A`.
2. Consequently, the entire dependent cone `DependentCone H A p` is disjoint from
   `derivableClosure H (A \ {p})`: no derived claim can survive the withdrawal of all its
   supporting hyperpaths.
3. Whenever `c ∈ derivableClosure H A ∩ DependentCone H A p`, retracting `p` causes strict
   shrinkage `derivableClosure H (A \ {p}) ⊂ derivableClosure H A`. -/
theorem essential_premise_retraction_invalidates_cone {V : Type u}
    (H : AndOrHypergraph V) (A : Set V) (p : V) :
    (∀ c : V, c ∉ derivableClosure H (A \ {p}) ↔ EssentialPremise H A c p) ∧
    Disjoint (DependentCone H A p) (derivableClosure H (A \ {p})) ∧
    (∀ c : V, c ∈ derivableClosure H A → EssentialPremise H A c p →
      derivableClosure H (A \ {p}) ⊂ derivableClosure H A) := by
  have hiff : ∀ c : V, c ∉ derivableClosure H (A \ {p}) ↔ EssentialPremise H A c p := by
    intro c
    rw [retract_hitting_set_invalidates_claim]
    exact ⟨fun h t htA => let ⟨_, hqp, huse⟩ := h t htA; Set.mem_singleton_iff.mp hqp ▸ huse,
      fun h t htA => ⟨p, Set.mem_singleton p, h t htA⟩⟩
  refine ⟨hiff, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro c hcCone hcDer
    exact (hiff c).mpr hcCone hcDer
  · intro c hcDer hcEss
    refine ⟨(retraction_monotone H).1 (A \ {p}) A (fun _ hx => hx.1), ?_⟩
    intro hrev
    exact (hiff c).mpr hcEss (hrev hcDer)

/-- **Alternative OR-Hyperpath Preservation Theorem.**
A claim `c` survives the retraction of premise `p` (`c ∈ derivableClosure H (A \ {p})`)
if and only if `c` possesses an independent OR-hyperpath disjoint from `p` under `A`. -/
theorem alternative_or_path_preserves_support {V : Type u}
    (H : AndOrHypergraph V) (A : Set V) (c p : V) :
    HasIndependentPath H A c p ↔ c ∈ derivableClosure H (A \ {p}) := by
  rw [derivable_iff_exists_derivTree]
  constructor
  · rintro ⟨t, htA, hnotp⟩
    exact ⟨t, (t.validFrom_diff_singleton_iff).mpr ⟨htA, hnotp⟩⟩
  · rintro ⟨t, htDiff⟩
    rcases (t.validFrom_diff_singleton_iff).mp htDiff with ⟨htA, hnotp⟩
    exact ⟨t, htA, hnotp⟩

/-- **Exact AND-vs-OR Retraction Dichotomy.**
For every hypergraph `H`, active axiom set `A`, claim `c`, and premise `p`, exactly one
of two mutually exclusive outcomes occurs when `p` is retracted:
- `p` is an AND-cut (`EssentialPremise H A c p`) and `c` is invalidated; or
- `c` has an independent OR-hyperpath disjoint from `p` (`HasIndependentPath H A c p`)
  and `c` survives retraction. -/
theorem and_or_retraction_dichotomy {V : Type u}
    (H : AndOrHypergraph V) (A : Set V) (c p : V) :
    ((EssentialPremise H A c p ∧ c ∉ derivableClosure H (A \ {p})) ∨
     (HasIndependentPath H A c p ∧ c ∈ derivableClosure H (A \ {p}))) ∧
    ¬ (EssentialPremise H A c p ∧ HasIndependentPath H A c p) := by
  refine ⟨?_, ?_⟩
  · by_cases hmem : c ∈ derivableClosure H (A \ {p})
    · exact Or.inr ⟨(alternative_or_path_preserves_support H A c p).mpr hmem, hmem⟩
    · exact Or.inl ⟨((essential_premise_retraction_invalidates_cone H A p).1 c).mp hmem, hmem⟩
  · rintro ⟨hess, ⟨t, htA, hnotp⟩⟩
    exact hnotp (hess t htA)

/-- Finite-cardinality retraction drop: over any `Fintype V`, retracting an essential
premise `p` of a derivable claim `c` strictly decreases the number of derivable claims. -/
theorem finite_retraction_strict_card_drop {V : Type u} [Fintype V]
    (H : AndOrHypergraph V) (A : Set V) (c p : V)
    [DecidablePred (fun x => x ∈ derivableClosure H A)]
    [DecidablePred (fun x => x ∈ derivableClosure H (A \ {p}))]
    (hcDer : c ∈ derivableClosure H A) (hcEss : EssentialPremise H A c p) :
    (Finset.univ.filter fun x => x ∈ derivableClosure H (A \ {p})).card <
      (Finset.univ.filter fun x => x ∈ derivableClosure H A).card := by
  have hsub :
      (Finset.univ.filter fun x => x ∈ derivableClosure H (A \ {p})) ⊆
        (Finset.univ.filter fun x => x ∈ derivableClosure H A) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ x, (retraction_monotone H).1 (A \ {p}) A (fun _ h => h.1) hx.2⟩
  have hssub :
      (Finset.univ.filter fun x => x ∈ derivableClosure H (A \ {p})) ⊂
        (Finset.univ.filter fun x => x ∈ derivableClosure H A) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcDer⟩, ?_⟩
    rw [Finset.mem_filter]
    rintro ⟨_, hcDiff⟩
    exact ((essential_premise_retraction_invalidates_cone H A p).1 c).mpr hcEss hcDiff
  exact Finset.card_lt_card hssub

/-- Cross-link to `DDF.Kernel.PhilologyLattice`: restricting an active reading set `A`
via `admissibleRestrict O` monotonically shrinks the derivable closure, and eliminates
every claim whose valid derivation trees all depend on at least one `linguisticallyRuledOut`
reading. -/
theorem philological_pruning_monotone_retraction {R : Type u}
    (H : AndOrHypergraph R)
    (O : DDF.Kernel.PhilologyLattice.PhilologyOracle R) (A : Set R) :
    derivableClosure H (DDF.Kernel.PhilologyLattice.admissibleRestrict O A) ⊆
      derivableClosure H A ∧
    (∀ c : R,
      (∀ t : DerivTree H c, t.ValidFrom A →
        ∃ r, O r = .linguisticallyRuledOut ∧ t.uses r) →
      c ∉ derivableClosure H (DDF.Kernel.PhilologyLattice.admissibleRestrict O A)) := by
  have hsub : DDF.Kernel.PhilologyLattice.admissibleRestrict O A ⊆ A :=
    (DDF.Kernel.PhilologyLattice.admissibleRestrict_interior O).2.1 A
  refine ⟨(retraction_monotone H).1 _ _ hsub, ?_⟩
  intro c hro hder
  obtain ⟨t, ht⟩ := (derivable_iff_exists_derivTree H _ c).mp hder
  have htA : t.ValidFrom A := fun r hr => hsub (ht r hr)
  obtain ⟨r, hrRo, hrUse⟩ := hro t htA
  exact (ht r hrUse).2 hrRo

/-! ### Concrete Finite Witness of AND-vs-OR Retraction Dichotomy on `Fin 5` -/

/-- AND-support hyperedge `{0, 1} ⊢ 3`: claim `3` requires both axioms `0` and `1`. -/
def demoEdgeAnd : Hyperedge (Fin 5) := ⟨{0, 1}, 3⟩

/-- First OR-support hyperedge `{0} ⊢ 4`: claim `4` can be derived from axiom `0`. -/
def demoEdgeOr₁ : Hyperedge (Fin 5) := ⟨{0}, 4⟩

/-- Second OR-support hyperedge `{2} ⊢ 4`: claim `4` has an independent path from axiom `2`. -/
def demoEdgeOr₂ : Hyperedge (Fin 5) := ⟨{2}, 4⟩

/-- Concrete 5-claim AND-OR dependency hypergraph combining one AND-gate (`3`) and one
OR-gate (`4`). -/
def demoHypergraph : AndOrHypergraph (Fin 5) :=
  ⟨{demoEdgeAnd, demoEdgeOr₁, demoEdgeOr₂}⟩

/-- Active axiom set `{0, 1, 2}` for the concrete 5-claim hypergraph witness. -/
def demoAxioms : Set (Fin 5) := {0, 1, 2}

/-- **Concrete Finite AND-vs-OR Retraction Witness.**
In `demoHypergraph` with active axioms `{0, 1, 2}`:
1. Both `3` (AND-gate on `{0, 1}`) and `4` (OR-gate on `{0}` or `{2}`) are derivable.
2. Retracting `0` strictly invalidates `3` (`0` is an essential AND-cut for `3`), while
   preserving `4` via its independent OR-path through `2`.
3. Retracting both `{0, 2}` hits every OR-hyperpath for `4` and invalidates `4`. -/
theorem concrete_and_vs_or_hypergraph_witness :
    (3 : Fin 5) ∈ derivableClosure demoHypergraph demoAxioms ∧
    (4 : Fin 5) ∈ derivableClosure demoHypergraph demoAxioms ∧
    EssentialPremise demoHypergraph demoAxioms 3 0 ∧
    (3 : Fin 5) ∉ derivableClosure demoHypergraph (demoAxioms \ {0}) ∧
    HasIndependentPath demoHypergraph demoAxioms 4 0 ∧
    (4 : Fin 5) ∈ derivableClosure demoHypergraph (demoAxioms \ {0}) ∧
    (4 : Fin 5) ∉ derivableClosure demoHypergraph (demoAxioms \ {0, 2}) := by
  have h3_der : (3 : Fin 5) ∈ derivableClosure demoHypergraph demoAxioms := by
    refine Derivable.hyperedge (e := demoEdgeAnd) (by simp [demoHypergraph]) ?_
    intro w hw
    simp only [demoEdgeAnd, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Derivable.axiom_base (by simp [demoAxioms])
    · exact Derivable.axiom_base (by simp [demoAxioms])
  have h4_diff0 : (4 : Fin 5) ∈ derivableClosure demoHypergraph (demoAxioms \ {0}) := by
    refine Derivable.hyperedge (e := demoEdgeOr₂) (by simp [demoHypergraph]) ?_
    intro w hw
    simp only [demoEdgeOr₂, Finset.mem_singleton] at hw
    subst hw
    refine Derivable.axiom_base ⟨by simp [demoAxioms], ?_⟩
    simp only [Set.mem_singleton_iff]
    decide
  have h4_der : (4 : Fin 5) ∈ derivableClosure demoHypergraph demoAxioms :=
    (retraction_monotone demoHypergraph).1 (demoAxioms \ {0}) demoAxioms (fun _ hx => hx.1)
      h4_diff0
  have hsource : ∀ u : Fin 5, u = 0 ∨ u = 2 →
      demoHypergraph.toSupportHypergraph.supports u = ∅ := by
    intro u hu
    apply Set.Subset.antisymm
    · intro S hS
      change ∃ e ∈ demoHypergraph.edges, e.conclusion = u ∧ (e.premises : Set (Fin 5)) = S at hS
      rcases hS with ⟨e, he, hconc, _⟩
      exfalso
      simp only [demoHypergraph, Finset.mem_insert, Finset.mem_singleton] at he
      rcases hu with rfl | rfl <;>
        (rcases he with rfl | rfl | rfl <;>
          (dsimp only [demoEdgeAnd, demoEdgeOr₁, demoEdgeOr₂] at hconc; revert hconc; decide))
    · exact Set.empty_subset _
  have h3_not_diff0 : (3 : Fin 5) ∉ derivableClosure demoHypergraph (demoAxioms \ {0}) := by
    rw [derivableClosure_eq_supportHypergraph]
    refine DDF.Foundations.OrderAndLattices.retract_hitting_set_invalidates_root
      demoHypergraph.toSupportHypergraph demoAxioms {0} 3 ?_ ?_ ?_
    · rintro ⟨h3, _⟩
      simp only [demoAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at h3
      revert h3; decide
    · intro u hu
      exact hsource u (Or.inl (Set.mem_singleton_iff.mp hu))
    · intro S hS
      change ∃ e ∈ demoHypergraph.edges, e.conclusion = 3 ∧ (e.premises : Set (Fin 5)) = S at hS
      rcases hS with ⟨e, he, hconc, rfl⟩
      simp only [demoHypergraph, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨0, Finset.mem_coe.mpr (by simp [demoEdgeAnd]), Set.mem_singleton 0⟩
      · exfalso; dsimp only [demoEdgeOr₁] at hconc; revert hconc; decide
      · exfalso; dsimp only [demoEdgeOr₂] at hconc; revert hconc; decide
  have h4_not_diff02 : (4 : Fin 5) ∉ derivableClosure demoHypergraph (demoAxioms \ {0, 2}) := by
    rw [derivableClosure_eq_supportHypergraph]
    refine DDF.Foundations.OrderAndLattices.retract_hitting_set_invalidates_root
      demoHypergraph.toSupportHypergraph demoAxioms {0, 2} 4 ?_ ?_ ?_
    · rintro ⟨h4, _⟩
      simp only [demoAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at h4
      revert h4; decide
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      exact hsource u hu
    · intro S hS
      change ∃ e ∈ demoHypergraph.edges, e.conclusion = 4 ∧ (e.premises : Set (Fin 5)) = S at hS
      rcases hS with ⟨e, he, hconc, rfl⟩
      simp only [demoHypergraph, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exfalso; dsimp only [demoEdgeAnd] at hconc; revert hconc; decide
      · exact ⟨0, Finset.mem_coe.mpr (by simp [demoEdgeOr₁]), by simp⟩
      · exact ⟨2, Finset.mem_coe.mpr (by simp [demoEdgeOr₂]), by simp⟩
  exact ⟨h3_der, h4_der,
    ((essential_premise_retraction_invalidates_cone demoHypergraph demoAxioms 0).1 3).mp
      h3_not_diff0,
    h3_not_diff0,
    (alternative_or_path_preserves_support demoHypergraph demoAxioms 4 0).mpr h4_diff0,
    h4_diff0,
    h4_not_diff02⟩

end PartIII_VerificationAndHypergraphRetraction

/-!
================================================================================
## Part IV: Unified Synthesis
================================================================================
-/

section PartIV_Synthesis

/-- **Unified Epistemic Anti-Promotion, Jurisdiction Barrier, and Retraction Conservation
Synthesis Theorem.**
Simultaneously certifies all four architectural invariants in one theorem:
1. No admissible lossy compression promotes any epistemic grade (`c.compress g ≤ g`,
   componentwise across inference status, provenance role, and confidence).
2. Whenever no explicit typed bridge witness in `W` exits `(d₁, role₁)` toward a distinct
   authority site `(d₂, role₂)`, zero authority transfer from `(d₁, role₁)` to `(d₂, role₂)`
   is derivable at any tier, maturity, or assumption set (even alongside ambient maximal
   observations as witnessed in `maximal_maturity_convergence_yields_no_authority_transfer`).
3. Passing formal verification layers `1..k` never entails layer `m` for any `k < m`.
4. Retracting an essential AND-premise invalidates every claim in its dependent cone while
   preserving every claim supported by an independent OR-hyperpath. -/
theorem epistemic_jurisdiction_retraction_synthesis
    {Prem : Type u} [PartialOrder Prem] (c : AdmissibleCompression Prem) (g : ClaimGrade)
    {Assump : Type v} [DecidableEq Assump]
    (d₁ d₂ : Jurisdiction) (role₁ role₂ : AuthorityRole)
    (hne : (d₁, role₁) ≠ (d₂, role₂))
    (W : Set (TypedBridgeWitness Assump))
    (hnoExit : ∀ b ∈ W, b.src = (d₁, role₁) → b.dst = (d₁, role₁))
    {V : Type w} (H : AndOrHypergraph V) (A : Set V) (p : V) :
    (c.compress g ≤ g) ∧
    (¬ ∃ (t : RelationTier) (m : EmpiricalMaturity) (B : Finset Assump),
      DerivesAuthority W (d₁, role₁) (d₂, role₂) t m B) ∧
    (∀ k m : VerificationLayer, k < m →
      ∃ a : FormalArtifact, a.PassesUpTo k ∧ ¬ a.PassesLayer m) ∧
    (∀ x : V,
      (EssentialPremise H A x p → x ∉ derivableClosure H (A \ {p})) ∧
      (HasIndependentPath H A x p → x ∈ derivableClosure H (A \ {p}))) := by
  refine ⟨(lossy_compression_cannot_promote_grade c g).1,
    (maximal_maturity_convergence_yields_no_authority_transfer d₁ d₂ role₁ role₂ hne W hnoExit).2,
    verification_layers_strictly_separated.1, ?_⟩
  intro x
  exact ⟨fun hess => ((essential_premise_retraction_invalidates_cone H A p).1 x).mpr hess,
    fun hind => (alternative_or_path_preserves_support H A x p).mp hind⟩

end PartIV_Synthesis

end DDF.FrontierDiscovery.EpistemicAntiPromotionAndJurisdictionBarriers
