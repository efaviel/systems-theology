import Mathlib.Tactic
import DDF.Sources.Empirical
import DDF.Sources.EmpiricalExtended
import DDF.Kernel.EpistemicFoundations
import DDF.Kernel.EmpiricalCalibrationFoundations

/-!
# Multi-Stream Testimony and Information-Thermodynamic Unification

Connects formal islands inside the DDF Kernel into machine-checked cross-domain
proof bridges:
1. **Multi-Stream Hierarchical Testimony Aggregator (`starThreeLR`,
   `hierarchicalTestimonyLR`):** generalizes two-witness copying to a
   Mark-rooted three-Synoptic star tree combined with arbitrary independent
   witness chains, proving directly from `SRC.EMPX.HONORE.SYNOPTIC.1968`
   (`3760/8630` Mk-Mt and `2891/8630` Mk-Lk Triple Tradition verbatim overlap)
   that Synoptic Triple Tradition strictly sits inside `(p/q, (p/q)^3)` while
   independent streams (`1 Cor 15`, John, Josephus, Tacitus, Pliny, Alexamenos)
   multiply strictly above the discounted Synoptic block.
2. **Information-Thermodynamic-Proxy Unification
   (`information_thermodynamic_proxy_unification`):** links Landauer erasure
   (`SRC.EMP.LANDAUER.1961`), Kolmogorov incompressibility
   (`SRC.EMP.KOLMOGOROV.1965`), dyadic MDL bit penalties (`1 / 2^k`), Kelly et al.
   (2024) behavioral-vs-self-report inflation (`2.5x`,
   `SRC.EMPX.KELLY.SOSIS.PROSOCIALITY`), and Farquhar (2024) residual
   confabulation gap (`21/100`) directly from `DDF.Sources`.
-/

namespace DDF.Kernel.MultiStreamTestimonyAndInformationBridges

open DDF.Sources
open DDF.Kernel.EpistemicFoundations
open DDF.Kernel.EmpiricalCalibrationFoundations

/-! ## 1. Mark-Rooted Synoptic Star Tree + Multi-Stream Independent Aggregator -/

/-- Exact joint affirmation probability of a three-witness star tree rooted at
one primary source (e.g., Mark) with two conditionally independent adapters
copying the root with probabilities `c₁` and `c₂` respectively. -/
def starThreeProb (c₁ c₂ x : Rat) : Rat :=
  x * (c₁ + (1 - c₁) * x) * (c₂ + (1 - c₂) * x)

/-- Exact likelihood ratio of three unanimous reports on a root-copying star tree. -/
def starThreeLR (c₁ c₂ p q : Rat) : Rat :=
  starThreeProb c₁ c₂ p / starThreeProb c₁ c₂ q

/-- Combined hierarchical likelihood ratio multiplying a discounted three-Synoptic
star block by a list of genuinely independent witness likelihood ratios. -/
def hierarchicalTestimonyLR (c₁ c₂ p q : Rat) (indepLRs : List Rat) : Rat :=
  starThreeLR c₁ c₂ p q * indepLRs.prod

private theorem branch_factor_bounds (c p q : Rat)
    (hcPos : 0 < c) (hcLt : c < 1) (hqPos : 0 < q) (hqp : q < p) :
    1 < (c + (1 - c) * p) / (c + (1 - c) * q) ∧
    (c + (1 - c) * p) / (c + (1 - c) * q) < p / q := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hcLt
  have hDen : 0 < c + (1 - c) * q := by nlinarith
  constructor
  · rw [one_lt_div hDen]
    nlinarith
  · rw [div_lt_div_iff₀ hDen hqPos]
    nlinarith

/-- General strict sandwich theorem for any partial-copying star tree
(`0 < c₁, c₂ < 1` and `0 < q < p`): three unanimous reports carry strictly more
weight than one single report `p/q` (retaining partial independent redaction)
yet strictly less than three independent reports `(p/q)^3`. -/
theorem starThreeLR_strict_sandwich (c₁ c₂ p q : Rat)
    (hc1Pos : 0 < c₁) (hc1Lt : c₁ < 1)
    (hc2Pos : 0 < c₂) (hc2Lt : c₂ < 1)
    (hqPos : 0 < q) (hqp : q < p) :
    p / q < starThreeLR c₁ c₂ p q ∧ starThreeLR c₁ c₂ p q < (p / q) ^ 3 := by
  have hpPos : 0 < p := lt_trans hqPos hqp
  have h1 := branch_factor_bounds c₁ p q hc1Pos hc1Lt hqPos hqp
  have h2 := branch_factor_bounds c₂ p q hc2Pos hc2Lt hqPos hqp
  have h1mc1 : 0 < 1 - c₁ := sub_pos.mpr hc1Lt
  have h1mc2 : 0 < 1 - c₂ := sub_pos.mpr hc2Lt
  have hd1 : 0 < c₁ + (1 - c₁) * q := by nlinarith
  have hd2 : 0 < c₂ + (1 - c₂) * q := by nlinarith
  have hSplit :
      starThreeLR c₁ c₂ p q =
      (p / q) * ((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q)) := by
    unfold starThreeLR starThreeProb
    field_simp [ne_of_gt hqPos, ne_of_gt hd1, ne_of_gt hd2]
  rw [hSplit]
  have hpqPos : 0 < p / q := div_pos hpPos hqPos
  have hb1Pos : 0 < (c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q) := by linarith [h1.1]
  have hb2Pos : 0 < (c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q) := by linarith [h2.1]
  constructor
  · have hProdGt : 1 < ((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q)) := by nlinarith [h1.1, h2.1]
    have hMul : (p / q) * 1 < (p / q) * (((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q))) :=
      mul_lt_mul_of_pos_left hProdGt hpqPos
    linarith [show (p / q) * ((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q)) =
        (p / q) * (((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q))) by ring]
  · have hProdLt : ((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q)) < (p / q) * (p / q) := by
      nlinarith [h1.2, h2.2, hb1Pos, hb2Pos, hpqPos]
    have hMul := mul_lt_mul_of_pos_left hProdLt hpqPos
    linarith [show (p / q) ^ 3 = (p / q) * ((p / q) * (p / q)) by ring,
      show (p / q) * ((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q)) =
        (p / q) * (((c₁ + (1 - c₁) * p) / (c₁ + (1 - c₁) * q)) *
        ((c₂ + (1 - c₂) * p) / (c₂ + (1 - c₂) * q))) by ring]

/-- Pure copying (`c₁ = 1, c₂ = 1`) collapses all three Synoptic reports to a
single witness `p/q`, whereas zero copying (`c₁ = 0, c₂ = 0`) recovers `(p/q)^3`. -/
theorem starThreeLR_endpoints (p q : Rat) (hq : q ≠ 0) :
    starThreeLR 1 1 p q = p / q ∧ starThreeLR 0 0 p q = (p / q) ^ 3 := by
  constructor
  · simp [starThreeLR, starThreeProb]
  · unfold starThreeLR starThreeProb
    field_simp [hq]
    ring

private theorem honore_cMt_eq :
    boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "matt_mark_triple_verbatim_share" =
      (3760 / 8630 : Rat) := by decide +kernel

private theorem honore_cLk_eq :
    boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_luke_triple_verbatim_share" =
      (2891 / 8630 : Rat) := by decide +kernel

private theorem list_prod_gt_one :
    ∀ {xs : List Rat}, xs ≠ [] → (∀ r ∈ xs, 1 < r) → 1 < xs.prod
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => by simpa using hall x List.mem_cons_self
  | x :: y :: rest, _, hall => by
    have hx : 1 < x := hall x List.mem_cons_self
    have htail : 1 < (y :: rest).prod :=
      list_prod_gt_one (List.cons_ne_nil y rest)
        (fun r hr => hall r (List.mem_cons_of_mem x hr))
    rw [List.prod_cons]
    nlinarith

/-- Directly reading Honore (1968) verbatim overlap fractions from
`SRC.EMPX.HONORE.SYNOPTIC.1968` (`cMt = 3760/8630`, `cLk = 2891/8630`):
1. For EVERY `0 < q < p`, the three-Synoptic star block strictly satisfies
   `p/q < starThreeLR cMt cLk p q < (p/q)^3`.
2. Multiplying the discounted Synoptic block by any nonempty list of genuinely
   independent corroborating streams (`∀ r ∈ indepLRs, 1 < r`, such as
   pre-Pauline 1 Cor 15, John, Josephus, Tacitus, Pliny, and Alexamenos)
   strictly amplifies the joint likelihood ratio above the Synoptic block alone. -/
theorem honore_multistream_hierarchical_testimony_bound (p q : Rat)
    (hqPos : 0 < q) (hqp : q < p) (indepLRs : List Rat)
    (hNonEmpty : indepLRs ≠ []) (hIndep : ∀ r ∈ indepLRs, 1 < r) :
    let cMt := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "matt_mark_triple_verbatim_share"
    let cLk := boundPoint "SRC.EMPX.HONORE.SYNOPTIC.1968" "mark_luke_triple_verbatim_share"
    p / q < starThreeLR cMt cLk p q ∧
    starThreeLR cMt cLk p q < (p / q) ^ 3 ∧
    starThreeLR cMt cLk p q < hierarchicalTestimonyLR cMt cLk p q indepLRs := by
  dsimp only
  rw [honore_cMt_eq, honore_cLk_eq]
  have hSand := starThreeLR_strict_sandwich (3760 / 8630) (2891 / 8630) p q
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hqPos hqp
  have hPos : 0 < starThreeLR (3760 / 8630) (2891 / 8630) p q :=
    lt_trans (div_pos (lt_trans hqPos hqp) hqPos) hSand.1
  have hProd : 1 < indepLRs.prod := list_prod_gt_one hNonEmpty hIndep
  refine ⟨hSand.1, hSand.2, ?_⟩
  unfold hierarchicalTestimonyLR
  nlinarith

/-! ## 2. Information-Thermodynamic-Proxy Unification Theorem -/

private theorem landauer_lo_eq :
    boundLower "SRC.EMP.LANDAUER.1961" "min_erasure_dissipation_per_bit_kbt" =
      (693147 / 1000000 : Rat) := by decide +kernel

/-- Unified quantitative bridge reading directly from `SRC.EMP.LANDAUER.1961`,
`SRC.EMP.KOLMOGOROV.1965`, `SRC.EMPX.KELLY.SOSIS.PROSOCIALITY`, and
`SRC.EMPX.FARQUHAR.HALLUCINATION.2024`:
- Every `k >= 1` extra coding bits incur at least `k * (69/100)` `k_B*T`
  physical erasure dissipation (Landauer) and dyadic prior weight `(1/2)^k <= 1/2`.
- At least `1/2` of length-`n` strings resist compression (Kolmogorov).
- Self-reported religious prosociality (`0.15`) inflates observed behavioral
  correlation (`0.06`) by an exact ratio `5/2 = 2.5x` (Kelly et al. 2024).
- Semantic-entropy hallucination detection (`790/1000` AUROC) retains a strictly
  positive `21/100 > 1/5` residual error gap (Farquhar et al. 2024). -/
theorem information_thermodynamic_proxy_unification :
    let landauerLo := boundLower "SRC.EMP.LANDAUER.1961" "min_erasure_dissipation_per_bit_kbt"
    let kolmLo := boundLower "SRC.EMP.KOLMOGOROV.1965" "incompressible_string_fraction_bound"
    let kellyBeh := boundLower "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r"
    let kellySelf := boundUpper "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r"
    let farSE := boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_semantic_entropy_30combos"
    (69 / 100 : Rat) < landauerLo ∧
    kolmLo = 1 / 2 ∧
    kellySelf / kellyBeh = 5 / 2 ∧
    (1 / 5 : Rat) < 1 - farSE ∧
    (∀ k : Nat, 1 ≤ k → (k : Rat) * (69 / 100) < (k : Rat) * landauerLo ∧ ((1 / 2 : Rat) ^ k) ≤ 1 / 2) := by
  have hNum :
      (69 / 100 : Rat) < boundLower "SRC.EMP.LANDAUER.1961" "min_erasure_dissipation_per_bit_kbt" ∧
      boundLower "SRC.EMP.KOLMOGOROV.1965" "incompressible_string_fraction_bound" = 1 / 2 ∧
      boundUpper "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r" /
        boundLower "SRC.EMPX.KELLY.SOSIS.PROSOCIALITY" "kelly_prosociality_correlation_r" = 5 / 2 ∧
      (1 / 5 : Rat) < 1 - boundPoint "SRC.EMPX.FARQUHAR.HALLUCINATION.2024" "sentence_length_mean_auroc_semantic_entropy_30combos" := by
    decide +kernel
  refine ⟨hNum.1, hNum.2.1, hNum.2.2.1, hNum.2.2.2, ?_⟩
  intro k hk
  rw [landauer_lo_eq]
  have hkPos : (0 : Rat) < (k : Rat) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  constructor
  · nlinarith
  · have hpow : ((1 / 2 : Rat) ^ k) ≤ ((1 / 2 : Rat) ^ 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    simpa using hpow

end DDF.Kernel.MultiStreamTestimonyAndInformationBridges
