/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

/-!
# Breen et al. Theorem 3.8, All-Runs Leading-00 Elimination, and Suffix-Potential Refutations

Part of the Divine Design Framework (DDF) in **systems theology**.

## Scope and main results

This module advances the formal verification of Kemeny's constant on connected
threshold graphs (Breen, Kim, Low Fung, Mann, Parfeni, and Tedesco, 2025,
*Linear Algebra and its Applications*, arXiv:2310.08552, Theorem 3.8 and
Conjecture 3.13) across four parts:

1. **Part I (All-orders proof of Theorem 3.8 and graph-level transport):**
   For every `n >= 2` and every valid connected threshold creation code `code`
   (`2 <= code.length` and `code.getLast? = some true`), we construct the
   `SimpleGraph` `thresholdGraph code`, prove connectivity and positive degrees,
   construct the exact Haar orthogonal modes `haarMode` and degree-centered
   factorization `Z = U * R` of the fundamental matrix `(I - P + W)^(-1)`, prove
   `R * (F * U) = 1`, `F * Z = 1`, `Z * F = 1`, and `Matrix.trace Z - 1 = kemenyCode code`,
   derive the exact mean first-passage matrix `M u v = (Z v v - Z u v) / pi v`,
   prove the hitting-time recurrence and its uniqueness, prove starting-vertex
   invariance `∑ v, pi v * M u v = kemenyCode code`, and transport the
   all-orders 2-run and 4-run elimination theorem directly to `graphK`.
2. **Part II (Universal all-orders, all-run-counts leading-`00` elimination):**
   We prove exact suffix-`Q` invariance across prefix edits for non-star
   leading-`00` codes (`1 <= rest.count true`) via the general decomposition
   `kemenyLoop = kemenySuffixLin - kemenySuffixQ / V`, derive the exact
   `Q`-cancelling positive linear combination of the `(1, 0)` and `(1, 1)`
   edits at the first `01` transition, factor its numerator into the positive
   outer factor `p - 1` times a 9-term inner polynomial (`>= 4`), prove the
   exact star gap `(4 * n - 15) / (6 * n) > 0` for all `n >= 4`, and conclude
   that every Kemeny-maximizing connected threshold graph of every order
   `n >= 4` and every run count has second bit `code[1]? = some true`
   (independently of `code[0]?`, and hence starts with `01` under Breen et al.'s
   canonical leading-`0` convention).
3. **Part III (Exact suffix potential, supremum `Q <= Q_*`, and local-edit refutations):**
   We formalize the exact suffix potential `T(j, k, s) = 4 * s^2 / (k * j)`,
   prove its zero-step, one-step, last-one, and variance identities, prove the
   exact attained supremum `Q <= Q_*` realized by `(0, ..., 0, e)`, and
   kernel-certify (via exact run-length telescoping, zero `native_decide`)
   explicit rational refutation witnesses of local 2-bit `01`-window ascent
   heuristics at orders `n = 329`, `341`, `48061`, and `48363` (including
   uniqueness of the single interior `01` window at `n = 48363`, its strict
   improvement by flipping the rightmost bit of `1^382` to `0`, and strict
   dominance by the same-order pineapple `pineappleCode 48363 310`; no
   exhaustive minimality certificate over smaller orders is supplied here).
4. **Part IV (Cross-layer transfers, monomorphic master, witness, and audit):**
   Eight pruned transfers (`XFER.W15K38.*`) spanning all four transfer kinds,
   a universe-monomorphic master theorem covering every public theorem,
   non-vacuity witness, and `#ddf_audit_frontier_module`.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination

open scoped BigOperators Matrix
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Foundations.WeightedGraphLaplaciansAndFlows (WeightedGraph)
open DDF.Foundations.WeightedSpectralAndBlockRayleigh (weightedSpectralGapN)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination

/-! ## Part I. Complete all-orders proof of Breen et al. (2025) Theorem 3.8 -/

/-- A binary threshold creation code specifies a connected threshold graph of
order `>= 2` when its length is at least `2` and its final vertex is dominating
(`code.getLast? = some true`). Vertex `0` creates no edges, so the random walk
depends only on `code.tail`. -/
def ValidThresholdCode (code : List Bool) : Prop :=
  2 ≤ code.length ∧ code.getLast? = some true

/-- Threshold simple graph on `Fin code.length` associated with creation code
`code`: distinct vertices `u, v` are adjacent iff `code[max u.val v.val]? = some true`. -/
def thresholdGraph (code : List Bool) : SimpleGraph (Fin code.length) where
  Adj u v := u ≠ v ∧ code[max u.val v.val]? = some true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance thresholdGraph_decidableAdj (code : List Bool) :
    DecidableRel (thresholdGraph code).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ code[max u.val v.val]? = some true))

/-- Rational adjacency matrix of a finite simple graph `G` on `Fin n`. -/
def graphAdjQ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- Rational degree `(G.degree u : ℚ)` of vertex `u` in `G`. -/
def graphDegQ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : ℚ :=
  (G.degree u : ℚ)

/-- Total degree volume `2 * |E(G)|` of `G` over `ℚ`. -/
def graphVolQ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℚ :=
  ∑ u : Fin n, graphDegQ G u

/-- Stationary probability law `pi(v) = deg(v) / V` of the simple random walk on `G`. -/
def graphStationary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℚ :=
  graphDegQ G v / graphVolQ G

/-- Random-walk transition matrix `P_{u, v} = A_{u, v} / deg(u)` of `G`. -/
def graphTransition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun u v => graphAdjQ G u v / graphDegQ G u

/-- Stationary projector `W_{u, v} = pi(v)` of the simple random walk on `G`. -/
def graphLimit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun _ v => graphStationary G v

/-- Fundamental operator `F = I - P + W` of the simple random walk on `G`. -/
def graphFundOp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℚ :=
  1 - graphTransition G + graphLimit G

/-- Kemeny's constant `K(G) = tr((I - P + W)^(-1)) - 1` of the simple random
walk on a finite simple graph `G`. Intended domain: connected finite simple
graphs with strictly positive vertex degrees (so `P` is row-stochastic and
`I - P + W` is invertible; on graphs with isolated vertices, rational division
by zero returns `0` and has no random-walk interpretation). -/
noncomputable def graphK {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℚ :=
  Matrix.trace (graphFundOp G)⁻¹ - 1

/-- Indicator bit `1` if `code[j]? = some true`, else `0`. -/
def bitQ (code : List Bool) (j : ℕ) : ℚ :=
  if code[j]? = some true then 1 else 0

/-- Integer Haar mode `h_i(u)` of the ordinary threshold graph Laplacian for
positive mode indices `1 <= i.val < n`: `1` for `u < i`, `-i` for `u = i`, and
`0` for `u > i`. At index `0`, `haarMode 0` is identically `0`; the fundamental
matrix factors `fundFactorU` and `fundFactorR` use the constant and stationary
columns at index `0` instead. -/
def haarMode {n : ℕ} (i u : Fin n) : ℚ :=
  if u.val < i.val then 1 else if u.val = i.val then -(i.val : ℚ) else 0

/-- Squared Euclidean norm `q_i = i * (i + 1)` of `haarMode i` (intended for
positive indices `1 <= i.val < n`). -/
def haarNorm {n : ℕ} (i : Fin n) : ℚ :=
  (i.val : ℚ) * ((i.val : ℚ) + 1)

/-- Count of `true` bits in `code` at indices `>= i`. -/
def remQ (code : List Bool) (i : Fin code.length) : ℚ :=
  ∑ j : Fin code.length, if i.val ≤ j.val then bitQ code j.val else 0

/-- Ordinary Laplacian eigenvalue `z_i = i * b_i + ∑_{j >= i} b_j = d_i + b_i`
corresponding to mode `haarMode i` on its intended domain `1 <= i.val < code.length`
(index `0` is unused in `fundFactorR`, which installs the stationary row there). -/
def zVal (code : List Bool) (i : Fin code.length) : ℚ :=
  (i.val : ℚ) * bitQ code i.val + remQ code i

/-- Degree-weighted Haar inner product `w_i = ∑_u d_u * h_i(u)`. -/
def wMode (code : List Bool) (i : Fin code.length) : ℚ :=
  ∑ u : Fin code.length, graphDegQ (thresholdGraph code) u * haarMode i u

/-- Stationary mean `mu_i = w_i / V` of `haarMode i`. -/
def muMode (code : List Bool) (i : Fin code.length) : ℚ :=
  wMode code i / graphVolQ (thresholdGraph code)

/-- Degree-centered Haar mode `t_i(u) = h_i(u) - mu_i`. -/
def tMode (code : List Bool) (i u : Fin code.length) : ℚ :=
  haarMode i u - muMode code i

/-- Left factor `U` of the explicit fundamental inverse `Z = U * R`. -/
def fundFactorU (code : List Bool) : Matrix (Fin code.length) (Fin code.length) ℚ :=
  Matrix.of fun u i => if i.val = 0 then 1 else tMode code i u

/-- Right factor `R` of the explicit fundamental inverse `Z = U * R`. -/
def fundFactorR (code : List Bool) : Matrix (Fin code.length) (Fin code.length) ℚ :=
  Matrix.of fun i v =>
    if i.val = 0 then graphStationary (thresholdGraph code) v
    else graphDegQ (thresholdGraph code) v * tMode code i v / (haarNorm i * zVal code i)

/-- Explicit closed-form rational fundamental inverse `Z = U * R` of `I - P + W`
for `thresholdGraph code`. -/
def thresholdFundInv (code : List Bool) : Matrix (Fin code.length) (Fin code.length) ℚ :=
  fundFactorU code * fundFactorR code

/-- Explicit mean first-passage matrix `M u v = (Z v v - Z u v) / pi(v)` of the
simple random walk on `thresholdGraph code`. -/
def thresholdFirstHit (code : List Bool) (u v : Fin code.length) : ℚ :=
  (thresholdFundInv code v v - thresholdFundInv code u v) /
    graphStationary (thresholdGraph code) v

private theorem graphAdjQ_threshold_eq_codeAdjQ (code : List Bool) :
    graphAdjQ (thresholdGraph code) = codeAdjQ (n := code.length) code := rfl

private theorem graphDegQ_eq_sum_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) :
    graphDegQ G u = ∑ v : Fin n, graphAdjQ G u v := by
  unfold graphDegQ graphAdjQ
  simp only [Matrix.of_apply, Finset.sum_boole]
  congr 1
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

private theorem graphDegQ_threshold_eq_codeDegQ (code : List Bool) (u : Fin code.length) :
    graphDegQ (thresholdGraph code) u = codeDegQ (n := code.length) code u := by
  rw [graphDegQ_eq_sum_adj, graphAdjQ_threshold_eq_codeAdjQ, codeDegQ]

private theorem graphFundOp_threshold_eq_kemenyFundamentalOp (code : List Bool) :
    graphFundOp (thresholdGraph code) = kemenyFundamentalOp (n := code.length) code := by
  ext u v
  simp only [graphFundOp, graphTransition, graphLimit, graphStationary, graphVolQ,
    kemenyFundamentalOp, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
    graphAdjQ_threshold_eq_codeAdjQ, graphDegQ_threshold_eq_codeDegQ]

private theorem valid_last_bit (code : List Bool) (h : ValidThresholdCode code) :
    code[code.length - 1]? = some true := by
  rcases h with ⟨hlen, hlast⟩
  have hne : code ≠ [] := by intro heq; simp [heq] at hlen
  rw [List.getLast?_eq_getElem?] at hlast
  exact hlast

private theorem valid_last_adj (code : List Bool) (h : ValidThresholdCode code)
    (u : Fin code.length) (hu : u.val ≠ code.length - 1) :
    (thresholdGraph code).Adj u ⟨code.length - 1, by omega⟩ := by
  refine ⟨fun heq => hu (congrArg Fin.val heq), ?_⟩
  have hmax : max u.val (code.length - 1) = code.length - 1 := max_eq_right (by omega)
  rw [hmax]
  exact valid_last_bit code h

/-- Every valid threshold creation code (`2 <= code.length`, ending in `true`)
generates a connected simple graph whose vertex degrees and total degree volume
are all strictly positive. -/
theorem thresholdGraph_connected_and_pos_deg (code : List Bool) (h : ValidThresholdCode code) :
    (thresholdGraph code).Connected ∧
    (∀ u : Fin code.length, 0 < graphDegQ (thresholdGraph code) u) ∧
    0 < graphVolQ (thresholdGraph code) := by
  have hlen : 2 ≤ code.length := h.1
  let lastV : Fin code.length := ⟨code.length - 1, by omega⟩
  have hconn : (thresholdGraph code).Connected := by
    have : Nonempty (Fin code.length) := ⟨lastV⟩
    refine ⟨?_⟩
    intro u v
    by_cases hu : u.val = code.length - 1
    · have huEq : u = lastV := Fin.ext hu
      subst huEq
      by_cases hv : v.val = code.length - 1
      · have hvEq : v = lastV := Fin.ext hv
        rw [hvEq]
      · exact ((valid_last_adj code h v hv).symm).reachable
    · by_cases hv : v.val = code.length - 1
      · have hvEq : v = lastV := Fin.ext hv
        subst hvEq
        exact (valid_last_adj code h u hu).reachable
      · exact (valid_last_adj code h u hu).reachable.trans
          ((valid_last_adj code h v hv).symm).reachable
  have hdegPos : ∀ u : Fin code.length, 0 < graphDegQ (thresholdGraph code) u := by
    intro u
    unfold graphDegQ
    have hposN : 0 < (thresholdGraph code).degree u := by
      rw [← (thresholdGraph code).card_neighborFinset_eq_degree, Finset.card_pos]
      by_cases hu : u.val = code.length - 1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        have huEq : u = lastV := Fin.ext hu
        rw [huEq]
        exact (valid_last_adj code h ⟨0, by omega⟩ (by dsimp; omega)).symm
      · refine ⟨lastV, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact valid_last_adj code h u hu
    exact_mod_cast hposN
  have hvolPos : 0 < graphVolQ (thresholdGraph code) := by
    unfold graphVolQ
    exact Finset.sum_pos (fun u _ => hdegPos u) ⟨lastV, Finset.mem_univ _⟩
  exact ⟨hconn, hdegPos, hvolPos⟩

private theorem fin_card_lt_q {n : ℕ} (i : Fin n) :
    (∑ u : Fin n, if u.val < i.val then (1 : ℚ) else 0) = (i.val : ℚ) := by
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun u : Fin n => u.val < i.val)).card = i.val := by
    have hbij : (Finset.univ.filter (fun u : Fin n => u.val < i.val)).card = (Finset.range i.val).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hmi i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact_mod_cast hcard

private theorem thresholdGraph_deg_formula (code : List Bool) (u : Fin code.length) :
    graphDegQ (thresholdGraph code) u =
      (u.val : ℚ) * bitQ code u.val +
        ∑ v : Fin code.length, if u.val < v.val then bitQ code v.val else 0 := by
  rw [graphDegQ_eq_sum_adj]
  have hsplit : ∀ v : Fin code.length,
      graphAdjQ (thresholdGraph code) u v =
        (if v.val < u.val then bitQ code u.val else 0) +
        (if u.val < v.val then bitQ code v.val else 0) := by
    intro v
    unfold graphAdjQ thresholdGraph bitQ
    simp only [Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmax : max u.val v.val = v.val := max_eq_right hlt.le
        have hnot : ¬ v.val < u.val := by omega
        simp [huv, hmax, hlt, hnot]
      · have hmax : max u.val v.val = u.val := max_eq_left hgt.le
        have hnot : ¬ u.val < v.val := by omega
        simp [huv, hmax, hgt, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  have hfac : (∑ v : Fin code.length, if v.val < u.val then bitQ code u.val else 0) =
      (∑ v : Fin code.length, if v.val < u.val then (1 : ℚ) else 0) * bitQ code u.val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hfac, fin_card_lt_q]

private theorem zVal_eq_deg_add_bit (code : List Bool) (i : Fin code.length) :
    zVal code i = graphDegQ (thresholdGraph code) i + bitQ code i.val := by
  rw [zVal, remQ, thresholdGraph_deg_formula]
  have hrem : (∑ j : Fin code.length, if i.val ≤ j.val then bitQ code j.val else 0) =
      bitQ code i.val + ∑ j : Fin code.length, if i.val < j.val then bitQ code j.val else 0 := by
    have hsplit : ∀ j : Fin code.length,
        (if i.val ≤ j.val then bitQ code j.val else 0) =
          (if j = i then bitQ code i.val else 0) +
          (if i.val < j.val then bitQ code j.val else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp
      · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        by_cases hlt : i.val < j.val
        · have hle : i.val ≤ j.val := hlt.le
          simp [hji, hlt, hle]
        · have hnot : ¬ i.val ≤ j.val := by omega
          simp [hji, hlt, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  rw [hrem]
  ring

private theorem zVal_pos (code : List Bool) (h : ValidThresholdCode code) (i : Fin code.length) :
    0 < zVal code i := by
  rw [zVal_eq_deg_add_bit]
  have hd := (thresholdGraph_connected_and_pos_deg code h).2.1 i
  have hb : 0 ≤ bitQ code i.val := by unfold bitQ; split_ifs <;> norm_num
  linarith

private theorem haarMode_sum_zero {n : ℕ} (i : Fin n) :
    (∑ u : Fin n, haarMode i u) = 0 := by
  have hsplit : ∀ u : Fin n,
      haarMode i u =
        (if u.val < i.val then (1 : ℚ) else 0) +
        (if u = i then -(i.val : ℚ) else 0) := by
    intro u
    unfold haarMode
    by_cases hlt : u.val < i.val
    · have hne : u ≠ i := fun h => by subst h; omega
      simp [hlt, hne]
    · by_cases heq : u = i
      · subst heq; simp
      · have hne : u.val ≠ i.val := fun h => heq (Fin.ext h)
        simp [hlt, heq, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [fin_card_lt_q]
  simp

private theorem haarMode_sq {n : ℕ} (i u : Fin n) :
    haarMode i u ^ 2 = haarMode i u + if u = i then haarNorm i else 0 := by
  unfold haarMode haarNorm
  by_cases hlt : u.val < i.val
  · have hne : u ≠ i := fun h => by subst h; omega
    simp [hlt, hne]
  · by_cases heq : u = i
    · subst heq; simp; ring
    · have hne : u.val ≠ i.val := fun h => heq (Fin.ext h)
      simp [hlt, heq, hne]

private theorem haarMode_orthog {n : ℕ} (i j : Fin n) :
    (∑ u : Fin n, haarMode i u * haarMode j u) = if i = j then haarNorm i else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsq : ∀ u : Fin n, haarMode i u * haarMode i u =
        haarMode i u + if u = i then haarNorm i else 0 := fun u => by
      rw [← sq, haarMode_sq]
    simp_rw [hsq, Finset.sum_add_distrib, haarMode_sum_zero, zero_add]
    simp
  · simp only [hij, ↓reduceIte]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hterm : ∀ u : Fin n, haarMode i u * haarMode j u = haarMode i u := by
        intro u
        by_cases hu : u.val ≤ i.val
        · have huj : u.val < j.val := lt_of_le_of_lt hu hlt
          simp [haarMode, huj]
        · have hnot1 : ¬ u.val < i.val := by omega
          have hnot2 : u.val ≠ i.val := by omega
          simp [haarMode, hnot1, hnot2]
      simp_rw [hterm]
      exact haarMode_sum_zero i
    · have hterm : ∀ u : Fin n, haarMode i u * haarMode j u = haarMode j u := by
        intro u
        by_cases hu : u.val ≤ j.val
        · have hui : u.val < i.val := lt_of_le_of_lt hu hgt
          simp [haarMode, hui]
        · have hnot1 : ¬ u.val < j.val := by omega
          have hnot2 : u.val ≠ j.val := by omega
          simp [haarMode, hnot1, hnot2]
      simp_rw [hterm]
      exact haarMode_sum_zero j

/-- Exact ordinary combinatorial Laplacian eigenvalue equation for every Haar
mode `haarMode i` on any threshold graph `thresholdGraph code`. -/
theorem thresholdGraph_laplacian_haarMode (code : List Bool) (i u : Fin code.length) :
    graphDegQ (thresholdGraph code) u * haarMode i u -
      ∑ v : Fin code.length, graphAdjQ (thresholdGraph code) u v * haarMode i v =
      zVal code i * haarMode i u := by
  rcases lt_trichotomy u.val i.val with hlt | heq | hgt
  · -- Case u < i: h_i(u) = 1.
    have hhu : haarMode i u = 1 := by simp [haarMode, hlt]
    rw [hhu, mul_one, mul_one]
    have hdeg := graphDegQ_eq_sum_adj (thresholdGraph code) u
    have hdiff : ∀ v : Fin code.length,
        graphAdjQ (thresholdGraph code) u v - graphAdjQ (thresholdGraph code) u v * haarMode i v =
          (if v = i then ((i.val : ℚ) + 1) * bitQ code i.val else 0) +
          (if i.val < v.val then bitQ code v.val else 0) := by
      intro v
      rcases lt_trichotomy v.val i.val with hvlt | hveq | hvgt
      · have hne : v ≠ i := fun h => by subst h; omega
        have hnot : ¬ i.val < v.val := by omega
        have hhv : haarMode i v = 1 := by simp [haarMode, hvlt]
        simp [hne, hnot, hhv]
      · have hvi : v = i := Fin.ext hveq
        rw [hvi]
        have hnot : ¬ i.val < i.val := lt_irrefl _
        have hhv : haarMode i i = -(i.val : ℚ) := by simp [haarMode]
        have hadj : graphAdjQ (thresholdGraph code) u i = bitQ code i.val := by
          have hne : u ≠ i := fun h => by subst h; omega
          have hmax : max u.val i.val = i.val := max_eq_right hlt.le
          simp [graphAdjQ, thresholdGraph, bitQ, hne, hmax]
        rw [hhv, hadj]
        simp
        ring
      · have hne : v ≠ i := fun h => by subst h; omega
        have hhv : haarMode i v = 0 := by
          have h1 : ¬ v.val < i.val := by omega
          have h2 : v.val ≠ i.val := by omega
          simp [haarMode, h1, h2]
        have hadj : graphAdjQ (thresholdGraph code) u v = bitQ code v.val := by
          have huv : u ≠ v := fun h => by subst h; omega
          have hmax : max u.val v.val = v.val := max_eq_right (lt_trans hlt hvgt).le
          simp [graphAdjQ, thresholdGraph, bitQ, huv, hmax]
        rw [hhv, hadj]
        simp [hne, hvgt]
    rw [hdeg, ← Finset.sum_sub_distrib]
    simp_rw [hdiff, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [zVal_eq_deg_add_bit, thresholdGraph_deg_formula]
    ring
  · -- Case u = i: h_i(i) = -i.
    have hui : u = i := Fin.ext heq
    rw [hui]
    have hhi : haarMode i i = -(i.val : ℚ) := by simp [haarMode]
    rw [hhi]
    have hterm : ∀ v : Fin code.length,
        graphAdjQ (thresholdGraph code) i v * haarMode i v =
          if v.val < i.val then bitQ code i.val else 0 := by
      intro v
      by_cases hv : v.val < i.val
      · have hne : i ≠ v := fun h => by subst h; omega
        have hmax : max i.val v.val = i.val := max_eq_left hv.le
        have hhv : haarMode i v = 1 := by simp [haarMode, hv]
        simp [graphAdjQ, thresholdGraph, bitQ, hne, hmax, hhv, hv]
      · by_cases hvi : v = i
        · subst hvi
          simp [graphAdjQ, thresholdGraph]
        · have hne : v.val ≠ i.val := fun h => hvi (Fin.ext h)
          have hhv : haarMode i v = 0 := by simp [haarMode, hv, hne]
          simp [hhv, hv]
    simp_rw [hterm]
    have hfac : (∑ v : Fin code.length, if v.val < i.val then bitQ code i.val else 0) =
        (∑ v : Fin code.length, if v.val < i.val then (1 : ℚ) else 0) * bitQ code i.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hfac, fin_card_lt_q, zVal_eq_deg_add_bit]
    ring
  · -- Case u > i: h_i(u) = 0, and A u v is constant (= b_u) on v <= i.
    have hhu : haarMode i u = 0 := by
      have h1 : ¬ u.val < i.val := by omega
      have h2 : u.val ≠ i.val := by omega
      simp [haarMode, h1, h2]
    rw [hhu, mul_zero, mul_zero, zero_sub, neg_eq_zero]
    have hterm : ∀ v : Fin code.length,
        graphAdjQ (thresholdGraph code) u v * haarMode i v = bitQ code u.val * haarMode i v := by
      intro v
      by_cases hv : v.val ≤ i.val
      · have hvu : v.val < u.val := lt_of_le_of_lt hv hgt
        have huv : u ≠ v := fun h => by subst h; omega
        have hmax : max u.val v.val = u.val := max_eq_left hvu.le
        simp [graphAdjQ, thresholdGraph, bitQ, huv, hmax]
      · have h1 : ¬ v.val < i.val := by omega
        have h2 : v.val ≠ i.val := by omega
        have hhv : haarMode i v = 0 := by simp [haarMode, h1, h2]
        simp [hhv]
    simp_rw [hterm, ← Finset.mul_sum, haarMode_sum_zero, mul_zero]

private theorem graphStationary_sum_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hV : graphVolQ G ≠ 0) :
    (∑ v : Fin n, graphStationary G v) = 1 := by
  unfold graphStationary
  rw [← Finset.sum_div]
  exact div_self hV

private theorem graphTransition_row_sum_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (hd : graphDegQ G u ≠ 0) :
    (∑ v : Fin n, graphTransition G u v) = 1 := by
  unfold graphTransition
  simp only [Matrix.of_apply]
  rw [← Finset.sum_div, ← graphDegQ_eq_sum_adj]
  exact div_self hd

private theorem tMode_deg_sum_zero (code : List Bool) (h : ValidThresholdCode code)
    (i : Fin code.length) :
    (∑ u : Fin code.length, graphDegQ (thresholdGraph code) u * tMode code i u) = 0 := by
  have hVne : graphVolQ (thresholdGraph code) ≠ 0 :=
    ne_of_gt (thresholdGraph_connected_and_pos_deg code h).2.2
  simp only [tMode, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change wMode code i - graphVolQ (thresholdGraph code) * (wMode code i / graphVolQ (thresholdGraph code)) = 0
  rw [mul_div_cancel₀ _ hVne, sub_self]

private theorem fundOp_mul_U (code : List Bool) (h : ValidThresholdCode code)
    (u j : Fin code.length) :
    (graphFundOp (thresholdGraph code) * fundFactorU code) u j =
      if j.val = 0 then 1
      else zVal code j * haarMode j u / graphDegQ (thresholdGraph code) u := by
  have hdegPos := (thresholdGraph_connected_and_pos_deg code h).2.1
  have hVPos := (thresholdGraph_connected_and_pos_deg code h).2.2
  have hduNe : graphDegQ (thresholdGraph code) u ≠ 0 := ne_of_gt (hdegPos u)
  have hVNe : graphVolQ (thresholdGraph code) ≠ 0 := ne_of_gt hVPos
  rw [Matrix.mul_apply]
  simp only [graphFundOp, graphTransition, graphLimit, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  by_cases hj0 : j.val = 0
  · simp only [hj0, ↓reduceIte, fundFactorU, Matrix.of_apply, mul_one]
    have hP : (∑ k : Fin code.length,
        graphAdjQ (thresholdGraph code) u k / graphDegQ (thresholdGraph code) u) = 1 :=
      graphTransition_row_sum_one (thresholdGraph code) u hduNe
    have hW : (∑ k : Fin code.length, graphStationary (thresholdGraph code) k) = 1 :=
      graphStationary_sum_one (thresholdGraph code) hVNe
    rw [hP, hW]
    ring
  · simp only [hj0, ↓reduceIte, fundFactorU, Matrix.of_apply]
    have hW0 : (∑ k : Fin code.length,
        graphStationary (thresholdGraph code) k * tMode code j k) = 0 := by
      have heq : ∀ k : Fin code.length,
          graphStationary (thresholdGraph code) k * tMode code j k =
            (graphDegQ (thresholdGraph code) k * tMode code j k) / graphVolQ (thresholdGraph code) := by
        intro k; unfold graphStationary; ring
      simp_rw [heq, ← Finset.sum_div, tMode_deg_sum_zero code h j, zero_div]
    rw [hW0, add_zero]
    have hPsub : (∑ k : Fin code.length,
        graphAdjQ (thresholdGraph code) u k / graphDegQ (thresholdGraph code) u * tMode code j k) =
        (∑ k : Fin code.length, graphAdjQ (thresholdGraph code) u k * haarMode j k) /
          graphDegQ (thresholdGraph code) u - muMode code j := by
      have hterm : ∀ k : Fin code.length,
          graphAdjQ (thresholdGraph code) u k / graphDegQ (thresholdGraph code) u * tMode code j k =
            (graphAdjQ (thresholdGraph code) u k * haarMode j k) / graphDegQ (thresholdGraph code) u -
            (graphAdjQ (thresholdGraph code) u k / graphDegQ (thresholdGraph code) u) * muMode code j := by
        intro k; unfold tMode; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      have hrow := graphTransition_row_sum_one (thresholdGraph code) u hduNe
      unfold graphTransition at hrow
      simp only [Matrix.of_apply] at hrow
      rw [hrow, one_mul]
    rw [hPsub]
    unfold tMode
    have hlap := thresholdGraph_laplacian_haarMode code j u
    field_simp [hduNe]
    linarith

/-- Explicit square-matrix factorization identity `R * (F * U) = 1`, yielding
both `F * Z = 1`, `Z * F = 1`, and `(graphFundOp (thresholdGraph code))⁻¹ = Z`
for every valid connected threshold creation code of arbitrary order `n >= 2`. -/
theorem thresholdFundInv_mul_and_inv (code : List Bool) (h : ValidThresholdCode code) :
    fundFactorR code * (graphFundOp (thresholdGraph code) * fundFactorU code) = 1 ∧
    graphFundOp (thresholdGraph code) * thresholdFundInv code = 1 ∧
    thresholdFundInv code * graphFundOp (thresholdGraph code) = 1 ∧
    (graphFundOp (thresholdGraph code))⁻¹ = thresholdFundInv code := by
  have hdegPos := (thresholdGraph_connected_and_pos_deg code h).2.1
  have hVPos := (thresholdGraph_connected_and_pos_deg code h).2.2
  have hVNe : graphVolQ (thresholdGraph code) ≠ 0 := ne_of_gt hVPos
  have hRFU : fundFactorR code * (graphFundOp (thresholdGraph code) * fundFactorU code) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [fundOp_mul_U code h]
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · have hij : i = j := Fin.ext (by omega)
        simp only [hj0, hij, ↓reduceIte, fundFactorR, Matrix.of_apply, mul_one]
        exact graphStationary_sum_one (thresholdGraph code) hVNe
      · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
        simp only [hi0, hj0, hij, ↓reduceIte, fundFactorR, Matrix.of_apply]
        have hterm : ∀ u : Fin code.length,
            graphStationary (thresholdGraph code) u *
              (zVal code j * haarMode j u / graphDegQ (thresholdGraph code) u) =
            (zVal code j / graphVolQ (thresholdGraph code)) * haarMode j u := by
          intro u
          have hduNe : graphDegQ (thresholdGraph code) u ≠ 0 := ne_of_gt (hdegPos u)
          unfold graphStationary
          field_simp [hduNe, hVNe]
        simp_rw [hterm, ← Finset.mul_sum, haarMode_sum_zero, mul_zero]
    · by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
        simp only [hj0, hij, ↓reduceIte, fundFactorR, Matrix.of_apply, mul_one]
        simp only [hi0, ↓reduceIte]
        rw [← Finset.sum_div, tMode_deg_sum_zero code h i, zero_div]
      · simp only [hi0, hj0, ↓reduceIte, fundFactorR, Matrix.of_apply]
        have hqiPos : (0 : ℚ) < haarNorm i := by
          unfold haarNorm
          have hiPos : (0 : ℚ) < (i.val : ℚ) := by
            have : 0 < i.val := Nat.pos_of_ne_zero hi0
            exact_mod_cast this
          positivity
        have hziPos : 0 < zVal code i := zVal_pos code h i
        have hterm : ∀ u : Fin code.length,
            graphDegQ (thresholdGraph code) u * tMode code i u / (haarNorm i * zVal code i) *
              (zVal code j * haarMode j u / graphDegQ (thresholdGraph code) u) =
            (zVal code j / (haarNorm i * zVal code i)) *
              (haarMode i u * haarMode j u - muMode code i * haarMode j u) := by
          intro u
          have hduNe : graphDegQ (thresholdGraph code) u ≠ 0 := ne_of_gt (hdegPos u)
          unfold tMode
          field_simp [hduNe, ne_of_gt hqiPos, ne_of_gt hziPos]
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          haarMode_sum_zero, mul_zero, sub_zero, haarMode_orthog]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          field_simp [ne_of_gt hqiPos, ne_of_gt hziPos]
        · simp [hij]
  have hZF : thresholdFundInv code * graphFundOp (thresholdGraph code) = 1 := by
    have h1 : (fundFactorR code * graphFundOp (thresholdGraph code)) * fundFactorU code = 1 := by
      simpa only [Matrix.mul_assoc] using hRFU
    have h2 : fundFactorU code * (fundFactorR code * graphFundOp (thresholdGraph code)) = 1 :=
      mul_eq_one_comm.mp h1
    simpa only [thresholdFundInv, Matrix.mul_assoc] using h2
  have hFZ : graphFundOp (thresholdGraph code) * thresholdFundInv code = 1 :=
    mul_eq_one_comm.mp hZF
  have hInv : (graphFundOp (thresholdGraph code))⁻¹ = thresholdFundInv code :=
    Matrix.inv_eq_right_inv hFZ
  exact ⟨hRFU, hFZ, hZF, hInv⟩

private theorem codeVolumeFrom_eq_double_fin_sum_q (idx : ℕ) (cs : List Bool) :
    (codeVolumeFrom idx cs : ℚ) =
      2 * ∑ j : Fin cs.length, if cs[j.val]? = some true then ((idx + j.val : ℕ) : ℚ) else 0 := by
  induction cs generalizing idx with
  | nil => simp [codeVolumeFrom]
  | cons b rest ih =>
    rw [codeVolumeFrom, Nat.cast_add, ih (idx + 1)]
    have hsum :
        (∑ j : Fin (b :: rest).length,
          if (b :: rest)[j.val]? = some true then ((idx + j.val : ℕ) : ℚ) else 0) =
        (if b = true then (idx : ℚ) else 0) +
          ∑ j : Fin rest.length, if rest[j.val]? = some true then ((idx + 1 + j.val : ℕ) : ℚ) else 0 := by
      change (∑ j : Fin (rest.length + 1),
          if (b :: rest)[j.val]? = some true then ((idx + j.val : ℕ) : ℚ) else 0) = _
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : idx + (j.val + 1) = idx + 1 + j.val := by omega
      rw [hidx]
    rw [hsum]
    cases b with
    | false => simp
    | true => simp; ring

private theorem graphVolQ_threshold_eq_codeVolume (code : List Bool) :
    graphVolQ (thresholdGraph code) = (codeVolume code : ℚ) := by
  unfold graphVolQ
  simp_rw [thresholdGraph_deg_formula, Finset.sum_add_distrib]
  have hswap :
      (∑ u : Fin code.length, ∑ v : Fin code.length, if u.val < v.val then bitQ code v.val else 0) =
      ∑ v : Fin code.length, (v.val : ℚ) * bitQ code v.val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hfac : (∑ u : Fin code.length, if u.val < v.val then bitQ code v.val else 0) =
        (∑ u : Fin code.length, if u.val < v.val then (1 : ℚ) else 0) * bitQ code v.val := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hfac, fin_card_lt_q]
  rw [hswap, ← two_mul]
  cases code with
  | nil => simp [codeVolume, codeVolumeFrom]
  | cons b rest =>
    rw [codeVolume, List.tail_cons, codeVolumeFrom_eq_double_fin_sum_q 1 rest]
    congr 1
    change (∑ j : Fin (rest.length + 1), (j.val : ℚ) * bitQ (b :: rest) j.val) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bitQ
    simp only [List.getElem?_cons_succ]
    have hidx : ((j.val + 1 : ℕ) : ℚ) = ((1 + j.val : ℕ) : ℚ) := by push_cast; ring
    split_ifs <;> simp [hidx]

private theorem wMode_eq_double_pref_sub (code : List Bool) (i : Fin code.length) :
    wMode code i =
      2 * (∑ u : Fin code.length, if u.val < i.val then (u.val : ℚ) * bitQ code u.val else 0) -
        (i.val : ℚ) * ((i.val : ℚ) - 1) * bitQ code i.val := by
  unfold wMode
  have hsplit : ∀ u : Fin code.length,
      graphDegQ (thresholdGraph code) u * haarMode i u =
        (if u.val < i.val then graphDegQ (thresholdGraph code) u else 0) +
        (if u = i then -(i.val : ℚ) * graphDegQ (thresholdGraph code) i else 0) := by
    intro u
    unfold haarMode
    by_cases hlt : u.val < i.val
    · have hne : u ≠ i := fun h => by subst h; omega
      simp [hlt, hne]
    · by_cases heq : u = i
      · subst heq; simp; ring
      · have hne : u.val ≠ i.val := fun h => heq (Fin.ext h)
        simp [hlt, heq, hne]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hltSum :
      (∑ u : Fin code.length, if u.val < i.val then graphDegQ (thresholdGraph code) u else 0) =
      2 * (∑ u : Fin code.length, if u.val < i.val then (u.val : ℚ) * bitQ code u.val else 0) +
        (i.val : ℚ) * (∑ v : Fin code.length, if i.val ≤ v.val then bitQ code v.val else 0) := by
    have hexp : ∀ u : Fin code.length,
        (if u.val < i.val then graphDegQ (thresholdGraph code) u else 0) =
          (if u.val < i.val then (u.val : ℚ) * bitQ code u.val else 0) +
          ∑ v : Fin code.length, if u.val < i.val ∧ u.val < v.val then bitQ code v.val else 0 := by
      intro u
      by_cases hu : u.val < i.val
      · simp only [hu, true_and, ↓reduceIte]
        exact thresholdGraph_deg_formula code u
      · simp [hu]
    simp_rw [hexp, Finset.sum_add_distrib]
    have hcomm :
        (∑ u : Fin code.length, ∑ v : Fin code.length,
          if u.val < i.val ∧ u.val < v.val then bitQ code v.val else 0) =
        (∑ v : Fin code.length, if v.val < i.val then (v.val : ℚ) * bitQ code v.val else 0) +
        (i.val : ℚ) * (∑ v : Fin code.length, if i.val ≤ v.val then bitQ code v.val else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.val < i.val
      · have hnot : ¬ i.val ≤ v.val := by omega
        simp only [hv, hnot, ↓reduceIte, mul_zero, add_zero]
        have hcond : ∀ u : Fin code.length,
            (if u.val < i.val ∧ u.val < v.val then bitQ code v.val else 0) =
              (if u.val < v.val then (1 : ℚ) else 0) * bitQ code v.val := by
          intro u
          by_cases huv : u.val < v.val
          · have hui : u.val < i.val := lt_trans huv hv
            simp [huv, hui]
          · simp [huv]
        simp_rw [hcond, ← Finset.sum_mul, fin_card_lt_q]
      · have hle : i.val ≤ v.val := by omega
        simp only [hv, hle, ↓reduceIte, zero_add]
        have hcond : ∀ u : Fin code.length,
            (if u.val < i.val ∧ u.val < v.val then bitQ code v.val else 0) =
              (if u.val < i.val then (1 : ℚ) else 0) * bitQ code v.val := by
          intro u
          by_cases hui : u.val < i.val
          · have huv : u.val < v.val := lt_of_lt_of_le hui hle
            simp [hui, huv]
          · simp [hui]
        simp_rw [hcond, ← Finset.sum_mul, fin_card_lt_q]
    rw [hcomm]
    ring
  rw [hltSum, thresholdGraph_deg_formula]
  have hremSplit :
      (∑ v : Fin code.length, if i.val ≤ v.val then bitQ code v.val else 0) =
      bitQ code i.val + ∑ v : Fin code.length, if i.val < v.val then bitQ code v.val else 0 := by
    have hsp : ∀ v : Fin code.length,
        (if i.val ≤ v.val then bitQ code v.val else 0) =
          (if v = i then bitQ code i.val else 0) +
          (if i.val < v.val then bitQ code v.val else 0) := by
      intro v
      by_cases hvi : v = i
      · subst hvi; simp
      · have hne : v.val ≠ i.val := fun h => hvi (Fin.ext h)
        by_cases hlt : i.val < v.val
        · simp [hvi, hlt, hlt.le]
        · have hnot : ¬ i.val ≤ v.val := by omega
          simp [hvi, hlt, hnot]
    simp_rw [hsp, Finset.sum_add_distrib]
    simp
  rw [hremSplit]
  ring

private theorem sum_prefix_drop_eq_kemenyLoop (V : ℚ) (idx rem pref : ℕ) (cs : List Bool)
    (hrem : rem = cs.count true) :
    (∑ j : Fin cs.length,
      kemenyStep V (idx + j.val) ((cs.drop j.val).count true)
        (pref + prefixSumFrom idx (cs.take j.val)) (cs[j.val])) =
      kemenyLoop V idx rem pref cs := by
  induction cs generalizing idx rem pref with
  | nil => simp [kemenyLoop]
  | cons b rest ih =>
    change (∑ j : Fin (rest.length + 1), _) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, List.drop_zero, List.take_zero, prefixSumFrom,
      List.getElem_cons_zero, Fin.val_succ, List.drop_succ_cons, List.take_succ_cons,
      List.getElem_cons_succ]
    rw [kemenyLoop, hrem]
    congr 1
    cases b with
    | false =>
      have hcnt : (false :: rest).count true = rest.count true := by simp
      simp only [Bool.false_eq_true, ↓reduceIte, hcnt]
      rw [← ih (idx + 1) (rest.count true) pref rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : idx + (j.val + 1) = idx + 1 + j.val := by omega
      rw [h1]
      simp
    | true =>
      have hcnt : (true :: rest).count true - 1 = rest.count true := by simp
      simp only [↓reduceIte, hcnt]
      rw [← ih (idx + 1) (rest.count true) (pref + idx) rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : idx + (j.val + 1) = idx + 1 + j.val := by omega
      have h2 : pref + (idx + prefixSumFrom (idx + 1) (rest.take j.val)) =
          pref + idx + prefixSumFrom (idx + 1) (rest.take j.val) := by omega
      rw [h1]
      simp only [h2]

private theorem remQ_cons_succ (b0 : Bool) (cs : List Bool) (j : Fin cs.length) :
    remQ (b0 :: cs) j.succ = ((cs.drop j.val).count true : ℚ) := by
  unfold remQ
  change (∑ k : Fin (cs.length + 1), _) = _
  rw [Fin.sum_univ_succ]
  rw [ite_eq_right (by simp), zero_add]
  simp only [Fin.val_succ, Nat.succ_le_succ_iff]
  have hcount : ∀ (k0 : ℕ) (xs : List Bool),
      (∑ k : Fin xs.length, if k0 ≤ k.val then bitQ xs k.val else 0) =
        ((xs.drop k0).count true : ℚ) := by
    intro k0 xs
    induction xs generalizing k0 with
    | nil => simp
    | cons a tl ih =>
      change (∑ k : Fin (tl.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      cases k0 with
      | zero =>
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Fin.val_succ, List.drop_zero]
        have htl : (∑ k : Fin tl.length, bitQ (a :: tl) (k.val + 1)) = (tl.count true : ℚ) := by
          have := ih 0
          simpa [bitQ, List.getElem?_cons_succ] using this
        rw [htl]
        cases a <;> simp [bitQ]
        ring
      | succ m =>
        rw [ite_eq_right (by simp), zero_add]
        simp only [Fin.val_succ, Nat.succ_le_succ_iff, List.drop_succ_cons]
        have := ih m
        simpa [bitQ, List.getElem?_cons_succ] using this
  have hmain := hcount j.val cs
  simpa [bitQ, List.getElem?_cons_succ] using hmain

private theorem prefQ_cons_succ (b0 : Bool) (cs : List Bool) (j : Fin cs.length) :
    (∑ u : Fin (b0 :: cs).length,
      if u.val < j.succ.val then (u.val : ℚ) * bitQ (b0 :: cs) u.val else 0) =
      (prefixSumFrom 1 (cs.take j.val) : ℚ) := by
  change (∑ u : Fin (cs.length + 1), _) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, ite_self, zero_add, Fin.val_succ,
    Nat.succ_lt_succ_iff]
  have hpref : ∀ (idx k0 : ℕ) (xs : List Bool),
      (∑ u : Fin xs.length, if u.val < k0 then ((idx + u.val : ℕ) : ℚ) * bitQ xs u.val else 0) =
        (prefixSumFrom idx (xs.take k0) : ℚ) := by
    intro idx k0 xs
    induction xs generalizing idx k0 with
    | nil => simp [prefixSumFrom]
    | cons a tl ih =>
      change (∑ u : Fin (tl.length + 1), _) = _
      rw [Fin.sum_univ_succ]
      cases k0 with
      | zero => simp [prefixSumFrom]
      | succ m =>
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, add_zero, Fin.val_succ,
          Nat.succ_lt_succ_iff, List.take_succ_cons, prefixSumFrom]
        have htl : (∑ u : Fin tl.length,
            if u.val < m then ((idx + (u.val + 1) : ℕ) : ℚ) * bitQ (a :: tl) (u.val + 1) else 0) =
            (prefixSumFrom (idx + 1) (tl.take m) : ℚ) := by
          rw [← ih (idx + 1) m]
          refine Finset.sum_congr rfl fun u _ => ?_
          have h1 : idx + (u.val + 1) = idx + 1 + u.val := by omega
          simp [h1, bitQ]
        rw [htl]
        cases a <;> simp [bitQ]
  have hmain := hpref 1 j.val cs
  refine Eq.trans ?_ hmain
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : ((u.val + 1 : ℕ) : ℚ) = ((1 + u.val : ℕ) : ℚ) := by push_cast; ring
  simp [h1, bitQ]

/-- **Breen et al. (2025) Theorem 3.8 (All Orders, All Valid Connected Threshold
Creation Codes):** For every valid connected threshold creation code `code` of
length `>= 2` ending in `true`, the exact rational random-walk Kemeny's constant
`graphK (thresholdGraph code) = tr((I - P + W)^(-1)) - 1` equals the recursive
creation-code functional `kemenyCode code`. -/
theorem graphK_thresholdGraph_eq_kemenyCode (code : List Bool) (h : ValidThresholdCode code) :
    graphK (thresholdGraph code) = kemenyCode code := by
  have hdegPos := (thresholdGraph_connected_and_pos_deg code h).2.1
  have hVPos := (thresholdGraph_connected_and_pos_deg code h).2.2
  have hVNe : graphVolQ (thresholdGraph code) ≠ 0 := ne_of_gt hVPos
  obtain ⟨_, _, _, hInv⟩ := thresholdFundInv_mul_and_inv code h
  rw [graphK, hInv, thresholdFundInv, Matrix.trace_mul_comm, Matrix.trace]
  cases code with
  | nil => exact absurd h.1 (by decide)
  | cons b0 cs =>
    change (∑ i : Fin (cs.length + 1), (fundFactorR (b0 :: cs) * fundFactorU (b0 :: cs)) i i) - 1 = _
    rw [Fin.sum_univ_succ]
    have h0 : (fundFactorR (b0 :: cs) * fundFactorU (b0 :: cs)) 0 0 = 1 := by
      rw [Matrix.mul_apply]
      simp only [fundFactorR, fundFactorU, Matrix.of_apply, Fin.val_zero, ↓reduceIte, mul_one]
      exact graphStationary_sum_one (thresholdGraph (b0 :: cs)) hVNe
    rw [h0, add_sub_cancel_left]
    have hdiag : ∀ j : Fin cs.length,
        (fundFactorR (b0 :: cs) * fundFactorU (b0 :: cs)) j.succ j.succ =
          1 + kemenyStep (codeVolume (b0 :: cs) : ℚ) (1 + j.val)
            ((cs.drop j.val).count true) (prefixSumFrom 1 (cs.take j.val)) cs[j.val] := by
      intro j
      set c := b0 :: cs
      set i : Fin c.length := j.succ
      have hiNe : i.val ≠ 0 := Nat.succ_ne_zero j.val
      have hiPos : (0 : ℚ) < (i.val : ℚ) := by positivity
      have hqiPos : (0 : ℚ) < haarNorm i := by unfold haarNorm; positivity
      have hziPos : 0 < zVal c i := zVal_pos c h i
      rw [Matrix.mul_apply]
      simp only [fundFactorR, fundFactorU, Matrix.of_apply, hiNe, ↓reduceIte]
      have hRU :
          (∑ u : Fin c.length,
            graphDegQ (thresholdGraph c) u * tMode c i u / (haarNorm i * zVal c i) * tMode c i u) =
          1 - bitQ c i.val / zVal c i +
            wMode c i * (graphVolQ (thresholdGraph c) - wMode c i) /
              (graphVolQ (thresholdGraph c) * haarNorm i * zVal c i) := by
        have hpull :
            (∑ u : Fin c.length,
              graphDegQ (thresholdGraph c) u * tMode c i u / (haarNorm i * zVal c i) * tMode c i u) =
            (∑ u : Fin c.length, graphDegQ (thresholdGraph c) u * tMode c i u ^ 2) /
              (haarNorm i * zVal c i) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [hpull]
        have hsq :
            (∑ u : Fin c.length, graphDegQ (thresholdGraph c) u * tMode c i u ^ 2) =
            wMode c i + haarNorm i * graphDegQ (thresholdGraph c) i -
              wMode c i ^ 2 / graphVolQ (thresholdGraph c) := by
          have hexp : ∀ u : Fin c.length,
              graphDegQ (thresholdGraph c) u * tMode c i u ^ 2 =
                graphDegQ (thresholdGraph c) u * haarMode i u +
                (if u = i then haarNorm i * graphDegQ (thresholdGraph c) i else 0) -
                2 * muMode c i * (graphDegQ (thresholdGraph c) u * haarMode i u) +
                muMode c i ^ 2 * graphDegQ (thresholdGraph c) u := by
            intro u
            unfold tMode
            rw [sub_sq, haarMode_sq]
            by_cases hui : u = i
            · subst hui; simp; ring
            · simp [hui]; ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            Finset.sum_ite_eq', ← Finset.mul_sum]
          simp only [Finset.mem_univ, ↓reduceIte]
          change wMode c i + haarNorm i * graphDegQ (thresholdGraph c) i -
            2 * muMode c i * wMode c i + muMode c i ^ 2 * graphVolQ (thresholdGraph c) = _
          unfold muMode
          field_simp [hVNe]
          ring
        rw [hsq]
        have hdi : graphDegQ (thresholdGraph c) i = zVal c i - bitQ c i.val := by
          linarith [zVal_eq_deg_add_bit c i]
        rw [hdi]
        field_simp [hVNe, ne_of_gt hqiPos, ne_of_gt hziPos]
        ring
      change (∑ u : Fin c.length,
        graphDegQ (thresholdGraph c) u * tMode c i u / (haarNorm i * zVal c i) * tMode c i u) = _
      rw [hRU, graphVolQ_threshold_eq_codeVolume, wMode_eq_double_pref_sub, prefQ_cons_succ,
        zVal, remQ_cons_succ]
      have hival : (i.val : ℚ) = ((1 + j.val : ℕ) : ℚ) := by
        change ((j.val + 1 : ℕ) : ℚ) = _; push_cast; ring
      have hbit : GetElem?.getElem? c i.val = some cs[j.val] := by
        simp [c, i]
      have hqInv : 1 / ((1 + j.val : ℕ) : ℚ) - 1 / (((1 + j.val : ℕ) : ℚ) + 1) =
          1 / haarNorm i := by
        unfold haarNorm
        rw [hival]
        have h1 : ((1 + j.val : ℕ) : ℚ) ≠ 0 := by positivity
        have h2 : ((1 + j.val : ℕ) : ℚ) + 1 ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      have hVNe' : (codeVolume (b0 :: cs) : ℚ) ≠ 0 := by
        rwa [← graphVolQ_threshold_eq_codeVolume]
      cases hcj : cs[j.val] with
      | true =>
        have hb1 : bitQ c i.val = 1 := by
          unfold bitQ
          rw [hbit, hcj]
          rfl
        have hzEq : (i.val : ℚ) * 1 + ((cs.drop j.val).count true : ℚ) = zVal c i := by
          rw [zVal, remQ_cons_succ, hb1]
        have hzNe : (i.val : ℚ) + ((cs.drop j.val).count true : ℚ) ≠ 0 := by
          linarith [hziPos, hzEq]
        rw [hb1]
        simp only [kemenyStep, ↓reduceIte, hqInv]
        rw [← hival]
        dsimp only [c]
        field_simp [hVNe', ne_of_gt hqiPos, hzNe]
        ring
      | false =>
        have hb0 : bitQ c i.val = 0 := by
          unfold bitQ
          rw [hbit, hcj]
          rfl
        have hremNe : ((cs.drop j.val).count true : ℚ) ≠ 0 := by
          have hz := zVal_pos c h i
          rw [zVal, remQ_cons_succ, hb0, mul_zero, zero_add] at hz
          exact ne_of_gt hz
        rw [hb0]
        simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte, hqInv]
        dsimp only [c]
        field_simp [hVNe', ne_of_gt hqiPos, hremNe]
        ring
    simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [kemenyCode, List.tail_cons]
    congr 1
    simpa only [zero_add] using
      sum_prefix_drop_eq_kemenyLoop (codeVolume (b0 :: cs) : ℚ) 1 (cs.count true) 0 cs rfl

/-- Exact random-walk first-passage recurrence, uniqueness of the hitting-time
matrix, and starting-vertex-invariant Kemeny constant identity
`∑ v, pi(v) * M(u, v) = graphK (thresholdGraph code) = kemenyCode code` for
every starting vertex `u` of every valid connected threshold graph. -/
theorem thresholdGraph_firstHit_recurrence_unique_and_kemeny (code : List Bool)
    (h : ValidThresholdCode code) :
    let G := thresholdGraph code
    let P := graphTransition G
    let pi := graphStationary G
    let M := thresholdFirstHit code
    (∀ v, M v v = 0) ∧
    (∀ u v, u ≠ v → M u v = 1 + ∑ k, P u k * M k v) ∧
    (∀ v (M' : Fin code.length → ℚ),
      M' v = 0 → (∀ u, u ≠ v → M' u = 1 + ∑ k, P u k * M' k) →
      ∀ u, M' u = M u v) ∧
    (∀ u, (∑ v, pi v * M u v) = graphK G ∧ (∑ v, pi v * M u v) = kemenyCode code) := by
  dsimp only
  set G := thresholdGraph code
  set P := graphTransition G
  set W := graphLimit G
  set F := graphFundOp G
  set pi := graphStationary G
  set Z := thresholdFundInv code
  set M := thresholdFirstHit code
  have hdegPos := (thresholdGraph_connected_and_pos_deg code h).2.1
  have hVPos := (thresholdGraph_connected_and_pos_deg code h).2.2
  have hVNe : graphVolQ G ≠ 0 := ne_of_gt hVPos
  have hpiPos : ∀ v, 0 < pi v := fun v => div_pos (hdegPos v) hVPos
  have hpiNe : ∀ v, pi v ≠ 0 := fun v => ne_of_gt (hpiPos v)
  obtain ⟨_, hFZ, hZF, hInv⟩ := thresholdFundInv_mul_and_inv code h
  have hWP : W * P = W := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [W, P, graphLimit, graphTransition, Matrix.of_apply]
    have hterm : ∀ k : Fin code.length,
        graphStationary G k * (graphAdjQ G k v / graphDegQ G k) =
          graphAdjQ G v k / graphVolQ G := by
      intro k
      have hdkNe : graphDegQ G k ≠ 0 := ne_of_gt (hdegPos k)
      have hsym : graphAdjQ G k v = graphAdjQ G v k := by
        unfold graphAdjQ; simp only [Matrix.of_apply]
        by_cases hadj : G.Adj k v
        · simp [hadj, hadj.symm]
        · have hnot : ¬ G.Adj v k := fun h => hadj h.symm
          simp [hadj, hnot]
      rw [hsym]
      unfold graphStationary
      field_simp [hdkNe, hVNe]
    simp_rw [hterm, ← Finset.sum_div, ← graphDegQ_eq_sum_adj]
    rfl
  have hWW : W * W = W := by
    ext u v
    rw [Matrix.mul_apply]
    simp only [W, graphLimit, Matrix.of_apply, ← Finset.sum_mul,
      graphStationary_sum_one G hVNe, one_mul]
  have hFdef : F = 1 - P + W := rfl
  have hWZ : W * Z = W := by
    have hWF : W * F = W := by
      rw [hFdef, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hWP, hWW, sub_self, zero_add]
    calc W * Z = (W * F) * Z := by rw [hWF]
      _ = W * (F * Z) := by rw [Matrix.mul_assoc]
      _ = W * 1 := by rw [hFZ]
      _ = W := Matrix.mul_one W
  have hPZ_eq : (1 - P) * Z = 1 - W := by
    have h1 : (1 - P) * Z + W * Z = 1 := by
      rw [← Matrix.add_mul, ← hFdef]
      exact hFZ
    rw [hWZ] at h1
    exact eq_sub_of_add_eq h1
  have hF1 : F *ᵥ (fun _ => (1 : ℚ)) = fun _ => 1 := by
    funext u
    simp only [Matrix.mulVec, dotProduct, F, graphFundOp, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [graphTransition_row_sum_one G u (ne_of_gt (hdegPos u))]
    have hW1 : (∑ x : Fin code.length, graphLimit G u x) = 1 :=
      graphStationary_sum_one G hVNe
    rw [hW1]
    ring
  have hZ1 : Z *ᵥ (fun _ => (1 : ℚ)) = fun _ => 1 := by
    calc Z *ᵥ (fun _ => (1 : ℚ)) = Z *ᵥ (F *ᵥ (fun _ => (1 : ℚ))) := by rw [hF1]
      _ = (Z * F) *ᵥ (fun _ => (1 : ℚ)) := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin code.length) (Fin code.length) ℚ) *ᵥ (fun _ => (1 : ℚ)) := by rw [hZF]
      _ = fun _ => 1 := Matrix.one_mulVec _
  have hMdiag : ∀ v, M v v = 0 := fun v => by simp [M, thresholdFirstHit]
  have hMrec : ∀ u v, u ≠ v → M u v = 1 + ∑ k, P u k * M k v := by
    intro u v huv
    have hPZuv : Z u v - (P * Z) u v = -pi v := by
      have hentry := congrFun (congrFun hPZ_eq u) v
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.one_apply,
        huv, ↓reduceIte, W, graphLimit, Matrix.of_apply, zero_sub] at hentry
      exact hentry
    have hMdef : ∀ a b, M a b = (Z b b - Z a b) / pi b := fun _ _ => rfl
    have hsumM : (∑ k, P u k * M k v) = (Z v v - (P * Z) u v) / pi v := by
      have hterm : ∀ k, P u k * M k v = (P u k * Z v v - P u k * Z k v) / pi v := by
        intro k; rw [hMdef]; ring
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
        graphTransition_row_sum_one G u (ne_of_gt (hdegPos u)), one_mul]
      rfl
    rw [hsumM, hMdef]
    field_simp [hpiNe v]
    linarith
  have hUnique : ∀ v (M' : Fin code.length → ℚ),
      M' v = 0 → (∀ u, u ≠ v → M' u = 1 + ∑ k, P u k * M' k) → ∀ u, M' u = M u v := by
    intro v M' hM'v hM'rec
    let f : Fin code.length → ℚ := fun u => M' u - M u v
    have hfv : f v = 0 := by simp [f, hM'v, hMdiag v]
    have h1P_apply : ∀ u, ((1 - P) *ᵥ f) u = f u - ∑ k, P u k * f k := by
      intro u
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      rfl
    have hdiffNe : ∀ u, u ≠ v → ((1 - P) *ᵥ f) u = 0 := by
      intro u huv
      rw [h1P_apply]
      have h1 := hM'rec u huv
      have h2 := hMrec u v huv
      have hsub : (∑ k, P u k * f k) = (∑ k, P u k * M' k) - (∑ k, P u k * M k v) := by
        simp only [f, mul_sub, Finset.sum_sub_distrib]
      rw [hsub]
      dsimp only [f]
      linarith
    have hpiSum0 : (∑ u, pi u * ((1 - P) *ᵥ f) u) = 0 := by
      have hrow : (∑ u, pi u * ((1 - P) *ᵥ f) u) =
          ∑ k, (pi k - ∑ u, pi u * P u k) * f k := by
        simp_rw [h1P_apply, mul_sub, Finset.sum_sub_distrib]
        have hswap : (∑ u, pi u * ∑ k, P u k * f k) = ∑ k, (∑ u, pi u * P u k) * f k := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ => by ring
        rw [hswap]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hrow]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hstat : (∑ u, pi u * P u k) = pi k := by
        have hEntry := congrFun (congrFun hWP v) k
        simpa only [W, graphLimit, Matrix.mul_apply, Matrix.of_apply] using hEntry
      rw [hstat, sub_self, zero_mul]
    have hpiAtV : (∑ u, pi u * ((1 - P) *ᵥ f) u) = pi v * ((1 - P) *ᵥ f) v := by
      rw [Finset.sum_eq_single v]
      · intro u _ huv; rw [hdiffNe u huv, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    have hdiffV : ((1 - P) *ᵥ f) v = 0 := by
      have hmul0 : pi v * ((1 - P) *ᵥ f) v = 0 := hpiAtV.symm.trans hpiSum0
      exact (mul_eq_zero.mp hmul0).resolve_left (hpiNe v)
    have hdiffAll : (1 - P) *ᵥ f = 0 := by
      funext u
      by_cases huv : u = v
      · subst huv; exact hdiffV
      · exact hdiffNe u huv
    set cConst : ℚ := ∑ k, pi k * f k
    have hFf : F *ᵥ f = cConst • (fun _ => (1 : ℚ)) := by
      funext u
      have h1 : (F *ᵥ f) u = ((1 - P) *ᵥ f) u + (W *ᵥ f) u := by
        rw [hFdef, Matrix.add_mulVec, Pi.add_apply]
      rw [h1, hdiffAll, Pi.zero_apply, zero_add]
      change (∑ k, pi k * f k) = cConst * 1
      ring
    have hfConst : f = cConst • (fun _ => (1 : ℚ)) := by
      calc f = (1 : Matrix (Fin code.length) (Fin code.length) ℚ) *ᵥ f := (Matrix.one_mulVec f).symm
        _ = (Z * F) *ᵥ f := by rw [hZF]
        _ = Z *ᵥ (F *ᵥ f) := by rw [Matrix.mulVec_mulVec]
        _ = Z *ᵥ (cConst • (fun _ => (1 : ℚ))) := by rw [hFf]
        _ = cConst • (Z *ᵥ (fun _ => (1 : ℚ))) := by rw [Matrix.mulVec_smul]
        _ = cConst • (fun _ => (1 : ℚ)) := by rw [hZ1]
    have hc0 : cConst = 0 := by
      have hv := congrFun hfConst v
      simp only [hfv, Pi.smul_apply, smul_eq_mul, mul_one] at hv
      exact hv.symm
    intro u
    have hu := congrFun hfConst u
    simp only [hc0, zero_smul, Pi.zero_apply] at hu
    exact sub_eq_zero.mp hu
  have hKemeny : ∀ u, (∑ v, pi v * M u v) = graphK G ∧ (∑ v, pi v * M u v) = kemenyCode code := by
    intro u
    have hsum : (∑ v, pi v * M u v) = Matrix.trace Z - 1 := by
      have hterm : ∀ v, pi v * M u v = Z v v - Z u v := fun v => by
        unfold M thresholdFirstHit
        exact mul_div_cancel₀ _ (hpiNe v)
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hrow1 : (∑ v, Z u v) = 1 := by
        have hu := congrFun hZ1 u
        simpa only [Matrix.mulVec, dotProduct, mul_one] using hu
      rw [hrow1]
      rfl
    have hEqG : (∑ v, pi v * M u v) = graphK G := by
      rw [hsum, graphK, hInv]
    exact ⟨hEqG, hEqG.trans (graphK_thresholdGraph_eq_kemenyCode code h)⟩
  exact ⟨hMdiag, hMrec, hUnique, hKemeny⟩

private theorem getLast?_replicate_succ (k : ℕ) (b : Bool) :
    (List.replicate (k + 1) b).getLast? = some b := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.getLast?_cons]
    simp [ih]

private theorem getLast?_append_singleton (xs : List Bool) (b : Bool) :
    (xs ++ [b]).getLast? = some b := by
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

/-- Helper certifying `ValidThresholdCode` for `twoRunCode p q` (`p >= 1, q >= 1`). -/
private theorem valid_twoRunCode (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ValidThresholdCode (twoRunCode p q) := by
  refine ⟨?_, ?_⟩
  · simp [twoRunCode]; omega
  · obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
    have hne : List.replicate (1 + q') true ≠ [] := by simp
    rw [twoRunCode, List.getLast?_append_of_ne_nil _ hne, Nat.add_comm 1 q']
    exact getLast?_replicate_succ q' true

/-- Helper certifying `ValidThresholdCode` for `fourRunCode p q s t` (`p >= 1, t >= 1`). -/
private theorem valid_fourRunCode (p q s t : ℕ) (hp : 1 ≤ p) (ht : 1 ≤ t) :
    ValidThresholdCode (fourRunCode p q s t) := by
  refine ⟨?_, ?_⟩
  · simp [fourRunCode]; omega
  · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le ht
    have hne : List.replicate (1 + t') true ≠ [] := by simp
    rw [fourRunCode, List.getLast?_append_of_ne_nil _ hne, Nat.add_comm 1 t']
    exact getLast?_replicate_succ t' true

/-- Helper certifying `ValidThresholdCode` for `pineappleCode n r`. -/
private theorem valid_pineappleCode (n r : ℕ) :
    ValidThresholdCode (pineappleCode n r) := by
  refine ⟨?_, ?_⟩
  · simp [pineappleCode]; omega
  · rw [pineappleCode]
    exact getLast?_append_singleton _ true

/-- **Graph-Level Transport of 2-Run/4-Run Elimination via Theorem 3.8:** Every
non-star 2-run threshold graph and every non-pineapple 4-run threshold graph
is strictly dominated in actual random-walk Kemeny's constant `graphK` by a
same-order pineapple graph `thresholdGraph (pineappleCode n r)`. -/
theorem all_two_run_and_four_run_threshold_graphs_strictly_dominated_in_graphK :
    (∀ p q, 1 ≤ p → 2 ≤ q →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q ∧
        graphK (thresholdGraph (twoRunCode p q)) <
          graphK (thresholdGraph (pineappleCode (p + q) r))) ∧
    (∀ p q s t, 1 ≤ p → 1 ≤ q → 1 ≤ s → 1 ≤ t → ¬ (p = 1 ∧ t = 1) →
      ∃ r, 1 ≤ r ∧ r + 1 < p + q + s + t ∧
        graphK (thresholdGraph (fourRunCode p q s t)) <
          graphK (thresholdGraph (pineappleCode (p + q + s + t) r))) := by
  obtain ⟨h2, h4⟩ := all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple
  refine ⟨?_, ?_⟩
  · intro p q hp hq
    obtain ⟨r, hr1, hrLt, hlt⟩ := h2 p q hp hq
    refine ⟨r, hr1, hrLt, ?_⟩
    rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_twoRunCode p q hp (by omega)),
      graphK_thresholdGraph_eq_kemenyCode _ (valid_pineappleCode (p + q) r)]
    exact hlt
  · intro p q s t hp hq hs ht hnot
    obtain ⟨r, hr1, hrLt, hlt⟩ := h4 p q s t hp hq hs ht hnot
    refine ⟨r, hr1, hrLt, ?_⟩
    rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_fourRunCode p q s t hp ht),
      graphK_thresholdGraph_eq_kemenyCode _ (valid_pineappleCode (p + q + s + t) r)]
    exact hlt

/-! ## Part II. Universal all-orders, all-run-counts leading-`00` elimination -/

/-- Prefix-independent linear suffix functional `B_suf(idx, rem, rest)` in the
exact decomposition `kemenyLoop V idx rem pref rest = B_suf - Q_suf / V`. -/
def kemenySuffixLin (idx rem : ℕ) : List Bool → ℚ
  | [] => 0
  | b :: rest =>
    let S : ℚ := (codeVolumeFrom idx (b :: rest) : ℚ)
    (if b then
      let U : ℚ := S + (idx : ℚ) * ((idx : ℚ) - 1)
      let z : ℚ := (idx : ℚ) + (rem : ℚ)
      U / z * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1)) - 1 / z
    else
      S / (rem : ℚ) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1))) +
    kemenySuffixLin (idx + 1) (if b then rem - 1 else rem) rest

/-- Prefix-independent quadratic suffix scalar `Q_suf(idx, rem, rest)` in the
exact decomposition `kemenyLoop V idx rem pref rest = B_suf - Q_suf / V`. -/
def kemenySuffixQ (idx rem : ℕ) : List Bool → ℚ
  | [] => 0
  | b :: rest =>
    let S : ℚ := (codeVolumeFrom idx (b :: rest) : ℚ)
    (if b then
      let U : ℚ := S + (idx : ℚ) * ((idx : ℚ) - 1)
      let z : ℚ := (idx : ℚ) + (rem : ℚ)
      U ^ 2 / z * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1))
    else
      S ^ 2 / (rem : ℚ) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1))) +
    kemenySuffixQ (idx + 1) (if b then rem - 1 else rem) rest

private theorem frac_sub_sq_split (V U z : ℚ) (hV : V ≠ 0) :
    ((V - U) * U) / (V * z) = U / z - U ^ 2 / z / V := by
  by_cases hz : z = 0
  · simp [hz]
  · field_simp [hV, hz]

/-- Exact prefix-suffix separation of `kemenyLoop`: whenever
`V = 2 * pref + codeVolumeFrom idx rest` is nonzero, the suffix contribution
depends on the prefix and total volume `V` strictly through `B_suf - Q_suf / V`,
where both `B_suf = kemenySuffixLin idx rem rest` and
`Q_suf = kemenySuffixQ idx rem rest` are completely independent of `pref` and `V`. -/
theorem kemenyLoop_eq_suffixLin_sub_suffixQ_div (V : ℚ) (idx rem pref : ℕ) (rest : List Bool)
    (hV : V = ((2 * pref + codeVolumeFrom idx rest : ℕ) : ℚ)) (hVne : V ≠ 0) :
    kemenyLoop V idx rem pref rest =
      kemenySuffixLin idx rem rest - kemenySuffixQ idx rem rest / V := by
  induction rest generalizing idx rem pref with
  | nil => simp [kemenyLoop, kemenySuffixLin, kemenySuffixQ]
  | cons b tail ih =>
    cases b with
    | false =>
      have hvol : codeVolumeFrom idx (false :: tail) = codeVolumeFrom (idx + 1) tail := by
        simp [codeVolumeFrom]
      have hV' : V = ((2 * pref + codeVolumeFrom (idx + 1) tail : ℕ) : ℚ) := by
        rwa [← hvol]
      rw [kemenyLoop, ite_eq_right (by decide), ih (idx + 1) rem pref hV']
      rw [kemenySuffixLin, kemenySuffixQ]
      simp only [Bool.false_eq_true, ↓reduceIte, kemenyStep]
      set S : ℚ := (codeVolumeFrom idx (false :: tail) : ℚ)
      have h2p : (2 * (pref : ℚ)) = V - S := by
        have hcast : V = 2 * (pref : ℚ) + S := by
          rw [hV]; dsimp only [S]; push_cast; ring
        linarith
      rw [h2p, sub_sub_cancel, frac_sub_sq_split V S (rem : ℚ) hVne]
      ring
    | true =>
      have hvol : codeVolumeFrom idx (true :: tail) = 2 * idx + codeVolumeFrom (idx + 1) tail := by
        simp [codeVolumeFrom]
      have hV' : V = ((2 * (pref + idx) + codeVolumeFrom (idx + 1) tail : ℕ) : ℚ) := by
        have hnat : 2 * (pref + idx) + codeVolumeFrom (idx + 1) tail =
            2 * pref + codeVolumeFrom idx (true :: tail) := by
          rw [hvol]; ring
        rw [hnat]
        exact hV
      rw [kemenyLoop, ite_eq_left rfl, ih (idx + 1) (rem - 1) (pref + idx) hV']
      rw [kemenySuffixLin, kemenySuffixQ]
      simp only [↓reduceIte, kemenyStep]
      set S : ℚ := (codeVolumeFrom idx (true :: tail) : ℚ)
      set U : ℚ := S + (idx : ℚ) * ((idx : ℚ) - 1)
      have hw : 2 * (pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1) = V - U := by
        have hcast : V = 2 * (pref : ℚ) + S := by
          rw [hV]; dsimp only [S]; push_cast; ring
        dsimp only [U]
        linarith
      rw [hw, sub_sub_cancel, frac_sub_sq_split V U ((idx : ℚ) + (rem : ℚ)) hVne]
      ring

private theorem codeVolumeFrom_ge_min (idx : ℕ) (rest : List Bool) :
    let m := rest.count true
    2 * m * idx + m * (m - 1) ≤ codeVolumeFrom idx rest := by
  induction rest generalizing idx with
  | nil => simp [codeVolumeFrom]
  | cons b tail ih =>
    dsimp only
    cases b with
    | false =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero,
        codeVolumeFrom, zero_add]
      have hstep : 2 * tail.count true * idx ≤ 2 * tail.count true * (idx + 1) := by
        have : idx ≤ idx + 1 := Nat.le_succ idx
        exact Nat.mul_le_mul_left _ this
      omega
    | true =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, codeVolumeFrom, Nat.add_sub_cancel]
      set k := tail.count true
      have hident : 2 * (k + 1) * idx + (k + 1) * k =
          2 * idx + (2 * k * (idx + 1) + k * (k - 1)) + (if k = 0 then 0 else 0) := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, add_zero]; ring
      simp only [ite_self, add_zero] at hident
      omega

/-- Leading-`00` creation code `0^p 1 rest` with first `true` bit at index `p`. -/
def leadingZeroZeroCode (p : ℕ) (rest : List Bool) : List Bool :=
  List.replicate p false ++ (true :: rest)

/-- Window `(1, 0)` edit at indices `(p - 1, p)`: `0^(p - 1) 1 0 rest`. -/
def leadingZeroZeroEdit10 (p : ℕ) (rest : List Bool) : List Bool :=
  List.replicate (p - 1) false ++ (true :: false :: rest)

/-- Window `(1, 1)` edit at indices `(p - 1, p)`: `0^(p - 1) 1 1 rest`. -/
def leadingZeroZeroEdit11 (p : ℕ) (rest : List Bool) : List Bool :=
  List.replicate (p - 1) false ++ (true :: true :: rest)

private theorem leadingZeroZero_volumes (p : ℕ) (hp : 2 ≤ p) (rest : List Bool) :
    codeVolume (leadingZeroZeroCode p rest) = 2 * p + codeVolumeFrom (p + 1) rest ∧
    codeVolume (leadingZeroZeroEdit10 p rest) = 2 * (p - 1) + codeVolumeFrom (p + 1) rest ∧
    codeVolume (leadingZeroZeroEdit11 p rest) = 2 * (p - 1) + 2 * p + codeVolumeFrom (p + 1) rest := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h1 : 2 + k - 1 = k + 1 := by omega
  have ht0 : (leadingZeroZeroCode (2 + k) rest).tail =
      List.replicate (k + 1) false ++ (true :: rest) := by
    simp [leadingZeroZeroCode, Nat.add_comm 2 k, List.replicate_succ]
  have ht10 : (leadingZeroZeroEdit10 (2 + k) rest).tail =
      List.replicate k false ++ (true :: false :: rest) := by
    simp [leadingZeroZeroEdit10, h1, List.replicate_succ]
  have ht11 : (leadingZeroZeroEdit11 (2 + k) rest).tail =
      List.replicate k false ++ (true :: true :: rest) := by
    simp [leadingZeroZeroEdit11, h1, List.replicate_succ]
  refine ⟨?_, ?_, ?_⟩
  · rw [codeVolume, ht0, codeVolumeFrom_replicate_false]
    have hidx : 1 + (k + 1) = 2 + k := by omega
    rw [hidx]
    simp [codeVolumeFrom]
  · rw [codeVolume, ht10, codeVolumeFrom_replicate_false]
    have hidx2 : 1 + k + 1 + 1 = 2 + k + 1 := by omega
    have hidx1 : 1 + k = 2 + k - 1 := by omega
    rw [codeVolumeFrom, ite_eq_left rfl, codeVolumeFrom, ite_eq_right (by decide), zero_add,
      hidx2, hidx1]
  · rw [codeVolume, ht11, codeVolumeFrom_replicate_false]
    have hidx3 : 1 + k + 1 + 1 = 2 + k + 1 := by omega
    have hidx2 : 1 + k + 1 = 2 + k := by omega
    have hidx1 : 1 + k = 2 + k - 1 := by omega
    rw [codeVolumeFrom, ite_eq_left rfl, codeVolumeFrom, ite_eq_left rfl, hidx3, hidx2, hidx1]
    ring

/-- **Exact Suffix-`Q` Invariance Across Leading-`00` Edits `(c, c10, c11)`:**
Editing `(c[p - 1], c[p]) = (0, 1)` to `(1, 0)` or `(1, 1)` preserves the exact
same suffix linear term `B_suf` and suffix quadratic scalar `Q_suf` for arbitrary
suffix `rest` of any length and any run count. -/
theorem leading_zero_zero_suffixQ_invariance (p : ℕ) (hp : 2 ≤ p) (rest : List Bool)
    (hrest : 1 ≤ rest.count true) :
    let c := leadingZeroZeroCode p rest
    let c10 := leadingZeroZeroEdit10 p rest
    let c11 := leadingZeroZeroEdit11 p rest
    let V0 : ℚ := (codeVolume c : ℚ)
    let R := rest.count true + 1
    let B := kemenySuffixLin (p + 1) (rest.count true) rest
    let Q := kemenySuffixQ (p + 1) (rest.count true) rest
    (codeVolume c10 : ℚ) = V0 - 2 ∧
    (codeVolume c11 : ℚ) = V0 + 2 * ((p : ℚ) - 1) ∧
    2 * p + (R - 1) * (2 * p + R) ≤ codeVolume c ∧
    kemenyCode c = ((p + rest.length : ℕ) : ℚ) + kemenyStep V0 p R 0 true + B - Q / V0 ∧
    kemenyCode c10 = ((p + rest.length : ℕ) : ℚ) +
        kemenyStep (V0 - 2) (p - 1) R 0 true + kemenyStep (V0 - 2) p (R - 1) (p - 1) false +
        B - Q / (V0 - 2) ∧
    kemenyCode c11 = ((p + rest.length : ℕ) : ℚ) +
        kemenyStep (V0 + 2 * ((p : ℚ) - 1)) (p - 1) (R + 1) 0 true +
        kemenyStep (V0 + 2 * ((p : ℚ) - 1)) p R (p - 1) true +
        B - Q / (V0 + 2 * ((p : ℚ) - 1)) := by
  dsimp only
  obtain ⟨hv0, hv10, hv11⟩ := leadingZeroZero_volumes p hp rest
  set m := rest.count true
  have hminRest := codeVolumeFrom_ge_min (p + 1) rest
  dsimp only at hminRest
  have hminVol : 2 * p + m * (2 * p + (m + 1)) ≤ codeVolume (leadingZeroZeroCode p rest) := by
    rw [hv0]
    have hrew : m * (2 * p + (m + 1)) = 2 * m * (p + 1) + m * (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hrew]
    dsimp only [m]
    omega
  have hV0ge : 10 ≤ codeVolume (leadingZeroZeroCode p rest) := by
    have : 1 * (2 * 2 + 2) ≤ m * (2 * p + (m + 1)) := by
      exact Nat.mul_le_mul hrest (by omega)
    omega
  have hV10N : codeVolume (leadingZeroZeroEdit10 p rest) + 2 = codeVolume (leadingZeroZeroCode p rest) := by
    omega
  have hV10Q : (codeVolume (leadingZeroZeroEdit10 p rest) : ℚ) =
      (codeVolume (leadingZeroZeroCode p rest) : ℚ) - 2 := by
    have hcast : (codeVolume (leadingZeroZeroEdit10 p rest) : ℚ) + 2 =
        (codeVolume (leadingZeroZeroCode p rest) : ℚ) := by exact_mod_cast hV10N
    linarith
  have hV11N : codeVolume (leadingZeroZeroEdit11 p rest) =
      codeVolume (leadingZeroZeroCode p rest) + 2 * (p - 1) := by omega
  have hV11Q : (codeVolume (leadingZeroZeroEdit11 p rest) : ℚ) =
      (codeVolume (leadingZeroZeroCode p rest) : ℚ) + 2 * ((p : ℚ) - 1) := by
    rw [hV11N, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  have hV0ne : (codeVolume (leadingZeroZeroCode p rest) : ℚ) ≠ 0 := by
    have : (10 : ℚ) ≤ (codeVolume (leadingZeroZeroCode p rest) : ℚ) := by exact_mod_cast hV0ge
    linarith
  have hV10ne : (codeVolume (leadingZeroZeroCode p rest) : ℚ) - 2 ≠ 0 := by
    have : (10 : ℚ) ≤ (codeVolume (leadingZeroZeroCode p rest) : ℚ) := by exact_mod_cast hV0ge
    linarith
  have hV11ne : (codeVolume (leadingZeroZeroCode p rest) : ℚ) + 2 * ((p : ℚ) - 1) ≠ 0 := by
    have : (10 : ℚ) ≤ (codeVolume (leadingZeroZeroCode p rest) : ℚ) := by exact_mod_cast hV0ge
    have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hsub1 : 2 + k - 1 = k + 1 := by omega
  have ht0 : (leadingZeroZeroCode (2 + k) rest).tail =
      List.replicate (k + 1) false ++ (true :: rest) := by
    simp [leadingZeroZeroCode, Nat.add_comm 2 k, List.replicate_succ]
  have ht10 : (leadingZeroZeroEdit10 (2 + k) rest).tail =
      List.replicate k false ++ (true :: false :: rest) := by
    simp [leadingZeroZeroEdit10, hsub1, List.replicate_succ]
  have ht11 : (leadingZeroZeroEdit11 (2 + k) rest).tail =
      List.replicate k false ++ (true :: true :: rest) := by
    simp [leadingZeroZeroEdit11, hsub1, List.replicate_succ]
  have hlen0 : (leadingZeroZeroCode (2 + k) rest).tail.length = 2 + k + rest.length := by
    rw [ht0]; simp; omega
  have hlen10 : (leadingZeroZeroEdit10 (2 + k) rest).tail.length = 2 + k + rest.length := by
    rw [ht10]; simp; omega
  have hlen11 : (leadingZeroZeroEdit11 (2 + k) rest).tail.length = 2 + k + rest.length := by
    rw [ht11]; simp; omega
  have hcnt0 : (leadingZeroZeroCode (2 + k) rest).tail.count true = m + 1 := by
    rw [ht0]; simp [m, List.count_replicate]
  have hcnt10 : (leadingZeroZeroEdit10 (2 + k) rest).tail.count true = m + 1 := by
    rw [ht10]; simp [m, List.count_replicate]
  have hcnt11 : (leadingZeroZeroEdit11 (2 + k) rest).tail.count true = m + 2 := by
    rw [ht11]; simp [m, List.count_replicate]
  refine ⟨hV10Q, hV11Q, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hminVol
  · -- Expand kemenyCode c
    rw [kemenyCode, hlen0, hcnt0, ht0, kemenyLoop_replicate_false]
    have hidx : 1 + (k + 1) = 2 + k := by omega
    rw [hidx, kemenyLoop, ite_eq_left rfl]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel]
    have hVsplit : (codeVolume (leadingZeroZeroCode (2 + k) rest) : ℚ) =
        ((2 * (2 + k) + codeVolumeFrom (2 + k + 1) rest : ℕ) : ℚ) := by
      rw [hv0]
    rw [kemenyLoop_eq_suffixLin_sub_suffixQ_div _ (2 + k + 1) m (2 + k) rest hVsplit hV0ne]
    ring
  · -- Expand kemenyCode c10
    rw [kemenyCode, hlen10, hcnt10, hV10Q, ht10, kemenyLoop_replicate_false]
    have hidx1 : 1 + k = 2 + k - 1 := by omega
    have hidx2 : 1 + k + 1 = 2 + k := by omega
    rw [hidx1, kemenyLoop, ite_eq_left rfl]
    have hstep1 : 2 + k - 1 + 1 = 2 + k := by omega
    rw [hstep1, kemenyLoop, ite_eq_right (by decide)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel]
    have hVsplit : (codeVolume (leadingZeroZeroCode (2 + k) rest) : ℚ) - 2 =
        ((2 * (2 + k - 1) + codeVolumeFrom (2 + k + 1) rest : ℕ) : ℚ) := by
      rw [← hV10Q, hv10]
    rw [kemenyLoop_eq_suffixLin_sub_suffixQ_div _ (2 + k + 1) m (2 + k - 1) rest hVsplit hV10ne]
    ring
  · -- Expand kemenyCode c11
    rw [kemenyCode, hlen11, hcnt11, hV11Q, ht11, kemenyLoop_replicate_false]
    have hidx1 : 1 + k = 2 + k - 1 := by omega
    rw [hidx1, kemenyLoop, ite_eq_left rfl]
    have hstep1 : 2 + k - 1 + 1 = 2 + k := by omega
    have hcntStep : m + 2 - 1 = m + 1 := by omega
    rw [hstep1, hcntStep, kemenyLoop, ite_eq_left rfl]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel]
    have hVsplit : (codeVolume (leadingZeroZeroCode (2 + k) rest) : ℚ) + 2 * (((2 + k : ℕ) : ℚ) - 1) =
        ((2 * (2 + k - 1 + (2 + k)) + codeVolumeFrom (2 + k + 1) rest : ℕ) : ℚ) := by
      rw [← hV11Q, hv11]
      congr 1
      ring
    rw [kemenyLoop_eq_suffixLin_sub_suffixQ_div _ (2 + k + 1) m (2 + k - 1 + (2 + k)) rest
      hVsplit hV11ne]
    have hRadd : m + 2 = m + 1 + 1 := by omega
    rw [hRadd]
    ring

/-- **Exact `Q`-Cancelling Positive Linear Combination and 9-Term Positive
Inner-Factor Certificate (All Orders, All Run Counts):** For EVERY `p >= 2` and
EVERY suffix `rest` containing at least one `true` bit (any length, any run
count), the positive linear combination
`((p - 1) / (V0 + 2 * (p - 1))) * (K(c10) - K(c)) + (1 / (V0 - 2)) * (K(c11) - K(c))`
cancels `Q` identically and equals an exact closed rational function whose
numerator factors into the positive outer factor `p - 1` times an inner
polynomial that expands in `(P = p - 2, r = R - 2, dV >= 0)` into 9 terms
(constant term `4` plus eight nonnegative terms, hence `>= 4 > 0`), proving
`K(c) < K(c10) ∨ K(c) < K(c11)`. -/
theorem leading_zero_zero_Q_cancelling_combo_pos (p : ℕ) (hp : 2 ≤ p) (rest : List Bool)
    (hrest : 1 ≤ rest.count true) :
    let c := leadingZeroZeroCode p rest
    let c10 := leadingZeroZeroEdit10 p rest
    let c11 := leadingZeroZeroEdit11 p rest
    let V0 : ℚ := (codeVolume c : ℚ)
    let R : ℚ := ((rest.count true + 1 : ℕ) : ℚ)
    (((p : ℚ) - 1) / (V0 + 2 * ((p : ℚ) - 1))) * (kemenyCode c10 - kemenyCode c) +
      (1 / (V0 - 2)) * (kemenyCode c11 - kemenyCode c) =
      (((p : ℚ) - 1) *
        (2 * ((p : ℚ) - 1) * V0 + R * (8 - 5 * (p : ℚ)) + R ^ 2 * ((p : ℚ) - 4) -
          4 * ((p : ℚ) - 1) ^ 2)) /
        ((V0 - 2) * (V0 + 2 * ((p : ℚ) - 1)) * (R - 1) * ((p : ℚ) + R - 1) * ((p : ℚ) + R)) ∧
    0 < (((p : ℚ) - 1) / (V0 + 2 * ((p : ℚ) - 1))) * (kemenyCode c10 - kemenyCode c) +
      (1 / (V0 - 2)) * (kemenyCode c11 - kemenyCode c) ∧
    (kemenyCode c < kemenyCode c10 ∨ kemenyCode c < kemenyCode c11) := by
  dsimp only
  obtain ⟨_, _, hminVol, hc, hc10, hc11⟩ := leading_zero_zero_suffixQ_invariance p hp rest hrest
  set c := leadingZeroZeroCode p rest
  set c10 := leadingZeroZeroEdit10 p rest
  set c11 := leadingZeroZeroEdit11 p rest
  set V0 : ℚ := (codeVolume c : ℚ)
  set pQ : ℚ := (p : ℚ)
  set RQ : ℚ := ((rest.count true + 1 : ℕ) : ℚ)
  have hp2 : (2 : ℚ) ≤ pQ := by dsimp only [pQ]; exact_mod_cast hp
  have hR2 : (2 : ℚ) ≤ RQ := by
    dsimp only [RQ]
    have : 2 ≤ rest.count true + 1 := by omega
    exact_mod_cast this
  have hminQ : 2 * pQ + (RQ - 1) * (2 * pQ + RQ) ≤ V0 := by
    have hcast : ((2 * p + rest.count true * (2 * p + (rest.count true + 1)) : ℕ) : ℚ) ≤ V0 := by
      dsimp only [V0]
      simp only [Nat.add_sub_cancel] at hminVol
      exact_mod_cast hminVol
    have heq : ((2 * p + rest.count true * (2 * p + (rest.count true + 1)) : ℕ) : ℚ) =
        2 * pQ + (RQ - 1) * (2 * pQ + RQ) := by
      dsimp only [pQ, RQ]
      push_cast
      ring
    linarith
  have hV0ge10 : (10 : ℚ) ≤ V0 := by nlinarith
  have hpm1Pos : 0 < pQ - 1 := by linarith
  have hpPos : 0 < pQ := by linarith
  have hpp1Pos : 0 < pQ + 1 := by linarith
  have hRm1Pos : 0 < RQ - 1 := by linarith
  have hpRm1Pos : 0 < pQ + RQ - 1 := by linarith
  have hpRPos : 0 < pQ + RQ := by linarith
  have hV0Pos : 0 < V0 := by linarith
  have hV10Pos : 0 < V0 - 2 := by linarith
  have hV11Pos : 0 < V0 + 2 * (pQ - 1) := by linarith
  have hcastPm1 : ((p - 1 : ℕ) : ℚ) = pQ - 1 := Nat.cast_sub (by omega)
  have hcastRm1 : ((rest.count true + 1 - 1 : ℕ) : ℚ) = RQ - 1 := by
    simp only [Nat.add_sub_cancel, RQ]; push_cast; ring
  have hcastRp1 : ((rest.count true + 1 + 1 : ℕ) : ℚ) = RQ + 1 := by
    dsimp only [RQ]; push_cast; ring
  have hEq : ((pQ - 1) / (V0 + 2 * (pQ - 1))) * (kemenyCode c10 - kemenyCode c) +
      (1 / (V0 - 2)) * (kemenyCode c11 - kemenyCode c) =
      ((pQ - 1) * (2 * (pQ - 1) * V0 + RQ * (8 - 5 * pQ) + RQ ^ 2 * (pQ - 4) - 4 * (pQ - 1) ^ 2)) /
        ((V0 - 2) * (V0 + 2 * (pQ - 1)) * (RQ - 1) * (pQ + RQ - 1) * (pQ + RQ)) := by
    rw [hc, hc10, hc11]
    simp only [kemenyStep, ↓reduceIte, Bool.false_eq_true, hcastPm1, hcastRm1, hcastRp1]
    field_simp [ne_of_gt hpm1Pos, ne_of_gt hpPos, ne_of_gt hpp1Pos, ne_of_gt hRm1Pos,
      ne_of_gt hpRm1Pos, ne_of_gt hpRPos, ne_of_gt hV0Pos, ne_of_gt hV10Pos, ne_of_gt hV11Pos]
    ring
  have hNumPos : 0 < 2 * (pQ - 1) * V0 + RQ * (8 - 5 * pQ) + RQ ^ 2 * (pQ - 4) - 4 * (pQ - 1) ^ 2 := by
    set P : ℚ := pQ - 2
    set r : ℚ := RQ - 2
    set dV : ℚ := V0 - (2 * pQ + (RQ - 1) * (2 * pQ + RQ))
    have hP : 0 ≤ P := by dsimp only [P]; linarith
    have hr : 0 ≤ r := by dsimp only [r]; linarith
    have hdV : 0 ≤ dV := by dsimp only [dV]; linarith
    have h9 : 2 * (pQ - 1) * V0 + RQ * (8 - 5 * pQ) + RQ ^ 2 * (pQ - 4) - 4 * (pQ - 1) ^ 2 =
        4 + 14 * P + 4 * P ^ 2 + 4 * r + 17 * P * r + 4 * P ^ 2 * r + 3 * P * r ^ 2 +
          2 * dV + 2 * P * dV := by
      dsimp only [P, r, dV]
      ring
    rw [h9]
    positivity
  have hComboPos : 0 < ((pQ - 1) / (V0 + 2 * (pQ - 1))) * (kemenyCode c10 - kemenyCode c) +
      (1 / (V0 - 2)) * (kemenyCode c11 - kemenyCode c) := by
    rw [hEq]
    positivity
  have hDisj : kemenyCode c < kemenyCode c10 ∨ kemenyCode c < kemenyCode c11 := by
    by_contra hnot
    push Not at hnot
    have h1 : ((pQ - 1) / (V0 + 2 * (pQ - 1))) * (kemenyCode c10 - kemenyCode c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hpm1Pos.le hV11Pos.le) (sub_nonpos.mpr hnot.1)
    have h2 : (1 / (V0 - 2)) * (kemenyCode c11 - kemenyCode c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hV10Pos.le) (sub_nonpos.mpr hnot.2)
    linarith
  exact ⟨hEq, hComboPos, hDisj⟩

/-- **Exact Star Gap (All `n >= 4`):** The pineapple `pineappleCode n 2`
(`0 1 0^(n - 3) 1`) strictly exceeds the star `S_n` (`0^(n - 1) 1`) in
`kemenyCode` by the exact gap `(4 * n - 15) / (6 * n) > 0`. -/
theorem kemenyCode_pineapple2_sub_star_exact (n : ℕ) (hn : 4 ≤ n) :
    kemenyCode (pineappleCode n 2) - kemenyCode (List.replicate (n - 1) false ++ [true]) =
      (4 * (n : ℚ) - 15) / (6 * (n : ℚ)) ∧
    0 < (4 * (n : ℚ) - 15) / (6 * (n : ℚ)) := by
  have hstarEq : List.replicate (n - 1) false ++ [true] = twoRunCode (n - 1) 1 := by
    simp [twoRunCode]
  have hpinEq : pineappleCode n 2 = fourRunCode 1 1 (n - 3) 1 := by
    rw [pineappleCode_eq_fourRun]
    have h1 : 2 - 1 = 1 := rfl
    have h2 : n - 1 - 2 = n - 3 := by omega
    rw [h1, h2]
  rw [hstarEq, hpinEq, kemenyCode_star_exact n (by omega),
    kemenyCode_fourRun_exact 1 1 (n - 3) 1 (Nat.le_refl 1) (Nat.le_refl 1) (by omega) (Nat.le_refl 1)]
  have hsub3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := Nat.cast_sub (by omega)
  have hn4 : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : (n : ℚ) ≠ 0 := by linarith
  have h2 : (n : ℚ) - 1 ≠ 0 := by linarith
  rw [hsub3]
  have hvol : fourRunVol 1 1 ((n : ℚ) - 3) 1 = 2 * (n : ℚ) := by
    unfold fourRunVol; ring
  have hden : fourRunDen 1 1 ((n : ℚ) - 3) 1 = 6 * (n : ℚ) * ((n : ℚ) - 1) := by
    unfold fourRunDen; rw [hvol]; ring
  have hnum : fourRunNum 1 1 ((n : ℚ) - 3) 1 =
      (n : ℚ) * (2 * (n : ℚ) ^ 2 - 32 * (n : ℚ) + 30) := by
    unfold fourRunNum; ring
  simp only [Nat.cast_one]
  rw [hden, hnum]
  refine ⟨?_, div_pos (by linarith) (by linarith)⟩
  have hsumN : (1 : ℚ) + 1 + ((n : ℚ) - 3) + 1 = (n : ℚ) := by ring
  rw [hsumN]
  field_simp [h1, h2]
  ring

private theorem split_leading_zero_zero (code : List Bool)
    (h0 : code[0]? = some false) (h1 : code[1]? = some false)
    (hlast : code.getLast? = some true) :
    ∃ p rest, 2 ≤ p ∧ code = leadingZeroZeroCode p rest ∧
      (rest = [] ∨ (1 ≤ rest.count true ∧ rest.getLast? = some true)) := by
  have haux : ∀ xs : List Bool, xs.getLast? = some true →
      ∃ k rest, xs = List.replicate k false ++ (true :: rest) ∧
        (rest = [] ∨ (1 ≤ rest.count true ∧ rest.getLast? = some true)) := by
    intro xs
    induction xs with
    | nil => intro h; simp at h
    | cons b tl ih =>
      intro hlt
      cases b with
      | true =>
        refine ⟨0, tl, by simp, ?_⟩
        cases tl with
        | nil => exact Or.inl rfl
        | cons c tl' =>
          have htlLast : (c :: tl').getLast? = some true := by
            simpa [List.getLast?_cons] using hlt
          refine Or.inr ⟨?_, htlLast⟩
          have hmem : true ∈ c :: tl' := List.mem_of_getLast? htlLast
          exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem)
      | false =>
        cases tl with
        | nil => simp at hlt
        | cons c tl' =>
          have htlLast : (c :: tl').getLast? = some true := by
            simpa [List.getLast?_cons] using hlt
          obtain ⟨k, rest, heq, hrest⟩ := ih htlLast
          refine ⟨k + 1, rest, ?_, hrest⟩
          rw [heq, List.replicate_succ, List.cons_append]
  obtain ⟨p, rest, heq, hrest⟩ := haux code hlast
  have hp2 : 2 ≤ p := by
    rcases p with _ | p'
    · rw [heq] at h0; simp at h0
    · rcases p' with _ | p''
      · rw [heq] at h1; simp at h1
      · omega
  exact ⟨p, rest, hp2, heq, hrest⟩

/-- **Grand All-Runs Leading-`00` Elimination Corollary (Both `kemenyCode` and
Actual Random-Walk `graphK`):** For EVERY order `n >= 4` and EVERY connected
threshold creation code `code` of length `n` starting with `00` (of ANY run
count `2, 4, 6, 8, ...`), there exists a strictly better same-order connected
threshold creation code `code'` starting with `0` with
`kemenyCode code < kemenyCode code'` and
`graphK (thresholdGraph code) < graphK (thresholdGraph code')`. -/
theorem all_runs_leading_zero_zero_strictly_dominated_in_graphK (code : List Bool)
    (hlen : 4 ≤ code.length) (h0 : code[0]? = some false) (h1 : code[1]? = some false)
    (hlast : code.getLast? = some true) :
    ∃ code' : List Bool,
      code'.length = code.length ∧
      code'[0]? = some false ∧
      ValidThresholdCode code' ∧
      kemenyCode code < kemenyCode code' ∧
      graphK (thresholdGraph code) < graphK (thresholdGraph code') := by
  have hvalid : ValidThresholdCode code := ⟨by omega, hlast⟩
  obtain ⟨p, rest, hp2, hcodeEq, hrest⟩ := split_leading_zero_zero code h0 h1 hlast
  rcases hrest with rfl | ⟨hcnt, hrestLast⟩
  · -- Star branch: `code = 0^(n - 1) 1`, strictly beaten by `pineappleCode n 2`.
    have hpEq : p = code.length - 1 := by
      have hlenEq := congrArg List.length hcodeEq
      simp [leadingZeroZeroCode] at hlenEq
      omega
    have hstar : code = List.replicate (code.length - 1) false ++ [true] := by
      conv_lhs => rw [hcodeEq]
      rw [hpEq, leadingZeroZeroCode]
    obtain ⟨hgap, hpos⟩ := kemenyCode_pineapple2_sub_star_exact code.length hlen
    have hltK : kemenyCode code < kemenyCode (pineappleCode code.length 2) := by
      have hkEq : kemenyCode code = kemenyCode (List.replicate (code.length - 1) false ++ [true]) :=
        congrArg kemenyCode hstar
      linarith
    have hvalid' : ValidThresholdCode (pineappleCode code.length 2) :=
      valid_pineappleCode code.length 2
    refine ⟨pineappleCode code.length 2, ?_, ?_, hvalid', hltK, ?_⟩
    · simp [pineappleCode]; omega
    · simp [pineappleCode]
    · rw [graphK_thresholdGraph_eq_kemenyCode code hvalid,
        graphK_thresholdGraph_eq_kemenyCode _ hvalid']
      exact hltK
  · -- Non-star branch (`R >= 2` ones, arbitrary run count): `(c10, c11)` elimination.
    obtain ⟨_, _, hdisj⟩ := leading_zero_zero_Q_cancelling_combo_pos p hp2 rest hcnt
    have hlenEq : code.length = p + 1 + rest.length := by
      rw [hcodeEq]; simp [leadingZeroZeroCode]; omega
    have hrestNe : rest ≠ [] := by intro h; simp [h] at hrestLast
    rcases hdisj with hlt10 | hlt11
    · set c10 := leadingZeroZeroEdit10 p rest
      have hlen10 : c10.length = code.length := by
        simp only [c10, leadingZeroZeroEdit10, List.length_append, List.length_replicate,
          List.length_cons]
        omega
      have h0_10 : c10[0]? = some false := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp2
        simp [c10, leadingZeroZeroEdit10, Nat.add_comm 2 k, List.replicate_succ]
      have hlast10 : c10.getLast? = some true := by
        have hne : (true :: false :: rest) ≠ [] := by simp
        dsimp only [c10]
        rw [leadingZeroZeroEdit10, List.getLast?_append_of_ne_nil _ hne, List.getLast?_cons,
          List.getLast?_cons, hrestLast]
        rfl
      have hvalid10 : ValidThresholdCode c10 := ⟨by omega, hlast10⟩
      have hltK : kemenyCode code < kemenyCode c10 := by rwa [hcodeEq]
      refine ⟨c10, hlen10, h0_10, hvalid10, hltK, ?_⟩
      rw [graphK_thresholdGraph_eq_kemenyCode code hvalid,
        graphK_thresholdGraph_eq_kemenyCode c10 hvalid10]
      exact hltK
    · set c11 := leadingZeroZeroEdit11 p rest
      have hlen11 : c11.length = code.length := by
        simp only [c11, leadingZeroZeroEdit11, List.length_append, List.length_replicate,
          List.length_cons]
        omega
      have h0_11 : c11[0]? = some false := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp2
        simp [c11, leadingZeroZeroEdit11, Nat.add_comm 2 k, List.replicate_succ]
      have hlast11 : c11.getLast? = some true := by
        have hne : (true :: true :: rest) ≠ [] := by simp
        dsimp only [c11]
        rw [leadingZeroZeroEdit11, List.getLast?_append_of_ne_nil _ hne, List.getLast?_cons,
          List.getLast?_cons, hrestLast]
        rfl
      have hvalid11 : ValidThresholdCode c11 := ⟨by omega, hlast11⟩
      have hltK : kemenyCode code < kemenyCode c11 := by rwa [hcodeEq]
      refine ⟨c11, hlen11, h0_11, hvalid11, hltK, ?_⟩
      rw [graphK_thresholdGraph_eq_kemenyCode code hvalid,
        graphK_thresholdGraph_eq_kemenyCode c11 hvalid11]
      exact hltK

/-- **Every Canonical Kemeny-Maximizing Connected Threshold Code Starts with `01`:**
Under Breen et al.'s canonical leading-`0` convention (`code[0]? = some false`,
chosen because vertex `0` creates no edges, so e.g. `0101` and `1101` encode
the same order-4 paw graph with `graphK = 61 / 24`), at every vertex order
`n >= 4` and across all alternating run counts, any connected threshold
creation code `code` maximizing actual random-walk Kemeny's constant
`graphK (thresholdGraph code)` must have `code[1]? = some true`. See also
`every_kemeny_maximizer_second_bit_true` for the representation-independent
statement dropping `code[0]? = some false`. -/
theorem every_kemeny_maximizer_starts_with_01 (code : List Bool)
    (hlen : 4 ≤ code.length) (h0 : code[0]? = some false) (hlast : code.getLast? = some true)
    (hmax : ∀ code' : List Bool, code'.length = code.length → code'[0]? = some false →
      ValidThresholdCode code' → graphK (thresholdGraph code') ≤ graphK (thresholdGraph code)) :
    code[1]? = some true := by
  have hlt1 : 1 < code.length := by omega
  rw [List.getElem?_eq_getElem hlt1]
  cases hb : code[1] with
  | true => rfl
  | false =>
    have h1 : code[1]? = some false := by rw [List.getElem?_eq_getElem hlt1, hb]
    obtain ⟨code', hlen', h0', hval', _, hlt⟩ :=
      all_runs_leading_zero_zero_strictly_dominated_in_graphK code hlen h0 h1 hlast
    exact absurd (hmax code' hlen' h0' hval') (not_le_of_gt hlt)

/-- **Representation-Independent Maximizer Law (`code[1]? = some true`):**
For EVERY valid connected threshold creation code `code` of order `n >= 4`
(with EITHER initial bit `code[0]? = some false` or `some true`, since bit `0`
creates no edges and leaves `graphK` unchanged), if `code` maximizes
`graphK (thresholdGraph _)` over all same-order valid connected threshold codes,
then its second bit MUST be `true` (`code[1]? = some true`). -/
theorem every_kemeny_maximizer_second_bit_true (code : List Bool)
    (hlen : 4 ≤ code.length) (hlast : code.getLast? = some true)
    (hmax : ∀ code' : List Bool, code'.length = code.length → ValidThresholdCode code' →
      graphK (thresholdGraph code') ≤ graphK (thresholdGraph code)) :
    code[1]? = some true := by
  cases code with
  | nil => simp at hlen
  | cons b0 cs =>
    have hcsNe : cs ≠ [] := by intro h; simp [h] at hlen
    let canon : List Bool := false :: cs
    have hcsLast : cs.getLast? = some true := by
      cases cs with
      | nil => exact absurd rfl hcsNe
      | cons c tl => simpa [List.getLast?_cons] using hlast
    have hcanonLast : canon.getLast? = some true := by
      simp only [canon, List.getLast?_cons, hcsLast]
      rfl
    have hvalidOrig : ValidThresholdCode (b0 :: cs) := ⟨by omega, hlast⟩
    have hvalidCanon : ValidThresholdCode canon := ⟨by simp only [canon, List.length_cons]; simp only [List.length_cons] at hlen; omega, hcanonLast⟩
    have hgraphEq : graphK (thresholdGraph canon) = graphK (thresholdGraph (b0 :: cs)) := by
      rw [graphK_thresholdGraph_eq_kemenyCode canon hvalidCanon,
        graphK_thresholdGraph_eq_kemenyCode (b0 :: cs) hvalidOrig]
      rfl
    have hcanonMax : ∀ code' : List Bool, code'.length = canon.length →
        code'[0]? = some false → ValidThresholdCode code' →
        graphK (thresholdGraph code') ≤ graphK (thresholdGraph canon) := by
      intro code' hlen' _ hval'
      rw [hgraphEq]
      exact hmax code' (by simpa [canon] using hlen') hval'
    have hres := every_kemeny_maximizer_starts_with_01 canon (by simpa [canon] using hlen)
      rfl hcanonLast hcanonMax
    simpa [canon] using hres

/-! ## Part III. Exact suffix potential, attained supremum `Q <= Q_*`, and local-edit refutations -/

/-- Exact suffix potential `T(j, k, s) = 4 * s^2 / (k * j)` where `k` is the
remaining count of `1`-bits and `s` is the sum of their indices. -/
def suffixPotential (j k s : ℚ) : ℚ :=
  4 * s ^ 2 / (k * j)

/-- Exact zero-step telescoping identity of `suffixPotential`:
at a `0`-bit, the quadratic suffix summand `4 * s^2 / (k * j * (j + 1))` equals
`T(j, k, s) - T(j + 1, k, s)`. -/
theorem suffixPotential_zero_step (j k s : ℚ) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) (hk : k ≠ 0) :
    4 * s ^ 2 / (k * j * (j + 1)) = suffixPotential j k s - suffixPotential (j + 1) k s := by
  unfold suffixPotential
  field_simp [hj, hj1, hk]
  ring

/-- Exact one-step telescoping identity of `suffixPotential` at a non-final `1`-bit
(`k > 1`): the summand minus `T(j, k, s)` plus `T(j + 1, k - 1, s - j)` equals
`-3 * j - k + 1 + (2 * s - k * (2 * j + k - 1))^2 / (k * (k - 1) * (j + k))`. -/
theorem suffixPotential_one_step (j k s : ℚ)
    (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) (hk : k ≠ 0) (hk1 : k - 1 ≠ 0) (hjk : j + k ≠ 0) :
    (2 * s + j * (j - 1)) ^ 2 / ((j + k) * j * (j + 1)) -
      suffixPotential j k s + suffixPotential (j + 1) (k - 1) (s - j) =
      -3 * j - k + 1 + (2 * s - k * (2 * j + k - 1)) ^ 2 / (k * (k - 1) * (j + k)) := by
  unfold suffixPotential
  field_simp [hj, hj1, hk, hk1, hjk]
  ring

/-- Exact terminal-one identity of `suffixPotential` at the final `1`-bit (`k = 1`, `s = j`):
`(2 * j + j * (j - 1))^2 / ((j + 1) * j * (j + 1)) - T(j, 1, j) = -3 * j`. -/
theorem suffixPotential_last_one (j : ℚ) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    (2 * j + j * (j - 1)) ^ 2 / ((j + 1) * j * (j + 1)) - suffixPotential j 1 j = -3 * j := by
  unfold suffixPotential
  field_simp [hj, hj1]
  ring

/-- Unweighted suffix offset dispersion sum `∑_{h: k_h >= 2} D_h^2 / (k_h * (k_h - 1))`. -/
def offsetVarianceSum : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | x :: rest =>
    let k : ℚ := (rest.length + 1 : ℕ)
    let D : ℚ := (rest.sum : ℚ) - (rest.length : ℚ) * (x : ℚ)
    D ^ 2 / (k * (k - 1)) + offsetVarianceSum rest

/-- Sum of squared entries `∑_h x_h^2` over `ℚ`. -/
def listSumSqQ : List ℕ → ℚ
  | [] => 0
  | x :: rest => (x : ℚ) ^ 2 + listSumSqQ rest

/-- Exact variance identity for arbitrary nonempty offset lists `xs`:
`∑_{h: k_h >= 2} D_h^2 / (k_h * (k_h - 1)) = ∑_h x_h^2 - (∑_h x_h)^2 / m`. -/
theorem suffix_variance_identity (xs : List ℕ) (hne : xs ≠ []) :
    offsetVarianceSum xs = listSumSqQ xs - (xs.sum : ℚ) ^ 2 / (xs.length : ℚ) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simp [offsetVarianceSum, listSumSqQ]
    | cons y tl =>
      have hrestNe : y :: tl ≠ [] := by simp
      have hih := ih hrestNe
      simp only [offsetVarianceSum, listSumSqQ, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at hih ⊢
      rw [hih]
      have hmPos : (0 : ℚ) < ((tl.length : ℚ) + 1) := by positivity
      have hm1Pos : (0 : ℚ) < ((tl.length : ℚ) + 1 + 1) := by positivity
      set mQ : ℚ := (tl.length : ℚ) + 1
      have h1 : mQ + 1 - 1 = mQ := by ring
      have hne1 : mQ ≠ 0 := ne_of_gt hmPos
      have hne2 : mQ + 1 ≠ 0 := ne_of_gt hm1Pos
      rw [h1]
      field_simp [hne1, hne2]
      ring

/-- Weighted suffix offset dispersion sum
`∑_{h: k_h >= 2} D_h^2 / (k_h * (k_h - 1) * (L + x_h))`. -/
def weightedDispersionSum (L : ℚ) : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | x :: rest =>
    let k : ℚ := (rest.length + 1 : ℕ)
    let D : ℚ := (rest.sum : ℚ) - (rest.length : ℚ) * (x : ℚ)
    D ^ 2 / (k * (k - 1) * (L + (x : ℚ))) + weightedDispersionSum L rest

/-- Exact closed-form attained supremum `Q_*(ell, m, e)` for fixed suffix start
`ell`, remaining ones `m`, and total offset excess `e` (`L = ell + m`). -/
def suffixQStar (ell m e : ℚ) : ℚ :=
  let L := ell + m
  m * (L - 1) ^ 2 / ell + (5 + 4 * (m - 1) / ell) * e + 4 * (ell + 1) / (ell * L) * e ^ 2

/-- Nondecreasing offset predicate `prev <= x_0 <= x_1 <= ...`. -/
def OffsetsMonotoneFrom (prev : ℕ) : List ℕ → Prop
  | [] => True
  | x :: rest => prev ≤ x ∧ OffsetsMonotoneFrom x rest

/-- Build the binary suffix from nondecreasing offsets relative to `prev`. -/
def suffixFromOffsetsAux (prev : ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => List.replicate (x - prev) false ++ (true :: suffixFromOffsetsAux x rest)

/-- Binary suffix realizing nondecreasing offsets `0 <= x_0 <= ... <= x_{m - 1}`. -/
def suffixFromOffsets (xs : List ℕ) : List Bool :=
  suffixFromOffsetsAux 0 xs

/-- Attaining offset vector `(0, ..., 0, e)` of length `m` (`m >= 1`). -/
def maxOffsets (m e : ℕ) : List ℕ :=
  List.replicate (m - 1) 0 ++ [e]

private theorem codeVolumeFrom_suffixFromOffsetsAux (ell prev : ℕ) (xs : List ℕ)
    (hmono : OffsetsMonotoneFrom prev xs) :
    codeVolumeFrom (ell + prev) (suffixFromOffsetsAux prev xs) =
      2 * xs.length * ell + xs.length * (xs.length - 1) + 2 * xs.sum := by
  induction xs generalizing ell prev with
  | nil => simp [suffixFromOffsetsAux, codeVolumeFrom]
  | cons x rest ih =>
    rcases hmono with ⟨hpx, hrest⟩
    rw [suffixFromOffsetsAux, codeVolumeFrom_replicate_false]
    have hidx : ell + prev + (x - prev) = ell + x := by omega
    rw [hidx, codeVolumeFrom, ite_eq_left rfl]
    have hnext : ell + x + 1 = (ell + 1) + x := by omega
    rw [hnext, ih (ell + 1) x hrest]
    simp only [List.length_cons, List.sum_cons, Nat.add_sub_cancel]
    cases hlen : rest.length with
    | zero => simp; ring
    | succ k => simp only [Nat.add_sub_cancel]; ring

private theorem kemenySuffixQ_replicate_false (j k d : ℕ) (tail : List Bool) (s : ℚ)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hs : 2 * s = (codeVolumeFrom (j + d) tail : ℚ)) :
    kemenySuffixQ j k (List.replicate d false ++ tail) =
      suffixPotential (j : ℚ) (k : ℚ) s - suffixPotential ((j + d : ℕ) : ℚ) (k : ℚ) s +
        kemenySuffixQ (j + d) k tail := by
  induction d generalizing j with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, kemenySuffixQ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx : j + 1 + m = j + (m + 1) := by omega
    have hvol : codeVolumeFrom j (false :: (List.replicate m false ++ tail)) =
        codeVolumeFrom (j + (m + 1)) tail := by
      rw [codeVolumeFrom, ite_eq_right (by decide), zero_add, codeVolumeFrom_replicate_false, hidx]
    have hstep : (codeVolumeFrom j (false :: (List.replicate m false ++ tail)) : ℚ) ^ 2 / (k : ℚ) *
        (1 / (j : ℚ) - 1 / ((j : ℚ) + 1)) =
        suffixPotential (j : ℚ) (k : ℚ) s - suffixPotential ((j + 1 : ℕ) : ℚ) (k : ℚ) s := by
      rw [hvol, ← hs]
      have hj0 : (j : ℚ) ≠ 0 := by positivity
      have hj1 : (j : ℚ) + 1 ≠ 0 := by positivity
      have hk0 : (k : ℚ) ≠ 0 := by positivity
      have hcast : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
      rw [hcast, ← suffixPotential_zero_step (j : ℚ) (k : ℚ) s hj0 hj1 hk0]
      field_simp [hj0, hj1, hk0]
      ring
    rw [hstep, ih (j + 1) (by omega) (by rwa [hidx]), hidx]
    ring

private theorem kemenySuffixQ_suffixFromOffsetsAux_exact (ell prev : ℕ) (xs : List ℕ)
    (hell : 1 ≤ ell) (hne : xs ≠ []) (hmono : OffsetsMonotoneFrom prev xs) :
    let m : ℚ := (xs.length : ℚ)
    let S : ℚ := m * (ell : ℚ) + m * (m - 1) / 2 + (xs.sum : ℚ)
    kemenySuffixQ (ell + prev) xs.length (suffixFromOffsetsAux prev xs) =
      suffixPotential ((ell + prev : ℕ) : ℚ) m S - 3 * S - m * (m - 1) / 2 +
        4 * weightedDispersionSum ((ell : ℚ) + m) xs := by
  induction xs generalizing ell prev with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    rcases hmono with ⟨hpx, hrestMono⟩
    have hidx : ell + prev + (x - prev) = ell + x := by omega
    have hvolAll := codeVolumeFrom_suffixFromOffsetsAux ell prev (x :: rest) ⟨hpx, hrestMono⟩
    have hvolTail : codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x rest) =
        2 * (x :: rest).length * ell + (x :: rest).length * ((x :: rest).length - 1) +
          2 * (x :: rest).sum := by
      rw [← hidx, ← codeVolumeFrom_replicate_false (ell + prev) (x - prev)]
      exact hvolAll
    set m : ℚ := ((x :: rest).length : ℚ)
    set S : ℚ := m * (ell : ℚ) + m * (m - 1) / 2 + ((x :: rest).sum : ℚ)
    have h2S : 2 * S = (codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x rest) : ℚ) := by
      rw [hvolTail]
      dsimp only [S, m]
      simp only [List.length_cons, Nat.add_sub_cancel]
      push_cast
      ring
    rw [suffixFromOffsetsAux,
      kemenySuffixQ_replicate_false (ell + prev) (x :: rest).length (x - prev)
        (true :: suffixFromOffsetsAux x rest) S (by omega) (by simp) (by rwa [hidx]),
      hidx, kemenySuffixQ]
    simp only [↓reduceIte]
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, suffixFromOffsetsAux, kemenySuffixQ,
        add_zero, weightedDispersionSum, mul_zero]
      have hSeq : S = ((ell + x : ℕ) : ℚ) := by
        dsimp only [S, m]; simp
      have hj0 : ((ell + x : ℕ) : ℚ) ≠ 0 := by positivity
      have hj1 : ((ell + x : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have hterm : ((codeVolumeFrom (ell + x) [true] : ℚ) +
            ((ell + x : ℕ) : ℚ) * (((ell + x : ℕ) : ℚ) - 1)) ^ 2 /
            (((ell + x : ℕ) : ℚ) + (1 : ℕ)) *
            (1 / ((ell + x : ℕ) : ℚ) - 1 / (((ell + x : ℕ) : ℚ) + 1)) -
          suffixPotential ((ell + x : ℕ) : ℚ) 1 ((ell + x : ℕ) : ℚ) =
          -3 * ((ell + x : ℕ) : ℚ) := by
        have hvol1 : (codeVolumeFrom (ell + x) [true] : ℚ) = 2 * ((ell + x : ℕ) : ℚ) := by
          simp [codeVolumeFrom]
        rw [hvol1, ← suffixPotential_last_one ((ell + x : ℕ) : ℚ) hj0 hj1]
        simp only [Nat.cast_one]
        field_simp [hj0, hj1]
        ring
      have hm1 : m = 1 := by simp [m]
      change suffixPotential ((ell + prev : ℕ) : ℚ) m S - suffixPotential ((ell + x : ℕ) : ℚ) m S +
        ((codeVolumeFrom (ell + x) [true] : ℚ) +
            ((ell + x : ℕ) : ℚ) * (((ell + x : ℕ) : ℚ) - 1)) ^ 2 /
          (((ell + x : ℕ) : ℚ) + (1 : ℕ)) *
          (1 / ((ell + x : ℕ) : ℚ) - 1 / (((ell + x : ℕ) : ℚ) + 1)) =
        suffixPotential ((ell + prev : ℕ) : ℚ) m S - 3 * S - m * (m - 1) / 2
      rw [hm1, hSeq]
      linarith
    | cons y tl =>
      have hrestNe : y :: tl ≠ [] := by simp
      have hnext : ell + x + 1 = (ell + 1) + x := by omega
      have hlenSub : (x :: y :: tl).length - 1 = (y :: tl).length := by simp
      rw [hnext, hlenSub]
      have hih := ih (ell + 1) x (by omega) hrestNe hrestMono
      dsimp only at hih
      rw [hih]
      set k : ℚ := ((y :: tl).length : ℚ)
      set j : ℚ := ((ell + x : ℕ) : ℚ)
      set S' : ℚ := k * ((ell + 1 : ℕ) : ℚ) + k * (k - 1) / 2 + ((y :: tl).sum : ℚ)
      have hmEq : m = k + 1 := by dsimp only [m, k]; simp
      have hS'Eq : S' = S - j := by
        dsimp only [S', S, j]; rw [hmEq]; simp only [List.sum_cons, Nat.cast_add, Nat.cast_one]; ring
      have hcastNext : (((ell + 1) + x : ℕ) : ℚ) = j + 1 := by dsimp only [j]; push_cast; ring
      have hcastL : ((ell + 1 : ℕ) : ℚ) + k = (ell : ℚ) + m := by rw [hmEq]; push_cast; ring
      have hj0 : j ≠ 0 := by dsimp only [j]; positivity
      have hj1 : j + 1 ≠ 0 := by dsimp only [j]; positivity
      have hm0 : m ≠ 0 := by rw [hmEq]; dsimp only [k]; positivity
      have hm1 : m - 1 ≠ 0 := by
        rw [hmEq]; have : (1 : ℚ) ≤ k := by dsimp only [k]; simp
        linarith
      have hjm : j + m ≠ 0 := by dsimp only [j]; rw [hmEq]; dsimp only [k]; positivity
      have hone := suffixPotential_one_step j m S hj0 hj1 hm0 hm1 hjm
      have hterm :
          ((codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x (y :: tl)) : ℚ) +
              j * (j - 1)) ^ 2 / (j + m) * (1 / j - 1 / (j + 1)) =
          (2 * S + j * (j - 1)) ^ 2 / ((j + m) * j * (j + 1)) := by
        rw [← h2S]
        field_simp [hj0, hj1, hjm]
        ring
      have hcastLen : ((x :: y :: tl).length : ℚ) = m := rfl
      rw [hcastLen, hcastNext, hS'Eq, hcastL]
      have hD : 2 * S - m * (2 * j + m - 1) =
          2 * (((y :: tl).sum : ℚ) - k * (x : ℚ)) := by
        dsimp only [S, j]; rw [hmEq]; simp only [List.sum_cons, Nat.cast_add]; ring
      have hLx : j + m = ((ell : ℚ) + m) + (x : ℚ) := by dsimp only [j]; push_cast; ring
      have hstepEq :
          ((codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x (y :: tl)) : ℚ) +
              j * (j - 1)) ^ 2 / (j + m) * (1 / j - 1 / (j + 1)) -
            suffixPotential j m S + suffixPotential (j + 1) k (S - j) =
          -3 * j - m + 1 +
            4 * (((y :: tl).sum : ℚ) - k * (x : ℚ)) ^ 2 / (m * (m - 1) * (((ell : ℚ) + m) + (x : ℚ))) := by
        have hkEq : k = m - 1 := by linarith
        calc
          ((codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x (y :: tl)) : ℚ) +
                j * (j - 1)) ^ 2 / (j + m) * (1 / j - 1 / (j + 1)) -
              suffixPotential j m S + suffixPotential (j + 1) k (S - j)
            = (2 * S + j * (j - 1)) ^ 2 / ((j + m) * j * (j + 1)) -
                suffixPotential j m S + suffixPotential (j + 1) (m - 1) (S - j) := by
                rw [hterm, hkEq]
          _ = -3 * j - m + 1 + (2 * S - m * (2 * j + m - 1)) ^ 2 / (m * (m - 1) * (j + m)) := hone
          _ = -3 * j - m + 1 +
                4 * (((y :: tl).sum : ℚ) - k * (x : ℚ)) ^ 2 / (m * (m - 1) * (((ell : ℚ) + m) + (x : ℚ))) := by
                rw [hD, hLx]; ring
      simp only [weightedDispersionSum]
      have hwd :
          (((y :: tl).sum : ℚ) - ((y :: tl).length : ℚ) * (x : ℚ)) ^ 2 /
              (((y :: tl).length + 1 : ℕ) * (((y :: tl).length + 1 : ℕ) - 1) * (((ell : ℚ) + m) + (x : ℚ))) =
            (((y :: tl).sum : ℚ) - k * (x : ℚ)) ^ 2 / (m * (m - 1) * (((ell : ℚ) + m) + (x : ℚ))) := by
        have hmN : (((y :: tl).length + 1 : ℕ) : ℚ) = m := by dsimp only [m]; simp
        rw [hmN]
      rw [hwd]
      have hmk : -3 * j - m + 1 - 3 * (S - j) - k * (k - 1) / 2 = -3 * S - m * (m - 1) / 2 := by
        rw [hmEq]; ring
      change suffixPotential ((ell + prev : ℕ) : ℚ) m S - suffixPotential j m S +
        (((codeVolumeFrom (ell + x) (true :: suffixFromOffsetsAux x (y :: tl)) : ℚ) +
            j * (j - 1)) ^ 2 / (j + m) * (1 / j - 1 / (j + 1)) +
          (suffixPotential (j + 1) k (S - j) - 3 * (S - j) - k * (k - 1) / 2 +
            4 * weightedDispersionSum ((ell : ℚ) + m) (y :: tl))) =
        suffixPotential ((ell + prev : ℕ) : ℚ) m S - 3 * S - m * (m - 1) / 2 +
          4 * ((((y :: tl).sum : ℚ) - k * (x : ℚ)) ^ 2 / (m * (m - 1) * (((ell : ℚ) + m) + (x : ℚ))) +
            weightedDispersionSum ((ell : ℚ) + m) (y :: tl))
      linear_combination hstepEq + hmk

private theorem monotone_length_mul_le_sum (prev : ℕ) (xs : List ℕ)
    (hmono : OffsetsMonotoneFrom prev xs) :
    xs.length * prev ≤ xs.sum := by
  induction xs generalizing prev with
  | nil => simp
  | cons x rest ih =>
    rcases hmono with ⟨hpx, hrest⟩
    have hih := ih x hrest
    have hle : rest.length * prev ≤ rest.length * x := Nat.mul_le_mul_left _ hpx
    simp only [List.length_cons, List.sum_cons]
    have : (rest.length + 1) * prev = rest.length * prev + prev := by ring
    omega

private theorem weightedDispersionSum_le_bound (L B : ℚ) (hL : 0 < L) (hB : 0 ≤ B)
    (prev : ℕ) (xs : List ℕ) (hne : xs ≠ []) (hmono : OffsetsMonotoneFrom prev xs)
    (hsum : (xs.sum : ℚ) ≤ B) :
    weightedDispersionSum L xs ≤ B ^ 2 / L * (1 - 1 / (xs.length : ℚ)) := by
  induction xs generalizing prev with
  | nil => exact absurd rfl hne
  | cons x rest ih =>
    cases rest with
    | nil => simp [weightedDispersionSum]
    | cons y tl =>
      rcases hmono with ⟨_, hrestMono⟩
      have hrestSumLe : ((y :: tl).sum : ℚ) ≤ B := by
        have hleN : (y :: tl).sum ≤ (x :: y :: tl).sum := by simp [List.sum_cons]
        have hleQ : ((y :: tl).sum : ℚ) ≤ ((x :: y :: tl).sum : ℚ) := by exact_mod_cast hleN
        linarith
      have hih := ih x (by simp) hrestMono hrestSumLe
      have hleN := monotone_length_mul_le_sum x (y :: tl) hrestMono
      have hleQ : ((y :: tl).length : ℚ) * (x : ℚ) ≤ ((y :: tl).sum : ℚ) := by exact_mod_cast hleN
      set D : ℚ := ((y :: tl).sum : ℚ) - ((y :: tl).length : ℚ) * (x : ℚ)
      have hDnonneg : 0 ≤ D := sub_nonneg.mpr hleQ
      have hDleB : D ≤ B := by
        dsimp only [D]
        have : (0 : ℚ) ≤ ((y :: tl).length : ℚ) * (x : ℚ) := by positivity
        linarith
      have hDsq : D ^ 2 ≤ B ^ 2 := by nlinarith
      set k : ℚ := ((y :: tl).length : ℚ)
      have hkPos : 0 < k := by dsimp only [k]; simp; positivity
      have hk1Pos : 0 < k + 1 := by linarith
      have hLxPos : 0 < L + (x : ℚ) := by positivity
      have hLxGe : L ≤ L + (x : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) x]
      have hdenGe : (k + 1) * k * L ≤ (k + 1) * k * (L + (x : ℚ)) :=
        mul_le_mul_of_nonneg_left hLxGe (by positivity)
      have hdenPos : 0 < (k + 1) * k * L := by positivity
      have htermLe : D ^ 2 / ((k + 1) * k * (L + (x : ℚ))) ≤ B ^ 2 / ((k + 1) * k * L) := by
        calc D ^ 2 / ((k + 1) * k * (L + (x : ℚ)))
            ≤ B ^ 2 / ((k + 1) * k * (L + (x : ℚ))) :=
              div_le_div_of_nonneg_right hDsq (by positivity)
          _ ≤ B ^ 2 / ((k + 1) * k * L) :=
              div_le_div_of_nonneg_left (sq_nonneg B) hdenPos hdenGe
      have hcastK1 : (((y :: tl).length + 1 : ℕ) : ℚ) = k + 1 := by dsimp only [k]; push_cast; ring
      have hcastLen : ((x :: y :: tl).length : ℚ) = k + 1 := by dsimp only [k]; simp
      have hsub1 : (k + 1 : ℚ) - 1 = k := by ring
      have hwdDef : weightedDispersionSum L (x :: y :: tl) =
          D ^ 2 / ((k + 1) * k * (L + (x : ℚ))) + weightedDispersionSum L (y :: tl) := by
        change (((y :: tl).sum : ℚ) - ((y :: tl).length : ℚ) * (x : ℚ)) ^ 2 /
            ((((y :: tl).length + 1 : ℕ) : ℚ) * ((((y :: tl).length + 1 : ℕ) : ℚ) - 1) * (L + (x : ℚ))) +
            weightedDispersionSum L (y :: tl) = _
        rw [hcastK1, hsub1]
      rw [hwdDef, hcastLen]
      have hteles : B ^ 2 / ((k + 1) * k * L) + B ^ 2 / L * (1 - 1 / k) =
          B ^ 2 / L * (1 - 1 / (k + 1)) := by
        field_simp [ne_of_gt hkPos, ne_of_gt hk1Pos, ne_of_gt hL]
        ring
      linarith

private theorem maxOffsets_aux_properties (k e : ℕ) (L : ℚ) (hL : L ≠ 0) :
    OffsetsMonotoneFrom 0 (List.replicate k 0 ++ [e]) ∧
    (List.replicate k 0 ++ [e]).length = k + 1 ∧
    (List.replicate k 0 ++ [e]).sum = e ∧
    weightedDispersionSum L (List.replicate k 0 ++ [e]) =
      (e : ℚ) ^ 2 / L * (1 - 1 / ((k + 1 : ℕ) : ℚ)) := by
  induction k with
  | zero =>
    simp [OffsetsMonotoneFrom, weightedDispersionSum]
  | succ r ih =>
    rcases ih with ⟨hmono, hlen, hsum, hwd⟩
    rw [List.replicate_succ, List.cons_append]
    refine ⟨⟨Nat.le_refl 0, hmono⟩, ?_, ?_, ?_⟩
    · simp [hlen]
    · simp [hsum]
    · have htailNe : List.replicate r 0 ++ [e] ≠ [] := by simp
      cases htl : List.replicate r 0 ++ [e] with
      | nil => exact absurd htl htailNe
      | cons a rest =>
        simp only [weightedDispersionSum]
        have hlen' : (a :: rest).length = r + 1 := by rw [← htl]; exact hlen
        have hsum' : (a :: rest).sum = e := by rw [← htl]; exact hsum
        have hwd' : weightedDispersionSum L (a :: rest) =
            (e : ℚ) ^ 2 / L * (1 - 1 / ((r + 1 : ℕ) : ℚ)) := by rw [← htl]; exact hwd
        rw [hlen', hsum', hwd']
        have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hr2 : ((r + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hcast2 : ((r + 1 + 1 : ℕ) : ℚ) = ((r + 1 : ℕ) : ℚ) + 1 := by push_cast; ring
        rw [hcast2]
        field_simp [hr1, hr2, hL]
        ring

private theorem maxOffsets_properties (m e : ℕ) (hm : 1 ≤ m) (L : ℚ) (hL : L ≠ 0) :
    OffsetsMonotoneFrom 0 (maxOffsets m e) ∧
    (maxOffsets m e).length = m ∧
    (maxOffsets m e).sum = e ∧
    weightedDispersionSum L (maxOffsets m e) = (e : ℚ) ^ 2 / L * (1 - 1 / (m : ℚ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : 1 + k - 1 = k := by omega
  have hadd : 1 + k = k + 1 := by omega
  rw [maxOffsets, hsub, hadd]
  exact maxOffsets_aux_properties k e L hL

/-- **Exact Suffix-`Q` Formula and Attained Supremum `Q <= Q_*`:**
For every suffix starting index `ell >= 1` and every nonempty nondecreasing
offset vector `xs` (`0 <= x_0 <= ... <= x_{m - 1}`) with `m = xs.length >= 1`
and total offset excess `e = xs.sum`:
1. `kemenySuffixQ ell m (suffixFromOffsets xs)` equals the exact closed formula
   `4 * S^2 / (m * ell) - 3 * S - m * (m - 1) / 2 + 4 * weightedDispersionSum (ell + m) xs`.
2. `kemenySuffixQ ell m (suffixFromOffsets xs) ≤ suffixQStar ell m e`.
3. Equality is attained identically by `maxOffsets m e = (0, ..., 0, e)`. -/
theorem suffixQ_exact_and_attained_supremum (ell : ℕ) (hell : 1 ≤ ell)
    (xs : List ℕ) (hne : xs ≠ []) (hmono : OffsetsMonotoneFrom 0 xs) :
    let m : ℚ := (xs.length : ℚ)
    let e : ℚ := (xs.sum : ℚ)
    let S : ℚ := m * (ell : ℚ) + m * (m - 1) / 2 + e
    kemenySuffixQ ell xs.length (suffixFromOffsets xs) =
      4 * S ^ 2 / (m * (ell : ℚ)) - 3 * S - m * (m - 1) / 2 +
        4 * weightedDispersionSum ((ell : ℚ) + m) xs ∧
    kemenySuffixQ ell xs.length (suffixFromOffsets xs) ≤ suffixQStar (ell : ℚ) m e ∧
    kemenySuffixQ ell xs.length (suffixFromOffsets (maxOffsets xs.length xs.sum)) =
      suffixQStar (ell : ℚ) m e := by
  dsimp only
  have hm1 : 1 ≤ xs.length := by
    cases xs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hexact := kemenySuffixQ_suffixFromOffsetsAux_exact ell 0 xs hell hne hmono
  simp only [Nat.add_zero, suffixPotential] at hexact
  set m : ℚ := (xs.length : ℚ)
  set e : ℚ := (xs.sum : ℚ)
  set S : ℚ := m * (ell : ℚ) + m * (m - 1) / 2 + e
  have hellPos : (0 : ℚ) < (ell : ℚ) := by exact_mod_cast hell
  have hmPos : (0 : ℚ) < m := by dsimp only [m]; exact_mod_cast hm1
  have hLPos : (0 : ℚ) < (ell : ℚ) + m := by linarith
  have hQstarEq :
      4 * S ^ 2 / (m * (ell : ℚ)) - 3 * S - m * (m - 1) / 2 +
        4 * (e ^ 2 / ((ell : ℚ) + m) * (1 - 1 / m)) =
      suffixQStar (ell : ℚ) m e := by
    unfold suffixQStar
    dsimp only [S]
    field_simp [ne_of_gt hellPos, ne_of_gt hmPos, ne_of_gt hLPos]
    ring
  have hbound : weightedDispersionSum ((ell : ℚ) + m) xs ≤ e ^ 2 / ((ell : ℚ) + m) * (1 - 1 / m) :=
    weightedDispersionSum_le_bound ((ell : ℚ) + m) e hLPos (by dsimp only [e]; positivity)
      0 xs hne hmono (le_refl e)
  obtain ⟨hmaxMono, hmaxLen, hmaxSum, hmaxWd⟩ :=
    maxOffsets_properties xs.length xs.sum hm1 ((ell : ℚ) + m) (ne_of_gt hLPos)
  have hmaxNe : maxOffsets xs.length xs.sum ≠ [] := by
    intro h; rw [h] at hmaxLen; simp at hmaxLen; omega
  have hmaxExact := kemenySuffixQ_suffixFromOffsetsAux_exact ell 0 (maxOffsets xs.length xs.sum)
    hell hmaxNe hmaxMono
  simp only [Nat.add_zero, suffixPotential, hmaxLen, hmaxSum] at hmaxExact
  refine ⟨hexact, ?_, ?_⟩
  · rw [suffixFromOffsets, hexact, ← hQstarEq]
    linarith
  · rw [suffixFromOffsets, hmaxExact, hmaxWd, hQstarEq]

/-! ### Run-length exact kernel evaluator (zero `native_decide`) and concrete refutations -/

/-- Expand a run-length specification `[(b₁, L₁), ...]` into a `List Bool`. -/
def expandRuns : List (Bool × ℕ) → List Bool
  | [] => []
  | (b, L) :: rest => List.replicate L b ++ expandRuns rest

/-- Exact total bit length of a run-length specification. -/
def runsLen : List (Bool × ℕ) → ℕ
  | [] => 0
  | (_, L) :: rest => L + runsLen rest

/-- Exact count of `true` bits in a run-length specification. -/
def runsCountTrue : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, L) :: rest => (if b then L else 0) + runsCountTrue rest

/-- Exact volume contribution `codeVolumeFrom idx (expandRuns rs)`. -/
def runsVolumeFrom (idx : ℕ) : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, L) :: rest =>
    (if b then 2 * L * idx + L * (L - 1) else 0) + runsVolumeFrom (idx + L) rest

/-- Exact telescoped run-length loop matching `kemenyLoop V idx rem pref (expandRuns rs)`. -/
def runsLoop (V : ℚ) (idx rem pref : ℕ) : List (Bool × ℕ) → ℚ
  | [] => 0
  | (b, L) :: rest =>
    if b then
      let w : ℚ := (2 * pref : ℚ) - (idx : ℚ) * ((idx : ℚ) - 1)
      let z : ℚ := (idx : ℚ) + (rem : ℚ)
      (w * (V - w)) / (V * z) * (1 / (idx : ℚ) - 1 / ((idx + L : ℕ) : ℚ)) - (L : ℚ) / z +
        runsLoop V (idx + L) (rem - L) (pref + L * idx + L * (L - 1) / 2) rest
    else
      ((2 * pref : ℚ) * (V - 2 * pref)) / (V * rem) *
        (1 / (idx : ℚ) - 1 / ((idx + L : ℕ) : ℚ)) +
        runsLoop V (idx + L) rem pref rest

/-- Exact run-length Kemeny functional for creation codes `false :: expandRuns tailRuns`. -/
def kemenyRuns (tailRuns : List (Bool × ℕ)) : ℚ :=
  (runsLen tailRuns : ℚ) +
    runsLoop (runsVolumeFrom 1 tailRuns : ℚ) 1 (runsCountTrue tailRuns) 0 tailRuns

private theorem expandRuns_length (rs : List (Bool × ℕ)) :
    (expandRuns rs).length = runsLen rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp [expandRuns, runsLen, ih]

private theorem expandRuns_countTrue (rs : List (Bool × ℕ)) :
    (expandRuns rs).count true = runsCountTrue rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    cases b <;> simp [expandRuns, runsCountTrue, List.count_replicate, ih]

private theorem codeVolumeFrom_expandRuns (idx : ℕ) (rs : List (Bool × ℕ)) :
    codeVolumeFrom idx (expandRuns rs) = runsVolumeFrom idx rs := by
  induction rs generalizing idx with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    cases b with
    | false =>
      simp only [expandRuns, runsVolumeFrom, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [codeVolumeFrom_replicate_false, ih]
    | true =>
      simp only [expandRuns, runsVolumeFrom, ↓reduceIte]
      rw [codeVolumeFrom_replicate_true, ih]

private theorem kemenyLoop_expandRuns (V : ℚ) (idx rem pref : ℕ) (rs : List (Bool × ℕ))
    (hrem : runsCountTrue rs ≤ rem) :
    kemenyLoop V idx rem pref (expandRuns rs) = runsLoop V idx rem pref rs := by
  induction rs generalizing idx rem pref with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    cases b with
    | false =>
      simp only [runsCountTrue, Bool.false_eq_true, ↓reduceIte, zero_add] at hrem
      simp only [expandRuns, runsLoop, Bool.false_eq_true, ↓reduceIte]
      rw [kemenyLoop_replicate_false, ih (idx + L) rem pref hrem]
    | true =>
      simp only [runsCountTrue, ↓reduceIte] at hrem
      simp only [expandRuns, runsLoop, ↓reduceIte]
      rw [kemenyLoop_replicate_true V idx rem pref L (expandRuns rest) (by omega),
        ih (idx + L) (rem - L) (pref + L * idx + L * (L - 1) / 2) (by omega)]

/-- Exact kernel-checked run-length evaluation identity:
`kemenyCode (false :: expandRuns tailRuns) = kemenyRuns tailRuns` for arbitrary
run-length specifications `tailRuns`. -/
theorem kemenyCode_expandRuns (tailRuns : List (Bool × ℕ)) :
    kemenyCode (false :: expandRuns tailRuns) = kemenyRuns tailRuns := by
  rw [kemenyCode, List.tail_cons, codeVolume, List.tail_cons, expandRuns_length,
    expandRuns_countTrue, codeVolumeFrom_expandRuns, kemenyRuns,
    kemenyLoop_expandRuns _ 1 (runsCountTrue tailRuns) 0 tailRuns (Nat.le_refl _)]

private theorem expandRuns_append (rs₁ rs₂ : List (Bool × ℕ)) :
    expandRuns (rs₁ ++ rs₂) = expandRuns rs₁ ++ expandRuns rs₂ := by
  induction rs₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp [expandRuns, ih, List.append_assoc]

private theorem valid_expandRuns_snoc_true (rs : List (Bool × ℕ)) (k : ℕ) :
    ValidThresholdCode (false :: expandRuns (rs ++ [(true, k + 1)])) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_cons, expandRuns_length]
    have hlen : runsLen (rs ++ [(true, k + 1)]) = runsLen rs + (k + 1) := by
      induction rs with
      | nil => simp [runsLen]
      | cons p tl ih => rcases p with ⟨b, L⟩; simp [runsLen, ih]; omega
    omega
  · rw [expandRuns_append]
    have hlast : (expandRuns [(true, k + 1)]).getLast? = some true := by
      simp only [expandRuns, List.append_nil]
      exact getLast?_replicate_succ k true
    have hne : expandRuns [(true, k + 1)] ≠ [] := by simp [expandRuns]
    rw [List.getLast?_cons, List.getLast?_append_of_ne_nil _ hne, hlast]
    rfl

/-- Replace the 2-bit window at positions `(i, i + 1)` with `(b₁, b₂)`.
Intended domain: interior indices `i + 1 < c.length` (so the total length
remains `c.length`; at out-of-range indices `i >= c.length`, `c.take i ++ [b₁, b₂]`
appends two bits). -/
def edit2Window (c : List Bool) (i : ℕ) (b₁ b₂ : Bool) : List Bool :=
  c.take i ++ [b₁, b₂] ++ c.drop (i + 2)

/-- Exact run-length helper: replacing `[a₁, a₂]` at `pref.length` gives
`pref ++ [b₁, b₂] ++ suf`. -/
private theorem edit2Window_split (pref suf : List Bool) (a₁ a₂ b₁ b₂ : Bool) :
    edit2Window (pref ++ [a₁, a₂] ++ suf) pref.length b₁ b₂ = pref ++ [b₁, b₂] ++ suf := by
  unfold edit2Window
  have h1 : (pref ++ [a₁, a₂] ++ suf).take pref.length = pref := by
    rw [List.append_assoc, List.take_left]
  have h2 : (pref ++ [a₁, a₂] ++ suf).drop (pref.length + 2) = suf := by
    have hlen : (pref ++ [a₁, a₂]).length = pref.length + 2 := by simp
    rw [← hlen, List.drop_left]
  rw [h1, h2]

/-! ### Concrete refutation witnesses at orders `n = 329`, `341`, `48061`, and `48363` -/

/-- Order-329 witness `0 1^149 0^72 1 0^104 1^2` (breaks penultimate-1 flip and
all three 2-bit edits at `idx = 326`). -/
def runs329 : List (Bool × ℕ) := [(true, 149), (false, 72), (true, 1), (false, 104), (true, 2)]
noncomputable def code329 : List Bool := false :: expandRuns runs329
def runs329_10 : List (Bool × ℕ) := [(true, 149), (false, 72), (true, 1), (false, 103), (true, 1), (false, 1), (true, 1)]
def runs329_11 : List (Bool × ℕ) := [(true, 149), (false, 72), (true, 1), (false, 103), (true, 3)]
def runs329_00 : List (Bool × ℕ) := [(true, 149), (false, 72), (true, 1), (false, 105), (true, 1)]

/-- Order-341 unique-hub witness `0 1^156 0^77 1 0^103 1 0 1` (breaks all three
2-bit edits at `idx = 337`). -/
def runs341 : List (Bool × ℕ) := [(true, 156), (false, 77), (true, 1), (false, 103), (true, 1), (false, 1), (true, 1)]
noncomputable def code341 : List Bool := false :: expandRuns runs341
def runs341_10 : List (Bool × ℕ) := [(true, 156), (false, 77), (true, 1), (false, 102), (true, 1), (false, 2), (true, 1)]
def runs341_11 : List (Bool × ℕ) := [(true, 156), (false, 77), (true, 1), (false, 102), (true, 2), (false, 1), (true, 1)]
def runs341_00 : List (Bool × ℕ) := [(true, 156), (false, 77), (true, 1), (false, 105), (true, 1)]

/-- Explicit kernel-certified first-window counterexample witness (`n = 48061`):
`0 1^1365 0^414 1^382 0 1^2 0^45895 1` (interior `01` windows at `1779` and
`2162`; no exhaustive minimality proof over smaller orders is supplied in this
file). -/
def runs48061 : List (Bool × ℕ) := [(true, 1365), (false, 414), (true, 382), (false, 1), (true, 2), (false, 45895), (true, 1)]
noncomputable def code48061 : List Bool := false :: expandRuns runs48061
def runs48061_w1_10 : List (Bool × ℕ) := [(true, 1365), (false, 413), (true, 1), (false, 1), (true, 381), (false, 1), (true, 2), (false, 45895), (true, 1)]
def runs48061_w1_11 : List (Bool × ℕ) := [(true, 1365), (false, 413), (true, 383), (false, 1), (true, 2), (false, 45895), (true, 1)]
def runs48061_w1_00 : List (Bool × ℕ) := [(true, 1365), (false, 415), (true, 381), (false, 1), (true, 2), (false, 45895), (true, 1)]
def runs48061_w2_10 : List (Bool × ℕ) := [(true, 1365), (false, 414), (true, 383), (false, 1), (true, 1), (false, 45895), (true, 1)]
def runs48061_w2_00 : List (Bool × ℕ) := [(true, 1365), (false, 414), (true, 382), (false, 2), (true, 1), (false, 45895), (true, 1)]
def runs48061_w2_11 : List (Bool × ℕ) := [(true, 1365), (false, 414), (true, 385), (false, 45895), (true, 1)]

/-- Explicit kernel-certified all-interior-windows counterexample witness
(`n = 48363`): `0 1^1384 0^399 1^382 0^46196 1` (unique interior `01` window at
`1783`; no exhaustive minimality proof over smaller orders is supplied in this
file). -/
def runs48363 : List (Bool × ℕ) := [(true, 1384), (false, 399), (true, 382), (false, 46196), (true, 1)]
noncomputable def code48363 : List Bool := false :: expandRuns runs48363
def runs48363_10 : List (Bool × ℕ) := [(true, 1384), (false, 398), (true, 1), (false, 1), (true, 381), (false, 46196), (true, 1)]
def runs48363_11 : List (Bool × ℕ) := [(true, 1384), (false, 398), (true, 383), (false, 46196), (true, 1)]
def runs48363_00 : List (Bool × ℕ) := [(true, 1384), (false, 400), (true, 381), (false, 46196), (true, 1)]
def runs48363_flipRight : List (Bool × ℕ) := [(true, 1384), (false, 399), (true, 381), (false, 46197), (true, 1)]
def runs48363_pineapple : List (Bool × ℕ) := [(true, 309), (false, 48052), (true, 1)]

private theorem replicate_split_right (n : ℕ) (b : Bool) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

private theorem code48363_edit2_eqs :
    edit2Window code48363 1783 true false = false :: expandRuns runs48363_10 ∧
    edit2Window code48363 1783 true true = false :: expandRuns runs48363_11 ∧
    edit2Window code48363 1783 false false = false :: expandRuns runs48363_00 ∧
    false :: expandRuns runs48363_pineapple = pineappleCode 48363 310 := by
  let pref := false :: (List.replicate 1384 true ++ List.replicate 398 false)
  let suf := List.replicate 381 true ++ (List.replicate 46196 false ++ [true])
  have hprefLen : pref.length = 1783 := by
    simp only [pref, List.length_cons, List.length_append, List.length_replicate]
  have hbase : code48363 = pref ++ [false, true] ++ suf := by
    simp only [code48363, runs48363, expandRuns, pref, suf, List.append_nil]
    rw [replicate_split_right 398 false, List.replicate_succ (a := true) (n := 381),
      List.replicate_one]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h10 : false :: expandRuns runs48363_10 = pref ++ [true, false] ++ suf := by
    simp only [runs48363_10, expandRuns, pref, suf, List.append_nil, List.replicate_one,
      List.cons_append, List.nil_append, List.append_assoc]
  have h11 : false :: expandRuns runs48363_11 = pref ++ [true, true] ++ suf := by
    simp only [runs48363_11, expandRuns, pref, suf, List.append_nil]
    rw [List.replicate_succ (a := true) (n := 382), List.replicate_succ (a := true) (n := 381),
      List.replicate_one]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h00 : false :: expandRuns runs48363_00 = pref ++ [false, false] ++ suf := by
    simp only [runs48363_00, expandRuns, pref, suf, List.append_nil]
    rw [replicate_split_right 399 false, replicate_split_right 398 false, List.replicate_one]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbase, ← hprefLen, edit2Window_split, h10]
  · rw [hbase, ← hprefLen, edit2Window_split, h11]
  · rw [hbase, ← hprefLen, edit2Window_split, h00]
  · simp only [runs48363_pineapple, expandRuns, pineappleCode, List.append_nil,
      List.replicate_one, List.cons_append, List.nil_append, List.append_assoc]

/-- `code48363` has exact length `48363` and `idx = 1783` is its UNIQUE interior
`01` window (`0 < i` and `i + 2 < 48363`). -/
theorem code48363_unique_interior_01_window :
    code48363.length = 48363 ∧
    code48363[1783]? = some false ∧
    code48363[1784]? = some true ∧
    (∀ i, 0 < i → i + 2 < code48363.length →
      code48363[i]? = some false → code48363[i + 1]? = some true → i = 1783) := by
  have hlen : code48363.length = 48363 := by
    simp only [code48363, List.length_cons, expandRuns_length, runs48363, runsLen]
  have hget : ∀ k, k < 48363 →
      code48363[k]? = some (if (1 ≤ k ∧ k ≤ 1384) ∨ (1784 ≤ k ∧ k ≤ 2165) ∨ k = 48362 then true else false) := by
    intro k hk
    cases k with
    | zero =>
      simp only [code48363, List.getElem?_cons_zero]
      decide
    | succ j =>
      simp only [code48363, List.getElem?_cons_succ, runs48363, expandRuns, List.append_nil]
      by_cases h1 : j < 1384
      · rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact h1),
          List.getElem?_replicate, ite_eq_left h1]
        have hcond : (1 ≤ j + 1 ∧ j + 1 ≤ 1384) ∨ (1784 ≤ j + 1 ∧ j + 1 ≤ 2165) ∨ j + 1 = 48362 :=
          Or.inl ⟨by omega, by omega⟩
        rw [ite_eq_left hcond]
      · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
        simp only [List.length_replicate]
        by_cases h2 : j - 1384 < 399
        · rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact h2),
            List.getElem?_replicate, ite_eq_left h2]
          have hcond : ¬ ((1 ≤ j + 1 ∧ j + 1 ≤ 1384) ∨ (1784 ≤ j + 1 ∧ j + 1 ≤ 2165) ∨ j + 1 = 48362) := by
            omega
          rw [ite_eq_right hcond]
        · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
          simp only [List.length_replicate]
          by_cases h3 : j - 1384 - 399 < 382
          · rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact h3),
              List.getElem?_replicate, ite_eq_left h3]
            have hcond : (1 ≤ j + 1 ∧ j + 1 ≤ 1384) ∨ (1784 ≤ j + 1 ∧ j + 1 ≤ 2165) ∨ j + 1 = 48362 :=
              Or.inr (Or.inl ⟨by omega, by omega⟩)
            rw [ite_eq_left hcond]
          · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
            simp only [List.length_replicate]
            by_cases h4 : j - 1384 - 399 - 382 < 46196
            · rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact h4),
                List.getElem?_replicate, ite_eq_left h4]
              have hcond : ¬ ((1 ≤ j + 1 ∧ j + 1 ≤ 1384) ∨ (1784 ≤ j + 1 ∧ j + 1 ≤ 2165) ∨ j + 1 = 48362) := by
                omega
              rw [ite_eq_right hcond]
            · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
              simp only [List.length_replicate]
              have hlastIdx : j - 1384 - 399 - 382 - 46196 = 0 := by omega
              have hcond : (1 ≤ j + 1 ∧ j + 1 ≤ 1384) ∨ (1784 ≤ j + 1 ∧ j + 1 ≤ 2165) ∨ j + 1 = 48362 :=
                Or.inr (Or.inr (by omega))
              rw [hlastIdx, List.replicate_one, List.getElem?_cons_zero, ite_eq_left hcond]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · rw [hget 1783 (by omega)]; decide
  · rw [hget 1784 (by omega)]; decide
  · intro i hi0 hiLt hbi hbi1
    rw [hget i (by omega)] at hbi
    rw [hget (i + 1) (by omega)] at hbi1
    by_cases hc0 : (1 ≤ i ∧ i ≤ 1384) ∨ (1784 ≤ i ∧ i ≤ 2165) ∨ i = 48362
    · rw [ite_eq_left hc0] at hbi
      exact absurd hbi (by decide)
    · by_cases hc1 : (1 ≤ i + 1 ∧ i + 1 ≤ 1384) ∨ (1784 ≤ i + 1 ∧ i + 1 ≤ 2165) ∨ i + 1 = 48362
      · omega
      · rw [ite_eq_right hc1] at hbi1
        exact absurd hbi1 (by decide)

/-- **Kernel-Verified Refutations of Local 2-Bit `01`-Window Ascent Heuristics
(`n = 329`, `341`, `48061`, and `48363`, Zero `native_decide`):**
Certifies exact rational `graphK (thresholdGraph _)` values and strict signs:
1. `n = 329`: all three 2-bit edits at `idx = 326` (including penultimate-1 flip
   `00`) strictly decrease `graphK`.
2. `n = 341` (unique dominating vertex): all three 2-bit edits at `idx = 337`
   strictly decrease `graphK`.
3. `n = 48061`: all three 2-bit edits at its first interior `01` window
   (`idx = 1779`) strictly decrease `graphK`, whereas its second window
   (`idx = 2162`) improves under `10` and `00` (and decreases under `11`).
4. `n = 48363`: all three 2-bit edits (`edit2Window code48363 1783`) at its
   UNIQUE interior `01` window strictly decrease `graphK` (refuting even the
   existential interior-`01` 2-bit ascent conjecture), while flipping the
   rightmost bit of `1^382` to `0` strictly increases `graphK` and the
   same-order pineapple `pineappleCode 48363 310` strictly beats `code48363`
   by exact gap `1085018440933369345685559 / 9669680781988930369667`. -/
theorem local_two_bit_interior_window_refutations_and_open_six_run_frontier :
    -- 1. n = 329
    (graphK (thresholdGraph (false :: expandRuns runs329_10)) < graphK (thresholdGraph code329) ∧
      graphK (thresholdGraph (false :: expandRuns runs329_11)) < graphK (thresholdGraph code329) ∧
      graphK (thresholdGraph (false :: expandRuns runs329_00)) < graphK (thresholdGraph code329)) ∧
    -- 2. n = 341 (unique dominating vertex)
    (graphK (thresholdGraph (false :: expandRuns runs341_10)) < graphK (thresholdGraph code341) ∧
      graphK (thresholdGraph (false :: expandRuns runs341_11)) < graphK (thresholdGraph code341) ∧
      graphK (thresholdGraph (false :: expandRuns runs341_00)) < graphK (thresholdGraph code341)) ∧
    -- 3. n = 48061 (first window fails all 3; second window improves on 10 and 00)
    (graphK (thresholdGraph (false :: expandRuns runs48061_w1_10)) < graphK (thresholdGraph code48061) ∧
      graphK (thresholdGraph (false :: expandRuns runs48061_w1_11)) < graphK (thresholdGraph code48061) ∧
      graphK (thresholdGraph (false :: expandRuns runs48061_w1_00)) < graphK (thresholdGraph code48061) ∧
      graphK (thresholdGraph code48061) < graphK (thresholdGraph (false :: expandRuns runs48061_w2_10)) ∧
      graphK (thresholdGraph code48061) < graphK (thresholdGraph (false :: expandRuns runs48061_w2_00)) ∧
      graphK (thresholdGraph (false :: expandRuns runs48061_w2_11)) < graphK (thresholdGraph code48061)) ∧
    -- 4. n = 48363 (refutes existential interior-01 2-bit conjecture; beaten by bit-flip and pineapple)
    (graphK (thresholdGraph (edit2Window code48363 1783 true false)) < graphK (thresholdGraph code48363) ∧
      graphK (thresholdGraph (edit2Window code48363 1783 true true)) < graphK (thresholdGraph code48363) ∧
      graphK (thresholdGraph (edit2Window code48363 1783 false false)) < graphK (thresholdGraph code48363) ∧
      graphK (thresholdGraph code48363) < graphK (thresholdGraph (false :: expandRuns runs48363_flipRight)) ∧
      graphK (thresholdGraph (pineappleCode 48363 310)) - graphK (thresholdGraph code48363) =
        1085018440933369345685559 / 9669680781988930369667 ∧
      graphK (thresholdGraph code48363) < graphK (thresholdGraph (pineappleCode 48363 310))) := by
  have hvalid : ∀ (rs : List (Bool × ℕ)) (k : ℕ),
      graphK (thresholdGraph (false :: expandRuns (rs ++ [(true, k + 1)]))) =
        kemenyRuns (rs ++ [(true, k + 1)]) := fun rs k => by
    rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_expandRuns_snoc_true rs k), kemenyCode_expandRuns]
  have h329 : graphK (thresholdGraph code329) = kemenyRuns runs329 :=
    hvalid [(true, 149), (false, 72), (true, 1), (false, 104)] 1
  have h329_10 : graphK (thresholdGraph (false :: expandRuns runs329_10)) = kemenyRuns runs329_10 :=
    hvalid [(true, 149), (false, 72), (true, 1), (false, 103), (true, 1), (false, 1)] 0
  have h329_11 : graphK (thresholdGraph (false :: expandRuns runs329_11)) = kemenyRuns runs329_11 :=
    hvalid [(true, 149), (false, 72), (true, 1), (false, 103)] 2
  have h329_00 : graphK (thresholdGraph (false :: expandRuns runs329_00)) = kemenyRuns runs329_00 :=
    hvalid [(true, 149), (false, 72), (true, 1), (false, 105)] 0
  have h341 : graphK (thresholdGraph code341) = kemenyRuns runs341 :=
    hvalid [(true, 156), (false, 77), (true, 1), (false, 103), (true, 1), (false, 1)] 0
  have h341_10 : graphK (thresholdGraph (false :: expandRuns runs341_10)) = kemenyRuns runs341_10 :=
    hvalid [(true, 156), (false, 77), (true, 1), (false, 102), (true, 1), (false, 2)] 0
  have h341_11 : graphK (thresholdGraph (false :: expandRuns runs341_11)) = kemenyRuns runs341_11 :=
    hvalid [(true, 156), (false, 77), (true, 1), (false, 102), (true, 2), (false, 1)] 0
  have h341_00 : graphK (thresholdGraph (false :: expandRuns runs341_00)) = kemenyRuns runs341_00 :=
    hvalid [(true, 156), (false, 77), (true, 1), (false, 105)] 0
  have h48061 : graphK (thresholdGraph code48061) = kemenyRuns runs48061 :=
    hvalid [(true, 1365), (false, 414), (true, 382), (false, 1), (true, 2), (false, 45895)] 0
  have h48061_w1_10 : graphK (thresholdGraph (false :: expandRuns runs48061_w1_10)) = kemenyRuns runs48061_w1_10 :=
    hvalid [(true, 1365), (false, 413), (true, 1), (false, 1), (true, 381), (false, 1), (true, 2), (false, 45895)] 0
  have h48061_w1_11 : graphK (thresholdGraph (false :: expandRuns runs48061_w1_11)) = kemenyRuns runs48061_w1_11 :=
    hvalid [(true, 1365), (false, 413), (true, 383), (false, 1), (true, 2), (false, 45895)] 0
  have h48061_w1_00 : graphK (thresholdGraph (false :: expandRuns runs48061_w1_00)) = kemenyRuns runs48061_w1_00 :=
    hvalid [(true, 1365), (false, 415), (true, 381), (false, 1), (true, 2), (false, 45895)] 0
  have h48061_w2_10 : graphK (thresholdGraph (false :: expandRuns runs48061_w2_10)) = kemenyRuns runs48061_w2_10 :=
    hvalid [(true, 1365), (false, 414), (true, 383), (false, 1), (true, 1), (false, 45895)] 0
  have h48061_w2_00 : graphK (thresholdGraph (false :: expandRuns runs48061_w2_00)) = kemenyRuns runs48061_w2_00 :=
    hvalid [(true, 1365), (false, 414), (true, 382), (false, 2), (true, 1), (false, 45895)] 0
  have h48061_w2_11 : graphK (thresholdGraph (false :: expandRuns runs48061_w2_11)) = kemenyRuns runs48061_w2_11 :=
    hvalid [(true, 1365), (false, 414), (true, 385), (false, 45895)] 0
  have h48363 : graphK (thresholdGraph code48363) = kemenyRuns runs48363 :=
    hvalid [(true, 1384), (false, 399), (true, 382), (false, 46196)] 0
  have h48363_10 : graphK (thresholdGraph (false :: expandRuns runs48363_10)) = kemenyRuns runs48363_10 :=
    hvalid [(true, 1384), (false, 398), (true, 1), (false, 1), (true, 381), (false, 46196)] 0
  have h48363_11 : graphK (thresholdGraph (false :: expandRuns runs48363_11)) = kemenyRuns runs48363_11 :=
    hvalid [(true, 1384), (false, 398), (true, 383), (false, 46196)] 0
  have h48363_00 : graphK (thresholdGraph (false :: expandRuns runs48363_00)) = kemenyRuns runs48363_00 :=
    hvalid [(true, 1384), (false, 400), (true, 381), (false, 46196)] 0
  have h48363_fr : graphK (thresholdGraph (false :: expandRuns runs48363_flipRight)) = kemenyRuns runs48363_flipRight :=
    hvalid [(true, 1384), (false, 399), (true, 381), (false, 46197)] 0
  have h48363_pin : graphK (thresholdGraph (false :: expandRuns runs48363_pineapple)) = kemenyRuns runs48363_pineapple :=
    hvalid [(true, 309), (false, 48052)] 0
  obtain ⟨he10, he11, he00, hpinEq⟩ := code48363_edit2_eqs
  rw [he10, he11, he00, ← hpinEq, h329, h329_10, h329_11, h329_00,
    h341, h341_10, h341_11, h341_00,
    h48061, h48061_w1_10, h48061_w1_11, h48061_w1_00, h48061_w2_10, h48061_w2_00, h48061_w2_11,
    h48363, h48363_10, h48363_11, h48363_00, h48363_fr, h48363_pin]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue,
      runs329, runs329_10, runs329_11, runs329_00,
      runs341, runs341_10, runs341_11, runs341_00,
      runs48061, runs48061_w1_10, runs48061_w1_11, runs48061_w1_00,
      runs48061_w2_10, runs48061_w2_00, runs48061_w2_11,
      runs48363, runs48363_10, runs48363_11, runs48363_00,
      runs48363_flipRight, runs48363_pineapple]

/-! ## Part IV. Cross-layer transfers, monomorphic master, witness, and audit -/

/-- Transfer target (`XFER.W15K38.GRAPH38`): for every valid connected threshold
creation code `code`, the `WeightedGraph` Laplacian is symmetric, annihilates
constants, equals `weightedDirichletN`, has exact degree volume matching
`graphVolQ (thresholdGraph code)`, and its random-walk Kemeny's constant
`graphK (thresholdGraph code)` equals `kemenyCode code`. -/
theorem threshold_graph_volume_and_kemeny_bridge (code : List Bool)
    (h : ValidThresholdCode code) (x : Fin code.length → ℝ) :
    let G := thresholdWeightedGraph code
    G.laplacian.IsSymm ∧
    G.laplacian *ᵥ (fun _ => (1 : ℝ)) = 0 ∧
    x ⬝ᵥ (G.laplacian *ᵥ x) = DDF.Foundations.WeightedSpectralAndBlockRayleigh.weightedDirichletN (codeConductance code) x ∧
    (∑ i : Fin code.length, G.deg i) = (graphVolQ (thresholdGraph code) : ℝ) ∧
    graphK (thresholdGraph code) = kemenyCode code := by
  obtain ⟨hsym, hones, hdir, hvol⟩ := threshold_graph_laplacian_dirichlet_and_volume code x
  refine ⟨hsym, hones, hdir, ?_, graphK_thresholdGraph_eq_kemenyCode code h⟩
  rw [hvol, graphVolQ_threshold_eq_codeVolume]
  norm_cast

/-- Transfer target (`XFER.W15K38.HITBUDGET`): for every valid connected
threshold graph of any order `n >= 2` and every starting vertex `u`, any finite
budgeted allocation strictly below `graphK (thresholdGraph code)` must
underfund the stationary expected first-passage cost `pi(v) * M(u, v)` of at
least one target vertex `v`. -/
theorem threshold_hitting_time_budget_exclusion (code : List Bool)
    (h : ValidThresholdCode code) (u : Fin code.length)
    (E : BudgetedEnvelope (Fin code.length))
    (hshort : E.budget < (graphK (thresholdGraph code) : ℝ)) :
    ∃ v : Fin code.length,
      E.allocation v <
        (graphStationary (thresholdGraph code) v * thresholdFirstHit code u v : ℝ) := by
  have hsumQ := ((thresholdGraph_firstHit_recurrence_unique_and_kemeny code h).2.2.2 u).1
  have hsumR :
      (∑ v : Fin code.length,
        (graphStationary (thresholdGraph code) v * thresholdFirstHit code u v : ℝ)) =
      (graphK (thresholdGraph code) : ℝ) := by
    exact_mod_cast hsumQ
  apply no_universal_escape E
    (fun v => (graphStationary (thresholdGraph code) v * thresholdFirstHit code u v : ℝ))
  rwa [hsumR]

/-- Transfer target (`XFER.W15K38.GAPORDER`): for every leading-`00` creation
code `c = 0^p 1 rest` (`p >= 2`, `1 <= rest.count true`), the `(1, 1)` edit
`c11` pointwise dominates `c` and weakly raises the combinatorial Rayleigh
spectral gap (`<=`), while at least one of `(c10, c11)` strictly raises
`kemenyCode`. -/
theorem leading_zero_zero_edit11_raises_spectral_gap_while_combo_ascends
    (p : ℕ) (hp : 2 ≤ p) (rest : List Bool) (hrest : 1 ≤ rest.count true) :
    let c := leadingZeroZeroCode p rest
    let c10 := leadingZeroZeroEdit10 p rest
    let c11 := leadingZeroZeroEdit11 p rest
    weightedSpectralGapN (I := Fin c.length) (codeConductance c) ≤
      weightedSpectralGapN (I := Fin c.length) (codeConductance c11) ∧
    (kemenyCode c < kemenyCode c10 ∨ kemenyCode c < kemenyCode c11) := by
  dsimp only
  refine ⟨?_, (leading_zero_zero_Q_cancelling_combo_pos p hp rest hrest).2.2⟩
  apply threshold_edge_dominance_spectral_gap_mono
  intro k _ hk
  unfold leadingZeroZeroCode at hk
  unfold leadingZeroZeroEdit11
  by_cases hlt : k < p
  · rw [List.getElem?_append_left (by simp only [List.length_replicate]; exact hlt),
      List.getElem?_replicate, ite_eq_left hlt] at hk
    exact absurd hk (by decide)
  · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)] at hk
    simp only [List.length_replicate] at hk
    rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate]
    have hkSub : k - (p - 1) = (k - p) + 1 := by omega
    rw [hkSub, List.getElem?_cons_succ]
    exact hk

/-- Existential interior `01`-window 2-bit ascent predicate on creation codes:
there exists an interior `01` window `(i, i + 1)` (`0 < i` and `i + 2 < c.length`)
at which at least one of the three 2-bit edits `10`, `11`, or `00` strictly
increases `kemenyCode`. Note that this predicate fails vacuously on codes with
no interior `01` window (such as `0101`); the kernel-certified witness
`code48363` establishes a non-vacuous failure on a code that actually possesses
an eligible interior `01` window (`i = 1783`). -/
def ExistentialInteriorWindowAscent (c : List Bool) : Prop :=
  ∃ i, 0 < i ∧ i + 2 < c.length ∧
    GetElem?.getElem? c i = some false ∧ GetElem?.getElem? c (i + 1) = some true ∧
    (kemenyCode c < kemenyCode (edit2Window c i true false) ∨
      kemenyCode c < kemenyCode (edit2Window c i true true) ∨
      kemenyCode c < kemenyCode (edit2Window c i false false))

/-- Transfer target (`XFER.W15K38.LOCALFIBER`): an order-only readout
`readout : ℕ → Prop` observing only the vertex order `c.length` cannot decide
`ExistentialInteriorWindowAscent`, witnessed at `n = 48363` by the fiber split
between `leadingZeroZeroCode 2 (List.replicate 48359 false ++ [true])` (which
possesses an interior `01` window at `i = 1` and strictly ascends via our
leading-`00` theorem) and the explicit kernel-certified witness `code48363`
(which possesses a unique interior `01` window at `i = 1783` where every 2-bit
edit strictly decreases `kemenyCode`). Note that the two witnesses use distinct
interior window indices (`1` vs. `1783`), and the archived readout receives
only vertex order `n`. -/
theorem order_and_window_cannot_readout_local_two_bit_ascent :
    ¬ ∃ readout : ℕ → Prop,
      ∀ c : List Bool, readout c.length ↔ ExistentialInteriorWindowAscent c := by
  let rest48363 : List Bool := List.replicate 48359 false ++ [true]
  let pos48363 : List Bool := leadingZeroZeroCode 2 rest48363
  have hlenPos : pos48363.length = 48363 := by
    simp only [pos48363, leadingZeroZeroCode, rest48363, List.length_append,
      List.length_replicate, List.length_cons, List.length_nil]
  have hlenNeg : code48363.length = 48363 := code48363_unique_interior_01_window.1
  have hposAsc : ExistentialInteriorWindowAscent pos48363 := by
    refine ⟨1, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [pos48363, leadingZeroZeroCode, List.replicate_succ, List.replicate_zero,
        List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    · simp only [pos48363, leadingZeroZeroCode, List.replicate_succ, List.replicate_zero,
        List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    · have hcnt : 1 ≤ rest48363.count true := by
        simp only [rest48363, List.count_append, List.count_replicate, beq_self_eq_true,
          ↓reduceIte, List.count_cons, List.count_nil]
        omega
      have hdisj := (leading_zero_zero_Q_cancelling_combo_pos 2 (Nat.le_refl 2) rest48363 hcnt).2.2
      have heq10 : edit2Window pos48363 1 true false = leadingZeroZeroEdit10 2 rest48363 := by
        have hsp := edit2Window_split [false] rest48363 false true true false
        simpa only [pos48363, leadingZeroZeroCode, leadingZeroZeroEdit10, List.replicate_succ,
          List.replicate_zero, List.cons_append, List.nil_append, List.length_singleton] using hsp
      have heq11 : edit2Window pos48363 1 true true = leadingZeroZeroEdit11 2 rest48363 := by
        have hsp := edit2Window_split [false] rest48363 false true true true
        simpa only [pos48363, leadingZeroZeroCode, leadingZeroZeroEdit11, List.replicate_succ,
          List.replicate_zero, List.cons_append, List.nil_append, List.length_singleton] using hsp
      rw [heq10, heq11]
      rcases hdisj with h10 | h11
      · exact Or.inl h10
      · exact Or.inr (Or.inl h11)
  have hnegAsc : ¬ ExistentialInteriorWindowAscent code48363 := by
    rintro ⟨i, hi0, hiLt, hbi, hbi1, hasc⟩
    have hiEq : i = 1783 := code48363_unique_interior_01_window.2.2.2 i hi0 hiLt hbi hbi1
    subst hiEq
    obtain ⟨_, _, _, ⟨hg10, hg11, hg00, _, _, _⟩⟩ :=
      local_two_bit_interior_window_refutations_and_open_six_run_frontier
    obtain ⟨he10, he11, he00, _⟩ := code48363_edit2_eqs
    have hval0 : ValidThresholdCode code48363 :=
      valid_expandRuns_snoc_true [(true, 1384), (false, 399), (true, 382), (false, 46196)] 0
    have hval10 : ValidThresholdCode (edit2Window code48363 1783 true false) := by
      rw [he10]
      exact valid_expandRuns_snoc_true
        [(true, 1384), (false, 398), (true, 1), (false, 1), (true, 381), (false, 46196)] 0
    have hval11 : ValidThresholdCode (edit2Window code48363 1783 true true) := by
      rw [he11]
      exact valid_expandRuns_snoc_true
        [(true, 1384), (false, 398), (true, 383), (false, 46196)] 0
    have hval00 : ValidThresholdCode (edit2Window code48363 1783 false false) := by
      rw [he00]
      exact valid_expandRuns_snoc_true
        [(true, 1384), (false, 400), (true, 381), (false, 46196)] 0
    rw [graphK_thresholdGraph_eq_kemenyCode _ hval10,
      graphK_thresholdGraph_eq_kemenyCode _ hval0] at hg10
    rw [graphK_thresholdGraph_eq_kemenyCode _ hval11,
      graphK_thresholdGraph_eq_kemenyCode _ hval0] at hg11
    rw [graphK_thresholdGraph_eq_kemenyCode _ hval00,
      graphK_thresholdGraph_eq_kemenyCode _ hval0] at hg00
    rcases hasc with h10 | h11 | h00
    · exact lt_asymm hg10 h10
    · exact lt_asymm hg11 h11
    · exact lt_asymm hg00 h00
  exact no_readout_of_fiber_split
    (observe := List.length) (P := ExistentialInteriorWindowAscent)
    (x := pos48363) (y := code48363) (by rw [hlenPos, hlenNeg]) hposAsc hnegAsc

/-- Transfer target (`XFER.W15K38.OPEN6RUN`): records two kernel-certified
failures of local ascent heuristics in the open `>= 6`-run regime (the
`n = 34` 6-run rightmost-interior-zero counterexample and the
`n = 48363` unique-interior-`01` 2-bit counterexample witness, both strictly
dominated by same-order pineapples), demarcating the remaining open frontier
of Breen et al. (2025) Conjecture 3.13: connected threshold graphs with `>= 6`
alternating runs and second bit `1` (`01` under the canonical leading-`0`
convention). -/
theorem open_six_run_frontier_couples_n34_and_n48363_refutations :
    kemenyCode sixRunFlip34 < kemenyCode sixRunCounterexample34 ∧
    kemenyCode sixRunSlide34 < kemenyCode sixRunCounterexample34 ∧
    kemenyCode sixRunCounterexample34 < kemenyCode (pineappleCode 34 21) ∧
    graphK (thresholdGraph (edit2Window code48363 1783 true false)) < graphK (thresholdGraph code48363) ∧
    graphK (thresholdGraph (edit2Window code48363 1783 true true)) < graphK (thresholdGraph code48363) ∧
    graphK (thresholdGraph (edit2Window code48363 1783 false false)) < graphK (thresholdGraph code48363) ∧
    graphK (thresholdGraph code48363) < graphK (thresholdGraph (pineappleCode 48363 310)) := by
  obtain ⟨_, _, ⟨_, _, _, _, _, h34Flip, h34Slide, h34Pin⟩, _, _⟩ :=
    kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample
  obtain ⟨_, _, _, ⟨h10, h11, h00, _, _, hpin⟩⟩ :=
    local_two_bit_interior_window_refutations_and_open_six_run_frontier
  exact ⟨h34Flip, h34Slide, h34Pin, h10, h11, h00, hpin⟩

/-- Eight direct pruned cross-layer transfers (`XFER.W15K38.*`) spanning all four
transfer kinds (`forbids`, `prices`, `shapes`, `leavesOpen`). -/
def wave15KemenyAllRunsTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W15K38.GRAPH38"
      .informationalQuantumSubstrate .r1_disposition
      ``threshold_graph_laplacian_dirichlet_and_volume ``threshold_graph_volume_and_kemeny_bridge .prices
      ["a discrepancy between graph-level volume / random-walk graphK and Breen et al.'s codeVolume / kemenyCode functionals"]
      "For every valid connected threshold code of order n >= 2, WeightedGraph degree volume matches graphVolQ and exact rational inversion Z = U * R proves graphK (thresholdGraph code) = kemenyCode code (volume alone does not determine graphK, e.g. 00011 and 01101 share volume 14 with graphK values 118/35 and 7/2)."
      "Closed-form rational fundamental matrices for non-threshold graphs."
      "All connected threshold creation codes of arbitrary order n >= 2."
  , ConstraintTransfer.ofNames "XFER.W15K38.FOURRUNGRAPH"
      .r1_disposition .r2_causalRole
      ``all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple
      ``all_two_run_and_four_run_threshold_graphs_strictly_dominated_in_graphK .forbids
      ["any non-pineapple 2-run or 4-run threshold graph maximizing actual random-walk Kemeny's constant graphK"]
      "Theorem 3.8 transports Wave 14 all-orders 2-run and 4-run elimination directly to graphK (thresholdGraph _)."
      "Connected threshold graphs with 6 or more alternating runs and second bit 1."
      "All 2-run and 4-run connected threshold graphs of arbitrary vertex order."
  , ConstraintTransfer.ofNames "XFER.W15K38.STARGAP"
      .r1_disposition .r2_causalRole
      ``kemenyCode_star_exact ``kemenyCode_pineapple2_sub_star_exact .forbids
      ["the star graph S_n maximizing Kemeny's constant at any order n >= 4"]
      "Exact gap kemenyCode (pineappleCode n 2) - kemenyCode S_n = (4 * n - 15) / (6 * n) > 0 for all n >= 4."
      "Which pineapple parameter r maximizes graphK at a given order n."
      "All vertex orders n >= 4."
  , ConstraintTransfer.ofNames "XFER.W15K38.SUFFIXINV"
      .informationalQuantumSubstrate .r1_disposition
      ``kemenyLoop_replicate_false ``leading_zero_zero_suffixQ_invariance .shapes
      ["prefix-dependent distortion of the suffix quadratic scalar Q across non-star leading-00 window edits"]
      "Across any non-star leading-00 code c = 0^p 1 rest (p >= 2, 1 <= rest.count true) and its (1, 0) and (1, 1) edits, the suffix contributes B_suf - Q_suf / V with identical prefix-independent B_suf and Q_suf (the star 0^(n - 1) 1 with empty rest is handled separately by STARGAP)."
      "Global monotonicity across multi-window edits inside 01-starting suffixes."
      "All non-star leading-00 connected threshold codes (p >= 2, 1 <= rest.count true) of arbitrary order and arbitrary run count."
  , ConstraintTransfer.ofNames "XFER.W15K38.HITBUDGET"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``no_universal_escape ``threshold_hitting_time_budget_exclusion .prices
      ["funding every stationary first-passage expectation pi(v) * M(u, v) on a budget below graphK"]
      "Starting-vertex invariance sum_v pi(v) * M(u, v) = graphK implies any budget strictly below graphK underfunds at least one target vertex v."
      "Which target vertex v absorbs the shortfall."
      "All connected threshold graphs of order n >= 2, arbitrary starting vertex u, and finite nonnegative budgets."
  , ConstraintTransfer.ofNames "XFER.W15K38.GAPORDER"
      .r1_disposition .r2_causalRole
      ``threshold_edge_dominance_spectral_gap_mono
      ``leading_zero_zero_edit11_raises_spectral_gap_while_combo_ascends .shapes
      ["a spectral-gap drop under the (1, 1) leading-00 edit or simultaneous Kemeny decrease under both (1, 0) and (1, 1)"]
      "The (1, 1) edit weakly raises weightedSpectralGapN while the Q-cancelling positive linear combination guarantees strict ascent in kemenyCode by either (1, 0) or (1, 1)."
      "Whether (1, 0) or (1, 1) wins at a particular suffix without checking V0."
      "All non-star leading-00 connected threshold codes with R >= 2 ones across all run counts."
  , ConstraintTransfer.ofNames "XFER.W15K38.LOCALFIBER"
      .r2_causalRole .r1_disposition
      ``no_readout_of_fiber_split ``order_and_window_cannot_readout_local_two_bit_ascent .forbids
      ["reading ExistentialInteriorWindowAscent from vertex order alone"]
      "At order n = 48363, the order-only fiber splits between the leading-00 code (strictly ascending at interior window 1) and the explicit kernel-certified witness code48363 (strictly decreasing under all three 2-bit edits at its unique interior 01 window 1783)."
      "Non-local or multi-bit ascent rules covering all 01-starting 6+-run codes."
      "Same-order creation codes at n = 48363."
  , ConstraintTransfer.ofNames "XFER.W15K38.OPEN6RUN"
      .r2_causalRole .r4_regulatoryTarget
      ``kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample
      ``open_six_run_frontier_couples_n34_and_n48363_refutations .leavesOpen
      ["a universal rightmost-interior-zero (n = 34) or 2-bit interior-01 (n = 48363) local ascent heuristic for all connected threshold graphs"]
      "Records two failed local ascent heuristics (rightmost-interior-zero flip/slide at n = 34 and all three 2-bit interior-01 edits at the kernel-certified witness n = 48363), both strictly dominated by same-order pineapples."
      "All-orders resolution of Breen et al. (2025) Conjecture 3.13 for connected threshold graphs with >= 6 alternating runs and second bit 1 (01 under the canonical leading-0 convention)."
      "Exact kernel-verified rational witness comparisons at orders 34 and 48363." ]

theorem wave15_kemeny_all_runs_transfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W15K38." 8 wave15KemenyAllRunsTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Monomorphic bundle of all public results in Kemeny Theorem 3.8 and All-Runs Elimination. -/
def Wave15KemenyAllRunsResults : Prop :=
  type_of% thresholdGraph_connected_and_pos_deg ∧
  type_of% thresholdGraph_laplacian_haarMode ∧
  type_of% thresholdFundInv_mul_and_inv ∧
  type_of% graphK_thresholdGraph_eq_kemenyCode ∧
  type_of% thresholdGraph_firstHit_recurrence_unique_and_kemeny ∧
  type_of% all_two_run_and_four_run_threshold_graphs_strictly_dominated_in_graphK ∧
  type_of% kemenyLoop_eq_suffixLin_sub_suffixQ_div ∧
  type_of% leading_zero_zero_suffixQ_invariance ∧
  type_of% leading_zero_zero_Q_cancelling_combo_pos ∧
  type_of% kemenyCode_pineapple2_sub_star_exact ∧
  type_of% all_runs_leading_zero_zero_strictly_dominated_in_graphK ∧
  type_of% every_kemeny_maximizer_starts_with_01 ∧
  type_of% every_kemeny_maximizer_second_bit_true ∧
  type_of% suffixPotential_zero_step ∧
  type_of% suffixPotential_one_step ∧
  type_of% suffixPotential_last_one ∧
  type_of% suffix_variance_identity ∧
  type_of% suffixQ_exact_and_attained_supremum ∧
  type_of% kemenyCode_expandRuns ∧
  type_of% code48363_unique_interior_01_window ∧
  type_of% local_two_bit_interior_window_refutations_and_open_six_run_frontier ∧
  type_of% threshold_graph_volume_and_kemeny_bridge ∧
  type_of% threshold_hitting_time_budget_exclusion ∧
  type_of% leading_zero_zero_edit11_raises_spectral_gap_while_combo_ascends ∧
  type_of% order_and_window_cannot_readout_local_two_bit_ascent ∧
  type_of% open_six_run_frontier_couples_n34_and_n48363_refutations ∧
  type_of% wave15_kemeny_all_runs_transfers_verified ∧
  type_of% @graphAdjQ.congr_simp ∧
  type_of% @graphDegQ.congr_simp ∧
  type_of% @graphVolQ.congr_simp ∧
  type_of% @graphStationary.congr_simp ∧
  type_of% @graphTransition.congr_simp ∧
  type_of% @graphLimit.congr_simp ∧
  type_of% @graphFundOp.congr_simp ∧
  type_of% @graphK.congr_simp ∧
  type_of% @offsetVarianceSum.eq_def ∧
  type_of% @weightedDispersionSum.eq_def

/-- Monomorphic master theorem covering every public theorem of this module. -/
theorem wave15_kemeny_theorem38_and_all_runs_elimination_master :
    Wave15KemenyAllRunsResults :=
  ⟨thresholdGraph_connected_and_pos_deg,
   thresholdGraph_laplacian_haarMode,
   thresholdFundInv_mul_and_inv,
   graphK_thresholdGraph_eq_kemenyCode,
   thresholdGraph_firstHit_recurrence_unique_and_kemeny,
   all_two_run_and_four_run_threshold_graphs_strictly_dominated_in_graphK,
   kemenyLoop_eq_suffixLin_sub_suffixQ_div,
   leading_zero_zero_suffixQ_invariance,
   leading_zero_zero_Q_cancelling_combo_pos,
   kemenyCode_pineapple2_sub_star_exact,
   all_runs_leading_zero_zero_strictly_dominated_in_graphK,
   every_kemeny_maximizer_starts_with_01,
   every_kemeny_maximizer_second_bit_true,
   suffixPotential_zero_step,
   suffixPotential_one_step,
   suffixPotential_last_one,
   suffix_variance_identity,
   suffixQ_exact_and_attained_supremum,
   kemenyCode_expandRuns,
   code48363_unique_interior_01_window,
   local_two_bit_interior_window_refutations_and_open_six_run_frontier,
   threshold_graph_volume_and_kemeny_bridge,
   threshold_hitting_time_budget_exclusion,
   leading_zero_zero_edit11_raises_spectral_gap_while_combo_ascends,
   order_and_window_cannot_readout_local_two_bit_ascent,
   open_six_run_frontier_couples_n34_and_n48363_refutations,
   wave15_kemeny_all_runs_transfers_verified,
   @graphAdjQ.congr_simp,
   @graphDegQ.congr_simp,
   @graphVolQ.congr_simp,
   @graphStationary.congr_simp,
   @graphTransition.congr_simp,
   @graphLimit.congr_simp,
   @graphFundOp.congr_simp,
   @graphK.congr_simp,
   @offsetVarianceSum.eq_def,
   @weightedDispersionSum.eq_def⟩

#ddf_witness wave15_kemeny_theorem38_and_all_runs_elimination_master :
    graphK (thresholdGraph (pineappleCode 4 2)) = kemenyCode (pineappleCode 4 2) ∧
    kemenyCode (pineappleCode 4 2) - kemenyCode (List.replicate 3 false ++ [true]) = 1 / 24 ∧
    (∃ code', code'.length = 6 ∧ code'[0]? = some false ∧ ValidThresholdCode code' ∧
      graphK (thresholdGraph [false, false, true, false, false, true]) < graphK (thresholdGraph code')) ∧
    graphK (thresholdGraph (edit2Window code48363 1783 true false)) < graphK (thresholdGraph code48363) ∧
    graphK (thresholdGraph code48363) < graphK (thresholdGraph (pineappleCode 48363 310)) := by
  obtain ⟨_, _, _, h38, _, _, _, _, _, hstar, h00, _, _, _, _, _, _, _, _, _, href, _⟩ :=
    wave15_kemeny_theorem38_and_all_runs_elimination_master
  have h1 := h38 (pineappleCode 4 2) (valid_pineappleCode 4 2)
  have h2 : kemenyCode (pineappleCode 4 2) - kemenyCode (List.replicate 3 false ++ [true]) = 1 / 24 := by
    have hgap := (hstar 4 (Nat.le_refl 4)).1
    norm_num at hgap
    exact hgap
  obtain ⟨c', hlen', h0', hval', _, hlt'⟩ :=
    h00 [false, false, true, false, false, true] (by decide) rfl rfl rfl
  exact ⟨h1, h2, ⟨c', hlen', h0', hval', hlt'⟩, href.2.2.2.1, href.2.2.2.2.2.2.2.2⟩

private def kemenyWave15ExtraCouplings : List (Lean.Name × Lean.Name) :=
  [ (``kemenyCode_fourRun_exact, ``kemenyCode_pineapple2_sub_star_exact)
  , (``pineappleCode_eq_fourRun, ``kemenyCode_pineapple2_sub_star_exact)
  , (``codeVolumeFrom_replicate_false, ``codeVolumeFrom_expandRuns)
  , (``codeVolumeFrom_replicate_true, ``codeVolumeFrom_expandRuns)
  , (``kemenyLoop_replicate_false, ``kemenyLoop_expandRuns)
  , (``kemenyLoop_replicate_true, ``kemenyLoop_expandRuns) ]

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
set_option maxHeartbeats 4000000 in
#ddf_audit_frontier_module
  ({ label := "Kemeny Theorem 38 and All-Runs Leading-00 Elimination"
     master := some ``wave15_kemeny_theorem38_and_all_runs_elimination_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.W15K38."
     expectedTransferCount := some 8
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true
     extraCouplings := kemenyWave15ExtraCouplings } : ModuleAuditConfig).withTransfers
    wave15KemenyAllRunsTransfers
