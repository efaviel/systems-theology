/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination

/-!
# Complete All-Orders Proof of Breen et al. (2025) Conjecture 3.13 for Kemeny's Constant on Connected Threshold Graphs

Part of the Divine Design Framework (DDF) in **systems theology**.

## Scope and main results

This module establishes the complete, machine-checked, all-orders proof of
**Breen, Kim, Low Fung, Mann, Parfeni, and Tedesco (2025, *Linear Algebra and
its Applications*, Vol. 709, pp. 284-313, arXiv:2310.08552) Conjecture 3.13**
for EVERY vertex order `n >= 4` and EVERY connected threshold graph, across five
parts:

1. **Part I (Head-bit invariance, combined potential `Phi`, whole-code telescoping
   Equation (1), and arbitrary-suffix affinity):**
   We prove `thresholdGraph (b :: tail) = thresholdGraph (false :: tail)` and
   `graphK (thresholdGraph (b :: tail)) = graphK (thresholdGraph (false :: tail))`,
   define the exact combined linear-and-quadratic potential
   `Phi(S, j, k, s) = 2 * s * (S - s) / (S * k * j)`, prove its exact zero-step,
   one-step, and terminal-one telescoping identities directly against `kemenyLoop`,
   derive the Whole-Code Telescoping Identity (Equation 1) in both recursive
   (`wholeCodeTeleSum`) and explicit indexed sum form over `h : Fin (R - 1)`,
   and prove exact affinity of the suffix contribution in the half-volume `S`.
2. **Part II (Exact chord-convexity Equations (2) and (3), strict 2-run
   elimination, and local 2-bit shift ascent):**
   For any prefix-shift family `0^p 1^(R - k) 0^b 1^(k - m) tail` (`p >= 1`,
   `b >= 1`, `m = tail.count true >= 1`, `m <= k <= R`), we prove the exact
   affine half-volume `S(k) = U + D + k * b > 0`, Equation (2)
   `F(k) = A + B * k + (1 / X - 1 / (X + b)) * (b * k^2 + 2 * U * D / k)`, and
   Equation (3) giving the exact strictly positive chord gap. From this single
   identity we deduce BOTH global strict 2-run elimination at endpoints `k = m`
   and `k = R` (preserving order `n` and number of ones `R` while reducing the
   alternating run count by 2) AND local 2-bit shift ascent between `k - 1` and
   `k + 1` (each differing in exactly 2 boundary bits).
3. **Part III (Complete all-orders proof of Breen et al. Conjecture 3.13,
   exact optimal pineapple selector `q*(n)`, relabeling invariance, and `n = 21` tie):**
   Using alternating run decomposition and strong induction on `runCount`, we
   reduce every normalized `ValidThresholdCode` with `>= 6` runs to a strictly
   better same-`(n, R)` code with `<= 4` runs, compose with all-orders
   2-run/4-run elimination (`ThresholdKemenyFourRunElimination`) and Theorem 3.8
   (`KemenyTheorem38AndAllRunsElimination`) plus the exact star gap, and prove:
   - `breen_conjecture_3_13_strict_domination_all_orders`: every non-pineapple
     connected threshold graph of order `n >= 4` is strictly dominated in
     `graphK` by a proper same-order pineapple `pineappleCode n r`
     (`2 <= r` and `r + 1 < n`).
   - `breen_conjecture_3_13_global_maximizer_is_pineapple`: for every `n >= 4`,
     some proper pineapple attains the global maximum of `graphK` over all
     `ValidThresholdCode`s of length `n`, and EVERY global maximizer is
     normalized-equal and graph-isomorphic to a proper pineapple.
   - `graphK_iso_invariant`, `thresholdGraph_pineappleCode_adj`, and
     `breen_conjecture_3_13_relabeled_threshold_graphs`: isomorphism invariance
     of `graphK`, explicit clique-and-pendant adjacency structure of
     `thresholdGraph (pineappleCode n r)` (clique `K_{r + 1}` plus `n - r - 1`
     pendant leaves attached to hub `n - 1`), and transport to arbitrary
     vertex-relabeled connected threshold graphs.
   - `breen_conjecture_3_13_exact_optimal_pineapple_selector` and
     `pineapple_global_maximizer_tie_at_n21`: exact all-orders optimal
     pineapple selector `optimalPineappleR n` (`q*(n) = optimalPineappleR n + 1`
     with `k = Nat.sqrt (2 * (n - 1))`, proving every global maximizer has
     `r' in {k - 1, k}` and uniqueness outside exact ties), together with the
     exact non-isomorphic global-maximum tie at `n = 21` (`r = 5`, 30 edges vs
     `r = 6`, 35 edges, both attaining `graphK = 21`).
4. **Part IV (Fixed-parameter sharpness and kernel-verified refutations of
   single-bit moves `M1..M4` up to `n = 10^9`):**
   We prove the fixed-`(n, R)` maximizer structure (`<= 4` runs with first
   `R - 1` ones consecutive), certify the `n = 20, R = 3` counterexample where
   `0 1 0 1 0^15 1` beats `pineappleCode 20 3` by exact `7 / 1265`, certify the
   `n = 6, V = 18` fixed-`(n, V)` 6-run dominance (`821 / 180` vs `79 / 18`),
   and kernel-verify (zero `native_decide`) the refutations of single-bit moves
   `M1..M4` at orders `n = 390`, `n = 604` (including the exact bit-364 gain
   `11912961211824015074837857 / 139512423707701415195056848`), and `n = 10^9`.
5. **Part V (Cross-layer transfers, monomorphic master, witness, and audit):**
   Direct-pruned `ConstraintTransfer` entries (`XFER.W16K313.*`) spanning all
   four transfer kinds, a universe-monomorphic master theorem covering every
   public theorem, `#ddf_witness`, and `#ddf_audit_frontier_module`.

## For Mathematical & Formal-Methods Researchers
**Standalone Pure-Mathematics Result:** This module is first and foremost a
complete, self-contained, machine-checked theorem of spectral graph theory and
Markov chains, resolving **Breen, Kim, Low Fung, Mann, Parfeni, and Tedesco
(2025, *Linear Algebra and its Applications*, 709:284-313) Conjecture 3.13** for
every vertex order `n >= 4` with zero `sorry`, zero `native_decide`, and zero
custom axioms. Via the exact combined potential
`Phi(S, j, k, s) = 2 * s * (S - s) / (S * k * j)`, whole-code telescoping, and
the strictly positive rational chord-gap identity on prefix-shift families
`0^p 1^(R - k) 0^b 1^(k - m) tail`, strong induction on alternating run count
proves `breen_conjecture_3_13_strict_domination_all_orders`,
`breen_conjecture_3_13_global_maximizer_is_pineapple`,
`breen_conjecture_3_13_relabeled_threshold_graphs`, and the exact optimal
pineapple clique selector `q*(n) = optimalPineappleR n + 1` with
`r' ∈ {Nat.sqrt (2 * (n - 1)) - 1, Nat.sqrt (2 * (n - 1))}` (including the exact
non-isomorphic tie at `n = 21` with `graphK = 21`). Part IV certifies fixed-`(n, R)`
and fixed-`(n, V)` counterexamples plus kernel-verified refutations of single-bit
boundary heuristics `M1..M4` up to `n = 10^9`.

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this standalone
spectral-graph-theory proof establishes the rigorous mathematical foundation
used downstream in institutional anti-capture governance: among all connected
threshold hierarchies of any size `n >= 4`, the unique worst-case topology that
maximizes stationary random-target hitting latency (`graphK`) is a pineapple
graph consisting of a tight sublinear insider clique (`Theta(sqrt(n))`) wired
through one universal gatekeeping hub to isolated peripheral leaves. Neither a
peer-connected quorum (`K_n`) nor a flat transparent hub (`S_n`) traps oversight
walks the way an opaque insider clique behind a single gatekeeper does.

### Scriptural Resonances
> Note: This module proves a standalone theorem in pure spectral graph theory.
> Scriptural references below identify structural and theological resonances with
> its downstream institutional interpretation; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **1 Samuel 8:10-18** (*"These will be the ways of the king who will reign over
  you"*): Resonates structurally with the pineapple global maximizer
  (`breen_conjecture_3_13_global_maximizer_is_pineapple`), where concentrating
  authority into a single gatekeeping hub paired with a closed insider clique
  systematically maximizes latency and opacity against peripheral accountability.
- **Proverbs 15:22** (*"Without counsel plans fail, but with many advisers they
  succeed"*): Resonates with the strict dominance of distributed peer quorums
  and flat transparency over insider-clique pineapple hierarchies.
- **1 Corinthians 13:9-12** (*"For we know in part... now we see in a mirror
  dimly"*): Resonates with the fixed-`(n, R)` and fixed-`(n, V)` fiber
  obstructions showing that coarse global summaries alone cannot read out exact
  structural maxima without inspecting the full code geometry.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

open scoped BigOperators Matrix
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)
open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination

/-! ## Part I. Head-bit invariance, combined potential `Phi`, and whole-code telescoping (Equation 1) -/

/-- The initial bit `code[0]` creates no edges in a threshold graph:
`thresholdGraph (b :: tail)` is literally equal to `thresholdGraph (false :: tail)`. -/
theorem thresholdGraph_head_invariance (b : Bool) (tail : List Bool) :
    thresholdGraph (b :: tail) = thresholdGraph (false :: tail) := by
  ext u v
  simp only [thresholdGraph]
  constructor <;> rintro ⟨hne, hadj⟩ <;> refine ⟨hne, ?_⟩
  · have hpos : 0 < max u.val v.val := by
      have hv : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm] at hadj ⊢
    simpa only [List.getElem?_cons_succ] using hadj
  · have hpos : 0 < max u.val v.val := by
      have hv : u.val ≠ v.val := fun h => hne (Fin.ext h)
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm] at hadj ⊢
    simpa only [List.getElem?_cons_succ] using hadj

private theorem graphK_congr_graph {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    @graphK n G₁ d₁ = @graphK n G₂ d₂ := by
  subst h
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  rfl

/-- Random-walk Kemeny's constant `graphK` is strictly invariant under replacing
the initial creation bit `b` with `false`. -/
theorem graphK_thresholdGraph_head_invariance (b : Bool) (tail : List Bool) :
    graphK (thresholdGraph (b :: tail)) = graphK (thresholdGraph (false :: tail)) :=
  graphK_congr_graph (thresholdGraph_head_invariance b tail)

/-- Normalization helper: `ValidThresholdCode` depends only on `code.tail` once
`code` is nonempty (`b :: tail`). -/
theorem validThresholdCode_head_iff (b : Bool) (tail : List Bool) :
    ValidThresholdCode (b :: tail) ↔ ValidThresholdCode (false :: tail) := by
  unfold ValidThresholdCode
  constructor <;> rintro ⟨hlen, hlast⟩ <;> refine ⟨by simpa using hlen, ?_⟩
  · have hne : tail ≠ [] := by intro h; simp [h] at hlen
    rw [List.getLast?_cons_of_ne_nil hne] at hlast ⊢
    exact hlast
  · have hne : tail ≠ [] := by intro h; simp [h] at hlen
    rw [List.getLast?_cons_of_ne_nil hne] at hlast ⊢
    exact hlast

/-- Exact combined linear-and-quadratic potential
`Phi(S, j, k, s) = 2 * s * (S - s) / (S * k * j)`, where `S = V / 2` is the
half-volume, `j` is the current index, `k` is the remaining count of `true`
bits, and `s` is the sum of indices of remaining `true` bits. -/
def combinedPotential (S j k s : ℚ) : ℚ :=
  2 * s * (S - s) / (S * k * j)

/-- Exact zero-step telescoping identity of `combinedPotential`:
at a `0`-bit (`b = false`) with `V = 2 * S` and `pref = S - s`, the entire
`kemenyStep` contribution equals `Phi(S, j, k, s) - Phi(S, j + 1, k, s)`. -/
theorem combinedPotential_zero_step (S j k s : ℚ)
    (hS : S ≠ 0) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) (hk : k ≠ 0) :
    ((2 * (S - s)) * (2 * S - 2 * (S - s))) / (2 * S * k) * (1 / j - 1 / (j + 1)) =
      combinedPotential S j k s - combinedPotential S (j + 1) k s := by
  unfold combinedPotential
  field_simp [hS, hj, hj1, hk]
  ring

/-- Exact non-final one-step telescoping identity of `combinedPotential`:
at a `1`-bit (`b = true`) with `k > 1`, `V = 2 * S`, `pref = S - s`, and offset
excess `D = s - k * j - k * (k - 1) / 2`, subtracting `Phi(S, j, k, s)` and
adding `Phi(S, j + 1, k - 1, s - j)` leaves exactly
`(3 * j + k - 1) / (2 * S) + (2 * D * (S - D) / (S * k * (k - 1)) - 1) / (j + k)`. -/
theorem combinedPotential_one_step (S j k s : ℚ)
    (hS : S ≠ 0) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) (hk : k ≠ 0) (hk1 : k - 1 ≠ 0) (hjk : j + k ≠ 0) :
    let w : ℚ := 2 * (S - s) - j * (j - 1)
    let D : ℚ := s - k * j - k * (k - 1) / 2
    (w * (2 * S - w)) / (2 * S * (j + k)) * (1 / j - 1 / (j + 1)) - 1 / (j + k) -
      combinedPotential S j k s + combinedPotential S (j + 1) (k - 1) (s - j) =
      (3 * j + k - 1) / (2 * S) + (2 * D * (S - D) / (S * k * (k - 1)) - 1) / (j + k) := by
  dsimp only
  unfold combinedPotential
  field_simp [hS, hj, hj1, hk, hk1, hjk]
  ring

/-- Exact terminal one-step telescoping identity of `combinedPotential`:
at the final `1`-bit (`k = 1`, `s = j`, `pref = S - j`), subtracting
`Phi(S, j, 1, j)` leaves `-2 + 3 * j / (2 * S)`. -/
theorem combinedPotential_last_one (S j : ℚ)
    (hS : S ≠ 0) (hj : j ≠ 0) (hj1 : j + 1 ≠ 0) :
    let w : ℚ := 2 * (S - j) - j * (j - 1)
    (w * (2 * S - w)) / (2 * S * (j + 1)) * (1 / j - 1 / (j + 1)) - 1 / (j + 1) -
      combinedPotential S j 1 j =
      -2 + 3 * j / (2 * S) := by
  dsimp only
  unfold combinedPotential
  field_simp [hS, hj, hj1]
  ring

/-- Zero-based positions of all `true` bits in a binary list starting at `idx`. -/
def onePositionsFrom (idx : ℕ) : List Bool → List ℕ
  | [] => []
  | b :: rest => if b then idx :: onePositionsFrom (idx + 1) rest else onePositionsFrom (idx + 1) rest

/-- Recursive whole-code telescoped sum over all non-final `1`-positions
`p_1 < ... < p_R`:
`∑_{h = 1}^{R - 1} (2 * D_h * (S - D_h) / (k_h * (k_h - 1)) - S) / (p_h + k_h)`. -/
def wholeCodeTeleSum (S : ℚ) : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | j :: rest =>
    let k : ℚ := (rest.length + 1 : ℕ)
    let s : ℚ := ((j :: rest).sum : ℚ)
    let D : ℚ := s - k * (j : ℚ) - k * (k - 1) / 2
    (2 * D * (S - D) / (k * (k - 1)) - S) / ((j : ℚ) + k) + wholeCodeTeleSum S rest

/-- `S`-linear coefficient of `wholeCodeTeleSum S ps`. -/
def wholeCodeTeleSlope : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | j :: rest =>
    let k : ℚ := (rest.length + 1 : ℕ)
    let s : ℚ := ((j :: rest).sum : ℚ)
    let D : ℚ := s - k * (j : ℚ) - k * (k - 1) / 2
    (2 * D / (k * (k - 1)) - 1) / ((j : ℚ) + k) + wholeCodeTeleSlope rest

/-- `S`-constant term of `wholeCodeTeleSum S ps`. -/
def wholeCodeTeleConst : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | j :: rest =>
    let k : ℚ := (rest.length + 1 : ℕ)
    let s : ℚ := ((j :: rest).sum : ℚ)
    let D : ℚ := s - k * (j : ℚ) - k * (k - 1) / 2
    (-(2 * D ^ 2) / (k * (k - 1))) / ((j : ℚ) + k) + wholeCodeTeleConst rest

/-- Exact affinity of `wholeCodeTeleSum S ps` in the half-volume `S`. -/
theorem wholeCodeTeleSum_affine (S : ℚ) (ps : List ℕ) :
    wholeCodeTeleSum S ps = wholeCodeTeleSlope ps * S + wholeCodeTeleConst ps := by
  induction ps with
  | nil => simp [wholeCodeTeleSum, wholeCodeTeleSlope, wholeCodeTeleConst]
  | cons j rest ih =>
    cases rest with
    | nil => simp [wholeCodeTeleSum, wholeCodeTeleSlope, wholeCodeTeleConst]
    | cons j' tl =>
      simp only [wholeCodeTeleSum, wholeCodeTeleSlope, wholeCodeTeleConst] at ih ⊢
      rw [ih]
      ring

private theorem onePositionsFrom_length (idx : ℕ) (cs : List Bool) :
    (onePositionsFrom idx cs).length = cs.count true := by
  induction cs generalizing idx with
  | nil => simp [onePositionsFrom]
  | cons b rest ih =>
    cases b <;> simp [onePositionsFrom, ih]

private theorem onePositionsFrom_sum (idx : ℕ) (cs : List Bool) :
    (onePositionsFrom idx cs).sum = prefixSumFrom idx cs := by
  induction cs generalizing idx with
  | nil => simp [onePositionsFrom, prefixSumFrom]
  | cons b rest ih =>
    cases b <;> simp [onePositionsFrom, prefixSumFrom, ih]

private theorem codeVolumeFrom_eq_two_mul_onePositionsFrom_sum (idx : ℕ) (cs : List Bool) :
    codeVolumeFrom idx cs = 2 * (onePositionsFrom idx cs).sum := by
  induction cs generalizing idx with
  | nil => simp [codeVolumeFrom, onePositionsFrom]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [codeVolumeFrom, onePositionsFrom, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih (idx + 1)
    | true =>
      simp only [codeVolumeFrom, onePositionsFrom, ↓reduceIte, List.sum_cons]
      rw [ih (idx + 1)]
      ring

private theorem onePositionsFrom_append (idx : ℕ) (xs ys : List Bool) :
    onePositionsFrom idx (xs ++ ys) =
      onePositionsFrom idx xs ++ onePositionsFrom (idx + xs.length) ys := by
  induction xs generalizing idx with
  | nil => simp [onePositionsFrom]
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [List.cons_append, onePositionsFrom, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [ih (idx + 1)]
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [hidx]
    | true =>
      simp only [List.cons_append, onePositionsFrom, ↓reduceIte, List.length_cons,
        List.cons_append]
      rw [ih (idx + 1)]
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [hidx]

private theorem onePositionsFrom_replicate_false (idx L : ℕ) :
    onePositionsFrom idx (List.replicate L false) = [] := by
  induction L generalizing idx with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, onePositionsFrom, ite_eq_right (by decide)]
    exact ih (idx + 1)

private theorem onePositionsFrom_replicate_true (idx L : ℕ) :
    onePositionsFrom idx (List.replicate L true) = List.range' idx L := by
  induction L generalizing idx with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, onePositionsFrom, ite_eq_left rfl, List.range'_succ, ih]

private theorem onePositionsFrom_ne_nil_of_getLast (idx : ℕ) (cs : List Bool)
    (hlast : cs.getLast? = some true) :
    onePositionsFrom idx cs ≠ [] := by
  have hmem : true ∈ cs := List.mem_of_getLast? hlast
  have hcnt : 0 < cs.count true := List.count_pos_iff.mpr hmem
  intro hnil
  have hlen := onePositionsFrom_length idx cs
  rw [hnil] at hlen
  simp at hlen
  omega

private theorem kemenyLoop_wholeCode_telescope (S : ℚ) (hS : S ≠ 0) (idx pref : ℕ) (cs : List Bool)
    (hidx : 1 ≤ idx) (hlast : cs.getLast? = some true)
    (hvol : 2 * S = ((2 * pref + codeVolumeFrom idx cs : ℕ) : ℚ)) :
    let ps := onePositionsFrom idx cs
    let k : ℚ := (ps.length : ℚ)
    let s : ℚ := (ps.sum : ℚ)
    S * kemenyLoop (2 * S) idx (cs.count true) pref cs =
      S * combinedPotential S (idx : ℚ) k s + 3 * s / 2 - 2 * S +
        k * (k - 1) / 4 + wholeCodeTeleSum S ps := by
  induction cs generalizing idx pref with
  | nil => simp at hlast
  | cons b rest ih =>
    dsimp only
    cases b with
    | false =>
      have hrestNe : rest ≠ [] := by intro h; subst h; simp at hlast
      have hrestLast : rest.getLast? = some true := by
        simpa only [List.getLast?_cons_of_ne_nil hrestNe] using hlast
      have hcnt : (false :: rest).count true = rest.count true := by simp
      have hps : onePositionsFrom idx (false :: rest) = onePositionsFrom (idx + 1) rest := by
        simp [onePositionsFrom]
      have hvol' : 2 * S = ((2 * pref + codeVolumeFrom (idx + 1) rest : ℕ) : ℚ) := by
        simpa [codeVolumeFrom] using hvol
      have hih := ih (idx + 1) pref (by omega) hrestLast hvol'
      dsimp only at hih
      rw [kemenyLoop, ite_eq_right (by decide), mul_add, hcnt, hih, hps]
      set ps := onePositionsFrom (idx + 1) rest
      set k : ℚ := (ps.length : ℚ)
      set s : ℚ := (ps.sum : ℚ)
      have hpsNe : ps ≠ [] := onePositionsFrom_ne_nil_of_getLast (idx + 1) rest hrestLast
      have hkPos : (0 : ℚ) < k := by
        dsimp only [k]
        have : 0 < ps.length := List.length_pos_iff.mpr hpsNe
        exact_mod_cast this
      have hidxPos : (0 : ℚ) < (idx : ℚ) := by exact_mod_cast hidx
      have hidx1Pos : (0 : ℚ) < (idx : ℚ) + 1 := by linarith
      have hprefEq : (pref : ℚ) = S - s := by
        rw [codeVolumeFrom_eq_two_mul_onePositionsFrom_sum] at hvol'
        have hcast : 2 * S = 2 * (pref : ℚ) + 2 * s := by
          dsimp only [s, ps]
          simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hvol'
        linarith
      have hcastCnt : ((rest.count true : ℕ) : ℚ) = k := by
        dsimp only [k, ps]; rw [onePositionsFrom_length]
      have hcastIdx1 : ((idx + 1 : ℕ) : ℚ) = (idx : ℚ) + 1 := by push_cast; ring
      have hstep : S * kemenyStep (2 * S) idx (rest.count true) pref false =
          S * combinedPotential S (idx : ℚ) k s - S * combinedPotential S ((idx + 1 : ℕ) : ℚ) k s := by
        simp only [kemenyStep, Bool.false_eq_true, ↓reduceIte, hcastCnt, hprefEq, hcastIdx1]
        have hz := combinedPotential_zero_step S (idx : ℚ) k s hS (ne_of_gt hidxPos)
          (ne_of_gt hidx1Pos) (ne_of_gt hkPos)
        calc S * (2 * (S - s) * (2 * S - 2 * (S - s)) / (2 * S * k) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1)))
            = S * (combinedPotential S (idx : ℚ) k s - combinedPotential S ((idx : ℚ) + 1) k s) := by rw [hz]
          _ = S * combinedPotential S (idx : ℚ) k s - S * combinedPotential S ((idx : ℚ) + 1) k s := by ring
      rw [hstep]
      ring
    | true =>
      cases rest with
      | nil =>
        simp only [kemenyLoop, add_zero, onePositionsFrom, ↓reduceIte,
          List.length_singleton, List.sum_cons, List.sum_nil, add_zero, wholeCodeTeleSum,
          List.count_cons_self, List.count_nil, Nat.cast_one]
        have hidxPos : (0 : ℚ) < (idx : ℚ) := by exact_mod_cast hidx
        have hidx1Pos : (0 : ℚ) < (idx : ℚ) + 1 := by linarith
        have hprefEq : (pref : ℚ) = S - (idx : ℚ) := by
          simp only [codeVolumeFrom, ↓reduceIte, add_zero] at hvol
          push_cast at hvol
          linarith
        have hstep := combinedPotential_last_one S (idx : ℚ) hS (ne_of_gt hidxPos) (ne_of_gt hidx1Pos)
        dsimp only at hstep
        have hmul : S * kemenyStep (2 * S) idx 1 pref true =
            S * combinedPotential S (idx : ℚ) 1 (idx : ℚ) + 3 * (idx : ℚ) / 2 - 2 * S := by
          simp only [kemenyStep, ↓reduceIte, hprefEq, Nat.cast_one]
          have h1 : S * (((2 * (S - (idx : ℚ)) - (idx : ℚ) * ((idx : ℚ) - 1)) *
              (2 * S - (2 * (S - (idx : ℚ)) - (idx : ℚ) * ((idx : ℚ) - 1))) /
                (2 * S * ((idx : ℚ) + 1)) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1)) -
              1 / ((idx : ℚ) + 1)) - combinedPotential S (idx : ℚ) 1 (idx : ℚ)) =
              S * (-2 + 3 * (idx : ℚ) / (2 * S)) := by rw [hstep]
          have h2 : S * (-2 + 3 * (idx : ℚ) / (2 * S)) = 3 * (idx : ℚ) / 2 - 2 * S := by
            field_simp [hS]; ring
          linarith
        have hzero : (1 : ℚ) * ((1 : ℚ) - 1) / 4 = 0 := by ring
        linarith
      | cons c tl =>
        set rest := c :: tl
        have hrestNe : rest ≠ [] := by simp [rest]
        have hrestLast : rest.getLast? = some true := by
          simpa only [List.getLast?_cons_of_ne_nil hrestNe] using hlast
        have hcnt : (true :: rest).count true = rest.count true + 1 := by simp
        have hcntSub : (true :: rest).count true - 1 = rest.count true := by simp
        have hvol' : 2 * S = ((2 * (pref + idx) + codeVolumeFrom (idx + 1) rest : ℕ) : ℚ) := by
          have hnat : 2 * (pref + idx) + codeVolumeFrom (idx + 1) rest =
              2 * pref + codeVolumeFrom idx (true :: rest) := by
            simp only [codeVolumeFrom, ↓reduceIte]; ring
          rw [hnat]
          exact hvol
        have hih := ih (idx + 1) (pref + idx) (by omega) hrestLast hvol'
        dsimp only at hih
        rw [kemenyLoop, ite_eq_left rfl, mul_add, hcntSub, hih]
        set ps' := onePositionsFrom (idx + 1) rest
        have hps'Ne : ps' ≠ [] := onePositionsFrom_ne_nil_of_getLast (idx + 1) rest hrestLast
        cases hps'Eq : ps' with
        | nil => exact absurd hps'Eq hps'Ne
        | cons j' tl' =>
          have hps : onePositionsFrom idx (true :: rest) = idx :: (j' :: tl') := by
            simp only [onePositionsFrom, ↓reduceIte]
            exact congrArg (List.cons idx) hps'Eq
          rw [hps]
          set k' : ℚ := ((j' :: tl').length : ℚ)
          set s' : ℚ := ((j' :: tl').sum : ℚ)
          set k : ℚ := k' + 1
          set s : ℚ := (idx : ℚ) + s'
          have hk'Pos : (0 : ℚ) < k' := by dsimp only [k']; simp; positivity
          have hkPos : (0 : ℚ) < k := by linarith
          have hk1Pos : (0 : ℚ) < k - 1 := by linarith
          have hidxPos : (0 : ℚ) < (idx : ℚ) := by exact_mod_cast hidx
          have hidx1Pos : (0 : ℚ) < (idx : ℚ) + 1 := by linarith
          have hjkPos : (0 : ℚ) < (idx : ℚ) + k := by linarith
          have hprefEq : (pref : ℚ) = S - s := by
            have hv := hvol
            rw [codeVolumeFrom_eq_two_mul_onePositionsFrom_sum, hps, List.sum_cons] at hv
            have hcast : 2 * S = 2 * (pref : ℚ) + 2 * s := by
              dsimp only [s, s']
              simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hv
              linarith
            linarith
          have hcastCnt : (((true :: rest).count true : ℕ) : ℚ) = k := by
            rw [hcnt]
            have hlen := onePositionsFrom_length (idx + 1) rest
            change (ps'.length : ℕ) = rest.count true at hlen
            rw [hps'Eq] at hlen
            dsimp only [k, k']
            rw [← hlen]
            push_cast
            ring
          have hcastIdx1 : ((idx + 1 : ℕ) : ℚ) = (idx : ℚ) + 1 := by push_cast; ring
          have hone := combinedPotential_one_step S (idx : ℚ) k s hS
            (ne_of_gt hidxPos) (ne_of_gt hidx1Pos) (ne_of_gt hkPos) (ne_of_gt hk1Pos) (ne_of_gt hjkPos)
          dsimp only at hone
          have hkm1 : k - 1 = k' := by ring
          have hsj : s - (idx : ℚ) = s' := by ring
          have hstepMul :
              S * kemenyStep (2 * S) idx ((true :: rest).count true) pref true =
                S * combinedPotential S (idx : ℚ) k s -
                  S * combinedPotential S ((idx : ℚ) + 1) k' s' +
                (3 * (idx : ℚ) + k - 1) / 2 +
                (2 * (s - k * (idx : ℚ) - k * (k - 1) / 2) *
                    (S - (s - k * (idx : ℚ) - k * (k - 1) / 2)) / (k * (k - 1)) - S) /
                  ((idx : ℚ) + k) := by
            simp only [kemenyStep, ↓reduceIte, hcastCnt, hprefEq]
            have hS1 : S * (((2 * (S - s) - (idx : ℚ) * ((idx : ℚ) - 1)) *
                (2 * S - (2 * (S - s) - (idx : ℚ) * ((idx : ℚ) - 1))) /
                  (2 * S * ((idx : ℚ) + k)) * (1 / (idx : ℚ) - 1 / ((idx : ℚ) + 1)) -
                1 / ((idx : ℚ) + k)) -
                combinedPotential S (idx : ℚ) k s + combinedPotential S ((idx : ℚ) + 1) (k - 1) (s - (idx : ℚ))) =
                S * ((3 * (idx : ℚ) + k - 1) / (2 * S) +
                  (2 * (s - k * (idx : ℚ) - k * (k - 1) / 2) *
                      (S - (s - k * (idx : ℚ) - k * (k - 1) / 2)) / (S * k * (k - 1)) - 1) /
                    ((idx : ℚ) + k)) := by rw [hone]
            have hS2 : S * ((3 * (idx : ℚ) + k - 1) / (2 * S) +
                (2 * (s - k * (idx : ℚ) - k * (k - 1) / 2) *
                    (S - (s - k * (idx : ℚ) - k * (k - 1) / 2)) / (S * k * (k - 1)) - 1) /
                  ((idx : ℚ) + k)) =
                (3 * (idx : ℚ) + k - 1) / 2 +
                (2 * (s - k * (idx : ℚ) - k * (k - 1) / 2) *
                    (S - (s - k * (idx : ℚ) - k * (k - 1) / 2)) / (k * (k - 1)) - S) /
                  ((idx : ℚ) + k) := by
              field_simp [hS, ne_of_gt hkPos, ne_of_gt hk1Pos, ne_of_gt hjkPos]
            have hcomb := hS1.trans hS2
            have hphi : combinedPotential S ((idx : ℚ) + 1) (k - 1) (s - (idx : ℚ)) =
                combinedPotential S ((idx : ℚ) + 1) k' s' := by rw [hkm1, hsj]
            rw [hphi] at hcomb
            linarith
          have hpsLen : ((idx :: j' :: tl').length : ℚ) = k := by
            dsimp only [k, k']; simp
          have hpsSum : ((idx :: j' :: tl').sum : ℚ) = s := by
            dsimp only [s, s']; simp
          rw [hcastIdx1, hstepMul, hpsLen, hpsSum]
          simp only [wholeCodeTeleSum]
          have hcastK : (((j' :: tl').length + 1 : ℕ) : ℚ) = k := by
            dsimp only [k, k']; push_cast; ring
          have hcastS : (((idx :: j' :: tl').sum : ℕ) : ℚ) = s := hpsSum
          rw [hcastK, hcastS]
          have hkk : (3 * (idx : ℚ) + k - 1) / 2 + (3 * s' / 2 - 2 * S + k' * (k' - 1) / 4) =
              3 * s / 2 - 2 * S + k * (k - 1) / 4 := by
            dsimp only [k, s]; ring
          linarith

/-- **Whole-Code Telescoping Identity (Equation 1, recursive form):**
For every `ValidThresholdCode code` (`2 <= code.length`, `code.getLast? = some true`),
with `ps := onePositionsFrom 1 code.tail`, `R := ps.length`, and half-volume
`S := (ps.sum : ℚ)` (so `codeVolume code = 2 * ps.sum`):
`S * (kemenyCode code - (code.length - 1)) = -S / 2 + R * (R - 1) / 4 + wholeCodeTeleSum S ps`. -/
theorem whole_code_telescoping_identity (code : List Bool) (h : ValidThresholdCode code) :
    let ps := onePositionsFrom 1 code.tail
    let R : ℚ := (ps.length : ℚ)
    let S : ℚ := (ps.sum : ℚ)
    0 < S ∧
    (codeVolume code : ℚ) = 2 * S ∧
    S * (kemenyCode code - ((code.length - 1 : ℕ) : ℚ)) =
      -S / 2 + R * (R - 1) / 4 + wholeCodeTeleSum S ps := by
  dsimp only
  cases code with
  | nil => exact absurd h.1 (by decide)
  | cons b cs =>
    have hcsNe : cs ≠ [] := by intro hnil; subst hnil; have hl := h.1; simp at hl
    have hcsLast : cs.getLast? = some true := by
      have hl := h.2
      rwa [List.getLast?_cons_of_ne_nil hcsNe] at hl
    have hpsNe : onePositionsFrom 1 cs ≠ [] := onePositionsFrom_ne_nil_of_getLast 1 cs hcsLast
    have hposMem : ∀ x ∈ onePositionsFrom 1 cs, 1 ≤ x := by
      have haux : ∀ (i : ℕ) (xs : List Bool), ∀ x ∈ onePositionsFrom i xs, i ≤ x := by
        intro i xs
        induction xs generalizing i with
        | nil => intro x hx; simp [onePositionsFrom] at hx
        | cons d tl ih =>
          intro x hx
          cases d with
          | false =>
            simp only [onePositionsFrom, Bool.false_eq_true, ↓reduceIte] at hx
            exact le_trans (Nat.le_succ i) (ih (i + 1) x hx)
          | true =>
            simp only [onePositionsFrom, ↓reduceIte, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact le_refl x
            · exact le_trans (Nat.le_succ i) (ih (i + 1) x hx')
      exact haux 1 cs
    have hSposN : 0 < (onePositionsFrom 1 cs).sum := by
      cases hps : onePositionsFrom 1 cs with
      | nil => exact absurd hps hpsNe
      | cons x tl =>
        have hx1 : 1 ≤ x := hposMem x (by rw [hps]; exact List.mem_cons_self)
        simp only [List.sum_cons]
        omega
    have hSpos : (0 : ℚ) < ((onePositionsFrom 1 cs).sum : ℚ) := by exact_mod_cast hSposN
    have hvolEq : (codeVolume (b :: cs) : ℚ) = 2 * ((onePositionsFrom 1 cs).sum : ℚ) := by
      rw [codeVolume, List.tail_cons, codeVolumeFrom_eq_two_mul_onePositionsFrom_sum]
      push_cast
      ring
    refine ⟨hSpos, hvolEq, ?_⟩
    have hvol : 2 * ((onePositionsFrom 1 cs).sum : ℚ) =
        ((2 * 0 + codeVolumeFrom 1 cs : ℕ) : ℚ) := by
      rw [codeVolumeFrom_eq_two_mul_onePositionsFrom_sum]
      simp only [mul_zero, zero_add]
      push_cast
      ring
    have htele := kemenyLoop_wholeCode_telescope ((onePositionsFrom 1 cs).sum : ℚ)
      (ne_of_gt hSpos) 1 0 cs (Nat.le_refl 1) hcsLast hvol
    dsimp only at htele
    have hphi0 : combinedPotential ((onePositionsFrom 1 cs).sum : ℚ) (1 : ℕ)
        ((onePositionsFrom 1 cs).length : ℚ) ((onePositionsFrom 1 cs).sum : ℚ) = 0 := by
      simp [combinedPotential]
    rw [hphi0, mul_zero, zero_add] at htele
    have hsub : kemenyCode (b :: cs) - (((b :: cs).length - 1 : ℕ) : ℚ) =
        kemenyLoop (2 * ((onePositionsFrom 1 cs).sum : ℚ)) 1 (cs.count true) 0 cs := by
      simp only [kemenyCode, List.tail_cons, List.length_cons, Nat.add_sub_cancel, hvolEq]
      ring
    rw [hsub]
    simp only [List.tail_cons]
    linarith

private theorem fin_sum_getElem_eq_list_sum (xs : List ℕ) :
    (∑ i : Fin xs.length, (xs[i.val] : ℚ)) = (xs.sum : ℚ) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    change (∑ i : Fin (tl.length + 1), ((a :: tl)[i.val] : ℚ)) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.sum_cons, Nat.cast_add]
    rw [ih]

private theorem fin_sum_val_q (m : ℕ) :
    (∑ i : Fin m, (i.val : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private theorem wholeCodeTeleSum_eq_indexed_sum_aux (S : ℚ) (h0 : ℕ) (ps : List ℕ) :
    wholeCodeTeleSum S ps =
      ∑ h : Fin (ps.length - 1),
        let p_h : ℚ := (ps[h.val]'(by omega) : ℚ)
        let R_full : ℚ := ((h0 + ps.length : ℕ) : ℚ)
        let x_h : ℚ := p_h - ((h0 + h.val + 1 : ℕ) : ℚ)
        let k_h : ℚ := ((ps.length - h.val : ℕ) : ℚ)
        let D_h : ℚ := ∑ i : Fin ps.length,
          if h.val ≤ i.val then
            ((ps[i.val] : ℚ) - ((h0 + i.val + 1 : ℕ) : ℚ)) - x_h
          else 0
        (2 * D_h * (S - D_h) / (k_h * (k_h - 1)) - S) / (R_full + 1 + x_h) := by
  induction ps generalizing h0 with
  | nil => simp [wholeCodeTeleSum]
  | cons j rest ih =>
    cases rest with
    | nil => simp [wholeCodeTeleSum]
    | cons j' tl =>
      simp only [wholeCodeTeleSum]
      change _ = ∑ h : Fin (tl.length + 1), _
      rw [Fin.sum_univ_succ]
      congr 1
      · -- Head term h = 0
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, List.getElem_cons_zero, Nat.sub_zero,
          Nat.add_zero]
        have hD0 :
            (∑ i : Fin (j :: j' :: tl).length,
              (((j :: j' :: tl)[i.val] : ℚ) - ((h0 + i.val + 1 : ℕ) : ℚ) -
                ((j : ℚ) - ((h0 + 1 : ℕ) : ℚ)))) =
            (((j :: j' :: tl).sum : ℕ) : ℚ) -
              (((j' :: tl).length + 1 : ℕ) : ℚ) * (j : ℚ) -
              (((j' :: tl).length + 1 : ℕ) : ℚ) * ((((j' :: tl).length + 1 : ℕ) : ℚ) - 1) / 2 := by
          have hterm : ∀ i : Fin (j :: j' :: tl).length,
              (((j :: j' :: tl)[i.val] : ℚ) - ((h0 + i.val + 1 : ℕ) : ℚ) -
                ((j : ℚ) - ((h0 + 1 : ℕ) : ℚ))) =
              ((j :: j' :: tl)[i.val] : ℚ) - (j : ℚ) - (i.val : ℚ) := by
            intro i; push_cast; ring
          simp_rw [hterm, Finset.sum_sub_distrib, fin_sum_getElem_eq_list_sum, fin_sum_val_q,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rfl
        have hden : ((h0 + (j :: j' :: tl).length : ℕ) : ℚ) + 1 + ((j : ℚ) - ((h0 + 1 : ℕ) : ℚ)) =
            (j : ℚ) + (((j' :: tl).length + 1 : ℕ) : ℚ) := by
          have hl : (j :: j' :: tl).length = (j' :: tl).length + 1 := rfl
          rw [hl]
          push_cast
          ring
        rw [hD0, hden]
        rfl
      · -- Tail sum h = h'.succ
        rw [ih (h0 + 1)]
        refine Finset.sum_congr rfl fun h' _ => ?_
        have hDsucc :
            (∑ i : Fin (j :: j' :: tl).length,
              if h'.succ.val ≤ i.val then
                (((j :: j' :: tl)[i.val] : ℚ) - ((h0 + i.val + 1 : ℕ) : ℚ)) -
                  (((j :: j' :: tl)[h'.succ.val] : ℚ) - ((h0 + h'.succ.val + 1 : ℕ) : ℚ))
              else 0) =
            ∑ i : Fin (j' :: tl).length,
              if h'.val ≤ i.val then
                (((j' :: tl)[i.val] : ℚ) - ((h0 + 1 + i.val + 1 : ℕ) : ℚ)) -
                  (((j' :: tl)[h'.val] : ℚ) - ((h0 + 1 + h'.val + 1 : ℕ) : ℚ))
              else 0 := by
          change (∑ i : Fin ((j' :: tl).length + 1), _) = _
          rw [Fin.sum_univ_succ]
          rw [ite_eq_right (by simp), zero_add]
          simp only [Fin.val_succ, Nat.succ_le_succ_iff, List.getElem_cons_succ]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : h0 + (i.val + 1) + 1 = h0 + 1 + i.val + 1 := by omega
          have h2 : h0 + (h'.val + 1) + 1 = h0 + 1 + h'.val + 1 := by omega
          rw [h1, h2]
        have hR : h0 + (j :: j' :: tl).length = h0 + 1 + (j' :: tl).length := by
          simp only [List.length_cons]; omega
        have hk : (j :: j' :: tl).length - h'.succ.val = (j' :: tl).length - h'.val := by
          simp only [List.length_cons, Fin.val_succ]; omega
        have hx : h0 + h'.succ.val + 1 = h0 + 1 + h'.val + 1 := by
          simp only [Fin.val_succ]; omega
        dsimp only
        rw [hDsucc, hR, hk, hx]
        simp only [Fin.val_succ, List.getElem_cons_succ]

/-- Exact indexed-sum form of `wholeCodeTeleSum S ps` with offsets
`x_h = p_h - (h + 1)`, remaining counts `k_h = R - h`, excesses
`D_h = ∑_{i >= h} (x_i - x_h)`, and denominators `R + 1 + x_h`. -/
theorem wholeCodeTeleSum_eq_indexed_sum (S : ℚ) (ps : List ℕ) :
    wholeCodeTeleSum S ps =
      ∑ h : Fin (ps.length - 1),
        let p_h : ℚ := (ps[h.val]'(by omega) : ℚ)
        let R : ℚ := (ps.length : ℚ)
        let x_h : ℚ := p_h - ((h.val + 1 : ℕ) : ℚ)
        let k_h : ℚ := ((ps.length - h.val : ℕ) : ℚ)
        let D_h : ℚ := ∑ i : Fin ps.length,
          if h.val ≤ i.val then
            ((ps[i.val] : ℚ) - ((i.val + 1 : ℕ) : ℚ)) - x_h
          else 0
        (2 * D_h * (S - D_h) / (k_h * (k_h - 1)) - S) / (R + 1 + x_h) := by
  simpa only [Nat.zero_add] using wholeCodeTeleSum_eq_indexed_sum_aux S 0 ps

/-- **Whole-Code Telescoping Identity in `graphK` and Arbitrary-Suffix Affinity:**
1. Transports Equation (1) directly to actual random-walk Kemeny's constant
   `graphK (thresholdGraph code)` via Theorem 3.8.
2. For any fixed suffix `tail` placed at fixed starting index `idx` with
   `rem = tail.count true`, `S * kemenyLoop (2 * S) idx rem pref tail` is
   strictly affine in `S` with slope `kemenySuffixLin idx rem tail` and
   constant `-kemenySuffixQ idx rem tail / 2`. -/
theorem whole_code_telescoping_identity_in_graphK (code : List Bool) (h : ValidThresholdCode code) :
    let ps := onePositionsFrom 1 code.tail
    let R : ℚ := (ps.length : ℚ)
    let S : ℚ := (ps.sum : ℚ)
    0 < S ∧
    S * (graphK (thresholdGraph code) - ((code.length - 1 : ℕ) : ℚ)) =
      -S / 2 + R * (R - 1) / 4 +
        ∑ h : Fin (ps.length - 1),
          let p_h : ℚ := (ps[h.val]'(by omega) : ℚ)
          let x_h : ℚ := p_h - ((h.val + 1 : ℕ) : ℚ)
          let k_h : ℚ := ((ps.length - h.val : ℕ) : ℚ)
          let D_h : ℚ := ∑ i : Fin ps.length,
            if h.val ≤ i.val then
              ((ps[i.val] : ℚ) - ((i.val + 1 : ℕ) : ℚ)) - x_h
            else 0
          (2 * D_h * (S - D_h) / (k_h * (k_h - 1)) - S) / (R + 1 + x_h) := by
  dsimp only
  obtain ⟨hS, _, hEq⟩ := whole_code_telescoping_identity code h
  refine ⟨hS, ?_⟩
  rw [graphK_thresholdGraph_eq_kemenyCode code h, hEq, wholeCodeTeleSum_eq_indexed_sum]

/-- Arbitrary-suffix affinity directly in `kemenyLoop`: for any fixed suffix
`tail` at starting index `idx`, `S * kemenyLoop (2 * S) idx rem pref tail` is
affine in the half-volume `S`. -/
theorem kemenyLoop_suffix_affine_in_halfVolume (S : ℚ) (idx rem pref : ℕ) (tail : List Bool)
    (hvol : 2 * S = ((2 * pref + codeVolumeFrom idx tail : ℕ) : ℚ)) (hS : S ≠ 0) :
    S * kemenyLoop (2 * S) idx rem pref tail =
      kemenySuffixLin idx rem tail * S - kemenySuffixQ idx rem tail / 2 := by
  have h2S : (2 * S) ≠ 0 := mul_ne_zero (by norm_num) hS
  rw [kemenyLoop_eq_suffixLin_sub_suffixQ_div (2 * S) idx rem pref tail hvol h2S]
  field_simp [hS]

/-! ## Part II. Exact chord-convexity Equations (2) and (3), strict 2-run elimination, and local 2-bit shift ascent -/

private theorem range'_sum_q (j L : ℕ) :
    ((List.range' j L).sum : ℚ) = (L : ℚ) * (j : ℚ) + (L : ℚ) * ((L : ℚ) - 1) / 2 := by
  induction L generalizing j with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.sum_cons, Nat.cast_add, ih (j + 1)]
    push_cast
    ring

/-- Exact run-telescoping of `wholeCodeTeleSum` across any consecutive block
`List.range' j L` of `1`-positions followed by a nonempty tail `rest`:
both `j_t + k_t = j + L + rest.length` and `D_t = D` remain constant across
the block, while the weights `1 / (k_t * (k_t - 1))` telescope to
`1 / rest.length - 1 / (L + rest.length)`. -/
theorem wholeCodeTeleSum_range'_append (S : ℚ) (j L : ℕ) (rest : List ℕ) (hrest : 1 ≤ rest.length) :
    let r : ℚ := (rest.length : ℚ)
    let k : ℚ := ((L + rest.length : ℕ) : ℚ)
    let D : ℚ := (rest.sum : ℚ) - r * ((j + L : ℕ) : ℚ) - r * (r - 1) / 2
    wholeCodeTeleSum S (List.range' j L ++ rest) =
      (2 * D * (S - D) * (1 / r - 1 / k) - (L : ℚ) * S) / ((j : ℚ) + k) +
        wholeCodeTeleSum S rest := by
  dsimp only
  induction L generalizing j with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range'_succ, List.cons_append]
    have htailNe : List.range' (j + 1) m ++ rest ≠ [] := by
      intro hnil
      rcases List.append_eq_nil_iff.mp hnil with ⟨_, hr⟩
      subst hr
      simp at hrest
    cases htl : List.range' (j + 1) m ++ rest with
    | nil => exact absurd htl htailNe
    | cons a tl =>
      simp only [wholeCodeTeleSum]
      rw [← htl, ih (j + 1)]
      set r : ℚ := (rest.length : ℚ)
      set km : ℚ := ((m + rest.length : ℕ) : ℚ)
      set k : ℚ := (((m + 1) + rest.length : ℕ) : ℚ)
      have hrPos : (0 : ℚ) < r := by dsimp only [r]; exact_mod_cast hrest
      have hkmPos : (0 : ℚ) < km := by
        dsimp only [km]
        exact Nat.cast_pos.mpr (by omega)
      have hkPos : (0 : ℚ) < k := by
        dsimp only [k]
        exact Nat.cast_pos.mpr (by omega)
      have hkEq : k = km + 1 := by dsimp only [k, km]; push_cast; ring
      have hlenTail : ((List.range' (j + 1) m ++ rest).length + 1 : ℕ) = (m + 1) + rest.length := by
        simp; omega
      have hlenCast : (((List.range' (j + 1) m ++ rest).length + 1 : ℕ) : ℚ) = k := by
        rw [hlenTail]
      have hsumCast : (((j :: (List.range' (j + 1) m ++ rest)).sum : ℕ) : ℚ) =
          (j : ℚ) + ((m : ℚ) * ((j : ℚ) + 1) + (m : ℚ) * ((m : ℚ) - 1) / 2) + (rest.sum : ℚ) := by
        simp only [List.sum_cons, List.sum_append, Nat.cast_add, range'_sum_q]
        push_cast
        ring
      have hidxEq : j + 1 + m = j + (m + 1) := by omega
      have hDhead : (((j :: (List.range' (j + 1) m ++ rest)).sum : ℕ) : ℚ) -
          k * (j : ℚ) - k * (k - 1) / 2 =
          (rest.sum : ℚ) - r * ((j + (m + 1) : ℕ) : ℚ) - r * (r - 1) / 2 := by
        rw [hsumCast]
        dsimp only [k, r]
        push_cast
        ring
      have hDenEq : ((j + 1 : ℕ) : ℚ) + km = (j : ℚ) + k := by
        rw [hkEq]; push_cast; ring
      have hDenPos : (0 : ℚ) < (j : ℚ) + k := by positivity
      rw [hlenCast, hDhead, hidxEq, hDenEq]
      set D : ℚ := (rest.sum : ℚ) - r * ((j + (m + 1) : ℕ) : ℚ) - r * (r - 1) / 2
      have hkmEq : k - 1 = km := by linarith
      rw [hkmEq]
      have hcastM1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
      rw [hcastM1]
      field_simp [ne_of_gt hrPos, ne_of_gt hkmPos, ne_of_gt hkPos, ne_of_gt hDenPos]
      rw [hkEq]
      ring

/-- Parameterized prefix-shift creation code family
`0^p 1^(R - k) 0^b 1^(k - m) tail`, where `m = tail.count true` and
`R = m + totalOnes` (`m <= k <= R`). -/
def shiftPrefixCode (p b totalOnes : ℕ) (tail : List Bool) (k : ℕ) : List Bool :=
  let m := tail.count true
  let R := m + totalOnes
  List.replicate p false ++ List.replicate (R - k) true ++
    List.replicate b false ++ List.replicate (k - m) true ++ tail

/-- Exact affine constant `A` in Equation (2) for `shiftPrefixCode p b totalOnes tail k`,
completely independent of `k`. -/
def shiftChordA (p b totalOnes : ℕ) (tail : List Bool) : ℚ :=
  let m : ℚ := (tail.count true : ℚ)
  let R : ℚ := ((tail.count true + totalOnes : ℕ) : ℚ)
  let x : ℚ := ((p - 1 : ℕ) : ℚ)
  let X : ℚ := R + 1 + x
  let U : ℚ := R * (R + 1) / 2 + R * x
  let psTail := onePositionsFrom (p + b + totalOnes) tail
  let D : ℚ := (psTail.sum : ℚ) - m * ((p + b + totalOnes : ℕ) : ℚ) - m * (m - 1) / 2
  let t1 : ℚ := wholeCodeTeleSlope psTail
  let t0 : ℚ := wholeCodeTeleConst psTail
  (-(U + D) / 2) + R * (R - 1) / 4 + t1 * (U + D) + t0 +
    (2 * U * (b : ℚ) - 2 * U * D / R - R * (U + D)) / X +
    (2 * D * U / m - 2 * D * (b : ℚ) + m * (U + D)) / (X + (b : ℚ))

/-- Exact affine slope `B` in Equation (2) for `shiftPrefixCode p b totalOnes tail k`,
completely independent of `k`. -/
def shiftChordB (p b totalOnes : ℕ) (tail : List Bool) : ℚ :=
  let m : ℚ := (tail.count true : ℚ)
  let R : ℚ := ((tail.count true + totalOnes : ℕ) : ℚ)
  let x : ℚ := ((p - 1 : ℕ) : ℚ)
  let X : ℚ := R + 1 + x
  let U : ℚ := R * (R + 1) / 2 + R * x
  let psTail := onePositionsFrom (p + b + totalOnes) tail
  let D : ℚ := (psTail.sum : ℚ) - m * ((p + b + totalOnes : ℕ) : ℚ) - m * (m - 1) / 2
  let t1 : ℚ := wholeCodeTeleSlope psTail
  (-(b : ℚ) / 2) + t1 * (b : ℚ) +
    (-2 * U * (b : ℚ) / R + (U + D) - R * (b : ℚ)) / X +
    (2 * D * (b : ℚ) / m - (U + D) + m * (b : ℚ)) / (X + (b : ℚ))

private theorem codeVolumeFrom_ge_min_local (idx : ℕ) (rest : List Bool) :
    let m := rest.count true
    2 * m * idx + m * (m - 1) ≤ codeVolumeFrom idx rest := by
  induction rest generalizing idx with
  | nil => simp [codeVolumeFrom]
  | cons b tl ih =>
    dsimp only
    cases b with
    | false =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [List.count_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, add_zero,
        codeVolumeFrom, zero_add]
      have hstep : 2 * tl.count true * idx ≤ 2 * tl.count true * (idx + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ idx)
      omega
    | true =>
      have hih := ih (idx + 1)
      dsimp only at hih
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, codeVolumeFrom, Nat.add_sub_cancel]
      set k := tl.count true
      have hident : 2 * (k + 1) * idx + (k + 1) * k =
          2 * idx + (2 * k * (idx + 1) + k * (k - 1)) := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega

private theorem valid_shiftPrefixCode (p b totalOnes k : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (hlast : tail.getLast? = some true) :
    ValidThresholdCode (shiftPrefixCode p b totalOnes tail k) := by
  have htailNe : tail ≠ [] := by intro h; subst h; simp at hlast
  have htailLen : 1 ≤ tail.length := List.length_pos_iff.mpr htailNe
  refine ⟨?_, ?_⟩
  · simp only [shiftPrefixCode, List.length_append, List.length_replicate]
    omega
  · rw [shiftPrefixCode, List.getLast?_append_of_ne_nil _ htailNe]
    exact hlast

private theorem shiftPrefixCode_length_and_count (p b totalOnes k : ℕ) (tail : List Bool)
    (hkm : tail.count true ≤ k) (hkR : k ≤ tail.count true + totalOnes) :
    (shiftPrefixCode p b totalOnes tail k).length = p + b + totalOnes + tail.length ∧
    (shiftPrefixCode p b totalOnes tail k).count true = tail.count true + totalOnes := by
  refine ⟨?_, ?_⟩
  · simp only [shiftPrefixCode, List.length_append, List.length_replicate]
    omega
  · simp only [shiftPrefixCode, List.count_append, List.count_replicate, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    omega

/-- **Exact Chord-Convexity Formula (Equation 2):**
For any `p >= 1`, `b >= 1`, `tail` ending in `true` (so `m = tail.count true >= 1`),
`R = m + totalOnes`, and every `k` with `m <= k <= R`:
1. The tail excess satisfies `0 <= D`.
2. The half-volume is strictly affine: `S(k) = U + D + k * b > 0`.
3. `F(k) := S(k) * (kemenyCode (shiftPrefixCode p b totalOnes tail k) - (n - 1))`
   equals `A + B * k + (1 / X - 1 / (X + b)) * (b * k^2 + 2 * U * D / k)`
   with `A = shiftChordA` and `B = shiftChordB` completely independent of `k`. -/
theorem shiftPrefixCode_equation2 (p b totalOnes k : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (hb : 1 ≤ b) (hlast : tail.getLast? = some true)
    (hkm : tail.count true ≤ k) (hkR : k ≤ tail.count true + totalOnes) :
    let m : ℚ := (tail.count true : ℚ)
    let R : ℚ := ((tail.count true + totalOnes : ℕ) : ℚ)
    let x : ℚ := ((p - 1 : ℕ) : ℚ)
    let X : ℚ := R + 1 + x
    let U : ℚ := R * (R + 1) / 2 + R * x
    let psTail := onePositionsFrom (p + b + totalOnes) tail
    let D : ℚ := (psTail.sum : ℚ) - m * ((p + b + totalOnes : ℕ) : ℚ) - m * (m - 1) / 2
    let code := shiftPrefixCode p b totalOnes tail k
    let S : ℚ := ((onePositionsFrom 1 code.tail).sum : ℚ)
    0 ≤ D ∧
    0 < U ∧
    0 < X ∧
    S = U + D + (k : ℚ) * (b : ℚ) ∧
    0 < S ∧
    S * (kemenyCode code - ((code.length - 1 : ℕ) : ℚ)) =
      shiftChordA p b totalOnes tail + shiftChordB p b totalOnes tail * (k : ℚ) +
        (1 / X - 1 / (X + (b : ℚ))) * ((b : ℚ) * (k : ℚ) ^ 2 + 2 * U * D / (k : ℚ)) := by
  dsimp only
  set mN := tail.count true
  set RN := mN + totalOnes
  have hmPosN : 1 ≤ mN := by
    have hmem : true ∈ tail := List.mem_of_getLast? hlast
    exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem)
  have hkPosN : 1 ≤ k := by omega
  have hRPosN : 1 ≤ RN := by omega
  set psTail := onePositionsFrom (p + b + totalOnes) tail
  have hpsTailLen : psTail.length = mN := onePositionsFrom_length (p + b + totalOnes) tail
  have hDnonneg : 0 ≤ (psTail.sum : ℚ) - (mN : ℚ) * ((p + b + totalOnes : ℕ) : ℚ) -
      (mN : ℚ) * ((mN : ℚ) - 1) / 2 := by
    have hmin := codeVolumeFrom_ge_min_local (p + b + totalOnes) tail
    dsimp only at hmin
    rw [codeVolumeFrom_eq_two_mul_onePositionsFrom_sum] at hmin
    have hcast : ((2 * mN * (p + b + totalOnes) + mN * (mN - 1) : ℕ) : ℚ) ≤
        ((2 * psTail.sum : ℕ) : ℚ) := by exact_mod_cast hmin
    have hmSub : ((mN - 1 : ℕ) : ℚ) = (mN : ℚ) - 1 := Nat.cast_sub hmPosN
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hmSub] at hcast
    have hpb : ((p + b + totalOnes : ℕ) : ℚ) = (p : ℚ) + (b : ℚ) + (totalOnes : ℚ) := by push_cast; ring
    rw [hpb]
    linarith
  set x : ℚ := ((p - 1 : ℕ) : ℚ)
  set X : ℚ := (RN : ℚ) + 1 + x
  set U : ℚ := (RN : ℚ) * ((RN : ℚ) + 1) / 2 + (RN : ℚ) * x
  set D : ℚ := (psTail.sum : ℚ) - (mN : ℚ) * ((p + b + totalOnes : ℕ) : ℚ) -
      (mN : ℚ) * ((mN : ℚ) - 1) / 2
  have hmPos : (0 : ℚ) < (mN : ℚ) := by exact_mod_cast hmPosN
  have hkPos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkPosN
  have hRPos : (0 : ℚ) < (RN : ℚ) := by exact_mod_cast hRPosN
  have hbPos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hxNonneg : (0 : ℚ) ≤ x := by dsimp only [x]; positivity
  have hUpos : 0 < U := by dsimp only [U]; positivity
  have hXpos : 0 < X := by dsimp only [X]; positivity
  have hXbPos : 0 < X + (b : ℚ) := by linarith
  have hpCast : (p : ℚ) = x + 1 := by
    dsimp only [x]; rw [Nat.cast_sub hp]; norm_num
  have hXeq : X = (p : ℚ) + (RN : ℚ) := by dsimp only [X]; linarith
  set code := shiftPrefixCode p b totalOnes tail k
  have hvalid : ValidThresholdCode code := valid_shiftPrefixCode p b totalOnes k tail hp hlast
  obtain ⟨hSpos, _, htele⟩ := whole_code_telescoping_identity code hvalid
  -- Compute exact onePositionsFrom 1 code.tail
  have htailCode : code.tail =
      List.replicate (p - 1) false ++ List.replicate (RN - k) true ++
      List.replicate b false ++ List.replicate (k - mN) true ++ tail := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
    have hsub : 1 + p' - 1 = p' := by omega
    simp only [code, shiftPrefixCode, mN, RN, hsub]
    rw [Nat.add_comm 1 p', List.replicate_succ]
    simp only [List.cons_append, List.tail_cons]
  have hpsEq : onePositionsFrom 1 code.tail =
      List.range' p (RN - k) ++ (List.range' (p + (RN - k) + b) (k - mN) ++ psTail) := by
    rw [htailCode]
    simp only [List.append_assoc, onePositionsFrom_append, onePositionsFrom_replicate_false,
      onePositionsFrom_replicate_true, List.nil_append, List.length_replicate]
    have h1 : 1 + (p - 1) = p := by omega
    have h3 : p + (RN - k) + b + (k - mN) = p + b + totalOnes := by omega
    rw [h1, h3]
  set ps2 := List.range' (p + (RN - k) + b) (k - mN) ++ psTail
  have hps2Len : ps2.length = k := by
    dsimp only [ps2]
    simp only [List.length_append, List.length_range', hpsTailLen]
    omega
  have hpsLen : (onePositionsFrom 1 code.tail).length = RN := by
    rw [hpsEq]
    simp only [List.length_append, List.length_range', hps2Len]
    omega
  have hcastRk : ((RN - k : ℕ) : ℚ) = (RN : ℚ) - (k : ℚ) := Nat.cast_sub hkR
  have hcastKm : ((k - mN : ℕ) : ℚ) = (k : ℚ) - (mN : ℚ) := Nat.cast_sub hkm
  have hcastTot : (totalOnes : ℚ) = (RN : ℚ) - (mN : ℚ) := by
    have : RN = mN + totalOnes := rfl
    have hq : (RN : ℚ) = (mN : ℚ) + (totalOnes : ℚ) := by exact_mod_cast this
    linarith
  have hpsTailSum : (psTail.sum : ℚ) =
      D + (mN : ℚ) * ((p + b + totalOnes : ℕ) : ℚ) + (mN : ℚ) * ((mN : ℚ) - 1) / 2 := by
    dsimp only [D]; ring
  have hps2Sum : (ps2.sum : ℚ) =
      D + (k : ℚ) * (b : ℚ) + (k : ℚ) * ((p + (RN - k) : ℕ) : ℚ) + (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    dsimp only [ps2]
    rw [List.sum_append, Nat.cast_add, range'_sum_q, hpsTailSum]
    push_cast [hcastRk, hcastKm, hcastTot]
    ring
  set S : ℚ := ((onePositionsFrom 1 code.tail).sum : ℚ)
  have hSeq : S = U + D + (k : ℚ) * (b : ℚ) := by
    dsimp only [S]
    rw [hpsEq, List.sum_append, Nat.cast_add, range'_sum_q, hps2Sum]
    dsimp only [U]
    push_cast [hcastRk]
    rw [hpCast]
    ring
  refine ⟨hDnonneg, hUpos, hXpos, hSeq, hSpos, ?_⟩
  -- Evaluate wholeCodeTeleSum via two calls to wholeCodeTeleSum_range'_append
  have htele1 := wholeCodeTeleSum_range'_append S p (RN - k) ps2 (by rw [hps2Len]; exact hkPosN)
  have htele2 := wholeCodeTeleSum_range'_append S (p + (RN - k) + b) (k - mN) psTail
    (by rw [hpsTailLen]; exact hmPosN)
  dsimp only at htele1 htele2
  rw [htele, hpsLen, hpsEq, htele1, htele2, wholeCodeTeleSum_affine S psTail]
  have hidx2 : p + (RN - k) + b + (k - mN) = p + b + totalOnes := by omega
  have hlen1 : RN - k + k = RN := by omega
  have hlen2 : k - mN + mN = k := by omega
  rw [hps2Len, hps2Sum, hlen1, hpsTailLen, hlen2, hidx2]
  have hD1 : D + (k : ℚ) * (b : ℚ) + (k : ℚ) * ((p + (RN - k) : ℕ) : ℚ) +
      (k : ℚ) * ((k : ℚ) - 1) / 2 - (k : ℚ) * ((p + (RN - k) : ℕ) : ℚ) -
      (k : ℚ) * ((k : ℚ) - 1) / 2 = D + (k : ℚ) * (b : ℚ) := by ring
  rw [hD1]
  have hden1 : (p : ℚ) + (RN : ℚ) = X := hXeq.symm
  have hden2 : ((p + (RN - k) + b : ℕ) : ℚ) + (k : ℚ) = X + (b : ℚ) := by
    push_cast [hcastRk]; rw [hXeq]; ring
  rw [hden1, hden2, hcastRk, hcastKm, hSeq]
  unfold shiftChordA shiftChordB
  dsimp only
  change -(U + D + (k : ℚ) * (b : ℚ)) / 2 + (RN : ℚ) * ((RN : ℚ) - 1) / 4 +
      ((2 * (D + (k : ℚ) * (b : ℚ)) * (U + D + (k : ℚ) * (b : ℚ) - (D + (k : ℚ) * (b : ℚ))) *
          (1 / (k : ℚ) - 1 / (RN : ℚ)) - ((RN : ℚ) - (k : ℚ)) * (U + D + (k : ℚ) * (b : ℚ))) / X +
        ((2 * D * (U + D + (k : ℚ) * (b : ℚ) - D) * (1 / (mN : ℚ) - 1 / (k : ℚ)) -
          ((k : ℚ) - (mN : ℚ)) * (U + D + (k : ℚ) * (b : ℚ))) / (X + (b : ℚ)) +
        (wholeCodeTeleSlope psTail * (U + D + (k : ℚ) * (b : ℚ)) + wholeCodeTeleConst psTail))) =
    (-(U + D) / 2 + (RN : ℚ) * ((RN : ℚ) - 1) / 4 + wholeCodeTeleSlope psTail * (U + D) +
        wholeCodeTeleConst psTail +
      (2 * U * (b : ℚ) - 2 * U * D / (RN : ℚ) - (RN : ℚ) * (U + D)) / X +
      (2 * D * U / (mN : ℚ) - 2 * D * (b : ℚ) + (mN : ℚ) * (U + D)) / (X + (b : ℚ))) +
    (-(b : ℚ) / 2 + wholeCodeTeleSlope psTail * (b : ℚ) +
      (-2 * U * (b : ℚ) / (RN : ℚ) + (U + D) - (RN : ℚ) * (b : ℚ)) / X +
      (2 * D * (b : ℚ) / (mN : ℚ) - (U + D) + (mN : ℚ) * (b : ℚ)) / (X + (b : ℚ))) * (k : ℚ) +
    (1 / X - 1 / (X + (b : ℚ))) * ((b : ℚ) * (k : ℚ) ^ 2 + 2 * U * D / (k : ℚ))
  field_simp [ne_of_gt hmPos, ne_of_gt hkPos, ne_of_gt hRPos, ne_of_gt hXpos, ne_of_gt hXbPos]
  ring

/-- Universal 3-point exact chord-gap identity for `f(t) = A + B * t + C * (b * t^2 + E / t)`. -/
theorem rational_convex_chord_gap_identity (A B C b E k₁ k k₂ : ℚ)
    (hk₁ : k₁ ≠ 0) (hk : k ≠ 0) (hk₂ : k₂ ≠ 0) (hdiff : k₂ - k₁ ≠ 0) :
    let f : ℚ → ℚ := fun t => A + B * t + C * (b * t ^ 2 + E / t)
    ((k₂ - k) * f k₁ + (k - k₁) * f k₂) / (k₂ - k₁) - f k =
      C * (k - k₁) * (k₂ - k) * (b + E / (k₁ * k * k₂)) := by
  dsimp only
  field_simp [hk₁, hk, hk₂, hdiff]
  ring

/-- **Exact Strict Chord-Gap Identity (Equation 3) for ANY `k₁ < k < k₂`:**
Specializes to global run-elimination (`k₁ = m, k₂ = R`) and local 2-bit shift
ascent (`k₁ = k - 1, k₂ = k + 1`), simultaneously certifying exact positive
chord gap and strict dominance `kemenyCode c_k < kemenyCode c_{k₁} ∨ kemenyCode c_k < kemenyCode c_{k₂}`. -/
theorem shiftPrefixCode_chord_gap_and_strict_ascent (p b totalOnes k₁ k k₂ : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (hb : 1 ≤ b) (hlast : tail.getLast? = some true)
    (hk₁m : tail.count true ≤ k₁) (hk₁k : k₁ < k) (hkk₂ : k < k₂)
    (hk₂R : k₂ ≤ tail.count true + totalOnes) :
    let m : ℚ := (tail.count true : ℚ)
    let R : ℚ := ((tail.count true + totalOnes : ℕ) : ℚ)
    let x : ℚ := ((p - 1 : ℕ) : ℚ)
    let X : ℚ := R + 1 + x
    let U : ℚ := R * (R + 1) / 2 + R * x
    let psTail := onePositionsFrom (p + b + totalOnes) tail
    let D : ℚ := (psTail.sum : ℚ) - m * ((p + b + totalOnes : ℕ) : ℚ) - m * (m - 1) / 2
    let c := shiftPrefixCode p b totalOnes tail
    let F : ℕ → ℚ := fun t =>
      ((onePositionsFrom 1 (c t).tail).sum : ℚ) *
        (kemenyCode (c t) - (((c t).length - 1 : ℕ) : ℚ))
    (((k₂ : ℚ) - (k : ℚ)) * F k₁ + ((k : ℚ) - (k₁ : ℚ)) * F k₂) / ((k₂ : ℚ) - (k₁ : ℚ)) - F k =
      (1 / X - 1 / (X + (b : ℚ))) * ((k : ℚ) - (k₁ : ℚ)) * ((k₂ : ℚ) - (k : ℚ)) *
        ((b : ℚ) + 2 * U * D / ((k₁ : ℚ) * (k : ℚ) * (k₂ : ℚ))) ∧
    0 < (((k₂ : ℚ) - (k : ℚ)) * F k₁ + ((k : ℚ) - (k₁ : ℚ)) * F k₂) / ((k₂ : ℚ) - (k₁ : ℚ)) - F k ∧
    (kemenyCode (c k) < kemenyCode (c k₁) ∨ kemenyCode (c k) < kemenyCode (c k₂)) ∧
    (graphK (thresholdGraph (c k)) < graphK (thresholdGraph (c k₁)) ∨
      graphK (thresholdGraph (c k)) < graphK (thresholdGraph (c k₂))) := by
  dsimp only
  obtain ⟨hD, hU, hX, hS₁, hS₁pos, hF₁⟩ :=
    shiftPrefixCode_equation2 p b totalOnes k₁ tail hp hb hlast hk₁m (by omega)
  obtain ⟨_, _, _, hSk, hSkPos, hFk⟩ :=
    shiftPrefixCode_equation2 p b totalOnes k tail hp hb hlast (by omega) (by omega)
  obtain ⟨_, _, _, hS₂, hS₂pos, hF₂⟩ :=
    shiftPrefixCode_equation2 p b totalOnes k₂ tail hp hb hlast (by omega) hk₂R
  have hmPosN : 1 ≤ tail.count true := by
    have hmem : true ∈ tail := List.mem_of_getLast? hlast
    exact Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem)
  have hk₁Pos : (0 : ℚ) < (k₁ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hkPos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk₂Pos : (0 : ℚ) < (k₂ : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk₁lt : (k₁ : ℚ) < (k : ℚ) := by exact_mod_cast hk₁k
  have hklt₂ : (k : ℚ) < (k₂ : ℚ) := by exact_mod_cast hkk₂
  have hdiffPos : (0 : ℚ) < (k₂ : ℚ) - (k₁ : ℚ) := by linarith
  have hbPos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  set mQ : ℚ := (tail.count true : ℚ)
  set RQ : ℚ := ((tail.count true + totalOnes : ℕ) : ℚ)
  set x : ℚ := ((p - 1 : ℕ) : ℚ)
  set X : ℚ := RQ + 1 + x
  set U : ℚ := RQ * (RQ + 1) / 2 + RQ * x
  set psTail := onePositionsFrom (p + b + totalOnes) tail
  set D : ℚ := (psTail.sum : ℚ) - mQ * ((p + b + totalOnes : ℕ) : ℚ) - mQ * (mQ - 1) / 2
  have hCpos : 0 < 1 / X - 1 / (X + (b : ℚ)) := by
    have hXb : 0 < X + (b : ℚ) := by linarith
    have heq : 1 / X - 1 / (X + (b : ℚ)) = (b : ℚ) / (X * (X + (b : ℚ))) := by
      field_simp [ne_of_gt hX, ne_of_gt hXb]; ring
    rw [heq]
    positivity
  have hgapEq :
      (((k₂ : ℚ) - (k : ℚ)) *
            (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₁).tail).sum : ℚ) *
              (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) -
                (((shiftPrefixCode p b totalOnes tail k₁).length - 1 : ℕ) : ℚ))) +
          ((k : ℚ) - (k₁ : ℚ)) *
            (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₂).tail).sum : ℚ) *
              (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) -
                (((shiftPrefixCode p b totalOnes tail k₂).length - 1 : ℕ) : ℚ)))) /
          ((k₂ : ℚ) - (k₁ : ℚ)) -
        (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k).tail).sum : ℚ) *
          (kemenyCode (shiftPrefixCode p b totalOnes tail k) -
            (((shiftPrefixCode p b totalOnes tail k).length - 1 : ℕ) : ℚ))) =
      (1 / X - 1 / (X + (b : ℚ))) * ((k : ℚ) - (k₁ : ℚ)) * ((k₂ : ℚ) - (k : ℚ)) *
        ((b : ℚ) + 2 * U * D / ((k₁ : ℚ) * (k : ℚ) * (k₂ : ℚ))) := by
    rw [hF₁, hFk, hF₂]
    exact rational_convex_chord_gap_identity
      (shiftChordA p b totalOnes tail) (shiftChordB p b totalOnes tail)
      (1 / X - 1 / (X + (b : ℚ))) (b : ℚ) (2 * U * D) (k₁ : ℚ) (k : ℚ) (k₂ : ℚ)
      (ne_of_gt hk₁Pos) (ne_of_gt hkPos) (ne_of_gt hk₂Pos) (ne_of_gt hdiffPos)
  have hgapPos : 0 < (1 / X - 1 / (X + (b : ℚ))) * ((k : ℚ) - (k₁ : ℚ)) * ((k₂ : ℚ) - (k : ℚ)) *
      ((b : ℚ) + 2 * U * D / ((k₁ : ℚ) * (k : ℚ) * (k₂ : ℚ))) := by
    have hkm1 : 0 < (k : ℚ) - (k₁ : ℚ) := by linarith
    have hk2m : 0 < (k₂ : ℚ) - (k : ℚ) := by linarith
    have hterm : 0 ≤ 2 * U * D / ((k₁ : ℚ) * (k : ℚ) * (k₂ : ℚ)) := by positivity
    have hbrack : 0 < (b : ℚ) + 2 * U * D / ((k₁ : ℚ) * (k : ℚ) * (k₂ : ℚ)) := by linarith
    positivity
  have hgapPosL : 0 < (((k₂ : ℚ) - (k : ℚ)) *
          (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₁).tail).sum : ℚ) *
            (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) -
              (((shiftPrefixCode p b totalOnes tail k₁).length - 1 : ℕ) : ℚ))) +
        ((k : ℚ) - (k₁ : ℚ)) *
          (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₂).tail).sum : ℚ) *
            (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) -
              (((shiftPrefixCode p b totalOnes tail k₂).length - 1 : ℕ) : ℚ)))) /
        ((k₂ : ℚ) - (k₁ : ℚ)) -
      (((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k).tail).sum : ℚ) *
        (kemenyCode (shiftPrefixCode p b totalOnes tail k) -
          (((shiftPrefixCode p b totalOnes tail k).length - 1 : ℕ) : ℚ))) := by
    rw [hgapEq]; exact hgapPos
  have hlen₁ := (shiftPrefixCode_length_and_count p b totalOnes k₁ tail hk₁m (by omega)).1
  have hlenk := (shiftPrefixCode_length_and_count p b totalOnes k tail (by omega) (by omega)).1
  have hlen₂ := (shiftPrefixCode_length_and_count p b totalOnes k₂ tail (by omega) hk₂R).1
  have hdisjK : kemenyCode (shiftPrefixCode p b totalOnes tail k) <
        kemenyCode (shiftPrefixCode p b totalOnes tail k₁) ∨
      kemenyCode (shiftPrefixCode p b totalOnes tail k) <
        kemenyCode (shiftPrefixCode p b totalOnes tail k₂) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1le, h2le⟩
    set n1 : ℚ := (((p + b + totalOnes + tail.length) - 1 : ℕ) : ℚ)
    set S₁ := ((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₁).tail).sum : ℚ)
    set Sk := ((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k).tail).sum : ℚ)
    set S₂ := ((onePositionsFrom 1 (shiftPrefixCode p b totalOnes tail k₂).tail).sum : ℚ)
    have hSaff : (((k₂ : ℚ) - (k : ℚ)) * S₁ + ((k : ℚ) - (k₁ : ℚ)) * S₂) / ((k₂ : ℚ) - (k₁ : ℚ)) = Sk := by
      rw [hS₁, hSk, hS₂]
      field_simp [ne_of_gt hdiffPos]
      ring
    have hF₁le : S₁ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) - n1) ≤
        S₁ * (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) :=
      mul_le_mul_of_nonneg_left (by linarith) hS₁pos.le
    have hF₂le : S₂ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) - n1) ≤
        S₂ * (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) :=
      mul_le_mul_of_nonneg_left (by linarith) hS₂pos.le
    have hw₁ : 0 ≤ (k₂ : ℚ) - (k : ℚ) := by linarith
    have hw₂ : 0 ≤ (k : ℚ) - (k₁ : ℚ) := by linarith
    have hcomb :
        (((k₂ : ℚ) - (k : ℚ)) * (S₁ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) - n1)) +
          ((k : ℚ) - (k₁ : ℚ)) * (S₂ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) - n1))) /
          ((k₂ : ℚ) - (k₁ : ℚ)) ≤
        Sk * (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) := by
      have hnum : ((k₂ : ℚ) - (k : ℚ)) * (S₁ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) - n1)) +
          ((k : ℚ) - (k₁ : ℚ)) * (S₂ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) - n1)) ≤
          (((k₂ : ℚ) - (k : ℚ)) * S₁ + ((k : ℚ) - (k₁ : ℚ)) * S₂) *
            (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) := by
        have ha := mul_le_mul_of_nonneg_left hF₁le hw₁
        have hb' := mul_le_mul_of_nonneg_left hF₂le hw₂
        linarith
      calc (((k₂ : ℚ) - (k : ℚ)) * (S₁ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₁) - n1)) +
              ((k : ℚ) - (k₁ : ℚ)) * (S₂ * (kemenyCode (shiftPrefixCode p b totalOnes tail k₂) - n1))) /
              ((k₂ : ℚ) - (k₁ : ℚ))
          ≤ ((((k₂ : ℚ) - (k : ℚ)) * S₁ + ((k : ℚ) - (k₁ : ℚ)) * S₂) *
              (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1)) /
              ((k₂ : ℚ) - (k₁ : ℚ)) :=
            div_le_div_of_nonneg_right hnum hdiffPos.le
        _ = ((((k₂ : ℚ) - (k : ℚ)) * S₁ + ((k : ℚ) - (k₁ : ℚ)) * S₂) / ((k₂ : ℚ) - (k₁ : ℚ))) *
              (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) := by ring
        _ = Sk * (kemenyCode (shiftPrefixCode p b totalOnes tail k) - n1) := by rw [hSaff]
    rw [hlen₁, hlenk, hlen₂] at hgapPosL
    linarith
  have hdisjG : graphK (thresholdGraph (shiftPrefixCode p b totalOnes tail k)) <
        graphK (thresholdGraph (shiftPrefixCode p b totalOnes tail k₁)) ∨
      graphK (thresholdGraph (shiftPrefixCode p b totalOnes tail k)) <
        graphK (thresholdGraph (shiftPrefixCode p b totalOnes tail k₂)) := by
    rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_shiftPrefixCode p b totalOnes k tail hp hlast),
      graphK_thresholdGraph_eq_kemenyCode _ (valid_shiftPrefixCode p b totalOnes k₁ tail hp hlast),
      graphK_thresholdGraph_eq_kemenyCode _ (valid_shiftPrefixCode p b totalOnes k₂ tail hp hlast)]
    exact hdisjK
  exact ⟨hgapEq, hgapPosL, hdisjK, hdisjG⟩

/-- Number of maximal constant alternating runs in a binary list `code`. -/
def runCount : List Bool → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + runCount (b :: rest)

private theorem runCount_replicate (L : ℕ) (b : Bool) (hL : 1 ≤ L) :
    runCount (List.replicate L b) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction k with
  | zero => rfl
  | succ m ih =>
    have hrew : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hrew, List.replicate_succ]
    cases hrep : List.replicate (1 + m) b with
    | nil =>
      have hlen := congrArg List.length hrep
      simp at hlen
    | cons c tl =>
      have hc : c = b := by
        have hmem : c ∈ List.replicate (1 + m) b := by rw [hrep]; exact List.mem_cons_self
        exact (List.mem_replicate.mp hmem).2
      subst hc
      rw [runCount, ite_eq_left rfl, zero_add, ← hrep]
      exact ih

private theorem runCount_append (xs ys : List Bool) (hx : xs ≠ []) (hy : ys ≠ []) :
    runCount (xs ++ ys) + (if xs.getLast? = ys.head? then 1 else 0) =
      runCount xs + runCount ys := by
  induction xs with
  | nil => exact absurd rfl hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hy
      | cons b tl =>
        simp only [List.singleton_append, runCount, List.getLast?_singleton, List.head?_cons,
          Option.some.injEq]
        by_cases hab : a = b
        · simp [hab]; omega
        · simp [hab]
    | cons c tl =>
      have hne : c :: tl ≠ [] := by simp
      have hih := ih hne
      simp only [List.cons_append] at hih
      have hlast : (a :: c :: tl).getLast? = (c :: tl).getLast? :=
        List.getLast?_cons_of_ne_nil hne
      simp only [List.cons_append, runCount, hlast]
      omega

private theorem getLast?_replicate_pos (L : ℕ) (b : Bool) (hL : 1 ≤ L) :
    (List.replicate L b).getLast? = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction k with
  | zero => rfl
  | succ m ih =>
    have hrew : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hrew, List.replicate_succ, List.getLast?_cons_of_ne_nil (by simp)]
    exact ih

private theorem head?_replicate_pos (L : ℕ) (b : Bool) (hL : 1 ≤ L) :
    (List.replicate L b).head? = some b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_comm 1 k, List.replicate_succ]
  rfl

private theorem runCount_shift_mid_and_endpoints (p a b c : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (htailHead : tail.head? = some false) :
    let m := tail.count true
    let R := m + (a + c)
    runCount (shiftPrefixCode p b (a + c) tail (m + c)) = 4 + runCount tail ∧
    runCount (shiftPrefixCode p b (a + c) tail m) = 2 + runCount tail ∧
    runCount (shiftPrefixCode p b (a + c) tail R) = 2 + runCount tail := by
  dsimp only
  set m := tail.count true
  set R := m + (a + c)
  have htailNe : tail ≠ [] := by intro h; subst h; simp at htailHead
  have hpNe : List.replicate p false ≠ [] := by simp; omega
  have haNe : List.replicate a true ≠ [] := by simp; omega
  have hbNe : List.replicate b false ≠ [] := by simp; omega
  have hcNe : List.replicate c true ≠ [] := by simp; omega
  have hacNe : List.replicate (a + c) true ≠ [] := by simp; omega
  have hpbNe : List.replicate (p + b) false ≠ [] := by simp; omega
  have hmidEq : shiftPrefixCode p b (a + c) tail (m + c) =
      List.replicate p false ++ (List.replicate a true ++
        (List.replicate b false ++ (List.replicate c true ++ tail))) := by
    have h1 : R - (m + c) = a := by omega
    have h2 : m + c - m = c := by omega
    simp only [shiftPrefixCode, m, R, h1, h2, List.append_assoc]
  have hleftEq : shiftPrefixCode p b (a + c) tail m =
      List.replicate p false ++ (List.replicate (a + c) true ++ (List.replicate b false ++ tail)) := by
    have h1 : R - m = a + c := by omega
    have h2 : m - m = 0 := by omega
    simp only [shiftPrefixCode, m, R, h1, h2, List.replicate_zero, List.append_nil, List.append_assoc]
  have hrightEq : shiftPrefixCode p b (a + c) tail R =
      List.replicate (p + b) false ++ (List.replicate (a + c) true ++ tail) := by
    have h1 : R - R = 0 := by omega
    have h2 : R - m = a + c := by omega
    simp only [shiftPrefixCode, m, R, h1, h2, List.replicate_zero, List.append_nil, List.append_assoc]
    rw [← List.append_assoc (List.replicate p false) (List.replicate b false),
      ← List.replicate_add]
  have hrc_ct : runCount (List.replicate c true ++ tail) = 1 + runCount tail := by
    have h := runCount_append (List.replicate c true) tail hcNe htailNe
    rw [runCount_replicate c true hc, getLast?_replicate_pos c true hc, htailHead] at h
    simp at h
    omega
  have hrc_bct : runCount (List.replicate b false ++ (List.replicate c true ++ tail)) = 2 + runCount tail := by
    have h := runCount_append (List.replicate b false) (List.replicate c true ++ tail) hbNe (by simp [hcNe])
    rw [runCount_replicate b false hb, getLast?_replicate_pos b false hb,
      List.head?_append_of_ne_nil _ hcNe, head?_replicate_pos c true hc, hrc_ct] at h
    simp at h
    omega
  have hrc_abct : runCount (List.replicate a true ++
      (List.replicate b false ++ (List.replicate c true ++ tail))) = 3 + runCount tail := by
    have h := runCount_append (List.replicate a true)
      (List.replicate b false ++ (List.replicate c true ++ tail)) haNe (by simp [hbNe])
    rw [runCount_replicate a true ha, getLast?_replicate_pos a true ha,
      List.head?_append_of_ne_nil _ hbNe, head?_replicate_pos b false hb, hrc_bct] at h
    simp at h
    omega
  have hrc_mid : runCount (shiftPrefixCode p b (a + c) tail (m + c)) = 4 + runCount tail := by
    rw [hmidEq]
    have h := runCount_append (List.replicate p false)
      (List.replicate a true ++ (List.replicate b false ++ (List.replicate c true ++ tail)))
      hpNe (by simp [haNe])
    rw [runCount_replicate p false hp, getLast?_replicate_pos p false hp,
      List.head?_append_of_ne_nil _ haNe, head?_replicate_pos a true ha, hrc_abct] at h
    simp at h
    omega
  have hrc_bt : runCount (List.replicate b false ++ tail) = runCount tail := by
    have h := runCount_append (List.replicate b false) tail hbNe htailNe
    rw [runCount_replicate b false hb, getLast?_replicate_pos b false hb, htailHead] at h
    simp at h
    omega
  have hrc_acbt : runCount (List.replicate (a + c) true ++ (List.replicate b false ++ tail)) =
      1 + runCount tail := by
    have h := runCount_append (List.replicate (a + c) true) (List.replicate b false ++ tail)
      hacNe (by simp [hbNe])
    rw [runCount_replicate (a + c) true (by omega), getLast?_replicate_pos (a + c) true (by omega),
      List.head?_append_of_ne_nil _ hbNe, head?_replicate_pos b false hb, hrc_bt] at h
    simp at h
    omega
  have hrc_left : runCount (shiftPrefixCode p b (a + c) tail m) = 2 + runCount tail := by
    rw [hleftEq]
    have h := runCount_append (List.replicate p false)
      (List.replicate (a + c) true ++ (List.replicate b false ++ tail)) hpNe (by simp [hacNe])
    rw [runCount_replicate p false hp, getLast?_replicate_pos p false hp,
      List.head?_append_of_ne_nil _ hacNe, head?_replicate_pos (a + c) true (by omega), hrc_acbt] at h
    simp at h
    omega
  have hrc_act : runCount (List.replicate (a + c) true ++ tail) = 1 + runCount tail := by
    have h := runCount_append (List.replicate (a + c) true) tail hacNe htailNe
    rw [runCount_replicate (a + c) true (by omega), getLast?_replicate_pos (a + c) true (by omega),
      htailHead] at h
    simp at h
    omega
  have hrc_right : runCount (shiftPrefixCode p b (a + c) tail R) = 2 + runCount tail := by
    rw [hrightEq]
    have h := runCount_append (List.replicate (p + b) false)
      (List.replicate (a + c) true ++ tail) hpbNe (by simp [hacNe])
    rw [runCount_replicate (p + b) false (by omega), getLast?_replicate_pos (p + b) false (by omega),
      List.head?_append_of_ne_nil _ hacNe, head?_replicate_pos (a + c) true (by omega), hrc_act] at h
    simp at h
    omega
  exact ⟨hrc_mid, hrc_left, hrc_right⟩

/-- **Strict Global 2-Run Elimination (All `>= 6`-Run Codes, All Orders, All `p >= 1`):**
Every code `0^p 1^a 0^b 1^c tail` (`p, a, b, c >= 1`, `tail` starting with `false`
and ending with `true`) is strictly beaten in BOTH `kemenyCode` and `graphK` by
at least one of the two chord endpoints `c_left = 0^p 1^(a + c) 0^b tail` or
`c_right = 0^(p + b) 1^(a + c) tail`, BOTH of which preserve length `n` and
number of ones `R`, start with `false`, are valid connected threshold codes,
and reduce `runCount` by exactly `2`. -/
theorem six_or_more_runs_strict_two_run_elimination (p a b c : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (htailHead : tail.head? = some false) (htailLast : tail.getLast? = some true) :
    let m := tail.count true
    let R := m + (a + c)
    let orig := List.replicate p false ++ List.replicate a true ++
      List.replicate b false ++ List.replicate c true ++ tail
    let cLeft := shiftPrefixCode p b (a + c) tail m
    let cRight := shiftPrefixCode p b (a + c) tail R
    cLeft.length = orig.length ∧ cRight.length = orig.length ∧
    cLeft.count true = orig.count true ∧ cRight.count true = orig.count true ∧
    cLeft[0]? = some false ∧ cRight[0]? = some false ∧
    ValidThresholdCode cLeft ∧ ValidThresholdCode cRight ∧
    runCount cLeft + 2 = runCount orig ∧ runCount cRight + 2 = runCount orig ∧
    (kemenyCode orig < kemenyCode cLeft ∨ kemenyCode orig < kemenyCode cRight) ∧
    (graphK (thresholdGraph orig) < graphK (thresholdGraph cLeft) ∨
      graphK (thresholdGraph orig) < graphK (thresholdGraph cRight)) := by
  dsimp only
  set m := tail.count true
  set R := m + (a + c)
  have horig : List.replicate p false ++ List.replicate a true ++
      List.replicate b false ++ List.replicate c true ++ tail =
      shiftPrefixCode p b (a + c) tail (m + c) := by
    have h1 : R - (m + c) = a := by omega
    have h2 : m + c - m = c := by omega
    simp only [shiftPrefixCode, m, R, h1, h2]
  obtain ⟨_, _, hdisjK, hdisjG⟩ :=
    shiftPrefixCode_chord_gap_and_strict_ascent p b (a + c) m (m + c) R tail
      hp hb htailLast (le_refl m) (by omega) (by omega) (le_refl R)
  obtain ⟨hrcMid, hrcLeft, hrcRight⟩ :=
    runCount_shift_mid_and_endpoints p a b c tail hp ha hb hc htailHead
  change runCount (shiftPrefixCode p b (a + c) tail (m + c)) = 4 + runCount tail at hrcMid
  change runCount (shiftPrefixCode p b (a + c) tail m) = 2 + runCount tail at hrcLeft
  change runCount (shiftPrefixCode p b (a + c) tail R) = 2 + runCount tail at hrcRight
  obtain ⟨hlenMid, hcntMid⟩ :=
    shiftPrefixCode_length_and_count p b (a + c) (m + c) tail (by omega) (by omega)
  obtain ⟨hlenLeft, hcntLeft⟩ :=
    shiftPrefixCode_length_and_count p b (a + c) m tail (le_refl m) (by omega)
  obtain ⟨hlenRight, hcntRight⟩ :=
    shiftPrefixCode_length_and_count p b (a + c) R tail (by omega) (le_refl R)
  have h0Left : (shiftPrefixCode p b (a + c) tail m)[0]? = some false := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
    simp [shiftPrefixCode, Nat.add_comm 1 p', List.replicate_succ]
  have h0Right : (shiftPrefixCode p b (a + c) tail R)[0]? = some false := by
    obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
    simp [shiftPrefixCode, Nat.add_comm 1 p', List.replicate_succ]
  rw [horig]
  exact ⟨by rw [hlenLeft, hlenMid], by rw [hlenRight, hlenMid],
    by rw [hcntLeft, hcntMid], by rw [hcntRight, hcntMid],
    h0Left, h0Right,
    valid_shiftPrefixCode p b (a + c) m tail hp htailLast,
    valid_shiftPrefixCode p b (a + c) R tail hp htailLast,
    by omega, by omega, hdisjK, hdisjG⟩

/-- Hamming distance between two equal-length binary lists. -/
def hammingDist : List Bool → List Bool → ℕ
  | [], [] => 0
  | x :: xs, y :: ys => (if x = y then 0 else 1) + hammingDist xs ys
  | _, _ => 0

private theorem hammingDist_self (xs : List Bool) : hammingDist xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp [hammingDist, ih]

private theorem hammingDist_append (xs₁ xs₂ ys₁ ys₂ : List Bool)
    (hlen : xs₁.length = ys₁.length) :
    hammingDist (xs₁ ++ xs₂) (ys₁ ++ ys₂) = hammingDist xs₁ ys₁ + hammingDist xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil => simp [hammingDist]
    | cons _ _ => simp at hlen
  | cons a tl ih =>
    cases ys₁ with
    | nil => simp at hlen
    | cons b tl' =>
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, hammingDist, ih tl' (by omega)]
      omega

private theorem replicate_split_right_w16 (n : ℕ) (b : Bool) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, ih]
    rw [← List.cons_append, ← List.replicate_succ]

private theorem hammingDist_shift_step (p b totalOnes k : ℕ) (tail : List Bool)
    (hb : 1 ≤ b) (hkm : tail.count true ≤ k) (hkR : k + 1 ≤ tail.count true + totalOnes) :
    hammingDist (shiftPrefixCode p b totalOnes tail k)
      (shiftPrefixCode p b totalOnes tail (k + 1)) = 2 := by
  set m := tail.count true
  set R := m + totalOnes
  have ha : R - k = (R - (k + 1)) + 1 := by omega
  have hc : (k + 1) - m = (k - m) + 1 := by omega
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  set pref := List.replicate p false ++ List.replicate (R - (k + 1)) true
  set suf := List.replicate (k - m) true ++ tail
  have h1 : shiftPrefixCode p (1 + b') totalOnes tail k =
      pref ++ (([true] ++ List.replicate b' false ++ [false]) ++ suf) := by
    dsimp only [shiftPrefixCode, pref, suf]
    change List.replicate p false ++ List.replicate (R - k) true ++
        List.replicate (1 + b') false ++ List.replicate (k - m) true ++ tail = _
    rw [ha, replicate_split_right_w16 (R - (k + 1)) true,
      Nat.add_comm 1 b', replicate_split_right_w16 b' false]
    simp only [List.append_assoc]
  have h2 : shiftPrefixCode p (1 + b') totalOnes tail (k + 1) =
      pref ++ (([false] ++ List.replicate b' false ++ [true]) ++ suf) := by
    dsimp only [shiftPrefixCode, pref, suf]
    change List.replicate p false ++ List.replicate (R - (k + 1)) true ++
        List.replicate (1 + b') false ++ List.replicate (k + 1 - m) true ++ tail = _
    rw [hc, List.replicate_succ (n := k - m) (a := true),
      Nat.add_comm 1 b', List.replicate_succ (n := b') (a := false)]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [h1, h2, hammingDist_append pref _ pref _ rfl,
    hammingDist_append _ suf _ suf (by simp),
    hammingDist_self, hammingDist_self, zero_add, add_zero]
  have hmid : hammingDist ([true] ++ (List.replicate b' false ++ [false]))
      ([false] ++ (List.replicate b' false ++ [true])) = 2 := by
    rw [hammingDist_append [true] _ [false] _ rfl,
      hammingDist_append (List.replicate b' false) [false] (List.replicate b' false) [true] rfl,
      hammingDist_self]
    decide
  simpa only [List.append_assoc] using hmid

/-- **Local 2-Bit Shift Ascent (All `>= 6`-Run Codes, Shifting the First Interior
`0^b` Run by 1 Position):**
For any `0^p 1^a 0^b 1^c tail` (`p, a, b, c >= 1`, `tail` ending in `true`),
at least one of the two 1-step shifts (`k -> k - 1` shifting `0^b` right by 1,
or `k -> k + 1` shifting `0^b` left by 1) strictly increases BOTH `kemenyCode`
and `graphK`, and each neighbor differs from the original code in EXACTLY 2
boundary bits (`hammingDist = 2`). -/
theorem six_or_more_runs_local_two_bit_shift_ascent (p a b c : ℕ) (tail : List Bool)
    (hp : 1 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (htailLast : tail.getLast? = some true) :
    let m := tail.count true
    let orig := shiftPrefixCode p b (a + c) tail (m + c)
    let shiftRight := shiftPrefixCode p b (a + c) tail (m + c - 1)
    let shiftLeft := shiftPrefixCode p b (a + c) tail (m + c + 1)
    hammingDist orig shiftRight = 2 ∧
    hammingDist orig shiftLeft = 2 ∧
    (kemenyCode orig < kemenyCode shiftRight ∨ kemenyCode orig < kemenyCode shiftLeft) ∧
    (graphK (thresholdGraph orig) < graphK (thresholdGraph shiftRight) ∨
      graphK (thresholdGraph orig) < graphK (thresholdGraph shiftLeft)) := by
  dsimp only
  set m := tail.count true
  have hkm1 : m ≤ m + c - 1 := by omega
  have hlt1 : m + c - 1 < m + c := by omega
  have hlt2 : m + c < m + c + 1 := by omega
  have hk2R : m + c + 1 ≤ m + (a + c) := by omega
  obtain ⟨_, _, hdisjK, hdisjG⟩ :=
    shiftPrefixCode_chord_gap_and_strict_ascent p b (a + c) (m + c - 1) (m + c) (m + c + 1) tail
      hp hb htailLast hkm1 hlt1 hlt2 hk2R
  have hdistL : hammingDist (shiftPrefixCode p b (a + c) tail (m + c))
      (shiftPrefixCode p b (a + c) tail (m + c + 1)) = 2 :=
    hammingDist_shift_step p b (a + c) (m + c) tail hb (by omega) (by omega)
  have hdistR : hammingDist (shiftPrefixCode p b (a + c) tail (m + c))
      (shiftPrefixCode p b (a + c) tail (m + c - 1)) = 2 := by
    have hsym : ∀ xs ys : List Bool, hammingDist xs ys = hammingDist ys xs := by
      intro xs ys
      induction xs generalizing ys with
      | nil => cases ys <;> rfl
      | cons u utl ih =>
        cases ys with
        | nil => rfl
        | cons v vtl =>
          simp only [hammingDist, ih vtl]
          by_cases huv : u = v <;> simp [huv, eq_comm]
    rw [hsym]
    have hstep := hammingDist_shift_step p b (a + c) (m + c - 1) tail hb hkm1 (by omega)
    have hrew : m + c - 1 + 1 = m + c := by omega
    rwa [hrew] at hstep
  exact ⟨hdistR, hdistL, hdisjK, hdisjG⟩

/-! ## Part III. Complete all-orders proof of Breen et al. (2025) Conjecture 3.13 (`n >= 4`) -/

private theorem split_leading_run (b : Bool) (xs : List Bool) (hhead : xs.head? = some b) :
    ∃ L rest, 1 ≤ L ∧ xs = List.replicate L b ++ rest ∧
      (rest = [] ∨ rest.head? = some (!b)) := by
  induction xs with
  | nil => simp at hhead
  | cons a tl ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases tl with
    | nil =>
      exact ⟨1, [], Nat.le_refl 1, by simp, Or.inl rfl⟩
    | cons c tl' =>
      by_cases hcb : c = a
      · subst hcb
        obtain ⟨L, rest, hL, heq, hrest⟩ := ih rfl
        refine ⟨L + 1, rest, by omega, ?_, hrest⟩
        rw [List.replicate_succ, List.cons_append, ← heq]
      · refine ⟨1, c :: tl', Nat.le_refl 1, by simp, Or.inr ?_⟩
        cases a <;> cases c <;> simp at hcb ⊢

private theorem normalized_code_run_trichotomy (code : List Bool)
    (h0 : code[0]? = some false) (hval : ValidThresholdCode code) :
    (runCount code = 2 ∧ ∃ p q, 1 ≤ p ∧ 1 ≤ q ∧ code = twoRunCode p q) ∨
    (runCount code = 4 ∧ ∃ p q s t, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ s ∧ 1 ≤ t ∧ code = fourRunCode p q s t) ∨
    (6 ≤ runCount code ∧
      ∃ p a b c tail, 1 ≤ p ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
        tail.head? = some false ∧ tail.getLast? = some true ∧
        code = List.replicate p false ++ List.replicate a true ++
          List.replicate b false ++ List.replicate c true ++ tail) := by
  have hhead0 : code.head? = some false := by
    cases code with
    | nil => simp at h0
    | cons x tl => simpa using h0
  obtain ⟨p, r₁, hp, hEq1, hr₁⟩ := split_leading_run false code hhead0
  have hr₁Ne : r₁ ≠ [] := by
    intro hnil
    subst hnil
    rw [List.append_nil] at hEq1
    have hlast := hval.2
    rw [hEq1, getLast?_replicate_pos p false hp] at hlast
    exact absurd hlast (by decide)
  have hr₁Head : r₁.head? = some true := hr₁.resolve_left hr₁Ne
  have hr₁Last : r₁.getLast? = some true := by
    have hlast := hval.2
    rw [hEq1, List.getLast?_append_of_ne_nil _ hr₁Ne] at hlast
    exact hlast
  obtain ⟨a, r₂, ha, hEq2, hr₂⟩ := split_leading_run true r₁ hr₁Head
  rcases hr₂ with rfl | hr₂Head
  · -- 2-run case
    rw [List.append_nil] at hEq2
    rw [hEq2] at hEq1
    refine Or.inl ⟨?_, p, a, hp, ha, hEq1⟩
    rw [hEq1]
    have h := runCount_append (List.replicate p false) (List.replicate a true)
      (by simp; omega) (by simp; omega)
    rw [runCount_replicate p false hp, runCount_replicate a true ha,
      getLast?_replicate_pos p false hp, head?_replicate_pos a true ha] at h
    simp at h
    omega
  · -- >= 4 runs
    have hr₂Ne : r₂ ≠ [] := by intro h; subst h; simp at hr₂Head
    have hr₂Last : r₂.getLast? = some true := by
      rw [hEq2, List.getLast?_append_of_ne_nil _ hr₂Ne] at hr₁Last
      exact hr₁Last
    obtain ⟨b, r₃, hb, hEq3, hr₃⟩ := split_leading_run false r₂ hr₂Head
    have hr₃Ne : r₃ ≠ [] := by
      intro hnil
      subst hnil
      rw [List.append_nil] at hEq3
      rw [hEq3, getLast?_replicate_pos b false hb] at hr₂Last
      exact absurd hr₂Last (by decide)
    have hr₃Head : r₃.head? = some true := hr₃.resolve_left hr₃Ne
    have hr₃Last : r₃.getLast? = some true := by
      rw [hEq3, List.getLast?_append_of_ne_nil _ hr₃Ne] at hr₂Last
      exact hr₂Last
    obtain ⟨c, tail, hc, hEq4, htail⟩ := split_leading_run true r₃ hr₃Head
    rcases htail with rfl | htailHead
    · -- 4-run case
      rw [List.append_nil] at hEq4
      have hcode4 : code = fourRunCode p a b c := by
        rw [hEq1, hEq2, hEq3, hEq4, fourRunCode]
        simp only [List.append_assoc]
      refine Or.inr (Or.inl ⟨?_, p, a, b, c, hp, ha, hb, hc, hcode4⟩)
      have hrc34 : runCount (List.replicate b false ++ List.replicate c true) = 2 := by
        have h := runCount_append (List.replicate b false) (List.replicate c true)
          (by simp; omega) (by simp; omega)
        rw [runCount_replicate b false hb, runCount_replicate c true hc,
          getLast?_replicate_pos b false hb, head?_replicate_pos c true hc] at h
        simp at h; omega
      have hrc234 : runCount (List.replicate a true ++ (List.replicate b false ++ List.replicate c true)) = 3 := by
        have h := runCount_append (List.replicate a true) (List.replicate b false ++ List.replicate c true)
          (by simp; omega) (by simp; omega)
        rw [runCount_replicate a true ha, getLast?_replicate_pos a true ha,
          List.head?_append_of_ne_nil _ (by simp; omega), head?_replicate_pos b false hb, hrc34] at h
        simp at h; omega
      have hrc1234 : runCount (List.replicate p false ++
          (List.replicate a true ++ (List.replicate b false ++ List.replicate c true))) = 4 := by
        have h := runCount_append (List.replicate p false)
          (List.replicate a true ++ (List.replicate b false ++ List.replicate c true))
          (by simp; omega) (by simp; omega)
        rw [runCount_replicate p false hp, getLast?_replicate_pos p false hp,
          List.head?_append_of_ne_nil _ (by simp; omega), head?_replicate_pos a true ha, hrc234] at h
        simp at h; omega
      simpa only [hcode4, fourRunCode, List.append_assoc] using hrc1234
    · -- >= 6 runs case
      have htailNe : tail ≠ [] := by intro h; subst h; simp at htailHead
      have htailLast : tail.getLast? = some true := by
        rw [hEq4, List.getLast?_append_of_ne_nil _ htailNe] at hr₃Last
        exact hr₃Last
      have hcode6 : code = List.replicate p false ++ List.replicate a true ++
          List.replicate b false ++ List.replicate c true ++ tail := by
        rw [hEq1, hEq2, hEq3, hEq4]
        simp only [List.append_assoc]
      -- tail starts with false and ends with true, so runCount tail >= 2
      have htailRC : 2 ≤ runCount tail := by
        obtain ⟨d, tl', hd, htlEq, htlRest⟩ := split_leading_run false tail htailHead
        have htl'Ne : tl' ≠ [] := by
          intro hnil; subst hnil; rw [List.append_nil] at htlEq
          rw [htlEq, getLast?_replicate_pos d false hd] at htailLast
          exact absurd htailLast (by decide)
        have htl'Head : tl'.head? = some true := htlRest.resolve_left htl'Ne
        have htl'RC : 1 ≤ runCount tl' := by
          cases tl' with
          | nil => exact absurd rfl htl'Ne
          | cons _ tl'' =>
            cases tl'' with
            | nil => simp [runCount]
            | cons _ _ =>
              have haux : ∀ xs : List Bool, xs ≠ [] → 1 ≤ runCount xs := by
                intro xs
                induction xs with
                | nil => intro h; exact absurd rfl h
                | cons x ys ihy =>
                  intro _
                  cases ys with
                  | nil => simp [runCount]
                  | cons y zs =>
                    have := ihy (by simp)
                    simp only [runCount]; omega
              exact haux _ htl'Ne
        have h := runCount_append (List.replicate d false) tl' (by simp; omega) htl'Ne
        rw [runCount_replicate d false hd, getLast?_replicate_pos d false hd, htl'Head] at h
        rw [htlEq]
        simp at h
        omega
      have hrcMid := (runCount_shift_mid_and_endpoints p a b c tail hp ha hb hc htailHead).1
      have hshiftEq : shiftPrefixCode p b (a + c) tail (tail.count true + c) = code := by
        have h1 : tail.count true + (a + c) - (tail.count true + c) = a := by omega
        have h2 : tail.count true + c - tail.count true = c := by omega
        simp only [shiftPrefixCode, h1, h2, hcode6]
      rw [hshiftEq] at hrcMid
      exact Or.inr (Or.inr ⟨by omega, p, a, b, c, tail, hp, ha, hb, hc, htailHead, htailLast, hcode6⟩)

/-- **Strong-Induction Reduction to `<= 4` Runs Preserving `(n, R)`:**
Every normalized `ValidThresholdCode` with `6 <= runCount code` is strictly
dominated in BOTH `kemenyCode` and `graphK` by a normalized `ValidThresholdCode`
of the exact same length `n`, the exact same count of `true` bits `R`, and
`runCount code' <= 4`. -/
theorem six_or_more_runs_dominated_by_at_most_four_runs_same_n_R (code : List Bool)
    (h0 : code[0]? = some false) (hval : ValidThresholdCode code) (h6 : 6 ≤ runCount code) :
    ∃ code' : List Bool,
      code'.length = code.length ∧
      code'.count true = code.count true ∧
      code'[0]? = some false ∧
      ValidThresholdCode code' ∧
      runCount code' ≤ 4 ∧
      kemenyCode code < kemenyCode code' ∧
      graphK (thresholdGraph code) < graphK (thresholdGraph code') := by
  have hstrong : ∀ r : ℕ, ∀ cs : List Bool, runCount cs = r →
      cs[0]? = some false → ValidThresholdCode cs → 6 ≤ r →
      ∃ cs' : List Bool,
        cs'.length = cs.length ∧ cs'.count true = cs.count true ∧
        cs'[0]? = some false ∧ ValidThresholdCode cs' ∧ runCount cs' ≤ 4 ∧
        kemenyCode cs < kemenyCode cs' ∧ graphK (thresholdGraph cs) < graphK (thresholdGraph cs') := by
    intro r
    refine Nat.strong_induction_on r ?_
    intro r ih cs hr hcs0 hcsval hr6
    rcases normalized_code_run_trichotomy cs hcs0 hcsval with
      ⟨hrc2, _⟩ | ⟨hrc4, _⟩ | ⟨_, p, a, b, d, tail, hp, ha, hb, hd, hth, htl, hcseq⟩
    · omega
    · omega
    · obtain ⟨hlenL, hlenR, hcntL, hcntR, h0L, h0R, hvalL, hvalR, hrcL, hrcR, hdisjK, _⟩ :=
        six_or_more_runs_strict_two_run_elimination p a b d tail hp ha hb hd hth htl
      rw [← hcseq] at hlenL hlenR hcntL hcntR hrcL hrcR hdisjK
      have hstep : ∃ cs₁ : List Bool,
          cs₁.length = cs.length ∧ cs₁.count true = cs.count true ∧
          cs₁[0]? = some false ∧ ValidThresholdCode cs₁ ∧ runCount cs₁ + 2 = runCount cs ∧
          kemenyCode cs < kemenyCode cs₁ := by
        rcases hdisjK with hltL | hltR
        · exact ⟨_, hlenL, hcntL, h0L, hvalL, hrcL, hltL⟩
        · exact ⟨_, hlenR, hcntR, h0R, hvalR, hrcR, hltR⟩
      obtain ⟨cs₁, hlen1, hcnt1, h01, hval1, hrc1, hlt1⟩ := hstep
      by_cases hle4 : runCount cs₁ ≤ 4
      · refine ⟨cs₁, hlen1, hcnt1, h01, hval1, hle4, hlt1, ?_⟩
        rw [graphK_thresholdGraph_eq_kemenyCode cs hcsval,
          graphK_thresholdGraph_eq_kemenyCode cs₁ hval1]
        exact hlt1
      · have hrc1ge6 : 6 ≤ runCount cs₁ := by
          rcases normalized_code_run_trichotomy cs₁ h01 hval1 with
            ⟨h2, _⟩ | ⟨h4, _⟩ | ⟨h6', _⟩
          · omega
          · omega
          · exact h6'
        obtain ⟨cs₂, hlen2, hcnt2, h02, hval2, hle4₂, hlt2, _⟩ :=
          ih (runCount cs₁) (by omega) cs₁ rfl h01 hval1 hrc1ge6
        have hlt12 : kemenyCode cs < kemenyCode cs₂ := lt_trans hlt1 hlt2
        refine ⟨cs₂, hlen2.trans hlen1, hcnt2.trans hcnt1, h02, hval2, hle4₂, hlt12, ?_⟩
        rw [graphK_thresholdGraph_eq_kemenyCode cs hcsval,
          graphK_thresholdGraph_eq_kemenyCode cs₂ hval2]
        exact hlt12
  exact hstrong (runCount code) code rfl h0 hval h6

private theorem upgrade_pineapple_param_ge2 (n r : ℕ) (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hrLt : r + 1 < n)
    (c : List Bool) (hlt : kemenyCode c < kemenyCode (pineappleCode n r)) :
    ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧ kemenyCode c < kemenyCode (pineappleCode n r') := by
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · obtain ⟨hgap, hpos⟩ := kemenyCode_pineapple2_sub_star_exact n hn
    have hstar : pineappleCode n 1 = List.replicate (n - 1) false ++ [true] := by
      rw [pineappleCode_eq_star n (by omega), twoRunCode, List.replicate_one]
    rw [hstar] at hlt
    exact ⟨2, Nat.le_refl 2, by omega, by linarith⟩
  · exact ⟨r, by omega, hrLt, hlt⟩

private theorem at_most_four_run_is_pineapple_or_dominated (code : List Bool)
    (hn : 4 ≤ code.length) (h0 : code[0]? = some false) (hval : ValidThresholdCode code)
    (hle4 : runCount code ≤ 4)
    (h24 :
      (∀ p q, 1 ≤ p → 2 ≤ q →
        ∃ r, 1 ≤ r ∧ r + 1 < p + q ∧
          kemenyCode (twoRunCode p q) < kemenyCode (pineappleCode (p + q) r)) ∧
      (∀ p q s t, 1 ≤ p → 1 ≤ q → 1 ≤ s → 1 ≤ t → ¬ (p = 1 ∧ t = 1) →
        ∃ r, 1 ≤ r ∧ r + 1 < p + q + s + t ∧
          kemenyCode (fourRunCode p q s t) < kemenyCode (pineappleCode (p + q + s + t) r))) :
    (∃ r, 2 ≤ r ∧ r + 1 < code.length ∧ code = pineappleCode code.length r) ∨
    (∃ r, 2 ≤ r ∧ r + 1 < code.length ∧ kemenyCode code < kemenyCode (pineappleCode code.length r)) := by
  rcases normalized_code_run_trichotomy code h0 hval with
    ⟨_, p, q, hp, hq, hcodeEq⟩ | ⟨_, p, q, s, t, hp, hq, hs, ht, hcodeEq⟩ | ⟨h6, _⟩
  · -- 2-run case
    have hlen : code.length = p + q := by rw [hcodeEq]; simp [twoRunCode]
    rcases eq_or_lt_of_le hq with rfl | hq2
    · -- Star S_n: strictly beaten by pineappleCode n 2
      have hstar : code = List.replicate (code.length - 1) false ++ [true] := by
        rw [hlen, hcodeEq]
        have hsub : p + 1 - 1 = p := by omega
        simp [twoRunCode, hsub]
      obtain ⟨hgap, hpos⟩ := kemenyCode_pineapple2_sub_star_exact code.length hn
      rw [← hstar] at hgap
      exact Or.inr ⟨2, Nat.le_refl 2, by omega, by linarith⟩
    · -- Non-star 2-run elimination
      obtain ⟨r, hr1, hrLt, hlt⟩ := h24.1 p q hp (by omega)
      rw [← hcodeEq, ← hlen] at hlt
      rw [← hlen] at hrLt
      exact Or.inr (upgrade_pineapple_param_ge2 code.length r hn hr1 hrLt code hlt)
  · -- 4-run case
    have hlen : code.length = p + q + s + t := by rw [hcodeEq]; simp [fourRunCode]; omega
    by_cases hpin : p = 1 ∧ t = 1
    · rcases hpin with ⟨rfl, rfl⟩
      refine Or.inl ⟨q + 1, by omega, by omega, ?_⟩
      rw [hlen, hcodeEq, pineappleCode_eq_fourRun]
      have h1 : q + 1 - 1 = q := by omega
      have h2 : 1 + q + s + 1 - 1 - (q + 1) = s := by omega
      rw [h1, h2]
    · obtain ⟨r, hr1, hrLt, hlt⟩ := h24.2 p q s t hp hq hs ht hpin
      rw [← hcodeEq, ← hlen] at hlt
      rw [← hlen] at hrLt
      exact Or.inr (upgrade_pineapple_param_ge2 code.length r hn hr1 hrLt code hlt)
  · omega

private theorem valid_pineappleCode_w16 (n r : ℕ) (hr : 1 ≤ r) (hrLt : r < n) :
    ValidThresholdCode (pineappleCode n r) ∧ (pineappleCode n r).length = n := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [pineappleCode]; omega
  · rw [pineappleCode, List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  · simp [pineappleCode]; omega

/-- **CROWN THEOREM 1: Complete All-Orders Proof of Breen et al. (2025) Conjecture 3.13
(Strict Domination of Every Non-Pineapple Connected Threshold Graph for All `n >= 4`):**
For EVERY vertex order `n >= 4` and EVERY connected threshold creation code
`code` (`ValidThresholdCode code`, `code.length = n`) whose normalized form
`false :: code.tail` is NOT a proper pineapple `pineappleCode n r`
(`2 <= r` and `r + 1 < n`), there exists a proper same-order pineapple
`pineappleCode n r` (`2 <= r` and `r + 1 < n`) strictly exceeding `code` in
BOTH `kemenyCode` and actual random-walk Kemeny's constant `graphK`. -/
theorem breen_conjecture_3_13_strict_domination_all_orders (n : ℕ) (hn : 4 ≤ n)
    (code : List Bool) (hlen : code.length = n) (hval : ValidThresholdCode code)
    (hnotPin : ¬ ∃ r, 2 ≤ r ∧ r + 1 < n ∧ false :: code.tail = pineappleCode n r) :
    ∃ r, 2 ≤ r ∧ r + 1 < n ∧
      kemenyCode code < kemenyCode (pineappleCode n r) ∧
      graphK (thresholdGraph code) < graphK (thresholdGraph (pineappleCode n r)) := by
  cases code with
  | nil => simp at hlen; omega
  | cons b tl =>
    set cs := false :: tl
    have hcLen : cs.length = n := by simpa [cs] using hlen
    have hcVal : ValidThresholdCode cs := (validThresholdCode_head_iff b tl).mp hval
    have hc0 : cs[0]? = some false := rfl
    have hkEq : kemenyCode (b :: tl) = kemenyCode cs := rfl
    have hGeq : graphK (thresholdGraph (b :: tl)) = graphK (thresholdGraph cs) :=
      graphK_thresholdGraph_head_invariance b tl
    have hdom : ∃ r, 2 ≤ r ∧ r + 1 < n ∧ kemenyCode cs < kemenyCode (pineappleCode n r) := by
      by_cases hle4 : runCount cs ≤ 4
      · rcases at_most_four_run_is_pineapple_or_dominated cs (by omega) hc0 hcVal hle4
            all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple with
          ⟨r, hr2, hrLt, hEq⟩ | ⟨r, hr2, hrLt, hlt⟩
        · rw [hcLen] at hrLt hEq
          exact absurd ⟨r, hr2, hrLt, hEq⟩ hnotPin
        · rw [hcLen] at hrLt hlt
          exact ⟨r, hr2, hrLt, hlt⟩
      · have hge6 : 6 ≤ runCount cs := by
          rcases normalized_code_run_trichotomy cs hc0 hcVal with ⟨h2, _⟩ | ⟨h4, _⟩ | ⟨h6, _⟩
          · omega
          · omega
          · exact h6
        obtain ⟨cs', hlen', _, h0', hval', hle4', hlt', _⟩ :=
          six_or_more_runs_dominated_by_at_most_four_runs_same_n_R cs hc0 hcVal hge6
        have hc'Len : cs'.length = n := hlen'.trans hcLen
        rcases at_most_four_run_is_pineapple_or_dominated cs' (by omega) h0' hval' hle4'
            all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple with
          ⟨r, hr2, hrLt, hEq⟩ | ⟨r, hr2, hrLt, hlt2⟩
        · rw [hc'Len] at hrLt hEq
          exact ⟨r, hr2, hrLt, by rwa [← hEq]⟩
        · rw [hc'Len] at hrLt hlt2
          exact ⟨r, hr2, hrLt, lt_trans hlt' hlt2⟩
    obtain ⟨r, hr2, hrLt, hltK⟩ := hdom
    have hpinVal := (valid_pineappleCode_w16 n r (by omega) (by omega)).1
    refine ⟨r, hr2, hrLt, ?_, ?_⟩
    · rwa [hkEq]
    · rw [hGeq, graphK_thresholdGraph_eq_kemenyCode cs hcVal,
        graphK_thresholdGraph_eq_kemenyCode _ hpinVal]
      exact hltK

/-- **CROWN THEOREM 2: Global Maximizer Existence and Classification of All Global Maximizers
of Breen et al. (2025) Conjecture 3.13 (All Orders `n >= 4`):**
For EVERY vertex order `n >= 4`:
1. There exists a proper pineapple parameter `r` (`2 <= r` and `r + 1 < n`)
   whose threshold graph `thresholdGraph (pineappleCode n r)` attains the GLOBAL
   MAXIMUM of `graphK (thresholdGraph _)` over ALL `ValidThresholdCode`s of
   length `n`.
2. EVERY `ValidThresholdCode code` of length `n` attaining that global maximum
   satisfies `false :: code.tail = pineappleCode n r'` for some proper pineapple
   parameter `r'` (`2 <= r'` and `r' + 1 < n`), AND its threshold graph is BOTH
   graph-isomorphic (`thresholdGraph code ≃g thresholdGraph (pineappleCode n r')`)
   AND heterogeneously equal (`HEq`) to `thresholdGraph (pineappleCode n r')`.
   (Two non-isomorphic pineapples can tie for the global maximum, as certified
   at `n = 21` in `pineapple_global_maximizer_tie_at_n21`.) -/
theorem breen_conjecture_3_13_global_maximizer_is_pineapple (n : ℕ) (hn : 4 ≤ n) :
    ∃ r, 2 ≤ r ∧ r + 1 < n ∧
      (pineappleCode n r).length = n ∧
      ValidThresholdCode (pineappleCode n r) ∧
      (∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n r))) ∧
      (∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph (pineappleCode n r)) ≤ graphK (thresholdGraph code) →
        ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧
          false :: code.tail = pineappleCode n r' ∧
          Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n r')) ∧
          HEq (thresholdGraph code) (thresholdGraph (pineappleCode n r'))) := by
  let S : Finset ℕ := Finset.Icc 2 (n - 2)
  have hSne : S.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_refl 2, by omega⟩⟩
  obtain ⟨rStar, hrStarMem, hrStarMax⟩ :=
    Finset.exists_max_image S (fun r => graphK (thresholdGraph (pineappleCode n r))) hSne
  have hrStar2 : 2 ≤ rStar := (Finset.mem_Icc.mp hrStarMem).1
  have hrStarLt : rStar + 1 < n := by
    have := (Finset.mem_Icc.mp hrStarMem).2
    omega
  obtain ⟨hpinVal, hpinLen⟩ := valid_pineappleCode_w16 n rStar (by omega) (by omega)
  have hglobal : ∀ code : List Bool, code.length = n → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n rStar)) := by
    intro code hlen hval
    by_cases hpin : ∃ r, 2 ≤ r ∧ r + 1 < n ∧ false :: code.tail = pineappleCode n r
    · obtain ⟨r, hr2, hrLt, hEq⟩ := hpin
      cases code with
      | nil => simp at hlen; omega
      | cons b tl =>
        rw [graphK_thresholdGraph_head_invariance b tl]
        simp only [List.tail_cons] at hEq
        rw [hEq]
        exact hrStarMax r (Finset.mem_Icc.mpr ⟨hr2, by omega⟩)
    · obtain ⟨r, hr2, hrLt, _, hltG⟩ :=
        breen_conjecture_3_13_strict_domination_all_orders n hn code hlen hval hpin
      exact le_trans hltG.le (hrStarMax r (Finset.mem_Icc.mpr ⟨hr2, by omega⟩))
  refine ⟨rStar, hrStar2, hrStarLt, hpinLen, hpinVal, hglobal, ?_⟩
  intro code hlen hval hge
  by_cases hpin : ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧ false :: code.tail = pineappleCode n r'
  · obtain ⟨r', hr'2, hr'Lt, hEq⟩ := hpin
    refine ⟨r', hr'2, hr'Lt, hEq, ?_, ?_⟩
    · cases code with
      | nil => simp at hlen; omega
      | cons b tl =>
        simp only [List.tail_cons] at hEq
        rw [← hEq, thresholdGraph_head_invariance b tl]
        exact ⟨SimpleGraph.Iso.refl⟩
    · cases code with
      | nil => simp at hlen; omega
      | cons b tl =>
        simp only [List.tail_cons] at hEq
        rw [← hEq]
        exact heq_of_eq (thresholdGraph_head_invariance b tl)
  · obtain ⟨r, hr2, hrLt, _, hltG⟩ :=
      breen_conjecture_3_13_strict_domination_all_orders n hn code hlen hval hpin
    have hle := hrStarMax r (Finset.mem_Icc.mpr ⟨hr2, by omega⟩)
    exact absurd (lt_of_lt_of_le hltG hle) (not_lt_of_ge hge)

private theorem graphVolQ_threshold_eq_codeVolume_w16 (code : List Bool)
    (h : ValidThresholdCode code) :
    graphVolQ (thresholdGraph code) = (codeVolume code : ℚ) := by
  have h1 := (threshold_graph_volume_and_kemeny_bridge code h (fun _ => 0)).2.2.2.1
  have h2 := (threshold_graph_laplacian_dirichlet_and_volume code (fun _ => 0)).2.2.2
  have hR : (graphVolQ (thresholdGraph code) : ℝ) = ((codeVolume code : ℚ) : ℝ) := by
    calc (graphVolQ (thresholdGraph code) : ℝ)
        = ∑ i : Fin code.length, (thresholdWeightedGraph code).deg i := h1.symm
      _ = (codeVolume code : ℝ) := h2
      _ = ((codeVolume code : ℚ) : ℝ) := by norm_cast
  exact_mod_cast hR

/-! ### Graph-isomorphism invariance, pineapple adjacency structure, exact `q*(n)` selector, and `n = 21` tie -/

/-- Total degree volume `graphVolQ` is invariant under graph isomorphism `G ≃g H`. -/
theorem graphVolQ_iso_invariant {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    graphVolQ G = graphVolQ H := by
  unfold graphVolQ graphDegQ
  have hdeg : ∀ u : Fin n, (G.degree u : ℚ) = (H.degree (f u) : ℚ) := fun u => by
    exact_mod_cast (f.degree_eq u).symm
  simp_rw [hdeg]
  exact Equiv.sum_comp f.toEquiv (fun v : Fin m => (H.degree v : ℚ))

/-- Random-walk Kemeny's constant `graphK` is invariant under arbitrary graph
isomorphism `G ≃g H` (so Conjecture 3.13 transports directly to arbitrarily
vertex-relabeled connected threshold graphs). -/
theorem graphK_iso_invariant {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : G ≃g H) :
    graphK G = graphK H := by
  have hdeg : ∀ v : Fin m, graphDegQ H v = graphDegQ G (f.symm v) := fun v => by
    unfold graphDegQ
    exact_mod_cast (f.symm.degree_eq v).symm
  have hvol : graphVolQ H = graphVolQ G := (graphVolQ_iso_invariant f).symm
  have hF : graphFundOp H = Matrix.reindex f.toEquiv f.toEquiv (graphFundOp G) := by
    ext u v
    simp only [graphFundOp, graphTransition, graphLimit, graphStationary, graphAdjQ,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, hdeg, hvol]
    have hadj : H.Adj u v ↔ G.Adj (f.symm u) (f.symm v) := f.symm.map_rel_iff.symm
    have heq : u = v ↔ f.symm u = f.symm v := f.symm.injective.eq_iff.symm
    simp only [hadj, heq]
    rfl
  have hInv : (graphFundOp H)⁻¹ = Matrix.reindex f.toEquiv f.toEquiv (graphFundOp G)⁻¹ := by
    rw [hF, Matrix.inv_def, Matrix.inv_def, Matrix.det_reindex_self, Matrix.adjugate_reindex]
    ext u v
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have htr : Matrix.trace (graphFundOp H)⁻¹ = Matrix.trace (graphFundOp G)⁻¹ := by
    rw [hInv, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp f.symm.toEquiv (fun i : Fin n => (graphFundOp G)⁻¹ i i)
  unfold graphK
  rw [htr]

/-- Explicit structural characterization of the proper pineapple threshold graph
`thresholdGraph (pineappleCode n r)` (`2 <= r` and `r + 1 < n`):
1. Exact adjacency relation: `u` and `v` are adjacent iff `u ≠ v` and either
   both lie in `{0, ..., r - 1}` or one of them is the hub `n - 1`.
2. Clique `C = {0, ..., r - 1, n - 1}` has exact cardinality `q = r + 1`
   (`3 <= q <= n - 1`) and every pair of distinct vertices in `C` is adjacent.
3. Pendant set `P = {r, ..., n - 2}` has exact cardinality `n - r - 1 >= 1`,
   and each pendant vertex is adjacent solely to the hub `n - 1`.
4. Exact total degree volume `graphVolQ = r * (r - 1) + 2 * (n - 1)`
   (corresponding to `r * (r - 1) / 2 + (n - 1)` edges). -/
theorem thresholdGraph_pineappleCode_adj (n r : ℕ) (hr2 : 2 ≤ r) (hrLt : r + 1 < n) :
    let G := thresholdGraph (pineappleCode n r)
    (∀ u v : Fin (pineappleCode n r).length,
      G.Adj u v ↔ u ≠ v ∧ ((u.val < r ∧ v.val < r) ∨ u.val = n - 1 ∨ v.val = n - 1)) ∧
    ((Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
      u.val < r ∨ u.val = n - 1)).card = r + 1 ∧
      ∀ u v : Fin (pineappleCode n r).length,
        (u.val < r ∨ u.val = n - 1) → (v.val < r ∨ v.val = n - 1) → u ≠ v → G.Adj u v) ∧
    ((Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
      r ≤ u.val ∧ u.val < n - 1)).card = n - r - 1 ∧
      ∀ u v : Fin (pineappleCode n r).length,
        (r ≤ u.val ∧ u.val < n - 1) → (G.Adj u v ↔ v.val = n - 1)) ∧
    graphVolQ G = (r : ℚ) * ((r : ℚ) - 1) + 2 * ((n : ℚ) - 1) := by
  dsimp only
  obtain ⟨hval, hlen⟩ := valid_pineappleCode_w16 n r (by omega) (by omega)
  have hbit : ∀ j : ℕ, 1 ≤ j → j < n →
      ((pineappleCode n r)[j]? = some true ↔ j < r ∨ j = n - 1) := by
    intro j hj1 hjn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj1
    have hrew : 1 + m = m + 1 := by omega
    rw [hrew, pineappleCode]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.getElem?_cons_succ]
    by_cases h1 : m < r - 1
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left h1]
      exact ⟨fun _ => Or.inl (by omega), fun _ => rfl⟩
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate]
      by_cases h2 : m - (r - 1) < n - 1 - r
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left h2]
        constructor
        · intro hf; exact absurd hf (by decide)
        · intro hor; omega
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_replicate]
        have hzero : m - (r - 1) - (n - 1 - r) = 0 := by omega
        rw [hzero, List.getElem?_cons_zero]
        exact ⟨fun _ => Or.inr (by omega), fun _ => rfl⟩
  have hadj : ∀ u v : Fin (pineappleCode n r).length,
      (thresholdGraph (pineappleCode n r)).Adj u v ↔
        u ≠ v ∧ ((u.val < r ∧ v.val < r) ∨ u.val = n - 1 ∨ v.val = n - 1) := by
    intro u v
    simp only [thresholdGraph]
    have huLt : u.val < n := Nat.lt_of_lt_of_eq u.isLt hlen
    have hvLt : v.val < n := Nat.lt_of_lt_of_eq v.isLt hlen
    constructor
    · rintro ⟨hne, hmax⟩
      refine ⟨hne, ?_⟩
      have hneVal : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have h1 : 1 ≤ max u.val v.val := by omega
      have h2 : max u.val v.val < n := by omega
      have hor := (hbit (max u.val v.val) h1 h2).mp hmax
      omega
    · rintro ⟨hne, hcond⟩
      refine ⟨hne, ?_⟩
      have hneVal : u.val ≠ v.val := fun h => hne (Fin.ext h)
      have h1 : 1 ≤ max u.val v.val := by omega
      have h2 : max u.val v.val < n := by omega
      exact (hbit (max u.val v.val) h1 h2).mpr (by omega)
  have hcliqueCard :
      (Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
        u.val < r ∨ u.val = n - 1)).card = r + 1 := by
    have hbij :
        (Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
          u.val < r ∨ u.val = n - 1)).card = (Finset.range r ∪ {n - 1}).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        rcases (Finset.mem_filter.mp hu).2 with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · have hlt : x < r := Finset.mem_range.mp hx1
          exact ⟨⟨x, by rw [hlen]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩, rfl⟩
        · have heq : x = n - 1 := Finset.mem_singleton.mp hx2
          exact ⟨⟨x, by rw [hlen]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr heq⟩, rfl⟩
    rw [hbij, Finset.card_union_of_disjoint]
    · simp [Finset.card_range]
    · rw [Finset.disjoint_singleton_right, Finset.mem_range]
      omega
  have hpendantCard :
      (Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
        r ≤ u.val ∧ u.val < n - 1)).card = n - r - 1 := by
    have hbij :
        (Finset.univ.filter (fun u : Fin (pineappleCode n r).length =>
          r ≤ u.val ∧ u.val < n - 1)).card = (Finset.Ico r (n - 1)).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hx
        exact ⟨⟨x, by rw [hlen]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
    omega
  have hvol : graphVolQ (thresholdGraph (pineappleCode n r)) =
      (r : ℚ) * ((r : ℚ) - 1) + 2 * ((n : ℚ) - 1) := by
    rw [graphVolQ_threshold_eq_codeVolume_w16 _ hval, codeVolume, pineappleCode]
    simp only [List.cons_append, List.nil_append, List.append_assoc, List.tail_cons]
    rw [codeVolumeFrom_replicate_true, codeVolumeFrom_replicate_false]
    have hidx : 1 + (r - 1) + (n - 1 - r) = n - 1 := by omega
    rw [hidx, codeVolumeFrom, ite_eq_left rfl, codeVolumeFrom, add_zero]
    have hrSub1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
    have hrSub2 : ((r - 1 - 1 : ℕ) : ℚ) = (r : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega), hrSub1]; ring
    have hnSub1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub (by omega)
    push_cast [hrSub1, hrSub2, hnSub1]
    ring
  refine ⟨hadj, ⟨hcliqueCard, fun u v hu hv hne => (hadj u v).mpr ⟨hne, by omega⟩⟩,
    ⟨hpendantCard, fun u v hu => ?_⟩, hvol⟩
  rw [hadj u v]
  constructor
  · rintro ⟨_, hor⟩; omega
  · intro hv; exact ⟨fun h => by subst h; omega, Or.inr (Or.inr hv)⟩

/-- Exact closed-form Kemeny's constant `f_t(r)` of the proper pineapple
`pineappleCode (t + 1) r` (`t = n - 1`, `2 <= r <= t - 1`):
`pineappleK t r = t - 3 + 2 / (r + 1) + t * (2 * r + 1) / (2 * t + r * (r - 1))`. -/
def pineappleK (t r : ℚ) : ℚ :=
  t - 3 + 2 / (r + 1) + t * (2 * r + 1) / (2 * t + r * (r - 1))

/-- Exact closed-form evaluation of `kemenyCode` and `graphK` on every proper
pineapple `pineappleCode n r` (`2 <= r`, `r + 1 < n`). -/
theorem kemenyCode_pineapple_eq_pineappleK (n r : ℕ) (hr2 : 2 ≤ r) (hrLt : r + 1 < n) :
    kemenyCode (pineappleCode n r) = pineappleK ((n - 1 : ℕ) : ℚ) (r : ℚ) ∧
    graphK (thresholdGraph (pineappleCode n r)) = pineappleK ((n - 1 : ℕ) : ℚ) (r : ℚ) := by
  have hval := (valid_pineappleCode_w16 n r (by omega) (by omega)).1
  have hk : kemenyCode (pineappleCode n r) = pineappleK ((n - 1 : ℕ) : ℚ) (r : ℚ) := by
    rw [pineappleCode_eq_fourRun,
      kemenyCode_fourRun_exact 1 (r - 1) (n - 1 - r) 1 (le_refl 1) (by omega) (by omega) (le_refl 1)]
    set t : ℚ := ((n - 1 : ℕ) : ℚ)
    set rQ : ℚ := (r : ℚ)
    have ht3 : (3 : ℚ) ≤ t := by
      dsimp only [t]; exact_mod_cast (by omega : 3 ≤ n - 1)
    have hr2Q : (2 : ℚ) ≤ rQ := by dsimp only [rQ]; exact_mod_cast hr2
    have hrm1 : ((r - 1 : ℕ) : ℚ) = rQ - 1 := Nat.cast_sub (by omega)
    have hsr : ((n - 1 - r : ℕ) : ℚ) = t - rQ := by
      rw [Nat.cast_sub (by omega)]
    rw [hrm1, hsr]
    simp only [Nat.cast_one]
    unfold fourRunNum fourRunDen fourRunVol pineappleK
    have h1 : (1 : ℚ) + (rQ - 1) + (t - rQ) + 1 = t + 1 := by ring
    have h2 : (1 : ℚ) + (rQ - 1) = rQ := by ring
    have h3 : (1 : ℚ) + (rQ - 1) + (t - rQ) = t := by ring
    have h4 : (1 : ℚ) + (rQ - 1) + 1 = rQ + 1 := by ring
    have hV : (rQ - 1) * (2 * 1 + (rQ - 1) - 1) + 1 * (2 * (t + 1) - 1 - 1) =
        2 * t + rQ * (rQ - 1) := by ring
    have htp1Pos : 0 < t + 1 := by linarith
    have htPos : 0 < t := by linarith
    have hrPos : 0 < rQ := by linarith
    have hrp1Pos : 0 < rQ + 1 := by linarith
    have hVpos : 0 < 2 * t + rQ * (rQ - 1) := by nlinarith
    dsimp only
    rw [h1, h3, h4, h2, hV]
    set V : ℚ := 2 * t + rQ * (rQ - 1)
    have hVne : V ≠ 0 := ne_of_gt hVpos
    have htp1Ne : t + 1 ≠ 0 := ne_of_gt htp1Pos
    have htNe : t ≠ 0 := ne_of_gt htPos
    have hrNe : rQ ≠ 0 := ne_of_gt hrPos
    have hrp1Ne : rQ + 1 ≠ 0 := ne_of_gt hrp1Pos
    field_simp [htp1Ne, htNe, hrNe, hrp1Ne, hVne]
    dsimp only [V]
    ring
  exact ⟨hk, (graphK_thresholdGraph_eq_kemenyCode _ hval).trans hk⟩

private theorem pineappleK_fwd_diff_exact (t r : ℚ) (hr : 1 ≤ r) (ht : 0 < t) :
    pineappleK t (r + 1) - pineappleK t r =
      (2 * r * (2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1))) /
        ((r + 1) * (r + 2) * (2 * t + r * (r - 1)) * (2 * t + (r + 1) * r)) := by
  unfold pineappleK
  have h1 : 0 < r + 1 := by linarith
  have h2 : 0 < r + 2 := by linarith
  have h3 : 0 < 2 * t + r * (r - 1) := by nlinarith
  have h4 : 0 < 2 * t + (r + 1) * r := by nlinarith
  have h4' : 2 * t + (r + 1) * ((r + 1) - 1) = 2 * t + (r + 1) * r := by ring
  have h2' : r + 1 + 1 = r + 2 := by ring
  rw [h4', h2']
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ne_of_gt h4]
  ring

/-- Forward-difference ascent law for proper pineapples (Breen et al., Lemma 3.14
regime): whenever `1 <= r`, `0 < t`, and `(r + 2)^2 <= 2 * t`,
`pineappleK t r < pineappleK t (r + 1)`. -/
theorem pineappleK_fwd_diff_pos (t r : ℚ) (hr : 1 ≤ r) (ht : 0 < t)
    (hle : (r + 2) ^ 2 ≤ 2 * t) :
    pineappleK t r < pineappleK t (r + 1) := by
  have hdiff := pineappleK_fwd_diff_exact t r hr ht
  have hden : 0 < (r + 1) * (r + 2) * (2 * t + r * (r - 1)) * (2 * t + (r + 1) * r) := by
    have h1 : 0 < r + 1 := by linarith
    have h2 : 0 < r + 2 := by linarith
    have h3 : 0 < 2 * t + r * (r - 1) := by nlinarith
    have h4 : 0 < 2 * t + (r + 1) * r := by nlinarith
    positivity
  set d : ℚ := 2 * t - (r + 2) ^ 2
  have hd : 0 ≤ d := sub_nonneg.mpr hle
  have hpoly :
      2 * (2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1)) =
        (2 * r ^ 4 + 10 * r ^ 3 + 32 * r ^ 2 + 50 * r + 32) +
          (r ^ 3 + 9 * r ^ 2 + 20 * r + 20) * d + (r + 3) * d ^ 2 := by
    dsimp only [d]; ring
  have hnum : 0 < 2 * r * (2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1)) := by
    have hr0 : 0 < r := by linarith
    have hq : 0 < 2 * (2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1)) := by
      rw [hpoly]; positivity
    nlinarith
  have hpos : 0 < pineappleK t (r + 1) - pineappleK t r := by
    rw [hdiff]; exact div_pos hnum hden
  linarith

/-- Forward-difference descent law for proper pineapples: whenever `1 <= r`,
`0 < t`, and `2 * t <= (r + 1)^2`, `pineappleK t (r + 1) < pineappleK t r`. -/
theorem pineappleK_fwd_diff_neg (t r : ℚ) (hr : 1 ≤ r) (ht : 0 < t)
    (hle : 2 * t ≤ (r + 1) ^ 2) :
    pineappleK t (r + 1) < pineappleK t r := by
  have hdiff := pineappleK_fwd_diff_exact t r hr ht
  have hden : 0 < (r + 1) * (r + 2) * (2 * t + r * (r - 1)) * (2 * t + (r + 1) * r) := by
    have h1 : 0 < r + 1 := by linarith
    have h2 : 0 < r + 2 := by linarith
    have h3 : 0 < 2 * t + r * (r - 1) := by nlinarith
    have h4 : 0 < 2 * t + (r + 1) * r := by nlinarith
    positivity
  set d : ℚ := (r + 1) ^ 2 - 2 * t
  have hd : 0 ≤ d := sub_nonneg.mpr hle
  have hpoly :
      2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1) =
        -(t * ((r + 3) * d + (5 * r + 1)) + r * (r - 1) * (r + 1)) := by
    dsimp only [d]; ring
  have hnum : 2 * r * (2 * (r + 3) * t ^ 2 - (r ^ 3 + 5 * r ^ 2 + 12 * r + 4) * t - r * (r ^ 2 - 1)) < 0 := by
    rw [hpoly]
    have h1 : 0 < t * ((r + 3) * d + (5 * r + 1)) := by positivity
    have h2 : 0 ≤ r * (r - 1) * (r + 1) := by
      have : 0 ≤ r - 1 := by linarith
      positivity
    nlinarith
  have hneg : pineappleK t (r + 1) - pineappleK t r < 0 := by
    rw [hdiff]; exact div_neg_of_neg_of_pos hnum hden
  linarith

/-- Exact all-orders optimal pineapple parameter `r_opt(n)` for `n >= 4`:
with `t = n - 1` and `k = Nat.sqrt (2 * t)`, select `k - 1` if `2 <= k - 1` and
`pineappleK t (k - 1) > pineappleK t k`, otherwise select `k`. The optimal
pineapple clique size is `q*(n) = optimalPineappleR n + 1`. -/
def optimalPineappleR (n : ℕ) : ℕ :=
  let t := n - 1
  let k := Nat.sqrt (2 * t)
  if 2 ≤ k - 1 ∧ pineappleK (t : ℚ) ((k - 1 : ℕ) : ℚ) > pineappleK (t : ℚ) (k : ℚ) then
    k - 1
  else k

private theorem sqrt_two_t_bounds (n : ℕ) (hn : 4 ≤ n) :
    let t := n - 1
    let k := Nat.sqrt (2 * t)
    2 ≤ k ∧ k + 1 < n ∧ k * k ≤ 2 * t ∧ 2 * t < (k + 1) * (k + 1) := by
  dsimp only
  set t := n - 1
  set k := Nat.sqrt (2 * t)
  have ht3 : 3 ≤ t := by omega
  have hle : k * k ≤ 2 * t := Nat.sqrt_le (2 * t)
  have hlt : 2 * t < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (2 * t)
  have hk2 : 2 ≤ k := by
    by_contra h
    have hk1 : k ≤ 1 := by omega
    have hsq : (k + 1) * (k + 1) ≤ 4 := by nlinarith
    omega
  have hkLtT : k < t := by
    by_contra h
    have htk : t ≤ k := by omega
    have hsq : t * t ≤ k * k := Nat.mul_le_mul htk htk
    have ht2 : 2 * t < t * t := by nlinarith
    linarith
  exact ⟨hk2, by omega, hle, hlt⟩

private theorem nat_sqrt_eq_of_bounds (m s : ℕ) (h1 : s * s ≤ m) (h2 : m < (s + 1) * (s + 1)) :
    Nat.sqrt m = s := by
  have hle := Nat.sqrt_le m
  have hlt := Nat.lt_succ_sqrt m
  by_contra hne
  rcases lt_or_gt_of_ne hne with hltS | hgtS
  · have hle1 : Nat.sqrt m + 1 ≤ s := hltS
    have : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ s * s := Nat.mul_le_mul hle1 hle1
    linarith
  · have hle2 : s + 1 ≤ Nat.sqrt m := hgtS
    have : (s + 1) * (s + 1) ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul hle2 hle2
    linarith

private theorem pineappleK_strict_asc_below (t k : ℕ) (ht : 3 ≤ t) (hk : k * k ≤ 2 * t) :
    ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → r + d + 1 = k →
      pineappleK (t : ℚ) (r : ℚ) < pineappleK (t : ℚ) ((k - 1 : ℕ) : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro _ hd _ _
    omega
  | succ m ih =>
    intro r _ hr2 hEq
    have hstep : pineappleK (t : ℚ) (r : ℚ) < pineappleK (t : ℚ) ((r + 1 : ℕ) : ℚ) := by
      have hcast : ((r + 1 : ℕ) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
      rw [hcast]
      have hr2k : r + 2 ≤ k := by omega
      have hsqN : (r + 2) * (r + 2) ≤ 2 * t := le_trans (Nat.mul_le_mul hr2k hr2k) hk
      have hsqQ : ((r : ℚ) + 2) ^ 2 ≤ 2 * (t : ℚ) := by
        have hq : (((r + 2) * (r + 2) : ℕ) : ℚ) ≤ ((2 * t : ℕ) : ℚ) := by exact_mod_cast hsqN
        push_cast at hq
        linarith
      exact pineappleK_fwd_diff_pos (t : ℚ) (r : ℚ) (by exact_mod_cast (by omega : 1 ≤ r))
        (by exact_mod_cast (by omega : 0 < t)) hsqQ
    cases m with
    | zero =>
      have hkEq : r + 1 = k - 1 := by omega
      rwa [← hkEq]
    | succ m' =>
      exact lt_trans hstep (ih (r + 1) (by omega) (by omega) (by omega))

private theorem pineappleK_strict_desc_above (t k : ℕ) (ht : 3 ≤ t) (hk : 2 * t < (k + 1) * (k + 1)) :
    ∀ d : ℕ, 1 ≤ d →
      pineappleK (t : ℚ) ((k + d : ℕ) : ℚ) < pineappleK (t : ℚ) (k : ℚ) := by
  intro d hd
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction m with
  | zero =>
    have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    have hsqQ : 2 * (t : ℚ) ≤ ((k : ℚ) + 1) ^ 2 := by
      have hq : ((2 * t : ℕ) : ℚ) < (((k + 1) * (k + 1) : ℕ) : ℚ) := by exact_mod_cast hk
      push_cast at hq
      linarith
    have hk1 : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0; simp at hk; omega
    exact pineappleK_fwd_diff_neg (t : ℚ) (k : ℚ) (by exact_mod_cast hk1)
      (by exact_mod_cast (by omega : 0 < t)) hsqQ
  | succ m' ih =>
    have hstep : pineappleK (t : ℚ) ((k + (1 + (m' + 1)) : ℕ) : ℚ) <
        pineappleK (t : ℚ) ((k + (1 + m') : ℕ) : ℚ) := by
      set r := k + (1 + m')
      have hcast : ((k + (1 + (m' + 1)) : ℕ) : ℚ) = (r : ℚ) + 1 := by
        dsimp only [r]; push_cast; ring
      rw [hcast]
      have hkr : k + 1 ≤ r + 1 := by omega
      have hsqN : 2 * t ≤ (r + 1) * (r + 1) := le_trans (Nat.le_of_lt hk) (Nat.mul_le_mul hkr hkr)
      have hsqQ : 2 * (t : ℚ) ≤ ((r : ℚ) + 1) ^ 2 := by
        have hq : ((2 * t : ℕ) : ℚ) ≤ (((r + 1) * (r + 1) : ℕ) : ℚ) := by exact_mod_cast hsqN
        push_cast at hq
        linarith
      exact pineappleK_fwd_diff_neg (t : ℚ) (r : ℚ) (by exact_mod_cast (by omega : 1 ≤ r))
        (by exact_mod_cast (by omega : 0 < t)) hsqQ
    exact lt_trans hstep ih

/-- **Exact All-Orders Optimal Pineapple Parameter Theorem (`q*(n) = optimalPineappleR n + 1`):**
For EVERY vertex order `n >= 4`, with `t = n - 1`, `k = Nat.sqrt (2 * t)`, and
`rStar = optimalPineappleR n`:
1. `2 <= rStar`, `rStar + 1 < n` (optimal clique size `3 <= q*(n) <= n - 1`),
   `(pineappleCode n rStar).length = n`, and `ValidThresholdCode (pineappleCode n rStar)`.
2. `pineappleCode n rStar` attains the **GLOBAL MAXIMUM** of `graphK (thresholdGraph code)`
   over ALL `ValidThresholdCode code` of length `n`.
3. EVERY `ValidThresholdCode code` of length `n` attaining that global maximum
   has parameter `r' ∈ {k - 1, k}` (`2 <= r'`, `r' + 1 < n`) with
   `false :: code.tail = pineappleCode n r'`, graph isomorphism
   `thresholdGraph code ≃g thresholdGraph (pineappleCode n r')`, and `HEq`.
4. Whenever `k = 2` or `pineappleK t (k - 1) ≠ pineappleK t k`, the optimal
   parameter is **UNIQUE**: every global maximizer satisfies
   `false :: code.tail = pineappleCode n rStar` and
   `Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n rStar))`. -/
theorem breen_conjecture_3_13_exact_optimal_pineapple_selector (n : ℕ) (hn : 4 ≤ n) :
    let t := n - 1
    let k := Nat.sqrt (2 * t)
    let rStar := optimalPineappleR n
    2 ≤ rStar ∧ rStar + 1 < n ∧
    (pineappleCode n rStar).length = n ∧
    ValidThresholdCode (pineappleCode n rStar) ∧
    (∀ code : List Bool, code.length = n → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n rStar))) ∧
    (∀ code : List Bool, code.length = n → ValidThresholdCode code →
      graphK (thresholdGraph (pineappleCode n rStar)) ≤ graphK (thresholdGraph code) →
      ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧ (r' = k - 1 ∨ r' = k) ∧
        false :: code.tail = pineappleCode n r' ∧
        Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n r')) ∧
        HEq (thresholdGraph code) (thresholdGraph (pineappleCode n r'))) ∧
    ((k = 2 ∨ pineappleK (t : ℚ) ((k - 1 : ℕ) : ℚ) ≠ pineappleK (t : ℚ) (k : ℚ)) →
      ∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph (pineappleCode n rStar)) ≤ graphK (thresholdGraph code) →
        false :: code.tail = pineappleCode n rStar ∧
        Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n rStar))) := by
  dsimp only
  set t := n - 1
  set k := Nat.sqrt (2 * t)
  set rStar := optimalPineappleR n
  obtain ⟨hk2, hkLt, hksqLe, hksqLt⟩ := sqrt_two_t_bounds n hn
  have ht3 : 3 ≤ t := by omega
  have hrStarBounds : 2 ≤ rStar ∧ rStar + 1 < n := by
    dsimp only [rStar, optimalPineappleR]
    split_ifs with h
    · exact ⟨h.1, by omega⟩
    · exact ⟨hk2, hkLt⟩
  obtain ⟨hpinVal, hpinLen⟩ := valid_pineappleCode_w16 n rStar (by omega) (by omega)
  have hfStar_ge_k : pineappleK (t : ℚ) (k : ℚ) ≤ pineappleK (t : ℚ) (rStar : ℚ) := by
    dsimp only [rStar, optimalPineappleR]
    split_ifs with h
    · exact le_of_lt h.2
    · exact le_refl _
  have hfStar_ge_km1 : 2 ≤ k - 1 →
      pineappleK (t : ℚ) ((k - 1 : ℕ) : ℚ) ≤ pineappleK (t : ℚ) (rStar : ℚ) := by
    intro hkm1
    dsimp only [rStar, optimalPineappleR]
    split_ifs with h
    · exact le_refl _
    · by_contra hlt
      exact h ⟨hkm1, lt_of_not_ge hlt⟩
  have hpinMax : ∀ r : ℕ, 2 ≤ r → r + 1 < n →
      graphK (thresholdGraph (pineappleCode n r)) ≤ graphK (thresholdGraph (pineappleCode n rStar)) ∧
      ((r ≠ k - 1 ∧ r ≠ k) →
        graphK (thresholdGraph (pineappleCode n r)) < graphK (thresholdGraph (pineappleCode n rStar))) := by
    intro r hr2 hrLt
    rw [(kemenyCode_pineapple_eq_pineappleK n r hr2 hrLt).2,
      (kemenyCode_pineapple_eq_pineappleK n rStar hrStarBounds.1 hrStarBounds.2).2]
    by_cases hlt1 : r < k - 1
    · have hltKm1 := pineappleK_strict_asc_below t k ht3 hksqLe ((k - 1) - r) r (by omega) hr2 (by omega)
      have hkm1ge2 : 2 ≤ k - 1 := by omega
      have hstrict := lt_of_lt_of_le hltKm1 (hfStar_ge_km1 hkm1ge2)
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · by_cases heq1 : r = k - 1
      · subst heq1
        exact ⟨hfStar_ge_km1 hr2, fun hne => absurd rfl hne.1⟩
      · by_cases heq2 : r = k
        · subst heq2
          exact ⟨hfStar_ge_k, fun hne => absurd rfl hne.2⟩
        · have hgt : k < r := by omega
          have hltK := pineappleK_strict_desc_above t k ht3 hksqLt (r - k) (by omega)
          have hrew : k + (r - k) = r := by omega
          rw [hrew] at hltK
          have hstrict := lt_of_lt_of_le hltK hfStar_ge_k
          exact ⟨hstrict.le, fun _ => hstrict⟩
  obtain ⟨r0, hr02, hr0Lt, _, _, hmax0, hclass0⟩ :=
    breen_conjecture_3_13_global_maximizer_is_pineapple n hn
  have hr0LeStar : graphK (thresholdGraph (pineappleCode n r0)) ≤
      graphK (thresholdGraph (pineappleCode n rStar)) := (hpinMax r0 hr02 hr0Lt).1
  have hglobal : ∀ code : List Bool, code.length = n → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n rStar)) :=
    fun code hlen hval => le_trans (hmax0 code hlen hval) hr0LeStar
  have hclassStar : ∀ code : List Bool, code.length = n → ValidThresholdCode code →
      graphK (thresholdGraph (pineappleCode n rStar)) ≤ graphK (thresholdGraph code) →
      ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧ (r' = k - 1 ∨ r' = k) ∧
        false :: code.tail = pineappleCode n r' ∧
        Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n r')) ∧
        HEq (thresholdGraph code) (thresholdGraph (pineappleCode n r')) := by
    intro code hlen hval hge
    have hge0 : graphK (thresholdGraph (pineappleCode n r0)) ≤ graphK (thresholdGraph code) :=
      le_trans hr0LeStar hge
    obtain ⟨r', hr'2, hr'Lt, hEq, hiso, hheq⟩ := hclass0 code hlen hval hge0
    have hGeq : graphK (thresholdGraph code) = graphK (thresholdGraph (pineappleCode n r')) := by
      rcases hiso with ⟨iso⟩
      exact graphK_iso_invariant iso
    have hcand : r' = k - 1 ∨ r' = k := by
      by_contra hnot
      push Not at hnot
      have hstrict := (hpinMax r' hr'2 hr'Lt).2 hnot
      linarith
    exact ⟨r', hr'2, hr'Lt, hcand, hEq, hiso, hheq⟩
  refine ⟨hrStarBounds.1, hrStarBounds.2, hpinLen, hpinVal, hglobal, hclassStar, ?_⟩
  intro huniqCond code hlen hval hge
  obtain ⟨r', hr'2, hr'Lt, hcand, hEq, hiso, _⟩ := hclassStar code hlen hval hge
  have hGeq : graphK (thresholdGraph code) = graphK (thresholdGraph (pineappleCode n r')) := by
    rcases hiso with ⟨iso⟩
    exact graphK_iso_invariant iso
  have hr'Eq : r' = rStar := by
    rcases hcand with rfl | rfl
    · dsimp only [rStar, optimalPineappleR]
      split_ifs with h
      · rfl
      · rcases huniqCond with hkEq2 | hne
        · omega
        · have hgeK : pineappleK (t : ℚ) (k : ℚ) ≤ pineappleK (t : ℚ) ((k - 1 : ℕ) : ℚ) := by
            have h1 := (kemenyCode_pineapple_eq_pineappleK n (k - 1) hr'2 hr'Lt).2
            have h2 := (kemenyCode_pineapple_eq_pineappleK n k hk2 hkLt).2
            have h3 : rStar = k := by
              dsimp only [rStar, optimalPineappleR]
              simp [h, k, t]
            rw [h3] at hge
            linarith
          exact absurd (lt_of_le_of_ne hgeK hne.symm) (fun hgt => h ⟨hr'2, hgt⟩)
    · dsimp only [rStar, optimalPineappleR]
      split_ifs with h
      · have h1 := (kemenyCode_pineapple_eq_pineappleK n (k - 1) h.1 (by omega)).2
        have h2 := (kemenyCode_pineapple_eq_pineappleK n k hk2 hkLt).2
        have h3 : rStar = k - 1 := by
          dsimp only [rStar, optimalPineappleR]
          simp [h, k, t]
        rw [h3] at hge
        linarith [h.2]
      · rfl
  subst hr'Eq
  exact ⟨hEq, hiso⟩

/-- **Arbitrary Vertex-Relabeled Transport of Conjecture 3.13 & Exact Selector:**
For EVERY order `n >= 4` and EVERY finite simple graph `G : SimpleGraph (Fin n)`
isomorphic to a connected threshold graph `thresholdGraph code`:
1. `graphK G <= graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))`.
2. If `G` attains that global maximum, then `G` is graph-isomorphic to
   `thresholdGraph (pineappleCode n r')` for some `r' ∈ {k - 1, k}`
   (`k = Nat.sqrt (2 * (n - 1))`, `2 <= r'`, `r' + 1 < n`). -/
theorem breen_conjecture_3_13_relabeled_threshold_graphs {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hThresh : ∃ code : List Bool, code.length = n ∧ ValidThresholdCode code ∧
      Nonempty (G ≃g thresholdGraph code)) :
    graphK G ≤ graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ∧
    (graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤ graphK G →
      ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧
        (r' = Nat.sqrt (2 * (n - 1)) - 1 ∨ r' = Nat.sqrt (2 * (n - 1))) ∧
        Nonempty (G ≃g thresholdGraph (pineappleCode n r'))) := by
  obtain ⟨code, hlen, hval, ⟨isoG⟩⟩ := hThresh
  obtain ⟨_, _, _, _, hglobal, hclass, _⟩ :=
    breen_conjecture_3_13_exact_optimal_pineapple_selector n hn
  have hKeq : graphK G = graphK (thresholdGraph code) := graphK_iso_invariant isoG
  refine ⟨by rw [hKeq]; exact hglobal code hlen hval, ?_⟩
  intro hge
  rw [hKeq] at hge
  obtain ⟨r', hr'2, hr'Lt, hcand, _, ⟨isoPin⟩, _⟩ := hclass code hlen hval hge
  exact ⟨r', hr'2, hr'Lt, hcand, ⟨isoG.trans isoPin⟩⟩

/-- **Exact Non-Isomorphic Global-Maximum Tie at `n = 21`:**
At order `n = 21`, BOTH `pineappleCode 21 5` (clique `K_6`, 30 edges, `graphVolQ = 60`)
and `pineappleCode 21 6` (clique `K_7`, 35 edges, `graphVolQ = 70`) attain the exact
global maximum `graphK = 21` over ALL `ValidThresholdCode`s of length `21`, and
there is NO graph isomorphism between them (`IsEmpty (G_5 ≃g G_6)`). -/
theorem pineapple_global_maximizer_tie_at_n21 :
    optimalPineappleR 21 = 6 ∧
    graphK (thresholdGraph (pineappleCode 21 5)) = 21 ∧
    graphK (thresholdGraph (pineappleCode 21 6)) = 21 ∧
    graphVolQ (thresholdGraph (pineappleCode 21 5)) = 60 ∧
    graphVolQ (thresholdGraph (pineappleCode 21 6)) = 70 ∧
    (∀ code : List Bool, code.length = 21 → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ 21) ∧
    IsEmpty (thresholdGraph (pineappleCode 21 5) ≃g thresholdGraph (pineappleCode 21 6)) := by
  have hK5 : graphK (thresholdGraph (pineappleCode 21 5)) = 21 := by
    rw [(kemenyCode_pineapple_eq_pineappleK 21 5 (by omega) (by omega)).2]
    norm_num [pineappleK]
  have hK6 : graphK (thresholdGraph (pineappleCode 21 6)) = 21 := by
    rw [(kemenyCode_pineapple_eq_pineappleK 21 6 (by omega) (by omega)).2]
    norm_num [pineappleK]
  have hvol5 : graphVolQ (thresholdGraph (pineappleCode 21 5)) = 60 := by
    rw [(thresholdGraph_pineappleCode_adj 21 5 (by omega) (by omega)).2.2.2]
    norm_num
  have hvol6 : graphVolQ (thresholdGraph (pineappleCode 21 6)) = 70 := by
    rw [(thresholdGraph_pineappleCode_adj 21 6 (by omega) (by omega)).2.2.2]
    norm_num
  have hsqrt40 : Nat.sqrt 40 = 6 := nat_sqrt_eq_of_bounds 40 6 (by decide) (by decide)
  have hopt21 : optimalPineappleR 21 = 6 := by
    unfold optimalPineappleR
    dsimp only
    have h2t : 2 * (21 - 1) = 40 := rfl
    rw [h2t, hsqrt40]
    norm_num [pineappleK]
  have hmax21 : ∀ code : List Bool, code.length = 21 → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ 21 := by
    intro code hlen hval
    have hle := (breen_conjecture_3_13_exact_optimal_pineapple_selector 21 (by omega)).2.2.2.2.1
      code hlen hval
    rw [hopt21, hK6] at hle
    exact hle
  have hnoIso : IsEmpty (thresholdGraph (pineappleCode 21 5) ≃g thresholdGraph (pineappleCode 21 6)) :=
    ⟨fun f => by
      have hv := graphVolQ_iso_invariant f
      rw [hvol5, hvol6] at hv
      norm_num at hv⟩
  exact ⟨hopt21, hK5, hK6, hvol5, hvol6, hmax21, hnoIso⟩

/-! ## Part IV. Fixed-parameter sharpness and kernel-verified refutations of single-bit moves `M1..M4` -/

/-- **Fixed-`(n, R)` Maximizer Structure (`<= 4` Runs and First `R - 1` Ones Consecutive):**
1. Every normalized `ValidThresholdCode` with `6 <= runCount code` is strictly
   dominated in BOTH `kemenyCode` and `graphK` by a same-`(n, R)` normalized
   `ValidThresholdCode` with `runCount code' <= 4`.
2. Every 4-run code `fourRunCode p a b c` with `2 <= c` (`p, a, b >= 1`) is
   strictly dominated in BOTH `kemenyCode` and `graphK` by either
   `fourRunCode p (a + c - 1) b 1` or `twoRunCode (p + b) (a + c)` (both
   preserving `(n, R)` and having their first `R - 1` ones consecutive).
3. Consequently, every fixed-`(n, R)` maximizer among normalized
   `ValidThresholdCode`s has `runCount code <= 4` and is either
   `twoRunCode (n - R) R` or `fourRunCode p (R - 1) s 1` (first `R - 1` ones
   consecutive). -/
theorem fixed_n_R_maximizer_at_most_four_runs :
    (∀ code : List Bool, code[0]? = some false → ValidThresholdCode code → 6 ≤ runCount code →
      ∃ code' : List Bool,
        code'.length = code.length ∧ code'.count true = code.count true ∧
        code'[0]? = some false ∧ ValidThresholdCode code' ∧ runCount code' ≤ 4 ∧
        kemenyCode code < kemenyCode code' ∧
        graphK (thresholdGraph code) < graphK (thresholdGraph code')) ∧
    (∀ p a b c, 1 ≤ p → 1 ≤ a → 1 ≤ b → 2 ≤ c →
      let orig := fourRunCode p a b c
      let cLeft := fourRunCode p (a + c - 1) b 1
      let cRight := twoRunCode (p + b) (a + c)
      cLeft.length = orig.length ∧ cRight.length = orig.length ∧
      cLeft.count true = orig.count true ∧ cRight.count true = orig.count true ∧
      (kemenyCode orig < kemenyCode cLeft ∨ kemenyCode orig < kemenyCode cRight) ∧
      (graphK (thresholdGraph orig) < graphK (thresholdGraph cLeft) ∨
        graphK (thresholdGraph orig) < graphK (thresholdGraph cRight))) ∧
    (∀ code : List Bool, code[0]? = some false → ValidThresholdCode code →
      (∀ code' : List Bool, code'.length = code.length → code'.count true = code.count true →
        code'[0]? = some false → ValidThresholdCode code' →
        graphK (thresholdGraph code') ≤ graphK (thresholdGraph code)) →
      runCount code ≤ 4 ∧
      ((∃ p q, 1 ≤ p ∧ 1 ≤ q ∧ code = twoRunCode p q) ∨
        (∃ p q s, 1 ≤ p ∧ 1 ≤ q ∧ 1 ≤ s ∧ code = fourRunCode p q s 1))) := by
  have h4c : ∀ p a b c, 1 ≤ p → 1 ≤ a → 1 ≤ b → 2 ≤ c →
      let orig := fourRunCode p a b c
      let cLeft := fourRunCode p (a + c - 1) b 1
      let cRight := twoRunCode (p + b) (a + c)
      cLeft.length = orig.length ∧ cRight.length = orig.length ∧
      cLeft.count true = orig.count true ∧ cRight.count true = orig.count true ∧
      (kemenyCode orig < kemenyCode cLeft ∨ kemenyCode orig < kemenyCode cRight) ∧
      (graphK (thresholdGraph orig) < graphK (thresholdGraph cLeft) ∨
        graphK (thresholdGraph orig) < graphK (thresholdGraph cRight)) := by
    intro p a b c hp ha hb hc
    dsimp only
    let tail : List Bool := [true]
    have htailLast : tail.getLast? = some true := rfl
    have hmEq : tail.count true = 1 := rfl
    have horig : shiftPrefixCode p b (a + (c - 1)) tail c = fourRunCode p a b c := by
      have h1 : 1 + (a + (c - 1)) - c = a := by omega
      have h2 : List.replicate (c - 1) true ++ [true] = List.replicate c true := by
        have hc1 : c = (c - 1) + 1 := by omega
        conv_rhs => rw [hc1, replicate_split_right_w16]
      simp only [shiftPrefixCode, tail, hmEq, h1, fourRunCode, List.append_assoc]
      rw [h2]
    have hleft : shiftPrefixCode p b (a + (c - 1)) tail 1 = fourRunCode p (a + c - 1) b 1 := by
      have h1 : 1 + (a + (c - 1)) - 1 = a + c - 1 := by omega
      simp only [shiftPrefixCode, tail, hmEq, h1, Nat.sub_self, List.replicate_zero,
        List.append_nil, fourRunCode, List.replicate_one, List.append_assoc]
    have hright : shiftPrefixCode p b (a + (c - 1)) tail (1 + (a + (c - 1))) =
        twoRunCode (p + b) (a + c) := by
      have h1 : 1 + (a + (c - 1)) - 1 = a + c - 1 := by omega
      have h2 : List.replicate (a + c - 1) true ++ [true] = List.replicate (a + c) true := by
        have hac : a + c = (a + c - 1) + 1 := by omega
        conv_rhs => rw [hac, replicate_split_right_w16]
      simp only [shiftPrefixCode, tail, hmEq, Nat.sub_self, List.replicate_zero, List.append_nil,
        h1, twoRunCode, List.append_assoc]
      rw [h2, ← List.append_assoc (List.replicate p false), ← List.replicate_add]
    obtain ⟨_, _, hdisjK, hdisjG⟩ :=
      shiftPrefixCode_chord_gap_and_strict_ascent p b (a + (c - 1)) 1 c (1 + (a + (c - 1))) tail
        hp hb htailLast (by omega) (by omega) (by omega) (by omega)
    rw [horig, hleft, hright] at hdisjK hdisjG
    refine ⟨?_, ?_, ?_, ?_, hdisjK, hdisjG⟩
    · simp [fourRunCode]; omega
    · simp [twoRunCode, fourRunCode]; omega
    · simp [fourRunCode, List.count_replicate]; omega
    · simp [twoRunCode, fourRunCode, List.count_replicate]
  refine ⟨fun code h0 hval h6 => six_or_more_runs_dominated_by_at_most_four_runs_same_n_R code h0 hval h6,
    h4c, ?_⟩
  intro code h0 hval hmax
  rcases normalized_code_run_trichotomy code h0 hval with
    ⟨h2, p, q, hp, hq, hEq⟩ | ⟨h4, p, q, s, t, hp, hq, hs, ht, hEq⟩ | ⟨h6, _⟩
  · exact ⟨by omega, Or.inl ⟨p, q, hp, hq, hEq⟩⟩
  · refine ⟨by omega, Or.inr ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact ⟨p, q, s, hp, hq, hs, hEq⟩
    · obtain ⟨hlenL, hlenR, hcntL, hcntR, _, hdisjG⟩ := h4c p q s t hp hq hs (by omega)
      rw [← hEq] at hlenL hlenR hcntL hcntR hdisjG
      have h0L : (fourRunCode p (q + t - 1) s 1)[0]? = some false := by
        obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
        simp [fourRunCode, Nat.add_comm 1 p', List.replicate_succ]
      have h0R : (twoRunCode (p + s) (q + t))[0]? = some false := by
        obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le hp
        have : 1 + p' + s = (p' + s) + 1 := by omega
        simp [twoRunCode, this, List.replicate_succ]
      have hvalL : ValidThresholdCode (fourRunCode p (q + t - 1) s 1) := by
        refine ⟨by simp [fourRunCode]; omega, ?_⟩
        rw [fourRunCode, List.replicate_one, List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      have hvalR : ValidThresholdCode (twoRunCode (p + s) (q + t)) := by
        refine ⟨by simp [twoRunCode]; omega, ?_⟩
        rw [twoRunCode, List.getLast?_append_of_ne_nil _ (by simp; omega)]
        exact getLast?_replicate_pos (q + t) true (by omega)
      rcases hdisjG with hltL | hltR
      · exact absurd (hmax _ hlenL hcntL h0L hvalL) (not_le_of_gt hltL)
      · exact absurd (hmax _ hlenR hcntR h0R hvalR) (not_le_of_gt hltR)
  · obtain ⟨code', hlen', hcnt', h0', hval', _, _, hltG⟩ :=
      six_or_more_runs_dominated_by_at_most_four_runs_same_n_R code h0 hval h6
    exact absurd (hmax code' hlen' hcnt' h0' hval') (not_le_of_gt hltG)

private theorem expandRuns_append_w16 (rs₁ rs₂ : List (Bool × ℕ)) :
    expandRuns (rs₁ ++ rs₂) = expandRuns rs₁ ++ expandRuns rs₂ := by
  induction rs₁ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp [expandRuns, ih, List.append_assoc]

private theorem expandRuns_length_w16 (rs : List (Bool × ℕ)) :
    (expandRuns rs).length = runsLen rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    simp [expandRuns, runsLen, ih]

private theorem expandRuns_countTrue_w16 (rs : List (Bool × ℕ)) :
    (expandRuns rs).count true = runsCountTrue rs := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨b, L⟩
    cases b <;> simp [expandRuns, runsCountTrue, List.count_replicate, ih]

private theorem valid_expandRuns_snoc_true_w16 (rs : List (Bool × ℕ)) (k : ℕ) :
    ValidThresholdCode (false :: expandRuns (rs ++ [(true, k + 1)])) := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_cons, expandRuns_length_w16]
    have hlen : runsLen (rs ++ [(true, k + 1)]) = runsLen rs + (k + 1) := by
      induction rs with
      | nil => simp [runsLen]
      | cons p tl ih => rcases p with ⟨b, L⟩; simp [runsLen, ih]; omega
    omega
  · rw [expandRuns_append_w16]
    have hlast : (expandRuns [(true, k + 1)]).getLast? = some true := by
      simp only [expandRuns, List.append_nil]
      exact getLast?_replicate_pos (k + 1) true (by omega)
    have hne : expandRuns [(true, k + 1)] ≠ [] := by simp [expandRuns]
    rw [List.getLast?_cons_of_ne_nil (by simp [hne]), List.getLast?_append_of_ne_nil _ hne, hlast]

private theorem graphK_expandRuns_snoc_true (rs : List (Bool × ℕ)) (k : ℕ) :
    graphK (thresholdGraph (false :: expandRuns (rs ++ [(true, k + 1)]))) =
      kemenyRuns (rs ++ [(true, k + 1)]) := by
  rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_expandRuns_snoc_true_w16 rs k),
    kemenyCode_expandRuns]

/-- Order-20, `R = 3` 6-run code `0 1 0 1 0^15 1` that strictly beats the
same-`(20, 3)` pineapple `pineappleCode 20 3` (`0 1^2 0^16 1`) by exact `7 / 1265`,
and is itself strictly beaten by the same-`(20, 3)` 4-run code `fourRunCode 2 2 15 1`. -/
def runs20_6run : List (Bool × ℕ) := [(true, 1), (false, 1), (true, 1), (false, 15), (true, 1)]
noncomputable def code20_6run : List Bool := false :: expandRuns runs20_6run
def runs20_pin3 : List (Bool × ℕ) := [(true, 2), (false, 16), (true, 1)]
def runs20_4run : List (Bool × ℕ) := [(false, 1), (true, 2), (false, 15), (true, 1)]

/-- **Fixed-`(n, R)` Pineapple Counterexample at `n = 20, R = 3`:**
`code20_6run = 0 1 0 1 0^15 1` has the exact same order `n = 20` and `1`-count
`R = 3` as `pineappleCode 20 3`, has 6 alternating runs, strictly beats
`pineappleCode 20 3` by exact `7 / 1265`, and is strictly beaten by the
same-`(20, 3)` 4-run chord endpoint `fourRunCode 2 2 15 1`. -/
theorem fixed_n_R_counterexample_n20_R3 :
    code20_6run.length = 20 ∧
    (pineappleCode 20 3).length = 20 ∧
    (fourRunCode 2 2 15 1).length = 20 ∧
    code20_6run.count true = 3 ∧
    (pineappleCode 20 3).count true = 3 ∧
    (fourRunCode 2 2 15 1).count true = 3 ∧
    runCount code20_6run = 6 ∧
    graphK (thresholdGraph code20_6run) - graphK (thresholdGraph (pineappleCode 20 3)) = 7 / 1265 ∧
    graphK (thresholdGraph (pineappleCode 20 3)) < graphK (thresholdGraph code20_6run) ∧
    graphK (thresholdGraph code20_6run) < graphK (thresholdGraph (fourRunCode 2 2 15 1)) := by
  have hpinEq : pineappleCode 20 3 = false :: expandRuns runs20_pin3 := by
    simp [pineappleCode, runs20_pin3, expandRuns]
  have h4Eq : fourRunCode 2 2 15 1 = false :: expandRuns runs20_4run := by
    simp [fourRunCode, runs20_4run, expandRuns, List.replicate_succ]
  have hK6 : graphK (thresholdGraph code20_6run) = kemenyRuns runs20_6run :=
    graphK_expandRuns_snoc_true [(true, 1), (false, 1), (true, 1), (false, 15)] 0
  have hKp : graphK (thresholdGraph (pineappleCode 20 3)) = kemenyRuns runs20_pin3 := by
    rw [hpinEq]
    exact graphK_expandRuns_snoc_true [(true, 2), (false, 16)] 0
  have hK4 : graphK (thresholdGraph (fourRunCode 2 2 15 1)) = kemenyRuns runs20_4run := by
    rw [h4Eq]
    exact graphK_expandRuns_snoc_true [(false, 1), (true, 2), (false, 15)] 0
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hK6, hKp]
    norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue,
      runs20_6run, runs20_pin3]
  · rw [hK6, hKp]
    norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue,
      runs20_6run, runs20_pin3]
  · rw [hK6, hK4]
    norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue,
      runs20_6run, runs20_4run]

/-- Fixed-`(n = 6, V = 18)` 6-run code `010101` (`graphK = 821 / 180`). -/
def code6_6run : List Bool := [false, true, false, true, false, true]

/-- Fixed-`(n = 6, V = 18)` 2-run code `000011` (`graphK = 79 / 18`). -/
def code6_2run : List Bool := [false, false, false, false, true, true]

/-- **Fixed-`(n, V)` 6-Run Dominance at `n = 6, V = 18`:**
At `n = 6` and total degree volume `V = 18`, the ONLY normalized connected
threshold creation codes are the 6-run code `010101` (`graphK = 821 / 180`) and
the 2-run code `000011` (`graphK = 79 / 18`). Thus fixed-`(n, V)` optimization
can require 6 runs, with `79 / 18 < 821 / 180`. -/
theorem fixed_n_V_six_run_dominance_n6_V18 :
    code6_6run.length = 6 ∧
    code6_2run.length = 6 ∧
    ValidThresholdCode code6_6run ∧
    ValidThresholdCode code6_2run ∧
    runCount code6_6run = 6 ∧
    runCount code6_2run = 2 ∧
    graphVolQ (thresholdGraph code6_6run) = 18 ∧
    graphVolQ (thresholdGraph code6_2run) = 18 ∧
    graphK (thresholdGraph code6_6run) = 821 / 180 ∧
    graphK (thresholdGraph code6_2run) = 79 / 18 ∧
    graphK (thresholdGraph code6_2run) < graphK (thresholdGraph code6_6run) ∧
    (∀ code : List Bool, code.length = 6 → code[0]? = some false →
      ValidThresholdCode code → codeVolume code = 18 →
      code = code6_6run ∨ code = code6_2run) := by
  have hv6 : ValidThresholdCode code6_6run := ⟨by decide, rfl⟩
  have hv2 : ValidThresholdCode code6_2run := ⟨by decide, rfl⟩
  have hvol6 : graphVolQ (thresholdGraph code6_6run) = 18 := by
    rw [graphVolQ_threshold_eq_codeVolume_w16 code6_6run hv6]
    norm_num [code6_6run, codeVolume, codeVolumeFrom]
  have hvol2 : graphVolQ (thresholdGraph code6_2run) = 18 := by
    rw [graphVolQ_threshold_eq_codeVolume_w16 code6_2run hv2]
    norm_num [code6_2run, codeVolume, codeVolumeFrom]
  have hK6 : graphK (thresholdGraph code6_6run) = 821 / 180 := by
    rw [graphK_thresholdGraph_eq_kemenyCode code6_6run hv6]
    norm_num [code6_6run, kemenyCode, codeVolume, codeVolumeFrom, kemenyLoop, kemenyStep]
  have hK2 : graphK (thresholdGraph code6_2run) = 79 / 18 := by
    rw [graphK_thresholdGraph_eq_kemenyCode code6_2run hv2]
    norm_num [code6_2run, kemenyCode, codeVolume, codeVolumeFrom, kemenyLoop, kemenyStep]
  refine ⟨rfl, rfl, hv6, hv2, rfl, rfl, hvol6, hvol2, hK6, hK2, by rw [hK6, hK2]; norm_num, ?_⟩
  intro code hlen h0 hval hvol
  rcases code with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, tl⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  subst hlen
  have hb0 : b0 = false := by simpa using h0
  have hb5 : b5 = true := by simpa using hval.2
  subst hb0 hb5
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [codeVolume, codeVolumeFrom, code6_6run, code6_2run] at hvol ⊢

/-! ### Single-bit flip helpers and kernel-verified refutations of `M1..M4` (`n = 390`, `604`, `10^9`) -/

/-- Flip the single bit at 0-based index `i` of creation code `code`. -/
def flipBitAt (code : List Bool) (i : ℕ) : List Bool :=
  code.take i ++ (match code[i]? with | some b => [!b] | none => []) ++ code.drop (i + 1)

private theorem flipBitAt_split (pref suf : List Bool) (b : Bool) :
    flipBitAt (pref ++ b :: suf) pref.length = pref ++ (!b) :: suf := by
  unfold flipBitAt
  have htake : (pref ++ b :: suf).take pref.length = pref := List.take_left
  have hget : (pref ++ b :: suf)[pref.length]? = some b := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hdrop : (pref ++ b :: suf).drop (pref.length + 1) = suf := by
    have hlen : (pref ++ [b]).length = pref.length + 1 := by simp
    rw [show pref ++ b :: suf = (pref ++ [b]) ++ suf by simp, ← hlen, List.drop_left]
  rw [htake, hget, hdrop]
  simp

private theorem flipBitAt_runs_head_right (pre post : List (Bool × ℕ)) (b : Bool) (L₁ L₂ : ℕ) :
    flipBitAt (false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post))
        (1 + runsLen pre + L₁) =
      false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post) := by
  let pref := false :: (expandRuns pre ++ List.replicate L₁ b)
  let suf := List.replicate L₂ (!b) ++ expandRuns post
  have hprefLen : pref.length = 1 + runsLen pre + L₁ := by
    simp only [pref, List.length_cons, List.length_append, expandRuns_length_w16,
      List.length_replicate]
    omega
  have h1 : false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post) =
      pref ++ (!b) :: suf := by
    simp only [expandRuns_append_w16, expandRuns, List.append_nil, pref, suf]
    rw [List.replicate_succ (n := L₂) (a := !b)]
    simp only [List.cons_append, List.append_assoc]
  have h2 : false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post) =
      pref ++ (!(!b)) :: suf := by
    simp only [Bool.not_not, expandRuns_append_w16, expandRuns, List.append_nil, pref, suf]
    rw [replicate_split_right_w16 L₁ b]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [h1, ← hprefLen, flipBitAt_split, h2]

private theorem flipBitAt_runs_tail_left (pre post : List (Bool × ℕ)) (b : Bool) (L₁ L₂ : ℕ) :
    flipBitAt (false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post))
        (1 + runsLen pre + L₁) =
      false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post) := by
  let pref := false :: (expandRuns pre ++ List.replicate L₁ b)
  let suf := List.replicate L₂ (!b) ++ expandRuns post
  have hprefLen : pref.length = 1 + runsLen pre + L₁ := by
    simp only [pref, List.length_cons, List.length_append, expandRuns_length_w16,
      List.length_replicate]
    omega
  have h1 : false :: expandRuns (pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post) =
      pref ++ b :: suf := by
    simp only [expandRuns_append_w16, expandRuns, List.append_nil, pref, suf]
    rw [replicate_split_right_w16 L₁ b]
    simp only [List.cons_append, List.nil_append, List.append_assoc]
  have h2 : false :: expandRuns (pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post) =
      pref ++ (!b) :: suf := by
    simp only [expandRuns_append_w16, expandRuns, List.append_nil, pref, suf]
    rw [List.replicate_succ (n := L₂) (a := !b)]
    simp only [List.cons_append, List.append_assoc]
  rw [h1, ← hprefLen, flipBitAt_split, h2]

private theorem expandRuns_merge_zero_middle (pre post : List (Bool × ℕ)) (b : Bool) (a c : ℕ) :
    expandRuns (pre ++ [(b, a), (!b, 0), (b, c)] ++ post) =
      expandRuns (pre ++ [(b, a + c)] ++ post) := by
  simp only [expandRuns_append_w16, expandRuns, List.replicate_zero, List.nil_append,
    List.append_nil, List.append_assoc]
  rw [← List.append_assoc (List.replicate a b) (List.replicate c b), ← List.replicate_add]

private theorem flipBitAt_runs_head_right_eq (rs₁ rs₂ pre post : List (Bool × ℕ))
    (b : Bool) (L₁ L₂ idx : ℕ)
    (h1 : rs₁ = pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post)
    (h2 : rs₂ = pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post)
    (hidx : idx = 1 + runsLen pre + L₁) :
    flipBitAt (false :: expandRuns rs₁) idx = false :: expandRuns rs₂ := by
  subst h1; subst h2; subst hidx
  exact flipBitAt_runs_head_right pre post b L₁ L₂

private theorem flipBitAt_runs_tail_left_eq (rs₁ rs₂ pre post : List (Bool × ℕ))
    (b : Bool) (L₁ L₂ idx : ℕ)
    (h1 : rs₁ = pre ++ [(b, L₁ + 1), (!b, L₂)] ++ post)
    (h2 : rs₂ = pre ++ [(b, L₁), (!b, L₂ + 1)] ++ post)
    (hidx : idx = 1 + runsLen pre + L₁) :
    flipBitAt (false :: expandRuns rs₁) idx = false :: expandRuns rs₂ := by
  subst h1; subst h2; subst hidx
  exact flipBitAt_runs_tail_left pre post b L₁ L₂

private theorem flipBitAt_runs_tail_left_merge_eq (rs₁ rs₂ pre post : List (Bool × ℕ))
    (a c idx : ℕ)
    (h1 : rs₁ = pre ++ [(false, a), (true, 1), (false, c)] ++ post)
    (h2 : rs₂ = pre ++ [(false, a + (c + 1))] ++ post)
    (hidx : idx = 1 + runsLen (pre ++ [(false, a)]) + 0) :
    flipBitAt (false :: expandRuns rs₁) idx = false :: expandRuns rs₂ := by
  subst h1; subst h2; subst hidx
  have h1' : pre ++ [(false, a), (true, 1), (false, c)] ++ post =
      (pre ++ [(false, a)]) ++ [(true, 0 + 1), (!true, c)] ++ post := by
    simp [List.append_assoc]
  rw [h1', flipBitAt_runs_tail_left]
  have h2' : (pre ++ [(false, a)]) ++ [(true, 0), (!true, c + 1)] ++ post =
      pre ++ [(false, a), (!false, 0), (false, c + 1)] ++ post := by
    simp [List.append_assoc]
  rw [h2', expandRuns_merge_zero_middle]

private theorem graphK_expandRuns_snoc_true_eq (rs pre : List (Bool × ℕ)) (k : ℕ)
    (h : rs = pre ++ [(true, k + 1)]) :
    graphK (thresholdGraph (false :: expandRuns rs)) = kemenyRuns rs := by
  subst h
  exact graphK_expandRuns_snoc_true pre k

/-- Order-390 witness `(1, 2, 24, 99, 105, 2, 154, 1, 1, 1)` (`t = 1`). -/
def runs390 : List (Bool × ℕ) :=
  [(true, 2), (false, 24), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1), (true, 1)]
noncomputable def code390 : List Bool := false :: expandRuns runs390
def runs390_M1 : List (Bool × ℕ) :=
  [(true, 3), (false, 23), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1), (true, 1)]
def runs390_M2 : List (Bool × ℕ) :=
  [(true, 1), (false, 25), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1), (true, 1)]
def runs390_M3 : List (Bool × ℕ) :=
  [(true, 2), (false, 24), (true, 99), (false, 105), (true, 2), (false, 156), (true, 1)]

/-- Order-604 witness `(1, 2, 58, 179, 122, 3, 235, 1, 1, 2)` (`t = 2`). -/
def runs604 : List (Bool × ℕ) :=
  [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1), (true, 2)]
noncomputable def code604 : List Bool := false :: expandRuns runs604
def runs604_M1 : List (Bool × ℕ) :=
  [(true, 3), (false, 57), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1), (true, 2)]
def runs604_M2 : List (Bool × ℕ) :=
  [(true, 1), (false, 59), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1), (true, 2)]
def runs604_M3 : List (Bool × ℕ) :=
  [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 237), (true, 2)]
def runs604_M4 : List (Bool × ℕ) :=
  [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 2), (true, 1)]
def runs604_flip364 : List (Bool × ℕ) :=
  [(true, 2), (false, 58), (true, 179), (false, 122), (true, 2), (false, 236), (true, 1), (false, 1), (true, 2)]

/-- Order-`10^9` witness `(1, 5332471, 13770731, 24590545, 19623765, 51012, 445851004, 3553, 490776916, 2)`. -/
def runs10e9 : List (Bool × ℕ) :=
  [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
noncomputable def code10e9 : List Bool := false :: expandRuns runs10e9
def runs10e9_M1 : List (Bool × ℕ) :=
  [(true, 5332472), (false, 13770730), (true, 24590545), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
def runs10e9_M2 : List (Bool × ℕ) :=
  [(true, 5332470), (false, 13770732), (true, 24590545), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
def runs10e9_M3 : List (Bool × ℕ) :=
  [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3552), (false, 490776917), (true, 2)]
def runs10e9_M4 : List (Bool × ℕ) :=
  [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
    (true, 51012), (false, 445851004), (true, 3553), (false, 490776917), (true, 1)]

private theorem witness_flip_equalities :
    (flipBitAt code390 3 = false :: expandRuns runs390_M1 ∧
      flipBitAt code390 2 = false :: expandRuns runs390_M2 ∧
      flipBitAt code390 387 = false :: expandRuns runs390_M3) ∧
    (flipBitAt code604 3 = false :: expandRuns runs604_M1 ∧
      flipBitAt code604 2 = false :: expandRuns runs604_M2 ∧
      flipBitAt code604 600 = false :: expandRuns runs604_M3 ∧
      flipBitAt code604 602 = false :: expandRuns runs604_M4 ∧
      flipBitAt code604 364 = false :: expandRuns runs604_flip364) ∧
    (flipBitAt code10e9 5332472 = false :: expandRuns runs10e9_M1 ∧
      flipBitAt code10e9 5332471 = false :: expandRuns runs10e9_M2 ∧
      flipBitAt code10e9 509223081 = false :: expandRuns runs10e9_M3 ∧
      flipBitAt code10e9 999999998 = false :: expandRuns runs10e9_M4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact flipBitAt_runs_head_right_eq runs390 runs390_M1 []
      [(true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1), (true, 1)]
      true 2 23 3 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_eq runs390 runs390_M2 []
      [(true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1), (true, 1)]
      true 1 24 2 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_merge_eq runs390 runs390_M3
      [(true, 2), (false, 24), (true, 99), (false, 105), (true, 2)] [(true, 1)]
      154 1 387 rfl rfl rfl
  · exact flipBitAt_runs_head_right_eq runs604 runs604_M1 []
      [(true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1), (true, 2)]
      true 2 57 3 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_eq runs604 runs604_M2 []
      [(true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1), (true, 2)]
      true 1 58 2 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_merge_eq runs604 runs604_M3
      [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3)] [(true, 2)]
      235 1 600 rfl rfl rfl
  · exact flipBitAt_runs_head_right_eq runs604 runs604_M4
      [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1)] []
      false 1 1 602 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_eq runs604 runs604_flip364
      [(true, 2), (false, 58), (true, 179), (false, 122)] [(true, 1), (false, 1), (true, 2)]
      true 2 235 364 rfl rfl rfl
  · exact flipBitAt_runs_head_right_eq runs10e9 runs10e9_M1 []
      [(true, 24590545), (false, 19623765), (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
      true 5332471 13770730 5332472 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_eq runs10e9 runs10e9_M2 []
      [(true, 24590545), (false, 19623765), (true, 51012), (false, 445851004), (true, 3553), (false, 490776916), (true, 2)]
      true 5332470 13770731 5332471 rfl rfl rfl
  · exact flipBitAt_runs_tail_left_eq runs10e9 runs10e9_M3
      [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765), (true, 51012), (false, 445851004)]
      [(true, 2)] true 3552 490776916 509223081 rfl rfl rfl
  · exact flipBitAt_runs_head_right_eq runs10e9 runs10e9_M4
      [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765), (true, 51012), (false, 445851004), (true, 3553)]
      [] false 490776916 1 999999998 rfl rfl rfl

/-- **Kernel-Verified Refutations of Single-Bit Moves `M1..M4` at Orders `n = 390`, `604`, and `10^9`
(Zero `native_decide`):**
1. At `n = 390` (`(1, 2, 24, 99, 105, 2, 154, 1, 1, 1)`, `t = 1`), all three valid
   moves `M1` (bit 3), `M2` (bit 2), and `M3` (bit 387) strictly decrease `graphK`.
2. At `n = 604` (`(1, 2, 58, 179, 122, 3, 235, 1, 1, 2)`, `t = 2`), ALL FOUR
   moves `M1` (bit 3), `M2` (bit 2), `M3` (bit 600), and `M4` (bit 602) strictly
   decrease `graphK`, while flipping 0-based bit `364` strictly increases `graphK`
   by exact `11912961211824015074837857 / 139512423707701415195056848`.
3. At `n = 10^9` (`(1, 5332471, 13770731, 24590545, 19623765, 51012, 445851004, 3553, 490776916, 2)`),
   ALL FOUR moves `M1` (bit `5332472`), `M2` (bit `5332471`), `M3` (bit `509223081`),
   and `M4` (bit `999999998`) strictly decrease `graphK`, verified in exact rational
   arithmetic via `kemenyCode_expandRuns`. -/
theorem single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine :
    -- 1. n = 390 (t = 1)
    (code390.length = 390 ∧
      graphK (thresholdGraph (flipBitAt code390 3)) < graphK (thresholdGraph code390) ∧
      graphK (thresholdGraph (flipBitAt code390 2)) < graphK (thresholdGraph code390) ∧
      graphK (thresholdGraph (flipBitAt code390 387)) < graphK (thresholdGraph code390)) ∧
    -- 2. n = 604 (t = 2) + exact bit-364 gain
    (code604.length = 604 ∧
      graphK (thresholdGraph (flipBitAt code604 3)) < graphK (thresholdGraph code604) ∧
      graphK (thresholdGraph (flipBitAt code604 2)) < graphK (thresholdGraph code604) ∧
      graphK (thresholdGraph (flipBitAt code604 600)) < graphK (thresholdGraph code604) ∧
      graphK (thresholdGraph (flipBitAt code604 602)) < graphK (thresholdGraph code604) ∧
      graphK (thresholdGraph (flipBitAt code604 364)) - graphK (thresholdGraph code604) =
        11912961211824015074837857 / 139512423707701415195056848 ∧
      graphK (thresholdGraph code604) < graphK (thresholdGraph (flipBitAt code604 364))) ∧
    -- 3. n = 10^9 (t = 2)
    (code10e9.length = 10 ^ 9 ∧
      graphK (thresholdGraph (flipBitAt code10e9 5332472)) < graphK (thresholdGraph code10e9) ∧
      graphK (thresholdGraph (flipBitAt code10e9 5332471)) < graphK (thresholdGraph code10e9) ∧
      graphK (thresholdGraph (flipBitAt code10e9 509223081)) < graphK (thresholdGraph code10e9) ∧
      graphK (thresholdGraph (flipBitAt code10e9 999999998)) < graphK (thresholdGraph code10e9)) := by
  have hvalK : ∀ (rs pre : List (Bool × ℕ)) (k : ℕ), rs = pre ++ [(true, k + 1)] →
      graphK (thresholdGraph (false :: expandRuns rs)) = kemenyRuns rs := fun rs pre k h => by
    subst h
    rw [graphK_thresholdGraph_eq_kemenyCode _ (valid_expandRuns_snoc_true_w16 pre k),
      kemenyCode_expandRuns]
  have hflipK : ∀ (c : List Bool) (rs pre : List (Bool × ℕ)) (k : ℕ),
      c = false :: expandRuns rs → rs = pre ++ [(true, k + 1)] →
      graphK (thresholdGraph c) = kemenyRuns rs := fun c rs pre k hc hrs => by
    subst hc
    exact hvalK rs pre k hrs
  obtain ⟨⟨hf390_1, hf390_2, hf390_3⟩, ⟨hf604_1, hf604_2, hf604_3, hf604_4, hf604_364⟩,
    ⟨hf10_1, hf10_2, hf10_3, hf10_4⟩⟩ := witness_flip_equalities
  have h390 : graphK (thresholdGraph code390) = kemenyRuns runs390 :=
    hvalK runs390 [(true, 2), (false, 24), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1)] 0 rfl
  have h390_1 : graphK (thresholdGraph (flipBitAt code390 3)) = kemenyRuns runs390_M1 :=
    hflipK _ runs390_M1 [(true, 3), (false, 23), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1)] 0 hf390_1 rfl
  have h390_2 : graphK (thresholdGraph (flipBitAt code390 2)) = kemenyRuns runs390_M2 :=
    hflipK _ runs390_M2 [(true, 1), (false, 25), (true, 99), (false, 105), (true, 2), (false, 154), (true, 1), (false, 1)] 0 hf390_2 rfl
  have h390_3 : graphK (thresholdGraph (flipBitAt code390 387)) = kemenyRuns runs390_M3 :=
    hflipK _ runs390_M3 [(true, 2), (false, 24), (true, 99), (false, 105), (true, 2), (false, 156)] 0 hf390_3 rfl
  have h604 : graphK (thresholdGraph code604) = kemenyRuns runs604 :=
    hvalK runs604 [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1)] 1 rfl
  have h604_1 : graphK (thresholdGraph (flipBitAt code604 3)) = kemenyRuns runs604_M1 :=
    hflipK _ runs604_M1 [(true, 3), (false, 57), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1)] 1 hf604_1 rfl
  have h604_2 : graphK (thresholdGraph (flipBitAt code604 2)) = kemenyRuns runs604_M2 :=
    hflipK _ runs604_M2 [(true, 1), (false, 59), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 1)] 1 hf604_2 rfl
  have h604_3 : graphK (thresholdGraph (flipBitAt code604 600)) = kemenyRuns runs604_M3 :=
    hflipK _ runs604_M3 [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 237)] 1 hf604_3 rfl
  have h604_4 : graphK (thresholdGraph (flipBitAt code604 602)) = kemenyRuns runs604_M4 :=
    hflipK _ runs604_M4 [(true, 2), (false, 58), (true, 179), (false, 122), (true, 3), (false, 235), (true, 1), (false, 2)] 0 hf604_4 rfl
  have h604_364 : graphK (thresholdGraph (flipBitAt code604 364)) = kemenyRuns runs604_flip364 :=
    hflipK _ runs604_flip364 [(true, 2), (false, 58), (true, 179), (false, 122), (true, 2), (false, 236), (true, 1), (false, 1)] 1 hf604_364 rfl
  have h10 : graphK (thresholdGraph code10e9) = kemenyRuns runs10e9 :=
    hvalK runs10e9 [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
      (true, 51012), (false, 445851004), (true, 3553), (false, 490776916)] 1 rfl
  have h10_1 : graphK (thresholdGraph (flipBitAt code10e9 5332472)) = kemenyRuns runs10e9_M1 :=
    hflipK _ runs10e9_M1 [(true, 5332472), (false, 13770730), (true, 24590545), (false, 19623765),
      (true, 51012), (false, 445851004), (true, 3553), (false, 490776916)] 1 hf10_1 rfl
  have h10_2 : graphK (thresholdGraph (flipBitAt code10e9 5332471)) = kemenyRuns runs10e9_M2 :=
    hflipK _ runs10e9_M2 [(true, 5332470), (false, 13770732), (true, 24590545), (false, 19623765),
      (true, 51012), (false, 445851004), (true, 3553), (false, 490776916)] 1 hf10_2 rfl
  have h10_3 : graphK (thresholdGraph (flipBitAt code10e9 509223081)) = kemenyRuns runs10e9_M3 :=
    hflipK _ runs10e9_M3 [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
      (true, 51012), (false, 445851004), (true, 3552), (false, 490776917)] 1 hf10_3 rfl
  have h10_4 : graphK (thresholdGraph (flipBitAt code10e9 999999998)) = kemenyRuns runs10e9_M4 :=
    hflipK _ runs10e9_M4 [(true, 5332471), (false, 13770731), (true, 24590545), (false, 19623765),
      (true, 51012), (false, 445851004), (true, 3553), (false, 490776917)] 0 hf10_4 rfl
  have hlen390 : code390.length = 390 := by
    rw [code390, List.length_cons, expandRuns_length_w16]; rfl
  have hlen604 : code604.length = 604 := by
    rw [code604, List.length_cons, expandRuns_length_w16]; rfl
  have hlen10 : code10e9.length = 10 ^ 9 := by
    rw [code10e9, List.length_cons, expandRuns_length_w16]; rfl
  have hltOfEq : ∀ {a b x y : ℚ}, a = x → b = y → x < y → a < b := by
    intro a b x y ha hb hxy; rwa [ha, hb]
  have hsubOfEq : ∀ {a b x y c : ℚ}, a = x → b = y → x - y = c → a - b = c := by
    intro a b x y c ha hb hxy; rwa [ha, hb]
  refine ⟨⟨hlen390, ?_, ?_, ?_⟩, ⟨hlen604, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hlen10, ?_, ?_, ?_, ?_⟩⟩
  · exact hltOfEq h390_1 h390 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs390, runs390_M1])
  · exact hltOfEq h390_2 h390 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs390, runs390_M2])
  · exact hltOfEq h390_3 h390 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs390, runs390_M3])
  · exact hltOfEq h604_1 h604 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_M1])
  · exact hltOfEq h604_2 h604 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_M2])
  · exact hltOfEq h604_3 h604 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_M3])
  · exact hltOfEq h604_4 h604 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_M4])
  · exact hsubOfEq h604_364 h604 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_flip364])
  · exact hltOfEq h604 h604_364 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs604, runs604_flip364])
  · exact hltOfEq h10_1 h10 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs10e9, runs10e9_M1])
  · exact hltOfEq h10_2 h10 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs10e9, runs10e9_M2])
  · exact hltOfEq h10_3 h10 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs10e9, runs10e9_M3])
  · exact hltOfEq h10_4 h10 (by norm_num [kemenyRuns, runsLoop, runsVolumeFrom, runsLen, runsCountTrue, runs10e9, runs10e9_M4])

/-! ## Part V. Cross-layer transfers, monomorphic master, witness, and audit -/

/-- Transfer target (`XFER.W16K313.GLOBALMAX`): for every order `n >= 4`,
some proper pineapple `pineappleCode n r` (`2 <= r` and `r + 1 < n`) attains
the global maximum of `graphK (thresholdGraph _)` over ALL connected threshold
graphs of order `n`, EVERY global maximizer is normalized-equal and isomorphic
to a proper pineapple `pineappleCode n r'`, and for every starting vertex `u`
of the selected global maximizer `pineappleCode n r`, any finite budget strictly
below that global pineapple maximum underfunds at least one target vertex's
stationary expected hitting time `pi(v) * M(u, v)`. -/
theorem breen_conjecture_3_13_global_maximizer_budget_floor (n : ℕ) (hn : 4 ≤ n) :
    ∃ r, 2 ≤ r ∧ r + 1 < n ∧
      (pineappleCode n r).length = n ∧
      ValidThresholdCode (pineappleCode n r) ∧
      (∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n r))) ∧
      (∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph (pineappleCode n r)) ≤ graphK (thresholdGraph code) →
        ∃ r', 2 ≤ r' ∧ r' + 1 < n ∧
          false :: code.tail = pineappleCode n r' ∧
          Nonempty (thresholdGraph code ≃g thresholdGraph (pineappleCode n r')) ∧
          HEq (thresholdGraph code) (thresholdGraph (pineappleCode n r'))) ∧
      (∀ (u : Fin (pineappleCode n r).length) (E : BudgetedEnvelope (Fin (pineappleCode n r).length)),
        E.budget < (graphK (thresholdGraph (pineappleCode n r)) : ℝ) →
        ∃ v : Fin (pineappleCode n r).length,
          E.allocation v <
            (graphStationary (thresholdGraph (pineappleCode n r)) v *
              thresholdFirstHit (pineappleCode n r) u v : ℝ)) := by
  obtain ⟨r, hr2, hrLt, hlen, hval, hmax, hclass⟩ :=
    breen_conjecture_3_13_global_maximizer_is_pineapple n hn
  refine ⟨r, hr2, hrLt, hlen, hval, hmax, hclass, ?_⟩
  intro u E hshort
  exact threshold_hitting_time_budget_exclusion (pineappleCode n r) hval u E hshort

/-- Transfer target (`XFER.W16K313.FIXEDNRV`):
1. The invariant pair `(code.length, code.count true)` alone cannot read out
   whether a creation code strictly exceeds `pineappleCode 20 3` in `graphK`
   (witnessed at `n = 20, R = 3` by `code20_6run` vs `pineappleCode 20 3`,
   with exact gap `7 / 1265`).
2. The invariant pair `(code.length, codeVolume code)` alone cannot read out
   whether `runCount code <= 4` (witnessed at `n = 6, V = 18` by 6-run
   `code6_6run` attaining `821 / 180` vs 2-run `code6_2run` attaining `79 / 18`). -/
theorem fixed_n_R_and_fixed_n_V_fiber_obstructions :
    (¬ ∃ readout : ℕ × ℕ → Prop,
      ∀ code : List Bool, readout (code.length, code.count true) ↔
        graphK (thresholdGraph (pineappleCode 20 3)) < graphK (thresholdGraph code)) ∧
    (¬ ∃ readout : ℕ × ℕ → Prop,
      ∀ code : List Bool, readout (code.length, codeVolume code) ↔ runCount code ≤ 4) := by
  obtain ⟨hlen20, hlenPin, _, hcnt20, hcntPin, _, _, _, hlt20, _⟩ := fixed_n_R_counterexample_n20_R3
  obtain ⟨hlen6, hlen2, hv6, hv2, hrc6, hrc2, hvol6, hvol2, _, _, _, _⟩ :=
    fixed_n_V_six_run_dominance_n6_V18
  refine ⟨?_, ?_⟩
  · refine no_readout_of_fiber_split
      (observe := fun code : List Bool => (code.length, code.count true))
      (P := fun code => graphK (thresholdGraph (pineappleCode 20 3)) < graphK (thresholdGraph code))
      (x := code20_6run) (y := pineappleCode 20 3) ?_ hlt20 (lt_irrefl _)
    ext <;> simp [hlen20, hlenPin, hcnt20, hcntPin]
  · have hvolEq : codeVolume code6_2run = codeVolume code6_6run := by
      rw [graphVolQ_threshold_eq_codeVolume_w16 code6_6run hv6] at hvol6
      rw [graphVolQ_threshold_eq_codeVolume_w16 code6_2run hv2] at hvol2
      exact_mod_cast hvol2.trans hvol6.symm
    refine no_readout_of_fiber_split
      (observe := fun code : List Bool => (code.length, codeVolume code))
      (P := fun code => runCount code ≤ 4)
      (x := code6_2run) (y := code6_6run) ?_ (by omega) (by omega)
    ext <;> simp [hlen6, hlen2, hvolEq]

/-- Transfer target (`XFER.W16K313.OPENPOST313`): couples the `n = 48363`
refutation and the complete all-orders proof of Conjecture 3.13 AND exact
all-orders optimal pineapple selector `q*(n) = optimalPineappleR n + 1` (including
the global winners `optimalPineappleR 6 = 2` and `optimalPineappleR 7 = 3` over
ALL admissible parameters, and the exact non-isomorphic global-maximum tie
`pineappleCode 21 5` vs `pineappleCode 21 6` at `n = 21`) with the `n = 604`
`M1..M4` failure / bit-364 gain witness. With both Conjecture 3.13 and the exact
selector `q*(n)` now completely proved for all `n >= 4`, the sole remaining open
post-3.13 question recorded here is the existence or non-existence of a
non-pineapple normalized (`c_0 = 0, c_1 = 1`) local maximum under all admissible
interior single-bit flips (indices `1 <= i <= n - 2`, distinguishing strict from
weak inequality because flipping raw bit `0` always ties by head invariance). -/
theorem post_conjecture_3_13_open_questions_certificate :
    (∀ n, 4 ≤ n →
      2 ≤ optimalPineappleR n ∧ optimalPineappleR n + 1 < n ∧
      ∀ code : List Bool, code.length = n → ValidThresholdCode code →
        graphK (thresholdGraph code) ≤ graphK (thresholdGraph (pineappleCode n (optimalPineappleR n)))) ∧
    optimalPineappleR 6 = 2 ∧
    optimalPineappleR 7 = 3 ∧
    (graphK (thresholdGraph (pineappleCode 21 5)) = 21 ∧
      graphK (thresholdGraph (pineappleCode 21 6)) = 21 ∧
      IsEmpty (thresholdGraph (pineappleCode 21 5) ≃g thresholdGraph (pineappleCode 21 6))) ∧
    graphK (thresholdGraph (edit2Window code48363 1783 true false)) < graphK (thresholdGraph code48363) ∧
    graphK (thresholdGraph (flipBitAt code604 3)) < graphK (thresholdGraph code604) ∧
    graphK (thresholdGraph code604) < graphK (thresholdGraph (flipBitAt code604 364)) := by
  have hsqrt10 : Nat.sqrt 10 = 3 := nat_sqrt_eq_of_bounds 10 3 (by decide) (by decide)
  have hsqrt12 : Nat.sqrt 12 = 3 := nat_sqrt_eq_of_bounds 12 3 (by decide) (by decide)
  have hopt6 : optimalPineappleR 6 = 2 := by
    unfold optimalPineappleR
    dsimp only
    have h2t : 2 * (6 - 1) = 10 := rfl
    rw [h2t, hsqrt10]
    norm_num [pineappleK]
  have hopt7 : optimalPineappleR 7 = 3 := by
    unfold optimalPineappleR
    dsimp only
    have h2t : 2 * (7 - 1) = 12 := rfl
    rw [h2t, hsqrt12]
    norm_num [pineappleK]
  obtain ⟨_, hK5, hK6, _, _, _, hnoIso⟩ := pineapple_global_maximizer_tie_at_n21
  obtain ⟨_, _, _, ⟨h48363_10, _, _, _, _, _⟩⟩ :=
    local_two_bit_interior_window_refutations_and_open_six_run_frontier
  obtain ⟨_, ⟨_, h604_M1, _, _, _, _, h604_364⟩, _⟩ :=
    single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine
  refine ⟨?_, hopt6, hopt7, ⟨hK5, hK6, hnoIso⟩, h48363_10, h604_M1, h604_364⟩
  intro n hn
  obtain ⟨hr2, hrLt, _, _, hmax, _, _⟩ := breen_conjecture_3_13_exact_optimal_pineapple_selector n hn
  exact ⟨hr2, hrLt, hmax⟩

/-- Seven direct-pruned cross-layer transfers (`XFER.W16K313.*`) spanning all
four transfer kinds (`forbids`, `prices`, `shapes`, `leavesOpen`). -/
def wave16KemenyConjecture313Transfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W16K313.TELESCOPE"
      .informationalQuantumSubstrate .r1_disposition
      ``graphK_thresholdGraph_eq_kemenyCode ``whole_code_telescoping_identity_in_graphK .shapes
      ["non-telescoping residual terms in S * (graphK - (n - 1)) across arbitrary connected threshold creation codes"]
      "Theorem 3.8 combined with the potential Phi(S, j, k, s) = 2 * s * (S - s) / (S * k * j) collapses S * (graphK - (n - 1)) into the exact whole-code identity Equation (1)."
      "Closed-form Kemeny potentials for non-threshold graphs."
      "All valid connected threshold creation codes of arbitrary order n >= 2."
  , ConstraintTransfer.ofNames "XFER.W16K313.SUFFIXAFF"
      .informationalQuantumSubstrate .r1_disposition
      ``kemenyLoop_eq_suffixLin_sub_suffixQ_div ``kemenyLoop_suffix_affine_in_halfVolume .shapes
      ["nonlinear dependence of the weighted suffix contribution S * kemenyLoop (2 * S) on the half-volume S"]
      "Under S != 0 and 2 * S = 2 * pref + codeVolumeFrom idx tail, multiplying B_suf - Q_suf / (2 * S) by S proves exact affinity B_suf * S - Q_suf / 2 for any fixed suffix."
      "Nonlinear prefix interaction when both prefix and suffix vary."
      "All suffixes at fixed starting index idx with S != 0 and 2 * S = 2 * pref + codeVolumeFrom idx tail."
  , ConstraintTransfer.ofNames "XFER.W16K313.CONJ313"
      .r1_disposition .r2_causalRole
      ``all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple
      ``breen_conjecture_3_13_strict_domination_all_orders .forbids
      ["any non-pineapple connected threshold graph of order n >= 4 maximizing random-walk Kemeny's constant graphK"]
      "Chord-convexity strict 2-run elimination reduces every >= 6-run code to <= 4 runs; W14-7 and the exact star gap then prove strict domination by a proper pineapple for all n >= 4."
      "Which of the two exact selector candidates k - 1 or k ties at isolated orders (e.g. n = 21); solved globally in breen_conjecture_3_13_exact_optimal_pineapple_selector."
      "All connected threshold graphs of all vertex orders n >= 4."
  , ConstraintTransfer.ofNames "XFER.W16K313.GLOBALMAX"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``threshold_hitting_time_budget_exclusion ``breen_conjecture_3_13_global_maximizer_budget_floor .prices
      ["funding every stationary first-passage expectation pi(v) * M(u, v) on the selected global Kemeny-maximizing pineapple with a budget below the global maximum"]
      "Conjecture 3.13 classifies every global maximizer as a proper pineapple and pins a global maximizer pineappleCode n r; Wave 15 hitting-time budget exclusion forces underfunding of at least one target vertex for any strictly smaller budget."
      "Which target vertex v absorbs the hitting-time shortfall."
      "All orders n >= 4, all starting vertices u, and all finite nonnegative budgets."
  , ConstraintTransfer.ofNames "XFER.W16K313.FIXEDNRV"
      .r2_causalRole .r1_disposition
      ``no_readout_of_fiber_split ``fixed_n_R_and_fixed_n_V_fiber_obstructions .forbids
      ["reading out pineapple domination from (n, R) alone or <= 4-run structure from (n, V) alone"]
      "Fiber splits at (n = 20, R = 3) (01010^15 1 beats pineappleCode 20 3 by 7 / 1265) and (n = 6, V = 18) (6-run 010101 beats 2-run 000011, 821 / 180 > 79 / 18) forbid both coarse readouts."
      "Global classification of fixed-(n, V) maximizers across all orders."
      "Exact fixed-(n, R) and fixed-(n, V) fibers."
  , ConstraintTransfer.ofNames "XFER.W16K313.M1M4REFUTE"
      .r1_disposition .r2_causalRole
      ``kemenyCode_expandRuns ``single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine .forbids
      ["universal ascent of the four single-bit boundary moves M1..M4 across all non-pineapple connected threshold graphs"]
      "Exact run-length kernel evaluation proves all three admissible moves at n = 390 (where t = 1 makes M4 inadmissible) and all four moves at n = 604 (where flipping bit 364 gains 11912961211824015074837857 / 139512423707701415195056848) and n = 10^9 strictly decrease graphK."
      "Whether a non-pineapple normalized (c_0 = 0, c_1 = 1) local maximum exists under all admissible interior single-bit flips (indices 1 <= i <= n - 2, strictly vs weakly improving)."
      "Kernel-certified exact rational witnesses up to order n = 10^9 (zero native_decide)."
  , ConstraintTransfer.ofNames "XFER.W16K313.OPENPOST313"
      .r2_causalRole .r4_regulatoryTarget
      ``local_two_bit_interior_window_refutations_and_open_six_run_frontier
      ``post_conjecture_3_13_open_questions_certificate .leavesOpen
      ["claiming universal single-bit interior local ascent without proof"]
      "Certifies the complete resolution of Conjecture 3.13 AND the all-orders optimal pineapple selector q*(n) = optimalPineappleR n + 1 (including optimalPineappleR 6 = 2, optimalPineappleR 7 = 3, and the exact non-isomorphic tie at n = 21) alongside the n = 604 and n = 48363 local-move failures."
      "Existence or non-existence of a non-pineapple normalized (c_0 = 0, c_1 = 1) local maximum under all admissible interior single-bit flips (indices 1 <= i <= n - 2, strict vs weak inequality since flipping raw bit 0 always ties)."
      "Exact proved frontier separating resolved Conjecture 3.13 and q*(n) from the sole remaining single-bit local-maximum question." ]

theorem wave16_kemeny_conjecture313_transfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W16K313." 7 wave16KemenyConjecture313Transfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- Monomorphic bundle of all public results in the Conjecture 3.13 Complete Proof. -/
def Wave16KemenyConjecture313Results : Prop :=
  type_of% thresholdGraph_head_invariance ∧
  type_of% graphK_thresholdGraph_head_invariance ∧
  type_of% validThresholdCode_head_iff ∧
  type_of% combinedPotential_zero_step ∧
  type_of% combinedPotential_one_step ∧
  type_of% combinedPotential_last_one ∧
  type_of% wholeCodeTeleSum_affine ∧
  type_of% whole_code_telescoping_identity ∧
  type_of% wholeCodeTeleSum_eq_indexed_sum ∧
  type_of% whole_code_telescoping_identity_in_graphK ∧
  type_of% kemenyLoop_suffix_affine_in_halfVolume ∧
  type_of% wholeCodeTeleSum_range'_append ∧
  type_of% shiftPrefixCode_equation2 ∧
  type_of% rational_convex_chord_gap_identity ∧
  type_of% shiftPrefixCode_chord_gap_and_strict_ascent ∧
  type_of% six_or_more_runs_strict_two_run_elimination ∧
  type_of% six_or_more_runs_local_two_bit_shift_ascent ∧
  type_of% six_or_more_runs_dominated_by_at_most_four_runs_same_n_R ∧
  type_of% breen_conjecture_3_13_strict_domination_all_orders ∧
  type_of% breen_conjecture_3_13_global_maximizer_is_pineapple ∧
  type_of% @graphVolQ_iso_invariant ∧
  type_of% @graphK_iso_invariant ∧
  type_of% thresholdGraph_pineappleCode_adj ∧
  type_of% kemenyCode_pineapple_eq_pineappleK ∧
  type_of% pineappleK_fwd_diff_pos ∧
  type_of% pineappleK_fwd_diff_neg ∧
  type_of% breen_conjecture_3_13_exact_optimal_pineapple_selector ∧
  type_of% @breen_conjecture_3_13_relabeled_threshold_graphs ∧
  type_of% pineapple_global_maximizer_tie_at_n21 ∧
  type_of% fixed_n_R_maximizer_at_most_four_runs ∧
  type_of% fixed_n_R_counterexample_n20_R3 ∧
  type_of% fixed_n_V_six_run_dominance_n6_V18 ∧
  type_of% single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine ∧
  type_of% breen_conjecture_3_13_global_maximizer_budget_floor ∧
  type_of% fixed_n_R_and_fixed_n_V_fiber_obstructions ∧
  type_of% post_conjecture_3_13_open_questions_certificate ∧
  type_of% wave16_kemeny_conjecture313_transfers_verified ∧
  type_of% @wholeCodeTeleSum.eq_def ∧
  type_of% @wholeCodeTeleSlope.eq_def ∧
  type_of% @wholeCodeTeleConst.eq_def ∧
  type_of% @runCount.eq_def ∧
  type_of% @hammingDist.eq_def

/-- Universe-monomorphic master theorem covering every public theorem of this module. -/
theorem wave16_kemeny_conjecture313_complete_proof_master :
    Wave16KemenyConjecture313Results :=
  ⟨thresholdGraph_head_invariance,
   graphK_thresholdGraph_head_invariance,
   validThresholdCode_head_iff,
   combinedPotential_zero_step,
   combinedPotential_one_step,
   combinedPotential_last_one,
   wholeCodeTeleSum_affine,
   whole_code_telescoping_identity,
   wholeCodeTeleSum_eq_indexed_sum,
   whole_code_telescoping_identity_in_graphK,
   kemenyLoop_suffix_affine_in_halfVolume,
   wholeCodeTeleSum_range'_append,
   shiftPrefixCode_equation2,
   rational_convex_chord_gap_identity,
   shiftPrefixCode_chord_gap_and_strict_ascent,
   six_or_more_runs_strict_two_run_elimination,
   six_or_more_runs_local_two_bit_shift_ascent,
   six_or_more_runs_dominated_by_at_most_four_runs_same_n_R,
   breen_conjecture_3_13_strict_domination_all_orders,
   breen_conjecture_3_13_global_maximizer_is_pineapple,
   @graphVolQ_iso_invariant,
   @graphK_iso_invariant,
   thresholdGraph_pineappleCode_adj,
   kemenyCode_pineapple_eq_pineappleK,
   pineappleK_fwd_diff_pos,
   pineappleK_fwd_diff_neg,
   breen_conjecture_3_13_exact_optimal_pineapple_selector,
   @breen_conjecture_3_13_relabeled_threshold_graphs,
   pineapple_global_maximizer_tie_at_n21,
   fixed_n_R_maximizer_at_most_four_runs,
   fixed_n_R_counterexample_n20_R3,
   fixed_n_V_six_run_dominance_n6_V18,
   single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine,
   breen_conjecture_3_13_global_maximizer_budget_floor,
   fixed_n_R_and_fixed_n_V_fiber_obstructions,
   post_conjecture_3_13_open_questions_certificate,
   wave16_kemeny_conjecture313_transfers_verified,
   @wholeCodeTeleSum.eq_def,
   @wholeCodeTeleSlope.eq_def,
   @wholeCodeTeleConst.eq_def,
   @runCount.eq_def,
   @hammingDist.eq_def⟩

#ddf_witness wave16_kemeny_conjecture313_complete_proof_master :
    (∀ code : List Bool, code.length = 21 → ValidThresholdCode code →
      graphK (thresholdGraph code) ≤ 21) ∧
    graphK (thresholdGraph (pineappleCode 21 5)) = 21 ∧
    graphK (thresholdGraph (pineappleCode 21 6)) = 21 ∧
    IsEmpty (thresholdGraph (pineappleCode 21 5) ≃g thresholdGraph (pineappleCode 21 6)) ∧
    graphK (thresholdGraph code20_6run) - graphK (thresholdGraph (pineappleCode 20 3)) = 7 / 1265 ∧
    graphK (thresholdGraph code6_2run) < graphK (thresholdGraph code6_6run) ∧
    graphK (thresholdGraph (flipBitAt code10e9 5332472)) < graphK (thresholdGraph code10e9) ∧
    graphK (thresholdGraph (flipBitAt code604 364)) - graphK (thresholdGraph code604) =
      11912961211824015074837857 / 139512423707701415195056848 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, h21, _, h20, h6V, hM1M4, _⟩ :=
    wave16_kemeny_conjecture313_complete_proof_master
  exact ⟨h21.2.2.2.2.2.1, h21.2.1, h21.2.2.1, h21.2.2.2.2.2.2,
    h20.2.2.2.2.2.2.2.1, h6V.2.2.2.2.2.2.2.2.2.2.1,
    hM1M4.2.2.2.1, hM1M4.2.1.2.2.2.2.2.1⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof in
open DDF.Meta.KernelHygieneAndVacuityAudit (ModuleAuditConfig) in
set_option maxHeartbeats 4000000 in
#ddf_audit_frontier_module
  ({ label := "Complete All-Orders Proof of Breen et al. Conjecture 3.13"
     master := some ``wave16_kemeny_conjecture313_complete_proof_master
     requireMasterWitness := true
     requireMasterCoversPublic := true
     masterCoverExempt := []
     nonVacuousExempt := []
     bridgeIdPrefix := "XFER.W16K313."
     expectedTransferCount := some 7
     requireAllFourKinds := true
     requireUniqueTargets := true
     reachabilityMode := .directPruned
     auditNonVacuous := true
     auditPrivateTheorems := true
     checkAllLocalStructures := true } : ModuleAuditConfig).withTransfers
    wave16KemenyConjecture313Transfers
