# A Complete Elementary and Machine-Checked Proof of Conjecture 3.13 of Breen et al. on Kemeny's Constant for Threshold Graphs

**Author:** Elijah Faviel[^provenance]

**MSC 2020:** 05C50, 05C81, 60J10, 68V20

**Keywords:** Kemeny's constant, threshold graphs, pineapple graphs, random walks on graphs, fundamental matrix, discrete convexity, formal verification, Lean 4

[^provenance]: All formal proofs cited in this manuscript are machine-checked in Lean 4 (`v4.36.0`) and reside in the local verification library [`formal/ddf-lean/`](../../../formal/ddf-lean/).

## Abstract

Kemeny's constant $K(G)$ of a finite connected graph $G$ is the expected hitting time of the simple random walk from an arbitrary starting vertex to a target vertex drawn from the stationary distribution. In 2025, Breen, Kim, Low Fung, Mann, Parfeni, and Tedesco (*Linear Algebra Appl.* **709** (2025), 284-313, arXiv:2310.08552) derived a closed-form summation formula for $K(G)$ in terms of the binary creation code of a threshold graph (Theorem 3.8) and conjectured (Conjecture 3.13) that for every order $n \ge 4$, $K(G)$ is maximized over all connected threshold graphs on $n$ vertices by a pineapple graph $\mathrm{PA}(n, q)$, obtained by attaching $n - q$ pendant leaves to a single vertex of the complete graph $K_q$.

We prove Conjecture 3.13 completely for every vertex order $n \ge 4$, and we formalize the entire argument from first principles in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) using only the standard foundations `{propext, Classical.choice, Quot.sound}` with zero `sorry` placeholders and zero `native_decide` calls. First, we formalize an algebraic proof of Breen et al.'s Theorem 3.8 via exact rational inversion $Z = U R$ of the fundamental operator $F = I - P + W$ in degree-centered Haar coordinates, proving hitting-time uniqueness, starting-vertex invariance, and graph-isomorphism invariance of $K(G)$. Second, we introduce a combined linear-and-quadratic potential $\Phi(S, j, k, s) = 2s(S - s)/(S k j)$ that collapses the entire creation-code sum into a whole-code telescoping identity (Equation (1)) indexed solely by the $1$-bit positions. Third, we prove that shifting the first interior block of $0$-bits across its two flanking $1$-runs makes $S(k)(K(G(c(k))) - (n - 1))$ strictly convex of the explicit rational form $A + B k + C(b k^2 + 2 U D / k)$ (Equations (2) and (3)), while $S(k)$ is affine in $k$. Endpoint dominance strictly increases $K$ while preserving $(n, R)$ and reducing the alternating run count by $2$. Strong induction reduces every code with at least $6$ alternating runs to at most $4$ runs, where exact polynomial and Bernstein certificates eliminate all non-pineapple $2$-run and $4$-run graphs.

In addition, we establish the exact all-orders optimal pineapple selector $q^*(n) = r_{\mathrm{opt}}(n) + 1$ with $r_{\mathrm{opt}}(n) \in \{\lfloor\sqrt{2(n - 1)}\rfloor - 1, \lfloor\sqrt{2(n - 1)}\rfloor\}$, prove the uniform two-sided band $k/2 - 9/4 < K(\mathrm{PA}(n, q^*(n))) - K(S_n) < k/2 - 1/3$ ($k = \lfloor\sqrt{2(n - 1)}\rfloor$) for the excess over the star $S_n$ (sharp in its asymptotic $\Theta(\sqrt{n})$ growth rate; adding $K(S_n) - K(K_n) = (n - 2)/(2n)$ yields the corresponding excess over the complete graph $K_n$), certify the exact non-isomorphic global-maximum tie at $n = 21$ between $\mathrm{PA}(21, 6)$ ($30$ edges) and $\mathrm{PA}(21, 7)$ ($35$ edges) at $K = 21$, prove sharpness counterexamples for fixed $(n, R)$ and fixed $(n, V)$, and develop the exact run-interior single-bit local-maximum theory (strict convexity for $1$-deletions, a degree-at-most-$2$ four-point test for $0$-insertions, infinite-family and asymptotic ascent theorems, exact-rational refutations of boundary heuristics $M_1, \dots, M_4$ up to $n = 10^9$, and the order-$5$ leading-$00$ obstruction `00101` explaining why the remaining single-bit local-maximum problem is properly posed on $01$-prefixed codes).

## 1. Introduction and Main Theorems

Let $G = (V(G), E(G))$ be a finite connected simple graph on $n \ge 2$ vertices with adjacency matrix $A$, vertex degrees $d_u = \sum_{v} A_{uv} > 0$, total degree volume $V = 2|E(G)| = \sum_{u} d_u$, transition matrix $P = D^{-1} A$ of the simple random walk ($D = \operatorname{diag}(d_u)$), stationary distribution $\pi_v = d_v / V$, and stationary rank-one projector $W = \mathbf{1}\pi^\top$. The mean first-passage matrix $M = (M_{uv})$ satisfies $M_{vv} = 0$ and $M_{uv} = 1 + \sum_{k} P_{uk} M_{kv}$ for $u \neq v$. Kemeny and Snell [2] showed that the weighted average $\sum_{v} \pi_v M_{uv}$ is independent of the starting vertex $u$; this graph invariant is **Kemeny's constant** $K(G)$ (see also [3, 4]). Writing $F = I - P + W$ for the fundamental operator and $Z = F^{-1}$ for the fundamental matrix, one has $M_{uv} = (Z_{vv} - Z_{uv})/\pi_v$ and the trace representation
$$K(G) = \operatorname{tr}(Z) - 1 = \sum_{i=2}^{n} \frac{1}{1 - \lambda_i},$$
where $1 = \lambda_1 > \lambda_2 \ge \dots \ge \lambda_n \ge -1$ are the eigenvalues of $P$.

Extremal questions for $K(G)$ within structured graph families exhibit subtle non-monotonicity under edge additions, famously illustrated by Braess-type paradoxes [6]. **Threshold graphs**, introduced by Chvátal and Hammer and systematically studied in [5], are graphs constructed iteratively from a single vertex by adding either an isolated vertex (code bit `0`) or a dominating vertex adjacent to all previously added vertices (code bit `1`). A threshold graph on $n \ge 2$ vertices is connected if and only if its final creation bit is `1`.

Breen, Kim, Low Fung, Mann, Parfeni, and Tedesco [1] established an exact closed-form summation formula for $K(G)$ in terms of the binary creation code of $G$ ([1, Theorem 3.8]) and formulated **Conjecture 3.13**: for every $n \ge 4$, the maximum of $K(G)$ over all connected threshold graphs on $n$ vertices is attained by a **pineapple graph** $\mathrm{PA}(n, q)$, formed by taking a clique $K_q$ and attaching $n - q$ pendant vertices of degree $1$ to a single hub vertex of the clique.

### 1.1 Notation: Creation-Code Parameter $r$ versus Clique Size $q = r + 1$

To eliminate off-by-one ambiguity between creation codes and clique sizes, we maintain a strict distinction between the two parameters throughout this paper:

- A **valid connected threshold creation code** (`ValidThresholdCode`) is a binary sequence $c = (c_0, c_1, \dots, c_{n-1}) \in \{0, 1\}^n$ with $n \ge 2$ and $c_{n-1} = 1$. Its associated threshold graph $G(c)$ (`thresholdGraph code`) on $\{0, \dots, n - 1\}$ has edges $\{u, v\}$ ($u \neq v$) whenever $c_{\max(u,v)} = 1$. Because $\max(u, v) \ge 1$ for $u \neq v$, the initial bit $c_0$ creates no edges; we call $c$ **normalized** if $c_0 = 0$.
- For $n \ge 2$ and $1 \le r \le n - 1$, the **pineapple creation code** (`pineappleCode n r`) is
  $$\mathrm{pin}(n, r) := 0\, 1^{r-1}\, 0^{n - 1 - r}\, 1 \in \{0, 1\}^n.$$
  Here $r$ is the total number of $1$-bits in $\mathrm{pin}(n, r)$, whereas the resulting graph $G(\mathrm{pin}(n, r))$ is the pineapple graph $\mathrm{PA}(n, q)$ of **clique size**
  $$q = r + 1 \in \{2, \dots, n\}.$$
  Specifically:
  - $r = 1$ ($q = 2$): $\mathrm{pin}(n, 1) = 0^{n-1} 1$ is the star $S_n = \mathrm{PA}(n, 2)$.
  - $2 \le r \le n - 2$ ($3 \le q \le n - 1$): $\mathrm{pin}(n, r)$ is the $4$-run code $0\, 1^{r-1}\, 0^{n-1-r}\, 1$, a **proper pineapple** $\mathrm{PA}(n, r+1)$ with clique $C = \{0, \dots, r-1, n-1\}$ of cardinality $q = r + 1$, pendant leaf set $L = \{r, \dots, n - 2\}$ of cardinality $n - r - 1 = n - q \ge 1$ attached solely to hub $n - 1$, total degree volume $V = r(r - 1) + 2(n - 1)$, and edge count $|E| = \binom{q}{2} + (n - q) = \binom{r}{2} + (n - 1)$.
  - $r = n - 1$ ($q = n$): $\mathrm{pin}(n, n - 1) = 0\, 1^{n-1}$ is the complete graph $K_n = \mathrm{PA}(n, n)$.

This distinction clarifies a finite-parameter discrepancy in version 1 of arXiv:2310.08552 (Proposition 3.15 / Conjecture 3.16), whose printed exponents at $n = 8$ correspond to $\mathrm{pin}(8, 4) = 01^3 0^3 1$ ($K = 887/130 \approx 6.8231$) and $\mathrm{pin}(8, 5) = 01^4 0^2 1$ ($K = 673/102 \approx 6.5980$). Both are strictly beaten by the $6$-run code `sixRunWitness8` $= 01010001$ ($K = 137/20 = 6.85$). However, $\mathrm{pin}(8, 3) = 01^2 0^4 1$, i.e., $\mathrm{PA}(8, 4)$ ($q = 4$, $r = 3$), attains $K = 139/20 = 6.95 > 137/20$ and is kernel-verified to be the unique strict global maximizer over all $2^6 = 64$ normalized connected order-$8$ threshold codes (`kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample` and `kemeny_order8_unique_maximizer_pineapple3` in `ThresholdKemenyFourRunElimination.lean`). Thus Conjecture 3.13 stands at $n = 8$ and, as we prove below, at every order $n \ge 4$.

### 1.2 Statements of Main Theorems

All theorems below are fully proved in prose in Sections 2 through 6 and machine-checked in Lean 4 across `ThresholdKemenyFourRunElimination.lean`, `KemenyTheorem38AndAllRunsElimination.lean`, `KemenyConjecture313CompleteProof.lean`, and `KemenyCaptureAndSingleBitConvexity.lean` (crosswalk in Section 7).

**Theorem 1.1 (Machine-Checked Theorem 3.8, Hitting-Time Uniqueness, and Isomorphism Invariance).**
*For every $n \ge 2$ and every valid connected threshold creation code $c \in \{0, 1\}^n$ ($c_{n-1} = 1$):*
1. *$G(c)$ is connected with strictly positive vertex degrees $d_u > 0$ and total volume $V = 2 \sum_{j=1}^{n-1} j c_j > 0$.*
2. *The fundamental operator $F = I - P + W$ of the simple random walk on $G(c)$ is invertible over $\mathbb{Q}$ with explicit rational inverse $Z = U R$ in degree-centered Haar coordinates.*
3. *The matrix $M_{uv} = (Z_{vv} - Z_{uv})/\pi_v$ is the unique solution of the first-passage linear system ($M_{vv} = 0$ and $M_{uv} = 1 + \sum_k P_{uk} M_{kv}$ for $u \neq v$), and for every starting vertex $u \in \{0, \dots, n - 1\}$,*
   $$\sum_{v=0}^{n-1} \pi_v M_{uv} = K(G(c)) = \operatorname{tr}(Z) - 1 = \operatorname{kemenyCode}(c).$$
4. *$G(c)$ and $K(G(c))$ are invariant under replacing $c_0$ by $0$, and $K(G)$ is invariant under arbitrary graph isomorphism $G \cong H$.*

*(Lean 4: `thresholdGraph_connected_and_pos_deg`, `thresholdFundInv_mul_and_inv`, `graphK_thresholdGraph_eq_kemenyCode`, `thresholdGraph_firstHit_recurrence_unique_and_kemeny` in `KemenyTheorem38AndAllRunsElimination.lean`; `thresholdGraph_head_invariance`, `graphK_thresholdGraph_head_invariance`, `graphK_iso_invariant` in `KemenyConjecture313CompleteProof.lean`.)*

**Theorem 1.2 (Complete Resolution of Breen et al. Conjecture 3.13, All Orders $n \ge 4$).**
*For every integer $n \ge 4$:*
1. *(Strict domination) Every valid connected threshold creation code $c \in \{0, 1\}^n$ whose normalized form $(0, c_1, \dots, c_{n-1})$ is not a proper pineapple code $\mathrm{pin}(n, r)$ ($2 \le r \le n - 2$) is strictly dominated by some proper pineapple of the same order:*
   $$K(G(c)) < K(G(\mathrm{pin}(n, r))) \quad \text{for some } r \in \{2, \dots, n - 2\}.$$
2. *(Global maximizer classification under arbitrary relabeling) Let $G$ be any connected threshold graph on $n$ vertices (arbitrarily labeled). Then $K(G) \le \max_{2 \le r \le n - 2} K(\mathrm{PA}(n, r + 1))$, and equality holds if and only if $G \cong \mathrm{PA}(n, r' + 1)$ for some proper pineapple parameter $r' \in \{2, \dots, n - 2\}$ attaining that maximum.*

*(Lean 4: `breen_conjecture_3_13_strict_domination_all_orders`, `breen_conjecture_3_13_global_maximizer_is_pineapple`, `breen_conjecture_3_13_relabeled_threshold_graphs` in `KemenyConjecture313CompleteProof.lean`.)*

**Theorem 1.3 (Exact All-Orders Optimal Pineapple Selector, Uniqueness Criterion, and the $n = 21$ Tie).**
*For every integer $n \ge 4$, set $t = n - 1 \ge 3$ and $k = \lfloor \sqrt{2t} \rfloor \in \{2, \dots, t - 1\}$. For $2 \le r \le t - 1$,*
$$f_t(r) := K(\mathrm{PA}(n, r + 1)) = t - 3 + \frac{2}{r + 1} + \frac{t(2r + 1)}{2t + r(r - 1)}.$$
*Define*
$$r_{\mathrm{opt}}(n) := \begin{cases} k - 1 & \text{if } k - 1 \ge 2 \text{ and } f_t(k - 1) > f_t(k), \\ k & \text{otherwise}, \end{cases}$$
*and $q^*(n) := r_{\mathrm{opt}}(n) + 1 \in \{3, \dots, n - 1\}$. Then:*
1. *$\mathrm{PA}(n, q^*(n))$ attains the global maximum of $K$ over all connected threshold graphs of order $n$.*
2. *Every global maximizer $G$ of order $n$ satisfies $G \cong \mathrm{PA}(n, r' + 1)$ for some $r' \in \{k - 1, k\} \cap \{2, \dots, n - 2\}$.*
3. *Whenever $k = 2$ or $f_t(k - 1) \neq f_t(k)$, the global maximizer is unique up to graph isomorphism.*
4. *At $n = 21$ ($t = 20$, $k = 6$), an exact non-isomorphic global-maximum tie occurs: both $\mathrm{PA}(21, 6)$ ($r = 5$, $30$ edges, $V = 60$) and $\mathrm{PA}(21, 7)$ ($r = 6$, $35$ edges, $V = 70$) attain the exact global maximum $K = 21$, and $\mathrm{PA}(21, 6) \not\cong \mathrm{PA}(21, 7)$.*

*(Lean 4: `kemenyCode_pineapple_eq_pineappleK`, `pineappleK_fwd_diff_pos`, `pineappleK_fwd_diff_neg`, `breen_conjecture_3_13_exact_optimal_pineapple_selector`, `pineapple_global_maximizer_tie_at_n21` in `KemenyConjecture313CompleteProof.lean`.)*

**Theorem 1.4 (Exact Ordering and Two-Sided $\Theta(\sqrt{n})$ Growth Band).**
*For every $n \ge 2$, $K(K_n) = (n - 1)^2 / n = n - 2 + 1/n$ and $K(S_n) = n - 3/2$. For every $n \ge 3$, $K(S_n) - K(K_n) = (n - 2)/(2n) > 0$. For every $n \ge 4$, with $k = \lfloor \sqrt{2(n - 1)} \rfloor$,*
$$K(K_n) < K(S_n) < K(\mathrm{PA}(n, q^*(n))),$$
*and the excess over the star $S_n$ satisfies the uniform two-sided bound (sharp in its asymptotic $\Theta(\sqrt{n})$ growth rate)*
$$\frac{k}{2} - \frac{9}{4} < K(\mathrm{PA}(n, q^*(n))) - K(S_n) < \frac{k}{2} - \frac{1}{3}.$$
*Adding the exact identity $K(S_n) - K(K_n) = (n - 2)/(2n)$ gives the corresponding uniform two-sided band for the excess over the complete graph $K_n$:*
$$\frac{k}{2} - \frac{9}{4} + \frac{n - 2}{2n} < K(\mathrm{PA}(n, q^*(n))) - K(K_n) < \frac{k}{2} - \frac{1}{3} + \frac{n - 2}{2n}.$$
*In particular, for every rational $M$, there exists $n \ge 4$ such that $K(\mathrm{PA}(n, q^*(n))) - K(S_n) > M$ and $K(\mathrm{PA}(n, q^*(n))) - K(K_n) > M$.*

*(Lean 4: `complete_quorum_star_and_pineapple_latency_ordering`, `pineapple_capture_excess_grows_unbounded_sqrt` in `KemenyCaptureAndSingleBitConvexity.lean`.)*

**Theorem 1.5 (Fixed-Parameter Sharpness: Fixed $(n, R)$ and Fixed $(n, V)$).**
1. *(Fixed order and $1$-bit count) Among normalized connected threshold creation codes of fixed order $n$ and fixed $1$-bit count $R$, every maximizer of $K$ has at most $4$ alternating runs and has its first $R - 1$ ones consecutive (so it has the form $0^{n-R} 1^R$ or $0^p 1^{R-1} 0^s 1$). However, fixing $(n, R)$ does not force pineapple dominance: at $(n, R) = (20, 3)$, the $6$-run code $01010^{15}1$ attains $K = 8983/460$, strictly exceeding $\mathrm{pin}(20, 3) = 01^2 0^{16} 1$ ($K = 859/44$) by exact gap $7/1265$ (while itself falling below the same-$(20, 3)$ $4$-run endpoint $0^2 1^2 0^{15} 1$, $K = 1573/80$).*
2. *(Fixed order and edge volume) Fixing $(n, V)$ does not even restrict maximizers to $\le 4$ runs: at $(n, V) = (6, 18)$, the only two normalized connected threshold codes are the $6$-run code $010101$ ($K = 821/180$) and the $2$-run code $0^4 1^2$ ($K = 79/18$), with $821/180 > 79/18$.*

*(Lean 4: `fixed_n_R_maximizer_at_most_four_runs`, `fixed_n_R_counterexample_n20_R3`, `fixed_n_V_six_run_dominance_n6_V18` in `KemenyConjecture313CompleteProof.lean`.)*

**Theorem 1.6 (Single-Bit Run-Interior Convexity, Quadratic Test, Infinite-Family Ascent, and Refutation of Boundary Heuristics $M_1, \dots, M_4$).**
*Let $c^{(j)}$ denote the creation code obtained from $c$ by flipping bit $j$ ($1 \le j \le n - 2$), and write $\Delta_j := K(G(c^{(j)})) - K(G(c))$ and $S := V/2$.*
1. *(Exact $1$-deletion strict convexity) On any $1$-run of length $L \ge 1$ starting at $p$ with $k \ge 2$ ones remaining at or after $p$, set $m = p + k - 1 - j \ge 1$ for each admissible deletion $j$ in the run. There exist rational constants $A, B$ independent of $j$ and nonnegative/positive parameters $D \ge 0$, $U > 0$ such that*
   $$(S - j)\Delta_j = A + B m + \left(\frac{1}{p + k - 1} - \frac{1}{p + k}\right)\left(m^2 + \frac{2 D U}{m}\right).$$
   *Consequently, for any three admissible deletion positions $j_1 < j < j_2$ inside that $1$-run, $\Delta_j \ge 0$ implies $\max(\Delta_{j_1}, \Delta_{j_2}) > 0$; in particular, if any admissible deletion in the run satisfies $\Delta_j > 0$ (or any deletion strictly between the two admissible run endpoints satisfies $\Delta_j \ge 0$), then at least one admissible endpoint of that $1$-run satisfies $\Delta > 0$.*
2. *(Exact $0$-insertion quadratic sign test) On any $0$-run of length $L \ge 1$ starting at $p$ followed by $r \ge 1$ ones ($k = r + 1$), there exist rational constants $c_2, c_1, c_0$ independent of $j$ such that for every position $j \in [p, p + L - 1]$,*
   $$(j + k)(S + j)\Delta_j = c_2 j^2 + c_1 j + c_0.$$
   *Consequently, evaluating at most $4$ positions (`quadTestPoints`: the endpoints $p, p + L - 1$, plus clamped $\lfloor v \rfloor$ and $\lfloor v \rfloor + 1$ for $v = -c_1/(2c_2)$ when $c_2 < 0$) completely decides whether any insertion in the $0$-run strictly improves $K$.*
3. *(All-$d$ six-run family and unrestricted asymptotic ascent) On $01010^d 1$ ($d \ge 1$), flipping bit $3$ improves $K$ for $1 \le d \le 3$ and flipping bit $2$ improves $K$ for all $d \ge 4$. More generally, for every fixed prefix $0^p 1^a 0\, w$ ($p, a \ge 1$) and terminal run $1^t$ ($t \ge 1$), setting $u = |w|_1 + t$ and $R = a + u$, lengthening the final zero-run $0^d$ eventually makes flipping bit $p + a$ strictly improve $K$, with limiting gain at least $\frac{1}{u} - \frac{u + 1}{(R + 1)(R + 2)} > 0$.*
4. *(Kernel-verified refutations of boundary heuristics $M_1, \dots, M_4$ up to $n = 10^9$) On explicit $10$-run witnesses of orders $n = 390$ ($t = 1$), $n = 604$ ($t = 2$), and $n = 10^9$ ($t = 2$), all admissible boundary single-bit moves strictly decrease $K$ (all $3$ admissible moves $M_1, M_2, M_3$ at $n = 390$; all $4$ moves $M_1, \dots, M_4$ at $n = 604$ and $n = 10^9$), while explicit interior-run boundary flips strictly increase $K$: bit $364$ at $n = 604$ (with exact gain $11912961211824015074837857 / 139512423707701415195056848$) and bit $19{,}103{,}203$ at $n = 10^9$ (first bit of the second $1$-run).*

*(Lean 4: `single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine` in `KemenyConjecture313CompleteProof.lean`; `one_deletion_run_interior_strict_convexity`, `discrete_quadratic_max_at_four_points`, `zero_insertion_quadratic_test`, `six_run_0101_0d_1_single_bit_ascent_all_d`, `asymptotic_first_gap_insertion_positive`, `ten_to_nine_bit_19103203_improves` in `KemenyCaptureAndSingleBitConvexity.lean`.)*

On the single-bit local-maximum question, restricting to **$01$-prefixed** connected codes ($c_0 = 0$, $c_1 = 1$, $c_{n-1} = 1$, which already contain every global maximizer for $n \ge 4$ by `KemenyTheorem38AndAllRunsElimination.lean`) is essential: under bare normalization ($c_0 = 0$, $c_{n-1} = 1$), the order-$5$ non-pineapple code `00101` ($K = 85/24$) is already a strict interior single-bit local maximum over all three neighbors `01101` ($7/2$), `00001` ($7/2$), and `00111` ($49/15$). See Remark 6.2 and Open Problem 6.1 in Section 6.4.

## 2. Preliminaries, Threshold Creation Codes, and Machine-Checked Theorem 3.8

### 2.1 Threshold Graphs and Basic Invariants

Let $c = (c_0, c_1, \dots, c_{n-1}) \in \{0, 1\}^n$ be a binary list of length $n \ge 2$ (`List Bool`, identifying `false` with $0$ and `true` with $1$). Define the simple graph $G(c) = \text{thresholdGraph}(c)$ on vertex set $\{0, \dots, n - 1\}$ (`Fin n`) by
$$u \sim v \iff u \neq v \ \text{ and }\ c_{\max(u, v)} = 1.$$
When $c_{n-1} = 1$ (`ValidThresholdCode`), vertex $n - 1$ is adjacent to every vertex $u < n - 1$, so $G(c)$ is connected of diameter at most $2$, every vertex has degree $d_u \ge 1$, and $V = \sum_{u=0}^{n-1} d_u > 0$ (`thresholdGraph_connected_and_pos_deg`).

**Lemma 2.1 (Head-Bit Invariance and Exact Degree / Volume Formulas).**
*For any creation code $c = (c_0, c_1, \dots, c_{n-1}) \in \{0, 1\}^n$:*
1. *For $u \neq v$, $\max(u, v) \ge 1$, so $G(c) = G(0, c_1, \dots, c_{n-1})$ identically as simple graphs on $\{0, \dots, n - 1\}$. Whenever $c$ is valid (so $G(c)$ is a connected graph with strictly positive degrees, on which Kemeny's constant $K$ is defined), $K(G(c)) = K(G(0, c_1, \dots, c_{n-1}))$.*
2. *Writing $b_j = c_j \in \{0, 1\}$, the degree of vertex $u$ and total volume $V$ satisfy*
   $$d_u = u b_u + \sum_{v = u + 1}^{n - 1} b_v, \qquad V = \sum_{u = 0}^{n - 1} d_u = 2 \sum_{j = 1}^{n - 1} j b_j = \operatorname{codeVolume}(c).$$

*Proof.* Part (1) is immediate because $u \neq v \implies \max(u, v) \ge 1$ (`thresholdGraph_head_invariance`, `graphK_thresholdGraph_head_invariance`). For (2), partitioning neighbors $v$ of $u$ into $v < u$ (where $\max(u, v) = u$) and $v > u$ (where $\max(u, v) = v$) gives $d_u = u b_u + \sum_{v > u} b_v$. Summing over $u$ and exchanging the order of summation in $\sum_{u < v} b_v = \sum_{v=1}^{n-1} v b_v$ yields $V = 2 \sum_{j=1}^{n-1} j b_j$ (`thresholdGraph_deg_formula`, `graphVolQ_threshold_eq_codeVolume`). $\square$

### 2.2 Explicit Rational Inversion of $F = I - P + W$ and Proof of Theorem 1.1

To make our formal proof of Conjecture 3.13 completely self-contained without importing Breen et al.'s Theorem 3.8 as an axiom, we prove Theorem 3.8 directly over $\mathbb{Q}$ using the orthogonal Haar eigenbasis of the combinatorial Laplacian $L = D - A$ of any threshold graph.

For each mode index $i \in \{1, \dots, n - 1\}$, define the integer Haar vector $h_i \in \mathbb{Q}^n$ (`haarMode`) by
$$h_i(u) := \begin{cases} 1 & \text{if } u < i, \\ -i & \text{if } u = i, \\ 0 & \text{if } u > i. \end{cases}$$
Immediately, $\sum_{u=0}^{n-1} h_i(u) = 0$, $h_i(u)^2 = h_i(u) + q_i \mathbf{1}_{u = i}$ where $q_i := \|h_i\|_2^2 = i(i + 1)$ (`haarNorm`), and for $i \neq j$ the vectors $h_i$ and $h_j$ are Euclidean-orthogonal (`haarMode_orthog`): if $i < j$, then $h_j(u) = 1$ on the entire support $\{0, \dots, i\}$ of $h_i$, so $\sum_u h_i(u) h_j(u) = \sum_u h_i(u) = 0$.

**Proposition 2.2 (Combinatorial Laplacian Eigenmodes of Threshold Graphs).**
*For every creation code $c \in \{0, 1\}^n$ and every $i \in \{1, \dots, n - 1\}$, define*
$$z_i := i b_i + \sum_{j = i}^{n - 1} b_j = d_i + b_i.$$
*Then $L h_i = z_i h_i$, i.e., $(D - A) h_i = z_i h_i$. When $c$ is valid, $z_i \ge d_i > 0$.*

*Proof (`thresholdGraph_laplacian_haarMode`).* Check $(L h_i)(u) = d_u h_i(u) - \sum_v A_{uv} h_i(v)$ in three cases:
- If $u < i$: $h_i(u) = 1$, $h_i(v) = 1$ for $v < i$, $h_i(i) = -i$ with $A_{ui} = b_i$, and $h_i(v) = 0$ for $v > i$ with $A_{uv} = b_v$. Hence
  $$d_u - \sum_{v} A_{uv} h_i(v) = \sum_{v} A_{uv}(1 - h_i(v)) = (i + 1) b_i + \sum_{v > i} b_v = i b_i + \sum_{v \ge i} b_v = z_i = z_i h_i(u).$$
- If $u = i$: $h_i(i) = -i$, and for $v < i$ we have $A_{iv} = b_i$ and $h_i(v) = 1$, while for $v > i$, $h_i(v) = 0$. Hence
  $$d_i(-i) - \sum_{v < i} b_i = -i d_i - i b_i = -(d_i + b_i) i = z_i h_i(i).$$
- If $u > i$: $h_i(u) = 0$, and for every $v \le i$ we have $A_{uv} = b_u$ (constant on the support of $h_i$). Hence $0 - b_u \sum_{v \le i} h_i(v) = 0 = z_i h_i(u)$. $\square$

Now define the degree-weighted inner product $w_i$, the stationary mean $\mu_i$, and the degree-centered Haar mode $t_i$ for $1 \le i \le n - 1$:
$$w_i := \sum_{u = 0}^{n - 1} d_u h_i(u), \qquad \mu_i := \frac{w_i}{V}, \qquad t_i(u) := h_i(u) - \mu_i.$$
By construction, $\sum_u d_u t_i(u) = w_i - V \mu_i = 0$ (`tMode_deg_sum_zero`), so $\sum_u \pi_u t_i(u) = 0$. Direct expansion of $w_i = \sum_{u < i} d_u - i d_i$ using Lemma 2.1(2) yields (`wMode_eq_double_pref_sub`)
$$w_i = 2 \sum_{u = 1}^{i - 1} u b_u - i(i - 1) b_i.$$
Form the $n \times n$ rational matrices $U$ (`fundFactorU`) and $R$ (`fundFactorR`) with entries
$$U_{u, 0} := 1, \quad U_{u, i} := t_i(u) \ (i \ge 1); \qquad R_{0, v} := \pi_v, \quad R_{i, v} := \frac{d_v t_i(v)}{q_i z_i} \ (i \ge 1),$$
and set $Z := U R$ (`thresholdFundInv`).

*Proof of Theorem 1.1.*
Let $F = I - P + W$. For column $0$ of $F U$, since $P \mathbf{1} = \mathbf{1}$ and $W \mathbf{1} = \mathbf{1}$, we have $(F U)_{u, 0} = 1$. For column $j \ge 1$, since $W t_j = (\sum_k \pi_k t_j(k))\mathbf{1} = 0$ and $(I - P)\mathbf{1} = 0$, Proposition 2.2 gives (`fundOp_mul_U`)
$$(F U)_{u, j} = ((I - P) t_j)(u) = ((I - P) h_j)(u) = \frac{(L h_j)(u)}{d_u} = \frac{z_j h_j(u)}{d_u}.$$
Now compute $R (F U)$ entrywise (`thresholdFundInv_mul_and_inv`):
- $(R(FU))_{0, 0} = \sum_u \pi_u = 1$.
- For $j \ge 1$: $(R(FU))_{0, j} = \sum_u \frac{d_u}{V} \frac{z_j h_j(u)}{d_u} = \frac{z_j}{V} \sum_u h_j(u) = 0$.
- For $i \ge 1$: $(R(FU))_{i, 0} = \frac{1}{q_i z_i} \sum_u d_u t_i(u) = 0$.
- For $i, j \ge 1$:
  $$(R(FU))_{i, j} = \frac{z_j}{q_i z_i} \sum_{u=0}^{n-1} t_i(u) h_j(u) = \frac{z_j}{q_i z_i} \left(\sum_{u} h_i(u) h_j(u) - \mu_i \sum_{u} h_j(u)\right) = \delta_{ij}.$$
Thus $(R F) U = I$. Because $R F$ and $U$ are square matrices over $\mathbb{Q}$, left-right inverse commutation gives $Z F = U (R F) = I$ and $F Z = I$, so $Z = F^{-1}$.

To obtain Theorem 3.8 of [1], use cyclicity of the trace: $\operatorname{tr}(Z) = \operatorname{tr}(U R) = \operatorname{tr}(R U)$. The $(0, 0)$ entry is $(RU)_{0, 0} = \sum_v \pi_v = 1$. For each $i \in \{1, \dots, n - 1\}$, expanding $t_i(u)^2 = h_i(u)^2 - 2 \mu_i h_i(u) + \mu_i^2$ with $h_i(u)^2 = h_i(u) + q_i \mathbf{1}_{u = i}$ gives
$$\sum_{u=0}^{n-1} d_u t_i(u)^2 = w_i + q_i d_i - 2 \mu_i w_i + \mu_i^2 V = q_i d_i + w_i - \frac{w_i^2}{V} = q_i(z_i - b_i) + \frac{w_i(V - w_i)}{V}.$$
Dividing by $q_i z_i$ and using $\frac{1}{q_i} = \frac{1}{i(i + 1)} = \frac{1}{i} - \frac{1}{i + 1}$ gives
$$(R U)_{i, i} = 1 - \frac{b_i}{z_i} + \frac{w_i(V - w_i)}{V z_i}\left(\frac{1}{i} - \frac{1}{i + 1}\right).$$
Summing over $i = 1, \dots, n - 1$ and subtracting $1$ proves (`graphK_thresholdGraph_eq_kemenyCode`)
$$K(G(c)) = \operatorname{tr}(Z) - 1 = (n - 1) + \sum_{i = 1}^{n - 1} \left[\frac{w_i(V - w_i)}{V z_i}\left(\frac{1}{i} - \frac{1}{i + 1}\right) - \frac{b_i}{z_i}\right] = \operatorname{kemenyCode}(c).$$

For the hitting-time characterization (`thresholdGraph_firstHit_recurrence_unique_and_kemeny`), note that $W P = W$, $W^2 = W$, and $W F = W$, so $W Z = W$, hence $(I - P) Z = I - W$, and $F \mathbf{1} = \mathbf{1} \implies Z \mathbf{1} = \mathbf{1}$. Setting $M_{uv} = (Z_{vv} - Z_{uv})/\pi_v$ gives $M_{vv} = 0$, and for $u \neq v$,
$$1 + \sum_{k} P_{uk} M_{kv} = 1 + \frac{Z_{vv} - (PZ)_{uv}}{\pi_v} = 1 + \frac{Z_{vv} - Z_{uv} - \pi_v}{\pi_v} = M_{uv}.$$
If $M'$ is any other vector satisfying $M'_v = 0$ and $M'_u = 1 + \sum_k P_{uk} M'_k$ ($u \neq v$), then $f_u := M'_u - M_{uv}$ satisfies $f_v = 0$ and $((I - P)f)_u = 0$ for all $u \neq v$. Since $\sum_u \pi_u ((I - P)f)_u = 0$ and $\pi_v > 0$, we get $((I - P)f)_v = 0$ as well, so $(I - P)f = 0$. Therefore $F f = W f = c_{\mathrm{const}} \mathbf{1}$, which implies $f = Z F f = c_{\mathrm{const}} Z \mathbf{1} = c_{\mathrm{const}} \mathbf{1}$; evaluating at $v$ forces $c_{\mathrm{const}} = 0$ and $f = 0$. Finally, for every $u$,
$$\sum_{v = 0}^{n - 1} \pi_v M_{uv} = \sum_{v = 0}^{n - 1} (Z_{vv} - Z_{uv}) = \operatorname{tr}(Z) - (Z\mathbf{1})_u = \operatorname{tr}(Z) - 1 = K(G(c)).$$

For graph-isomorphism invariance (`graphVolQ_iso_invariant`, `graphK_iso_invariant`), if $f : G \xrightarrow{\sim} H$ is a graph isomorphism, then $d_H(f(u)) = d_G(u)$, $V(H) = V(G)$, and the fundamental operators are conjugate by the permutation matrix of $f$: $F_H = \operatorname{reindex}_f(F_G)$. Hence $F_H^{-1} = \operatorname{reindex}_f(F_G^{-1})$ and $\operatorname{tr}(F_H^{-1}) = \operatorname{tr}(F_G^{-1})$, yielding $K(G) = K(H)$. $\square$

### 2.3 Universal Bit-Sign Separation and Exact Run-Length Evaluation

From `kemenyCode`, two auxiliary properties established in `ThresholdKemenyFourRunElimination.lean` and `KemenyTheorem38AndAllRunsElimination.lean` are immediately useful:

1. **Universal bit-sign separation (`kemeny_bit_sign_separation`):** At every $1$-bit ($b_i = 1$) of any connected threshold code, $2\sum_{u < i} u b_u \le i(i - 1)$ (`kemeny_prefix_double_bound_and_eq_iff`), so $w_i \le 0$ and the step term is strictly negative ($\le -1/z_i < 0$). At every $0$-bit ($b_i = 0$) followed by at least one $1$-bit, $0 \le w_i < V$ and the step term is nonnegative (strictly positive iff at least one earlier tail bit is $1$).
2. **Exact run-length telescoping (`kemenyLoop_replicate_false`, `kemenyLoop_replicate_true`, `kemenyCode_expandRuns`):** Across any $0$-run of length $L$, both `rem` and `pref` are constant and $\sum_{t=0}^{L-1}(\frac{1}{j+t} - \frac{1}{j+t+1}) = \frac{1}{j} - \frac{1}{j+L}$. Across any $1$-run of length $L$, both $z = j + \mathrm{rem}$ and $w = 2\cdot\mathrm{pref} - j(j - 1)$ remain invariant at every step, so the entire $1$-run collapses into a single closed expression. Consequently, `kemenyRuns` evaluates $K(G(c))$ in $O(\text{number of runs})$ exact rational operations regardless of vertex order $n$, enabling kernel-checked exact arithmetic even at $n = 10^9$.

## 3. Whole-Code Telescoping Identity (Equation 1) and Arbitrary-Suffix Affinity

Let $c \in \{0, 1\}^n$ be a valid connected threshold creation code (`ValidThresholdCode`), and let
$$1 \le p_1 < p_2 < \dots < p_R = n - 1$$
be the indices of the $1$-bits in $(c_1, \dots, c_{n-1})$ (`onePositionsFrom 1 code.tail`), where $R \ge 1$. Write
$$S := \sum_{h = 1}^{R} p_h = \frac{V}{2} > 0$$
for the **half-volume** of $G(c)$. For each $h \in \{1, \dots, R\}$, define:
- the remaining $1$-bit count $k_h := R - h + 1$ (so $k_1 = R$ and $k_R = 1$),
- the remaining index sum $s_h := \sum_{i = h}^{R} p_i$ (so $s_1 = S$ and $s_R = p_R$),
- the nondecreasing **offset** $x_h := p_h - h \ge 0$ (satisfying $0 \le x_1 \le \dots \le x_R$ and $p_h + k_h = R + 1 + x_h$), and
- the **offset excess**
  $$D_h := s_h - k_h p_h - \frac{k_h(k_h - 1)}{2} = \sum_{i = h}^{R} (x_i - x_h) \ge 0.$$
(Note: in Lean's 0-based indexing `h : Fin (R - 1)`, $k_h = R - h$ and $x_h = p_h - (h + 1)$, which gives identical values for the $R - 1$ non-final $1$-positions.)

### 3.1 The Combined Potential $\Phi$

At any position $j \in \{1, \dots, n - 1\}$ of the creation-code sum, let $k$ be the number of $1$-bits at indices $\ge j$ and $s$ the sum of those indices, so the prefix sum is $\mathrm{pref} = S - s$. Define the **combined potential** (`combinedPotential`)
$$\Phi(S, j, k, s) := \frac{2 s (S - s)}{S k j} = \frac{2 s}{k j} - \frac{2 s^2}{S k j}.$$
Notice that $\Phi$ simultaneously absorbs both the $S^0$ (linear in $s$) and $S^{-1}$ (quadratic in $s$) terms of the step functional.

**Lemma 3.1 (Exact Step Telescoping of $\Phi$).**
*Let $S, j, k, s \in \mathbb{Q}$ with nonzero denominators as needed, and write $\operatorname{step}(S, j, k, s, b)$ for the $j$-th summand of `kemenyCode` with $V = 2S$ and $\mathrm{pref} = S - s$.*
1. *(Zero-step, `combinedPotential_zero_step`) For $b = 0$:*
   $$\operatorname{step}(S, j, k, s, 0) = \Phi(S, j, k, s) - \Phi(S, j + 1, k, s).$$
2. *(Non-final one-step, `combinedPotential_one_step`) For $b = 1$ and $k \neq 1$, with $D = s - k j - k(k - 1)/2$:*
   $$\operatorname{step}(S, j, k, s, 1) - \Phi(S, j, k, s) + \Phi(S, j + 1, k - 1, s - j) = \frac{3j + k - 1}{2S} + \frac{1}{j + k}\left(\frac{2 D (S - D)}{S k (k - 1)} - 1\right).$$
3. *(Terminal one-step, `combinedPotential_last_one`) For $b = 1$, $k = 1$, and $s = j$:*
   $$\operatorname{step}(S, j, 1, j, 1) - \Phi(S, j, 1, j) = -2 + \frac{3j}{2S}.$$

*Proof.*
For (1), at $b = 0$ we have $w = 2(S - s)$, $V - w = 2s$, and $z = k$, so
$$\operatorname{step}(S, j, k, s, 0) = \frac{2(S - s) \cdot 2s}{2 S k}\left(\frac{1}{j} - \frac{1}{j + 1}\right) = \frac{2 s(S - s)}{S k j} - \frac{2 s(S - s)}{S k (j + 1)} = \Phi(S, j, k, s) - \Phi(S, j + 1, k, s).$$

For (2), set $U := 2S - w = 2s + j(j - 1)$, so $w(2S - w)/(2S) = U - U^2/(2S)$ and
$$\operatorname{step}(S, j, k, s, 1) = \left[\frac{U}{(j + k) j (j + 1)} - \frac{1}{j + k}\right] - \frac{1}{2S}\frac{U^2}{(j + k) j (j + 1)}.$$
Splitting $\Phi(S, j, k, s) = \frac{2s}{kj} - \frac{1}{2S}\frac{4s^2}{kj}$ separates the identity cleanly into its $S^0$ and $S^{-1}$ parts:
- For the $S^0$ part, clearing the common denominator $k(k - 1) j (j + 1)(j + k)$ yields the exact identity
  $$\frac{2s + j(j - 1)}{(j + k) j (j + 1)} - \frac{1}{j + k} - \frac{2s}{k j} + \frac{2(s - j)}{(k - 1)(j + 1)} = \frac{2s - k(2j + k - 1)}{k(k - 1)(j + k)} - \frac{1}{j + k} = \frac{1}{j + k}\left(\frac{2D}{k(k - 1)} - 1\right).$$
- For the $S^{-1}$ part (which is $-\frac{1}{2S}$ times the suffix-$Q$ identity `suffixPotential_one_step` of `KemenyTheorem38AndAllRunsElimination.lean`), substituting $2s = 2D + k(2j + k - 1)$ into the numerator gives
  $$\frac{(2s + j(j - 1))^2}{(j + k) j (j + 1)} - \frac{4 s^2}{k j} + \frac{4(s - j)^2}{(k - 1)(j + 1)} = -3j - k + 1 + \frac{4 D^2}{k(k - 1)(j + k)}.$$
Multiplying the second identity by $-\frac{1}{2S}$ and adding it to the first yields
$$\frac{3j + k - 1}{2S} + \frac{1}{j + k}\left(\frac{2D}{k(k - 1)} - \frac{2 D^2}{S k (k - 1)} - 1\right) = \frac{3j + k - 1}{2S} + \frac{1}{j + k}\left(\frac{2 D (S - D)}{S k (k - 1)} - 1\right).$$

For (3), at $k = 1$ and $s = j$, $U = 2j + j(j - 1) = j(j + 1)$ cancels the factor $j(j + 1)$ immediately:
$$\operatorname{step}(S, j, 1, j, 1) - \Phi(S, j, 1, j) = \frac{2S - j(j + 1)}{2S(j + 1)} - \frac{1}{j + 1} - \frac{2j(S - j)}{S j} = \left(\frac{1}{j + 1} - \frac{j}{2S}\right) - \frac{1}{j + 1} - 2 + \frac{2j}{S} = -2 + \frac{3j}{2S}. \quad \square$$

### 3.2 Equation (1), Block Telescoping, and Arbitrary-Suffix Affinity

**Theorem 3.2 (Whole-Code Telescoping Identity, Equation (1)).**
*For every valid connected threshold creation code $c \in \{0, 1\}^n$ with $1$-positions $1 \le p_1 < \dots < p_R = n - 1$ and half-volume $S = \sum_{h=1}^{R} p_h > 0$,*
$$S\bigl(K(G(c)) - (n - 1)\bigr) = -\frac{S}{2} + \frac{R(R - 1)}{4} + \sum_{h = 1}^{R - 1} \frac{1}{p_h + k_h}\left(\frac{2 D_h (S - D_h)}{k_h(k_h - 1)} - S\right). \tag{1}$$

*Proof (`whole_code_telescoping_identity`, `wholeCodeTeleSum_eq_indexed_sum`, `whole_code_telescoping_identity_in_graphK`).*
Sum Lemma 3.1 across $j = 1, \dots, n - 1$. Every intermediate value of $\Phi$ cancels between consecutive steps, and the initial boundary term vanishes identically because at $j = 1$ we have $s = S$ and hence $\Phi(S, 1, R, S) = 0$. Therefore,
$$K(G(c)) - (n - 1) = -2 + \sum_{h = 1}^{R} \frac{3 p_h}{2 S} + \sum_{h = 1}^{R - 1} \frac{k_h - 1}{2 S} + \sum_{h = 1}^{R - 1} \frac{1}{p_h + k_h}\left(\frac{2 D_h (S - D_h)}{S k_h(k_h - 1)} - 1\right).$$
Since $\sum_{h=1}^{R} p_h = S$ and $\sum_{h=1}^{R-1} (k_h - 1) = \sum_{r=1}^{R-1} r = R(R - 1)/2$, we obtain $-2 + \frac{3}{2} + \frac{R(R - 1)}{4S} = -\frac{1}{2} + \frac{R(R - 1)}{4S}$. Multiplying both sides by $S > 0$ yields Equation (1). $\square$

Writing `wholeCodeTeleSum S ps` for the sum on the right-hand side of Equation (1), two immediate structural consequences drive the entire proof of Conjecture 3.13:

**Proposition 3.3 (Consecutive-Block Telescoping and Arbitrary-Suffix Affinity).**
1. *(Consecutive-block telescoping, `wholeCodeTeleSum_range'_append`) Suppose $L$ consecutive $1$-positions $j, j + 1, \dots, j + L - 1$ are followed by a nonempty tail $P_{\mathrm{rest}}$ of $r \ge 1$ one-positions. Set $k = L + r$ and $D = (\sum P_{\mathrm{rest}}) - r(j + L) - r(r - 1)/2$. Then*
   $$\operatorname{wholeCodeTeleSum}(S, [j, \dots, j + L - 1] \mathbin{+\!+} P_{\mathrm{rest}}) = \frac{2 D (S - D)\left(\frac{1}{r} - \frac{1}{k}\right) - L S}{j + k} + \operatorname{wholeCodeTeleSum}(S, P_{\mathrm{rest}}).$$
2. *(Arbitrary-suffix affinity, `wholeCodeTeleSum_affine`, `kemenyLoop_suffix_affine_in_halfVolume`) For any fixed list of suffix $1$-positions $P_{\mathrm{tail}}$, $\operatorname{wholeCodeTeleSum}(S, P_{\mathrm{tail}}) = t_1 S + t_0$ is affine in $S$ (with zero slope when $P_{\mathrm{tail}}$ has at most one element), where*
   $$t_1 = \sum_{h} \frac{1}{p_h + k_h}\left(\frac{2 D_h}{k_h(k_h - 1)} - 1\right), \qquad t_0 = -\sum_{h} \frac{2 D_h^2}{k_h(k_h - 1)(p_h + k_h)}$$
   *depend only on $P_{\mathrm{tail}}$ and not on $S$ or on any preceding bits.*

*Proof.* For (1), across the block $p_t = j + t$ ($0 \le t < L$), the remaining count is $k_t = k - t$, so $p_t + k_t = j + k$ is constant. Moreover, the remaining sum is $s_t = \sum_{u = t}^{L - 1} (j + u) + \sum P_{\mathrm{rest}}$, and direct calculation shows $D_t = s_t - (k - t)(j + t) - (k - t)(k - t - 1)/2 = D$ is also constant across all $0 \le t < L$. Factoring out $2D(S - D)/(j + k)$ leaves $\sum_{t = 0}^{L - 1} \frac{1}{(k - t)(k - t - 1)} = \frac{1}{r} - \frac{1}{k}$, while summing $-S/(j + k)$ over $L$ terms gives $-L S/(j + k)$. Part (2) is immediate from the definition of each summand in Equation (1) because $D_h$, $k_h$, and $p_h + k_h$ depend solely on $P_{\mathrm{tail}}$ (equivalently, in `KemenyTheorem38AndAllRunsElimination.lean`, `kemenyLoop_eq_suffixLin_sub_suffixQ_div` writes the suffix loop as $B_{\mathrm{suf}} - Q_{\mathrm{suf}}/(2S)$, so multiplying by $S$ gives $B_{\mathrm{suf}} S - Q_{\mathrm{suf}}/2$). $\square$

## 4. Prefix-Shift Convexity (Equations 2 and 3), Strict 2-Run Reduction, and Proof of Conjecture 3.13

### 4.1 The Prefix-Shift Family and Exact Convexity Equations (2) and (3)

Fix integers $p \ge 1$, $b \ge 1$, $\mathrm{totalOnes} \ge 0$, and an arbitrary nonempty binary suffix $w$ (`tail`) ending in $1$. Let $m = |w|_1 \ge 1$ be the number of $1$-bits in $w$, and set $R := m + \mathrm{totalOnes}$. For every integer $k$ with $m \le k \le R$, define the **prefix-shift code** (`shiftPrefixCode p b totalOnes tail k`):
$$c(k) := 0^p\, 1^{R - k}\, 0^b\, 1^{k - m}\, w.$$
Every code $c(k)$ in this family is a valid normalized connected threshold creation code of the exact same vertex order $n = p + b + (R - m) + |w|$ and the exact same $1$-bit count $R$. Varying $k$ slides the $0^b$ block rigidly between the two flanking $1$-runs while keeping the suffix $w$ fixed at starting index $p + b + (R - m)$.

Define four $k$-independent parameters:
$$x := p - 1 \ge 0, \qquad X := p + R = R + 1 + x > 0, \qquad U := \frac{R(R + 1)}{2} + R x > 0,$$
and let $D \ge 0$ be the offset excess of the $m$ ones in $w$ starting at index $p + b + R - m$:
$$D := \left(\sum_{q \in P(w)} q\right) - m(p + b + R - m) - \frac{m(m - 1)}{2} \ge 0.$$

**Theorem 4.1 (Exact Chord-Convexity Formula, Equation (2)).**
*For every $k \in \{m, \dots, R\}$, the half-volume $S(k)$ of $c(k)$ is affine in $k$ (with positive slope $b$):*
$$S(k) = U + D + b k > 0,$$
*and there exist explicit rational constants $A$ (`shiftChordA`) and $B$ (`shiftChordB`), completely independent of $k$, such that*
$$F(k) := S(k)\bigl(K(G(c(k))) - (n - 1)\bigr) = A + B k + \left(\frac{1}{X} - \frac{1}{X + b}\right)\left(b k^2 + \frac{2 U D}{k}\right). \tag{2}$$

*Proof (`shiftPrefixCode_equation2`).*
The $1$-positions of $c(k)$ consist of three consecutive pieces:
1. $P_1 = [p, \dots, p + R - k - 1]$ of length $R - k$,
2. $P_2 = [p + R - k + b, \dots, p + R - m + b - 1]$ of length $k - m$, and
3. $P(w)$ of length $m$, with $\sum P(w) = D + m(p + b + R - m) + m(m - 1)/2$.

Summing $P_2 \mathbin{+\!+} P(w)$ gives $\sum (P_2 \mathbin{+\!+} P(w)) = D + k b + k(p + R - k) + k(k - 1)/2$, and adding $\sum P_1$ immediately yields $S(k) = R(R + 1)/2 + R(p - 1) + D + k b = U + D + k b$.

Now apply Theorem 3.2 (Equation (1)) together with two invocations of Proposition 3.3(1) and Proposition 3.3(2):
- **First block $P_1$** (length $R - k$, remaining count $k$, starting index $p$, denominator $p + R = X$): the excess of $P_2 \mathbin{+\!+} P(w)$ relative to $p + (R - k)$ is $D_1 = D + k b$, so $S(k) - D_1 = U$. Hence $P_1$ contributes
  $$\frac{1}{X}\left(2(D + k b) U\left(\frac{1}{k} - \frac{1}{R}\right) - (R - k)(U + D + k b)\right) = \frac{1}{X}\left(\text{affine in } k + b k^2 + \frac{2 U D}{k}\right).$$
- **Second block $P_2$** (length $k - m$, remaining count $m$, starting index $p + R - k + b$, denominator $(p + R - k + b) + k = X + b$): the excess of $P(w)$ relative to $p + b + R - m$ is $D_2 = D$, so $S(k) - D_2 = U + k b$. Hence $P_2$ contributes
  $$\frac{1}{X + b}\left(2 D(U + k b)\left(\frac{1}{m} - \frac{1}{k}\right) - (k - m)(U + D + k b)\right) = \frac{1}{X + b}\left(\text{affine in } k - b k^2 - \frac{2 U D}{k}\right).$$
- **Suffix $P(w)$ and leading affine terms:** by Proposition 3.3(2), $\operatorname{wholeCodeTeleSum}(S(k), P(w)) = t_1(U + D + k b) + t_0$ (affine in $k$, reducing to a constant when $m = 1$), and $-\frac{S(k)}{2} + \frac{R(R - 1)}{4}$ is also affine in $k$.

Collecting all affine terms into $A + B k$ (explicitly given by `shiftChordA` and `shiftChordB` in `KemenyConjecture313CompleteProof.lean`) leaves precisely $\left(\frac{1}{X} - \frac{1}{X + b}\right)\left(b k^2 + \frac{2 U D}{k}\right)$, proving Equation (2). $\square$

**Lemma 4.2 (Universal 3-Point Rational Chord-Gap Identity).**
*For any rational constants $A, B, C, b, E$ and nonzero $k_1, k, k_2 \in \mathbb{Q}$ with $k_2 \neq k_1$, setting $f(t) := A + B t + C(b t^2 + E / t)$,*
$$\frac{(k_2 - k) f(k_1) + (k - k_1) f(k_2)}{k_2 - k_1} - f(k) = C (k - k_1)(k_2 - k)\left(b + \frac{E}{k_1 k k_2}\right).$$

*Proof (`rational_convex_chord_gap_identity`).* The affine part $A + B t$ cancels identically. For $t^2$, direct factorization gives
$$\frac{(k_2 - k) k_1^2 + (k - k_1) k_2^2}{k_2 - k_1} - k^2 = \frac{(k_2 - k) k_1^2 + (k - k_1) k_2^2 - (k_2 - k_1) k^2}{k_2 - k_1} = (k - k_1)(k_2 - k),$$
and for $1/t$,
$$\frac{(k_2 - k)/k_1 + (k - k_1)/k_2}{k_2 - k_1} - \frac{1}{k} = \frac{(k_2 - k) k k_2 + (k - k_1) k k_1 - (k_2 - k_1) k_1 k_2}{(k_2 - k_1) k_1 k k_2} = \frac{(k - k_1)(k_2 - k)}{k_1 k k_2}. \quad \square$$

**Corollary 4.3 (Strict Chord Gap [Equation (3)] and Quasiconvexity of $K$).**
*For every triple of integers $m \le k_1 < k < k_2 \le R$,*
$$\frac{(k_2 - k) F(k_1) + (k - k_1) F(k_2)}{k_2 - k_1} - F(k) = \left(\frac{1}{X} - \frac{1}{X + b}\right)(k - k_1)(k_2 - k)\left(b + \frac{2 U D}{k_1 k k_2}\right) > 0, \tag{3}$$
*and consequently*
$$K(G(c(k))) < \max\bigl(K(G(c(k_1))),\, K(G(c(k_2)))\bigr).$$

*Proof (`shiftPrefixCode_chord_gap_and_strict_ascent`).*
Equation (3) follows immediately from Theorem 4.1 and Lemma 4.2, with strict positivity because $\frac{1}{X} - \frac{1}{X + b} = \frac{b}{X(X + b)} > 0$, $k - k_1 > 0$, $k_2 - k > 0$, $b \ge 1$, and $2 U D \ge 0$. Now let $\lambda = \frac{k_2 - k}{k_2 - k_1} \in (0, 1)$, so $1 - \lambda = \frac{k - k_1}{k_2 - k_1}$. Because $S(t) = U + D + b t$ is affine in $t$, we have $\lambda S(k_1) + (1 - \lambda) S(k_2) = S(k)$. Suppose for contradiction that $K(G(c(k_1))) \le K(G(c(k)))$ and $K(G(c(k_2))) \le K(G(c(k)))$. Since $S(k_1), S(k_2) > 0$,
$$\lambda F(k_1) + (1 - \lambda) F(k_2) \le \bigl(\lambda S(k_1) + (1 - \lambda) S(k_2)\bigr)\bigl(K(G(c(k))) - (n - 1)\bigr) = F(k),$$
contradicting Equation (3). $\square$

### 4.2 Strict 2-Run Reduction and Local 2-Bit Shift Ascent

Let $\operatorname{runCount}(c)$ denote the number of maximal constant alternating runs in $c$. Every normalized valid code $c$ starts with $0$ and ends with $1$, so $\operatorname{runCount}(c)$ is an even integer $\ge 2$: either $2$ runs ($0^p 1^q$), $4$ runs ($0^p 1^q 0^s 1^t$), or $\ge 6$ runs, in which case $c = 0^p 1^a 0^b 1^c w$ with $p, a, b, c \ge 1$ and $w$ starting with $0$ and ending with $1$ (`normalized_code_run_trichotomy`).

Applying Corollary 4.3 to $c = 0^p 1^a 0^b 1^c w = c(m + c)$ (with $\mathrm{totalOnes} = a + c$, $R = m + a + c$) yields two immediate consequences:

1. **Global strict $2$-run elimination (`six_or_more_runs_strict_two_run_elimination`):** Taking $k_1 = m < k = m + c < k_2 = R$, the two endpoints
   $$c_{\mathrm{left}} = c(m) = 0^p 1^{a + c} 0^b w, \qquad c_{\mathrm{right}} = c(R) = 0^{p + b} 1^{a + c} w$$
   both preserve $(n, R)$, remain normalized and valid, and drop the alternating run count by **exactly $2$** (in $c_{\mathrm{left}}$, $0^b$ merges with the leading $0$ of $w$; in $c_{\mathrm{right}}$, $0^b$ merges with $0^p$). By Corollary 4.3, $K(G(c)) < \max(K(G(c_{\mathrm{left}})), K(G(c_{\mathrm{right}})))$.
2. **Local $2$-bit shift ascent (`six_or_more_runs_local_two_bit_shift_ascent`):** Taking $k_1 = m + c - 1$ and $k_2 = m + c + 1$ shifts $0^b$ by one position right or left; each neighbor has exact Hamming distance $2$ from $c$, and at least one strictly increases $K$.

**Corollary 4.4 (Strong-Induction Reduction to $\le 4$ Runs Preserving $(n, R)$).**
*Every normalized valid connected creation code $c$ with $\operatorname{runCount}(c) \ge 6$ is strictly dominated in $K$ by a normalized valid connected creation code $c'$ of the same order $n$, the same $1$-bit count $R$, and $\operatorname{runCount}(c') \le 4$.*

*Proof (`six_or_more_runs_dominated_by_at_most_four_runs_same_n_R`).* Strong induction on $\operatorname{runCount}(c)$, applying global strict $2$-run elimination at each step until $\operatorname{runCount} \le 4$. $\square$

### 4.3 Elimination of Non-Pineapple $2$-Run and $4$-Run Codes and Proof of Theorem 1.2

To complete the proof of Conjecture 3.13, it remains to strictly dominate every non-pineapple normalized code with $2$ or $4$ alternating runs (`ThresholdKemenyFourRunElimination.lean` and `KemenyTheorem38AndAllRunsElimination.lean`). Using the run-telescoping formulas of Section 2.3, `ThresholdKemenyFourRunElimination.lean` derives exact closed rational expressions for every $2$-run code `twoRunCode p q` $= 0^p 1^q$ (`kemenyCode_twoRun_exact`) and every $4$-run code `fourRunCode p q s t` $= 0^p 1^q 0^s 1^t$ (`kemenyCode_fourRun_exact`):

1. **Star $S_n = 0^{n-1} 1$ ($n \ge 4$, `kemenyCode_pineapple2_sub_star_exact` in `KemenyTheorem38AndAllRunsElimination.lean`):** Direct evaluation gives $K(S_n) = n - 3/2$ (`kemenyCode_star_exact`) and
   $$K(\mathrm{PA}(n, 3)) - K(S_n) = K(G(\mathrm{pin}(n, 2))) - K(S_n) = \frac{4n - 15}{6n} > 0 \quad (n \ge 4).$$
2. **Non-star $2$-run codes $0^p 1^q$ ($p \ge 1$, $q \ge 2$):**
   - For $q = 2$ (`kemenyCode_twoRun_q2_dominated_by_star`): $K(S_{p+2}) - K(0^p 1^2) = \frac{3p}{2(p+2)(2p+1)} > 0$.
   - For $q \ge 3$ (`kemenyCode_twoRun_ge3_dominated_by_fourRun`): $K(0^p 1^q) < K(0^p 1^{q-2} 0 1)$, certified after clearing positive denominators by the shifted polynomial `twoRunCertPoly` in $(P, Q) = (p - 1, q - 3) \in \mathbb{Z}_{\ge 0}^2$, every coefficient of which is strictly positive.
3. **Non-pineapple $4$-run codes $0^p 1^q 0^s 1^t$ ($p, q, s, t \ge 1$, not $(p = 1 \land t = 1)$):**
   - **$t$-reduction (`kemenyCode_fourRun_t_reduction`):** Whenever $t \ge 2$, flipping the first bit of the terminal $1^t$ run to $0$ yields $K(0^p 1^q 0^s 1^t) < K(0^p 1^q 0^{s+1} 1^{t-1})$. In shifted variables $(P, Q, S, T) = (p-1, q-1, s-1, t-2) \ge 0$, the cleared numerator splits into six degree-slices $S^0, \dots, S^5$ (`tRedSlice0` through `tRedSlice5`), each a polynomial in $(T, P, Q)$ with exclusively positive coefficients. Inducting on $t - 1$ reduces strictly to $t = 1$.
   - **$p$-reduction at $t = 1$:** For $p \ge 2$, split at the exact threshold $M(p, q) := p q + \lfloor q(q - 1)/2 \rfloor$ (treated separately for odd $q = 2K + 1$ and even $q = 2K + 2$):
     - *Large-$s$ regime* ($s \ge M(p, q)$, `kemenyCode_fourRun_p_reduction_large_s`): flipping the rightmost initial $0$ to $1$ strictly increases $K$: $K(0^p 1^q 0^s 1) < K(0^{p-1} 1^{q+1} 0^s 1)$, certified by all-positive Horner polynomials `largeSOddPoly` and `largeSEvenPoly` in $(D, P, K) = (s - M(p, q), p - 2, K) \ge 0$.
     - *Small-$s$ regime* ($1 \le s \le M(p, q)$, `kemenyCode_fourRun_p_reduction_small_s`): sliding one initial $0$ across $1^q$ into $0^s$ strictly increases $K$: $K(0^p 1^q 0^s 1) < K(0^{p-1} 1^q 0^{s+1} 1)$. Writing $u = s - 1 \ge 0$, $v = M(p, q) - s \ge 0$, and $L = u + v = M(p, q) - 1 > 0$, the cleared degree-$4$ numerator in $u$ satisfies the exact Bernstein identity (`degree4_bernstein_identity`)
       $$L^4 \sum_{i=0}^{4} c_i u^i = B_0 v^4 + B_1 u v^3 + B_2 u^2 v^2 + B_3 u^3 v + B_4 u^4,$$
       where every Bernstein coefficient $B_0, \dots, B_4$ is an explicitly verified all-positive polynomial in $(P, K) \ge 0$ (`smallOddC0`, `smallOddB1..B4`; `smallEvenC0`, `smallEvenB1..B4`).
     - Inducting on $p - 1$ strictly reduces every $4$-run code with $p \ge 2$ or $t \ge 2$ to a proper pineapple $0 1^{r-1} 0^{n-1-r} 1$. (Note also that `KemenyTheorem38AndAllRunsElimination.lean` independently proves `leading_zero_zero_Q_cancelling_combo_pos` and `every_kemeny_maximizer_second_bit_true`, directly eliminating every leading-$00$ code of arbitrary run count via a $Q$-cancelling positive linear combination of the $(1, 0)$ and $(1, 1)$ edits at the first $01$ transition.)

*Proof of Theorem 1.2.*
Let $n \ge 4$ and let $c \in \{0, 1\}^n$ be any valid connected creation code. By Lemma 2.1(1), replacing $c_0$ with $0$ yields a normalized valid code $\tilde{c}$ with $G(c) = G(\tilde{c})$ and $K(G(c)) = K(G(\tilde{c}))$. If $\operatorname{runCount}(\tilde{c}) \ge 6$, Corollary 4.4 produces a normalized valid same-order code $c'$ with $\operatorname{runCount}(c') \le 4$ and $K(G(\tilde{c})) < K(G(c'))$. By Section 4.3 (`all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple` and `kemenyCode_pineapple2_sub_star_exact`), any normalized code with $\le 4$ runs is either a proper pineapple $\mathrm{pin}(n, r)$ ($2 \le r \le n - 2$) or strictly dominated by one. This proves Part (1) (`breen_conjecture_3_13_strict_domination_all_orders`).

Since the set of proper pineapple parameters $\{2, \dots, n - 2\}$ is finite and nonempty for $n \ge 4$, some $r^* \in \{2, \dots, n - 2\}$ maximizes $K(G(\mathrm{pin}(n, r)))$ over $\{2, \dots, n - 2\}$. By Part (1), $G(\mathrm{pin}(n, r^*))$ attains the global maximum over all valid creation codes of length $n$, and no non-pineapple code can attain it (`breen_conjecture_3_13_global_maximizer_is_pineapple`). Finally, by graph-isomorphism invariance of $K$ (Theorem 1.1(4)), both the upper bound and the classification of maximizers transport immediately to arbitrary vertex-relabeled connected threshold graphs on $n$ vertices (`breen_conjecture_3_13_relabeled_threshold_graphs`). $\square$

## 5. Exact Optimal Pineapple Selector, $\Theta(\sqrt{n})$ Asymptotics, and the $n = 21$ Tie

### 5.1 Closed Form and Exact Forward Difference on Proper Pineapples

Let $n \ge 4$, $t := n - 1 \ge 3$, and $2 \le r \le t - 1$. Evaluating `kemenyCode_fourRun_exact` on $\mathrm{pin}(n, r) = 0\, 1^{r-1}\, 0^{t-r}\, 1$ gives the compact rational closed form (`kemenyCode_pineapple_eq_pineappleK`)
$$f_t(r) := K(\mathrm{PA}(t + 1, r + 1)) = t - 3 + \frac{2}{r + 1} + \frac{t(2r + 1)}{2t + r(r - 1)}.$$
Direct rational subtraction yields the exact forward difference (`pineappleK_fwd_diff_exact`)
$$f_t(r + 1) - f_t(r) = \frac{2 r \Bigl(2(r + 3) t^2 - (r^3 + 5r^2 + 12r + 4) t - r(r^2 - 1)\Bigr)}{(r + 1)(r + 2)\bigl(2t + r(r - 1)\bigr)\bigl(2t + r(r + 1)\bigr)}.$$

**Lemma 5.1 (Exact Unimodality Brackets for $f_t(r)$).**
*For all $r \ge 1$ and $t > 0$:*
1. *(Ascent, `pineappleK_fwd_diff_pos`) If $(r + 2)^2 \le 2t$, then $f_t(r) < f_t(r + 1)$.*
2. *(Descent, `pineappleK_fwd_diff_neg`) If $2t \le (r + 1)^2$, then $f_t(r + 1) < f_t(r)$.*

*Proof.* The denominator and the factor $2r$ are strictly positive, so the sign of $f_t(r + 1) - f_t(r)$ is that of $Q(t, r) := 2(r + 3) t^2 - (r^3 + 5r^2 + 12r + 4) t - r(r^2 - 1)$.
- If $(r + 2)^2 \le 2t$, write $d := 2t - (r + 2)^2 \ge 0$. Direct expansion gives
  $$2 Q(t, r) = (2r^4 + 10r^3 + 32r^2 + 50r + 32) + (r^3 + 9r^2 + 20r + 20) d + (r + 3) d^2 > 0.$$
- If $2t \le (r + 1)^2$, write $d := (r + 1)^2 - 2t \ge 0$. Direct expansion gives
  $$Q(t, r) = -\Bigl(t\bigl((r + 3) d + (5r + 1)\bigr) + r(r - 1)(r + 1)\Bigr) < 0. \quad \square$$

*Proof of Theorem 1.3.*
Let $k = \lfloor \sqrt{2t} \rfloor$. Since $t \ge 3$, we have $2t \ge 6 \ge 4$, so $k \ge 2$, and $k^2 \le 2t < t^2$ (for $t \ge 3$), so $k < t$ and thus $k + 1 < n$. By definition of integer square root, $k^2 \le 2t < (k + 1)^2$.
- For any $2 \le r \le k - 2$, we have $(r + 2)^2 \le k^2 \le 2t$, so Lemma 5.1(1) implies $f_t(r) < f_t(r + 1)$; inducting yields $f_t(r) < f_t(k - 1)$ for all $2 \le r < k - 1$.
- For any $r \ge k$, we have $2t < (k + 1)^2 \le (r + 1)^2$, so Lemma 5.1(2) implies $f_t(r + 1) < f_t(r)$; inducting yields $f_t(r) < f_t(k)$ for all $k < r \le t - 1$.

Therefore, on $\{2, \dots, n - 2\}$, the maximum of $f_t(r)$ is attained strictly inside $\{k - 1, k\} \cap \{2, \dots, n - 2\}$. Combining this with Theorem 1.2 proves Parts (1), (2), and (3) (`breen_conjecture_3_13_exact_optimal_pineapple_selector`).

For Part (4) at $n = 21$ ($t = 20$, $2t = 40$, $k = \lfloor\sqrt{40}\rfloor = 6$), direct evaluation gives
$$f_{20}(5) = 17 + \frac{2}{6} + \frac{20 \cdot 11}{40 + 20} = 17 + \frac{1}{3} + \frac{11}{3} = 21, \qquad f_{20}(6) = 17 + \frac{2}{7} + \frac{20 \cdot 13}{40 + 30} = 17 + \frac{2}{7} + \frac{26}{7} = 21.$$
The total degree volumes are $V(\mathrm{PA}(21, 6)) = 5 \cdot 4 + 40 = 60$ ($30$ edges) and $V(\mathrm{PA}(21, 7)) = 6 \cdot 5 + 40 = 70$ ($35$ edges), so $\mathrm{PA}(21, 6) \not\cong \mathrm{PA}(21, 7)$ (`pineapple_global_maximizer_tie_at_n21`). $\square$

### 5.2 Small-Order Examples, the $n = 21$ Tie, and the Exact $n = 28$ Benchmark

Table 1 collects representative exact rational values verified in Lean 4 across `ThresholdKemenyFourRunElimination.lean`, `KemenyConjecture313CompleteProof.lean`, and `KemenyCaptureAndSingleBitConvexity.lean`. Notice that at $n = 6$ ($k = \lfloor\sqrt{10}\rfloor = 3$), $r_{\mathrm{opt}}(6) = k - 1 = 2$ strictly beats $r = k = 3$ ($19/4 > 75/16$), whereas at $n = 7$ ($k = \lfloor\sqrt{12}\rfloor = 3$), $r_{\mathrm{opt}}(7) = k = 3$ strictly beats $r = 2$ ($35/6 > 122/21$), confirming that both candidates in $\{k - 1, k\}$ are genuinely realized. At $n = 28$ ($t = 27$, $k = \lfloor\sqrt{54}\rfloor = 7$), $\mathrm{PA}(28, 8)$ ($r = 7$, clique $K_8$, $20$ pendant leaves, $48$ edges, $V = 96$) is the unique global maximizer up to isomorphism (`governance_benchmark_n28_federation_scale`), attaining $K(\mathrm{PA}(28, 8)) = 911/32$ versus $K(\mathrm{PA}(28, 7)) = 797/28$, $K(S_{28}) = 53/2$ (exact excess $63/32$), and $K(K_{28}) = 729/28$ (exact excess $545/224$).

| Order $n$ | $k = \lfloor\sqrt{2(n-1)}\rfloor$ | $r_{\mathrm{opt}}(n)$ | Optimal $\mathrm{PA}(n, q^*(n))$ | Exact $K(\mathrm{PA}(n, q^*(n)))$ | $K(S_n)$ | $K(K_n)$ | Notes |
| --: | --: | --: | :-- | --: | --: | --: | :-- |
| $4$ | $2$ | $2$ | $\mathrm{PA}(4, 3)$ (paw) | $61/24$ | $5/2$ | $9/4$ | Unique maximizer |
| $5$ | $2$ | $2$ | $\mathrm{PA}(5, 3)$ | $11/3$ | $7/2$ | $16/5$ | Unique maximizer |
| $6$ | $3$ | $2$ | $\mathrm{PA}(6, 3)$ | $19/4$ | $9/2$ | $25/6$ | $r = k - 1 = 2$ beats $r = 3$ ($75/16$) |
| $7$ | $3$ | $3$ | $\mathrm{PA}(7, 4)$ | $35/6$ | $11/2$ | $36/7$ | $r = k = 3$ beats $r = 2$ ($122/21$) |
| $8$ | $3$ | $3$ | $\mathrm{PA}(8, 4)$ | $139/20$ | $13/2$ | $49/8$ | Exhaustive $64$-code unique maximizer |
| $21$ | $6$ | $6$ (tied with $5$) | $\mathrm{PA}(21, 6)$ and $\mathrm{PA}(21, 7)$ | $21$ | $39/2$ | $400/21$ | Exact non-isomorphic tie ($30$ vs. $35$ edges) |
| $28$ | $7$ | $7$ | $\mathrm{PA}(28, 8)$ | $911/32$ | $53/2$ | $729/28$ | Unique; beats $\mathrm{PA}(28, 7)$ ($797/28$) |

At $n = 21$, we also record the non-pineapple competitor `code21_V60_alt` $= 0\, 1\, 0^2\, 1^2\, 0^{14}\, 1$ (`edge_volume_cannot_readout_capture_ceiling_at_n21`), which shares the exact order and edge volume $(n, V) = (21, 60)$ with $\mathrm{PA}(21, 6)$ while attaining strictly smaller Kemeny constant $K = 6539/315 < 21$. Together with the tie $K(\mathrm{PA}(21, 6)) = K(\mathrm{PA}(21, 7)) = 21$ at volumes $60$ and $70$, this shows that neither $(n, V)$ determines global optimality nor $(n, K)$ determines edge volume.

### 5.3 Proof of Theorem 1.4: Exact Ordering and Two-Sided $\Theta(\sqrt{n})$ Band

*Proof of Theorem 1.4.*
Evaluating `kemenyCode_twoRun_exact` at $(p, q) = (1, n - 1)$ gives $K(K_n) = (n - 1)^2/n = n - 2 + 1/n$ for $n \ge 2$, while $K(S_n) = n - 3/2$ (`kemenyCode_star_exact`). Hence $K(S_n) - K(K_n) = (n - 2)/(2n) > 0$ for all $n \ge 3$, and for $n \ge 4$ the exact star gap $K(\mathrm{PA}(n, 3)) - K(S_n) = (4n - 15)/(6n) > 0$ implies $K(K_n) < K(S_n) < K(\mathrm{PA}(n, q^*(n)))$ (`complete_quorum_star_and_pineapple_latency_ordering`).

Now fix $n \ge 4$, $t = n - 1 \ge 3$, and $k = \lfloor \sqrt{2t} \rfloor \ge 2$, so $k^2 \le 2t < (k + 1)^2$ and $K(S_n) = t - 1/2$.
- **Lower bound:** By optimality of $r_{\mathrm{opt}}(n)$, $K(\mathrm{PA}(n, q^*(n))) \ge f_t(k)$. Writing $D_k := 2t + k(k - 1) > 0$, we have $2t - k^2 + k \ge k > 0$, hence
  $$\frac{t(2k + 1)}{D_k} - \frac{2k + 1}{4} = \frac{(2k + 1)(2t - k^2 + k)}{4 D_k} > 0.$$
  Since $\frac{2}{k + 1} > 0$, it follows that
  $$K(\mathrm{PA}(n, q^*(n))) - K(S_n) \ge f_t(k) - \left(t - \frac{1}{2}\right) = -\frac{5}{2} + \frac{2}{k + 1} + \frac{t(2k + 1)}{D_k} > -\frac{5}{2} + \frac{2k + 1}{4} = \frac{k}{2} - \frac{9}{4}.$$
- **Upper bound:** Let $2 \le r \le t - 1$ be arbitrary and set $s := k + 1 \ge 3$, so $2t < s^2$. We have $\frac{2}{r + 1} \le \frac{2}{3}$. We claim that
  $$\frac{t(2r + 1)}{2t + r(r - 1)} < \frac{s + 2}{2} = \frac{k}{2} + \frac{3}{2},$$
  which after clearing denominators is equivalent to $2t(s + 1 - 2r) + (s + 2)r(r - 1) > 0$. If $s + 1 - 2r \ge 0$, this is immediate since $(s + 2)r(r - 1) > 0$. If $s + 1 - 2r < 0$, then $2t < s^2$ yields $2t(s + 1 - 2r) > s^2(s + 1 - 2r)$, and setting $u := r - s$ completes the square identically:
  $$4(s + 2)\bigl(s^2(s + 1 - 2r) + (s + 2)r(r - 1)\bigr) = \bigl(2(s + 2) u + (3s - 2)\bigr)^2 + \bigl((s - 3)(8s^2 + 23s + 65) + 191\bigr) > 0.$$
  Combining with $-\frac{5}{2} + \frac{2}{3} + \frac{k}{2} + \frac{3}{2} = \frac{k}{2} - \frac{1}{3}$ gives $f_t(r) - K(S_n) < \frac{k}{2} - \frac{1}{3}$ for every $2 \le r \le t - 1$, and in particular for $r = r_{\mathrm{opt}}(n)$ (`pineapple_capture_excess_grows_unbounded_sqrt`). Adding the exact identity $K(S_n) - K(K_n) = (n - 2)/(2n)$ immediately yields the corresponding two-sided band for the excess over $K_n$:
  $$\frac{k}{2} - \frac{9}{4} + \frac{n - 2}{2n} < K(\mathrm{PA}(n, q^*(n))) - K(K_n) < \frac{k}{2} - \frac{1}{3} + \frac{n - 2}{2n}.$$

Finally, given any $M \in \mathbb{Q}$, choosing an integer $m \ge \max(2, \lceil M + 3 \rceil)$ and $n = 2m^2 + 1$ gives $k = \lfloor \sqrt{4m^2} \rfloor = 2m$, so $K(\mathrm{PA}(n, q^*(n))) - K(S_n) > m - 9/4 > M$, and hence also $K(\mathrm{PA}(n, q^*(n))) - K(K_n) > M$. $\square$

As an immediate asymptotic corollary, the two-sided band over $S_n$ is sharp in its $\Theta(\sqrt{n})$ growth rate: $K(\mathrm{PA}(n, q^*(n))) = n + \sqrt{n/2} + O(1)$, exceeding both $K(S_n) = n - 3/2$ and $K(K_n) = n - 2 + 1/n$ by $\sqrt{n/2} + O(1) = \Theta(\sqrt{n})$.

## 6. Fixed-Parameter Sharpness and the Single-Bit Local-Maximum Frontier

### 6.1 Fixed-$(n, R)$ and Fixed-$(n, V)$ Sharpness (Proof of Theorem 1.5)

A natural question is whether Conjecture 3.13 strengthens to fixed-$R$ (fixed number of dominating creation steps) or fixed-$V$ (fixed edge count) slices. Theorem 1.5 shows the exact boundary of both strengthenings.

*Proof of Theorem 1.5.*
1. For fixed $(n, R)$, let $c$ be a normalized valid connected threshold code maximizing $K$ among all same-$(n, R)$ normalized valid codes. By Corollary 4.4, $\operatorname{runCount}(c) \le 4$. If $\operatorname{runCount}(c) = 2$, then $c = 0^{n - R} 1^R$. If $\operatorname{runCount}(c) = 4$, write $c = 0^p 1^a 0^b 1^t$ ($p, a, b, t \ge 1$). If $t \ge 2$, apply Corollary 4.3 to the prefix-shift family with $w = [1]$ ($m = 1$, $\mathrm{totalOnes} = a + t - 1$) and $k_1 = 1 < k = t < k_2 = a + t$: then $c = c(t)$ is strictly beaten by either $c(1) = 0^p 1^{a + t - 1} 0^b 1$ or $c(a + t) = 0^{p + b} 1^{a + t}$, both preserving $(n, R)$, a contradiction. Hence $t = 1$, so $c = 0^p 1^{R - 1} 0^s 1$ (`fixed_n_R_maximizer_at_most_four_runs`).

   To see that pineapples need not dominate within a fixed-$(n, R)$ fiber, consider $n = 20$ and $R = 3$ (`fixed_n_R_counterexample_n20_R3`). Exact run-length evaluation gives:
   $$K(G(01^2 0^{16} 1)) = \frac{859}{44} \approx 19.5227 < K(G(01010^{15}1)) = \frac{8983}{460} \approx 19.5283 < K(G(0^2 1^2 0^{15} 1)) = \frac{1573}{80} = 19.6625,$$
   with exact gap $K(G(01010^{15}1)) - K(G(\mathrm{pin}(20, 3))) = 7/1265$. Note that $0^2 1^2 0^{15} 1$ is the $c_{\mathrm{right}}$ chord endpoint of $01010^{15}1$ (and is a non-pineapple $4$-run code with $p = 2$).
2. For fixed $(n, V)$, take $n = 6$ and $V = 18$ (`fixed_n_V_six_run_dominance_n6_V18`). A normalized valid code $0 b_1 b_2 b_3 b_4 1$ has half-volume $S = 5 + \sum_{j=1}^{4} j b_j = 9 \iff \sum_{j=1}^{4} j b_j = 4$. Among all $16$ choices of $(b_1, b_2, b_3, b_4) \in \{0, 1\}^4$, the unique solutions are $(1, 0, 1, 0)$ (the $6$-run code `code6_6run` $= 010101$, $K = 821/180 \approx 4.5611$) and $(0, 0, 0, 1)$ (the $2$-run code `code6_2run` $= 0^4 1^2$, $K = 79/18 \approx 4.3889$). Thus the unique fixed-$(6, 18)$ maximizer has $6$ alternating runs. $\square$

### 6.2 Refutations of Local Multi-Bit and Single-Bit Boundary Heuristics

Why was a whole-code telescoping identity (Equation (1)) paired with the nonlocal $0^b$-shift family (Equations (2)-(3)) needed to prove Conjecture 3.13? Earlier attempts to prove Conjecture 3.13 by localized greedy rules fail systematically on explicit kernel-verified witnesses:

- **Rightmost-interior-zero flip-or-slide (`ThresholdKemenyFourRunElimination.lean`):** On the $34$-vertex $6$-run code `sixRunCounterexample34` $= 0 1^{20} 0^{10} 1 0 1$ ($K = 13650173/415932 \approx 32.8183$), the rightmost interior zero sits at index $30$, yet both flipping it to $1$ ($K = 655621/20064 \approx 32.6765$) and sliding it before the hub ($K = 2197945/66976 \approx 32.8169$) strictly decrease $K$ (`kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample`).
- **All interior `01`-window $2$-bit edits (`KemenyTheorem38AndAllRunsElimination.lean`):** At $n = 329$, $341$, and $48{,}061$ (first interior window), all three $2$-bit edits (`10`, `11`, `00`) at an interior `01` transition strictly decrease $K$. More strongly, on the $6$-run witness `code48363` $= 0 1^{1384} 0^{399} 1^{382} 0^{46196} 1$, index $1783$ is its **unique** interior `01` window (`code48363_unique_interior_01_window`), and all three $2$-bit edits (`10`, `11`, `00`) at index $1783$ strictly decrease $K$ (whereas flipping the rightmost bit of $1^{382}$ to $0$ strictly increases $K$, and $\mathrm{pin}(48363, 310)$ beats `code48363` by exact gap $1085018440933369345685559 / 9669680781988930369667$, `local_two_bit_interior_window_refutations_and_open_six_run_frontier`).
- **Four boundary single-bit moves $M_1, \dots, M_4$ (`KemenyConjecture313CompleteProof.lean` and `KemenyCaptureAndSingleBitConvexity.lean`):** Consider the four natural single-bit flips at the outermost run boundaries of a normalized code $0 1^a 0^b \cdots 1^t$:
  - $M_1$: insert $1$ at the first $0$ after the initial $1$-run (bit $a + 1$);
  - $M_2$: delete the last $1$ of the initial $1$-run (bit $a$);
  - $M_3$: delete the last $1$ of the penultimate $1$-run;
  - $M_4$: delete the first $1$ of the terminal $1$-run (when $t \ge 2$).

  All admissible moves among $M_1, \dots, M_4$ strictly decrease $K$ on three kernel-verified $10$-run witnesses (`single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine` in `KemenyConjecture313CompleteProof.lean`, `ten_to_nine_bit_19103203_improves` in `KemenyCaptureAndSingleBitConvexity.lean`). The table below separates what is formally certified by the Lean 4 kernel from supplementary external Python computations (non-Lean, detailed in Section 6.4):

| Order $n$ | Run lengths $(L_0, L_1, \dots, L_9)$ starting with `0` | Failing $M_1, \dots, M_4$ bits (Lean 4) | Improving flip (Lean 4) | Full single-bit census (External Python, non-Lean) |
| --: | :-- | :-- | :-- | :-- |
| $390$ | $(1, 2, 24, 99, 105, 2, 154, 1, 1, 1)$ ($t = 1$) | $M_1: 3$, $M_2: 2$, $M_3: 387$ | *(not formalized in Lean)* | $101$ improving vs. $287$ decreasing; best flip at bit $232$ (gain $\frac{127990005928477061401}{551862543499742030920}$) |
| $604$ | $(1, 2, 58, 179, 122, 3, 235, 1, 1, 2)$ ($t = 2$) | $M_1: 3$, $M_2: 2$, $M_3: 600$, $M_4: 602$ | Bit $364$, exact gain $\frac{11912961211824015074837857}{139512423707701415195056848}$ (`KemenyConjecture313CompleteProof.lean`) | $182$ improving vs. $420$ decreasing; bit $364$ is best |
| $10^9$ | $(1, 5332471, 13770731, 24590545, 19623765, 51012, 445851004, 3553, 490776916, 2)$ | $M_1: 5332472$, $M_2: 5332471$, $M_3: 509223081$, $M_4: 999999998$ | Bit $19{,}103{,}203$ (first bit of 2nd $1$-run, `KemenyCaptureAndSingleBitConvexity.lean`) | $42{,}907{,}340$ improving ($5$ intervals) vs. $957{,}092{,}658$ decreasing |

### 6.3 Exact Run-Interior Single-Bit Theory (Proof of Theorem 1.6)

To analyze arbitrary single-bit flips inside arbitrarily long runs without per-bit scanning, we establish a shared prefix-affinity lemma (`wholeCodeTeleSum_prefix_affine_in_shift` in `KemenyCaptureAndSingleBitConvexity.lean`) and apply Equation (1) to both $1$-deletions and $0$-insertions.

**Lemma 6.1 (Prefix Affinity Under Tail Sum Shifts).**
*Suppose the list of $1$-positions splits as $P = P_{\mathrm{pre}} \mathbin{+\!+} P_{\mathrm{tail}}$ where $|P_{\mathrm{tail}}| = K \ge 1$ is fixed, $\sum P_{\mathrm{tail}} = s_0 + t$, and the total half-volume is $S = S_0 + t$. Then the contribution of $P_{\mathrm{pre}}$ to $\operatorname{wholeCodeTeleSum}(S_0 + t, P_{\mathrm{pre}} \mathbin{+\!+} P_{\mathrm{tail}})$ is affine in $t$ (with zero slope when $P_{\mathrm{pre}}$ is empty):*
$$\operatorname{wholeCodeTeleSum}(S_0 + t, P_{\mathrm{pre}} \mathbin{+\!+} P_{\mathrm{tail}}) = \alpha_{\mathrm{pre}} t + \beta_{\mathrm{pre}} + \operatorname{wholeCodeTeleSum}(S_0 + t, P_{\mathrm{tail}}),$$
*where $\alpha_{\mathrm{pre}} = \operatorname{telePrefixSlope}(K, s_0, S_0, P_{\mathrm{pre}})$ and $\beta_{\mathrm{pre}} = \operatorname{telePrefixConst}(K, s_0, S_0, P_{\mathrm{pre}})$ are independent of $t$.*

*Proof.* For each position $x \in P_{\mathrm{pre}}$, its remaining count $k$ and denominator $x + k$ depend only on $|P_{\mathrm{tail}}| = K$, while its offset excess is $D = c_D + t$ (affine in $t$) and the complementary factor is $S - D = (S_0 + t) - (c_D + t) = S_0 - c_D$ (**constant** in $t$). Hence $2 D(S - D)/(k(k - 1)) - S$ is affine in $t$ for every $x \in P_{\mathrm{pre}}$. $\square$

*Proof of Theorem 1.6(1) (Exact $1$-Deletion Strict Convexity, `one_deletion_run_interior_strict_convexity`).*
Consider a code $c = 0 \mathbin{::} (\mathrm{pref} \mathbin{+\!+} 1^L \mathbin{+\!+} \mathrm{suf})$ with $L \ge 1$, where either $\mathrm{suf}$ ends in $1$ or ($\mathrm{suf} = []$ and $L \ge 2$). Set $p := |\mathrm{pref}| + 1$, $r := |\mathrm{suf}|_1$, and $k := L + r \ge 2$. Let $P$ be the sum of $1$-positions in $\mathrm{pref}$, $s$ the sum of $1$-positions in $1^L \mathbin{+\!+} \mathrm{suf}$, $S := P + s$, and define the $j$-independent nonnegative/positive quantities
$$D := s - k p - \frac{k(k - 1)}{2} \ge 0, \qquad U := P + (k - 1) p + \frac{(k - 1)(k - 2)}{2} > 0.$$
Delete an admissible $1$-bit at position $j = p + a$ ($0 \le a < L$, and $a < L - 1$ if $\mathrm{suf} = []$), leaving $b := L - 1 - a$ ones to the right of $j$ in the run. Set $m := b + r = p + k - 1 - j \ge 1$. Then:
- The new half-volume is $S - j = U + D + m > 0$, while the surviving tail $P_{\mathrm{tail}} = [p, \dots, p + a - 1] \mathbin{+\!+} [j + 1, \dots, p + L - 1] \mathbin{+\!+} P_{\mathrm{suf}}$ has fixed length $k - 1$ and sum $s - j = s_0 + m$ with $s_0 = s - (p + k - 1)$. By Lemma 6.1, the prefix $P_{\mathrm{pre}}$ contributes an affine function of $m$.
- The surviving left run segment $[p, \dots, p + a - 1]$ (length $a$, remaining count $m$, denominator $p + k - 1$, excess $D_1 = D + m$, complement $(S - j) - D_1 = U$) contributes via Proposition 3.3(1):
  $$\frac{2(D + m) U\left(\frac{1}{m} - \frac{1}{k - 1}\right) - a(U + D + m)}{p + k - 1} = \text{affine in } m + \frac{1}{p + k - 1}\left(m^2 + \frac{2 D U}{m}\right).$$
- The surviving right run segment $[j + 1, \dots, p + L - 1]$ (denominator $(j + 1) + m = p + k$): if $r \ge 1$, Proposition 3.3(1) with excess $D$ and complement $U + m$ plus Proposition 3.3(2) for $P_{\mathrm{suf}}$ yields $\text{affine in } m - \frac{1}{p + k}\left(m^2 + \frac{2 D U}{m}\right)$; if $r = 0$, then $D = 0$ and `wholeCodeTeleSum_range'_only` gives $-\frac{(m - 1)(U + m)}{p + k} = \text{affine in } m - \frac{1}{p + k} m^2$, which matches the exact same formula.

Subtracting $(S - j)(K(G(c)) - (n - 1))$ (affine in $m$) yields
$$(S - j)\Delta_j = A + B m + \left(\frac{1}{p + k - 1} - \frac{1}{p + k}\right)\left(m^2 + \frac{2 D U}{m}\right),$$
the exact $b = 1$ analogue of Equation (2). Applying Lemma 4.2 (`rational_convex_chord_gap_identity`) to any three admissible positions $a_1 < a < a_2$ (which reverse order to $m_2 < m < m_1$) yields a strictly positive chord gap, so $\Delta_{p+a} \ge 0$ forces $\max(\Delta_{p+a_1}, \Delta_{p+a_2}) > 0$. Taking $a_1 = 0$ and $a_2 = L - 1$ (or $L - 2$ when $\mathrm{suf} = []$) shows that if any deletion strictly between the two admissible run endpoints satisfies $\Delta_{p+a} \ge 0$, or if any admissible deletion in the run satisfies $\Delta_{p+a} > 0$, then at least one admissible endpoint of the run satisfies $\Delta > 0$. $\square$

*Proof of Theorem 1.6(2) (Exact $0$-Insertion Quadratic Sign Test, `discrete_quadratic_max_at_four_points`, `zero_insertion_quadratic_test`).*
Consider $c = 0 \mathbin{::} (\mathrm{pref} \mathbin{+\!+} 0^L \mathbin{+\!+} \mathrm{suf})$ with $L \ge 1$ and $\mathrm{suf}$ ending in $1$. Set $p := |\mathrm{pref}| + 1$, $r := |\mathrm{suf}|_1 \ge 1$, and $k := r + 1 \ge 2$. Inserting a $1$ at $j = p + a$ ($0 \le a < L$) transforms the $1$-positions from $P_{\mathrm{pre}} \mathbin{+\!+} P_{\mathrm{suf}}$ to $P_{\mathrm{pre}} \mathbin{+\!+} (j \mathbin{::} P_{\mathrm{suf}})$, shifting both the tail sum and the total half-volume by $+j$ while keeping $|j \mathbin{::} P_{\mathrm{suf}}| = r + 1$ fixed. By Lemma 6.1 and Proposition 3.3(2), the prefix and suffix contributions to $(S + j)\Delta_j$ are affine in $j$: $u_1 j + u_0$. The sole new term at position $j$ has denominator $j + k$, excess $D_{\mathrm{new}} = d_0 - r j$ (where $d_0 = (\sum P_{\mathrm{suf}}) - k(k - 1)/2$), and complement $(S + j) - D_{\mathrm{new}} = (S - d_0) + k j$, so its numerator $\frac{2 D_{\mathrm{new}}((S + j) - D_{\mathrm{new}})}{k(k - 1)} - (S + j)$ is a quadratic polynomial $q_2 j^2 + q_1 j + q_0$ in $j$. Multiplying by $(j + k) > 0$ gives
$$(j + k)(S + j)\Delta_j = (j + k)(u_1 j + u_0) + (q_2 j^2 + q_1 j + q_0) = c_2 j^2 + c_1 j + c_0.$$
Since $(j + k)(S + j) > 0$, $\Delta_j > 0 \iff P(j) := c_2 j^2 + c_1 j + c_0 > 0$. On an integer interval $[a, b]$ ($0 \le a \le b$):
- If $c_2 \ge 0$, $P$ is convex or affine and attains its maximum on $[a, b]$ at an endpoint $u \in \{a, b\}$.
- If $c_2 < 0$, write $v := -c_1/(2c_2)$ so $P(y) - P(x) = (-c_2)(y - x)(2v - x - y)$. Thus $P$ is nondecreasing for integers $\le \lfloor v \rfloor$ and nonincreasing for integers $\ge \lfloor v \rfloor + 1$, so its maximum on $[a, b]$ is attained in
  $$\operatorname{quadTestPoints}(c_2, c_1, a, b) := \bigl\{a,\ b,\ \max(a, \min(b, \lfloor v \rfloor)),\ \max(a, \min(b, \lfloor v \rfloor + 1))\bigr\},$$
  a subset of $[a, b]$ of cardinality at most $4$ (implemented in Lean via `Int.toNat` before clamping to $[a, b]$, which agrees identically since $a \ge 0$; using clamped $\lfloor v \rfloor$ and $\lfloor v \rfloor + 1$ avoids any special case when $v$ is an integer). $\square$

*Proof of Theorem 1.6(3) (All-$d$ Six-Run Family and Unrestricted Asymptotic Ascent).*
For $c(d) = 01010^d 1$ ($d \ge 1$), exact run-length evaluation (`kemenyCode_expandRuns`) gives (`six_run_0101_0d_1_single_bit_ascent_all_d`)
$$K(G(c(d))) = d + 4 + \frac{23d - 102}{20(d + 8)}, \quad K(G(c^{(2)}(d))) = d + 4 + \frac{19d - 80}{10(d + 10)}, \quad K(G(c^{(3)}(d))) = d + 4 + \frac{d - 10}{6(d + 5)},$$
so
$$\Delta_2(d) = \frac{15d^2 + 16d - 260}{20(d + 8)(d + 10)}, \qquad \Delta_3(d) = \frac{730 - 59d^2 - 59d}{60(d + 5)(d + 8)}.$$
Direct checking shows $730 - 59d^2 - 59d > 0$ for $1 \le d \le 3$ and $15d^2 + 16d - 260 > 0$ for $d \ge 4$.

For the unrestricted asymptotic family $c(d) = 0^p 1^a 0\, w\, 0^d 1^t$ ($p, a, t \ge 1$, $u = |w|_1 + t \ge 1$, $R = a + u \ge 2$, $j = p + a$), as $d$ varies the terminal block $[q_0 + d, \dots, q_0 + d + t - 1]$ shifts its sum by $+t d$, making $S(d) = S_0 + t d$ and $S^{(j)}(d) = S_0 + j + t d$. Applying Equation (1), Proposition 3.3(1) on the initial block $1^a$ (and $1^{a+1}$), and Lemma 6.1 on $P(w)$ cancels the terminal term $-\frac{t - 1}{q_0 + d + t}$ identically between $c^{(j)}(d)$ and $c(d)$, leaving (`asymptotic_first_gap_insertion_positive`)
$$\Delta_j(d) = L_{\mathrm{gap}} + \frac{c_{\mathrm{new}}}{S_0 + j + t d} - \frac{c_{\mathrm{old}}}{S_0 + t d}.$$
Here $L_{\mathrm{gap}} = (L_{\mathrm{init}}^{\mathrm{new}} - L_{\mathrm{init}}^{\mathrm{old}}) + (m_{\mathrm{slope}}^{\mathrm{new}} - m_{\mathrm{slope}}^{\mathrm{old}})$. By monotonicity of `telePrefixSlope` in $S_0$ (`telePrefixSlope_mono_S0`), $m_{\mathrm{slope}}^{\mathrm{new}} - m_{\mathrm{slope}}^{\mathrm{old}} \ge 0$ (every intermediate $1$-bit in $w$ contributes a nonnegative limiting gain), while for $x = p - 1 \ge 0$ and $X = R + 1 + x \ge R + 1$, exact algebra gives
$$L_{\mathrm{init}}^{\mathrm{new}} - L_{\mathrm{init}}^{\mathrm{old}} = \frac{1 + \frac{x(x + 1)}{X(X + 1)}}{u} - \frac{u + 1}{X(X + 1)} \ge \frac{1}{u} - \frac{u + 1}{(R + 1)(R + 2)} = \frac{(R + 1)(R + 2) - u(u + 1)}{u(R + 1)(R + 2)} > 0$$
since $1 \le u < R$. Hence $L_{\mathrm{gap}} > 0$, and for all $d > (|c_{\mathrm{new}}| + |c_{\mathrm{old}}|)/(t L_{\mathrm{gap}})$ we have $\Delta_j(d) > 0$. $\square$

### 6.4 Open Problem, the Order-$5$ `00101` Obstruction, and External Computational Evidence

Although Theorem 1.2 completely resolves Conjecture 3.13 (and Theorem 1.3 identifies the exact optimal pineapple for every $n \ge 4$), the single-bit hill-climbing landscape on threshold creation codes remains an intriguing open problem once the $c_1 = 1$ prefix condition is imposed.

**Open Problem 6.1 (Single-Bit Local Maxima on $01$-Prefixed Connected Threshold Creation Codes).**
*Does there exist an order $n \ge 4$ and a **$01$-prefixed** ($c_0 = 0$, $c_1 = 1$, $c_{n-1} = 1$) non-pineapple connected threshold creation code $c \in \{0, 1\}^n$ that is a local maximum (strict or weak) of $K(G(c))$ under all admissible interior single-bit flips $c \mapsto c^{(j)}$ ($1 \le j \le n - 2$, including flipping bit $1$)?*

*(Note: Restricting to interior indices $1 \le j \le n - 2$ is necessary because flipping $j = 0$ always ties by Lemma 2.1(1) and flipping $j = n - 1$ disconnects $G(c)$. By `every_kemeny_maximizer_second_bit_true` in `KemenyTheorem38AndAllRunsElimination.lean`, every global maximizer of order $n \ge 4$ is already $01$-prefixed.)*

*(Subsequent resolution in the companion sub-package: the promoted 95-module sub-package [`KemenyAscent/KSearch/Kemeny.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean) resolves Open Problem 6.1 in the negative unconditionally for all orders $n \ge 4$, proving `all_orders_strict_ascent`, `all_orders_terminal_iff_global`, and `every_maximal_greedy_path_is_global`.)*

**Remark 6.2 (Necessity of the $c_1 = 1$ Hypothesis: Order-$5$ Strict Single-Bit Local Maximum `00101`).**
The $c_1 = 1$ hypothesis in Open Problem 6.1 cannot be dropped in favor of bare normalization ($c_0 = 0$, $c_{n-1} = 1$). Across $4 \le n \le 25$, there are $\sum_{n=4}^{25} 2^{n-2} = 16{,}777{,}212$ bare normalized connected creation codes, and already at order $n = 5$ the non-pineapple $4$-run code `fourRunCode 2 1 1 1` $= 00101$ is a **strict** interior single-bit local maximum:
$$K(G(00101)) = \frac{85}{24} \approx 3.5417,$$
whereas all three interior single-bit neighbors have strictly smaller Kemeny's constant:
- flipping bit $1$ gives $01101 = \mathrm{pin}(5, 3)$, with $K = 7/2 = 84/24$;
- flipping bit $2$ gives $00001 = \mathrm{pin}(5, 1) = S_5$, with $K = 7/2 = 84/24$;
- flipping bit $3$ gives $00111 = 0^2 1^3$, with $K = 49/15 \approx 3.2667$ (by `kemenyCode_twoRun_exact` at $(p, q) = (2, 3)$, strictly below `00101` by `kemenyCode_twoRun_ge3_dominated_by_fourRun`).

The global maximizer at $n = 5$ is the proper pineapple $\mathrm{pin}(5, 2) = 01001$ ($K = 11/3 = 88/24$), which lies at Hamming distance $2$ from `00101` (all four values $85/24$, $7/2$, $7/2$, and $11/3$ are kernel-verified in `kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample` in `ThresholdKemenyFourRunElimination.lean`). This concrete obstruction demonstrates why global leading-$00$ elimination (`KemenyTheorem38AndAllRunsElimination.lean`, via a $2$-bit slide/flip combination) is genuinely required even before posing single-bit ascent on $01$-prefixed codes.

**External Computational Evidence (Non-Lean Python Computations).**
Separately from the Lean 4 kernel-verified theorems above, exact arbitrary-precision integer Python computations based on Equation (1) and the four-point run test of Theorem 1.6(1)-(2) yield the following non-Lean observations:

1. **Exhaustive census of $01$-prefixed codes through order $n = 25$ (non-Lean Python):** Restricting to the $8{,}388{,}606 = \sum_{n=4}^{25} 2^{n-3}$ **$01$-prefixed** connected codes ($c_0 = 0$, $c_1 = 1$, $c_{n-1} = 1$) of orders $4 \le n \le 25$ (out of the $16{,}777{,}212$ bare normalized codes), every code was checked exhaustively over all interior single-bit flips $1 \le j \le n - 2$ (allowing flips of bit $1$ into $00$-starting codes as well). Zero non-pineapple single-bit local maxima (strict or weak) occur: every weak local maximum is a proper pineapple, unique at each order except the two tied pineapples at $n = 21$. Thus any $01$-prefixed non-pineapple single-bit local maximizer requires **order $n \ge 26$**.
2. **Exploratory unbounded final-gap sweeps (non-Lean Python observations, not kernel-certified theorems):** Exploratory exact integer quadratic root-isolation sweeps in the final zero-run length $d \ge 1$ (for fixed prefixes with singleton initial `0` and terminal `1`) observed no single-bit local maximizer across $2{,}097{,}152$ six-run patterns (each intervening run length $\le 128$, $24{,}017{,}736$ integer test points), $7{,}776$ eight-run patterns ($\le 6$), $16{,}384$ ten-run patterns ($\le 4$), and $19{,}683$ twelve-run patterns ($\le 3$) for all $d \ge 1$.
3. **Complete external single-bit census of the three $M_1, \dots, M_4$ counterexamples (non-Lean Python):** Complementing the Lean-certified boundary losses and improving witnesses in Theorem 1.6(4), exact external Python computations over every interior flip give:
   - $n = 390$: $101$ strictly improving flips ($27 \dots 125$, $231 \dots 232$) and $287$ strictly decreasing flips; best flip at bit $232$ with exact gain $127990005928477061401 / 551862543499742030920$ (non-Lean).
   - $n = 604$: $182$ strictly improving flips ($61 \dots 239$, $362 \dots 364$) and $420$ strictly decreasing flips; best-flip ranking identifies bit $364$ (whose exact positive gain is independently Lean-kernel-certified in `KemenyConjecture313CompleteProof.lean`).
   - $n = 10^9$: exact rational root isolation across all runs partitions the $999{,}999{,}998$ interior flips into $42{,}907{,}340$ strictly improving flips spanning five intervals ($19{,}103{,}203 \dots 43{,}693{,}747$, $63{,}317{,}513 \dots 63{,}368{,}524$, $497{,}241{,}892 \dots 509{,}219{,}528$, $509{,}223{,}082 \dots 509{,}299{,}187$, and $993{,}787{,}958 \dots 999{,}999{,}997$) versus $957{,}092{,}658$ strictly decreasing flips (non-Lean; the single improving witness at bit $19{,}103{,}203$ is independently Lean-kernel-certified by `ten_to_nine_bit_19103203_improves` in `KemenyCaptureAndSingleBitConvexity.lean`).

## 7. Formal Verification Architecture, Lean 4 Crosswalk, and Reproducibility

### 7.1 Verification Standards and Axiom Hygiene

All mathematical theorems stated in Theorems 1.1 through 1.6 are machine-checked in Lean 4 (`leanprover/lean4:v4.36.0`) [7] against Mathlib `v4.36.0` [8] across four layered modules under [`formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/):

1. [`ThresholdKemenyFourRunElimination.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean) ($2{,}534$ lines): creation-code functional `kemenyCode`, general run telescoping, universal bit-sign separation, exact $2$-run and $4$-run closed forms, all-orders $2$-run and $4$-run elimination via positive Horner and degree-$4$ Bernstein certificates, order-$4$ fundamental matrix cross-checks, exhaustive $64$-code order-$8$ uniqueness of $\mathrm{pin}(8, 3)$, and the $n = 34$ six-run counterexample.
2. [`KemenyTheorem38AndAllRunsElimination.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean) ($3{,}149$ lines): graph-level random walk `graphK`, all-orders algebraic proof of Breen et al. Theorem 3.8 via $Z = U R$, hitting-time recurrence and uniqueness, exact star gap $(4n - 15)/(6n)$, all-runs leading-$00$ elimination, suffix-$Q$ potential and attained supremum, run-length kernel evaluator `kemenyCode_expandRuns`, and the $n = 329, 341, 48{,}061, 48{,}363$ local $2$-bit refutations.
3. [`KemenyConjecture313CompleteProof.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean) ($3{,}530$ lines): head-bit invariance, combined potential $\Phi$, whole-code telescoping identity Equation (1), prefix-shift convexity Equations (2) and (3), strict $2$-run elimination, local $2$-bit shift ascent, complete all-orders proof of Conjecture 3.13, graph-isomorphism invariance, clique/pendant structural characterization of `thresholdGraph (pineappleCode n r)`, exact optimal pineapple selector `optimalPineappleR`, exact $n = 21$ tie, fixed-$(n, R)$ and fixed-$(n, V)$ sharpness, and $M_1, \dots, M_4$ refutations at $n = 390, 604, 10^9$.
4. [`KemenyCaptureAndSingleBitConvexity.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean) ($3{,}418$ lines): closed-form ordering $K(K_n) < K(S_n) < K(\mathrm{PA}(n, q^*(n)))$, uniform two-sided $\Theta(\sqrt{n})$ excess band, exact $n = 21$ volume-vs-Kemeny separation, exact $n = 28$ benchmark, shared prefix-affinity lemma, $1$-deletion run-interior strict convexity, $0$-insertion degree-$\le 2$ four-point test, all-$d$ six-run ascent on $01010^d 1$, unrestricted asymptotic first-gap ascent, and the kernel-checked $n = 10^9$ improving flip at bit $19{,}103{,}203$.

In addition, the promoted 95-module sub-package [`KemenyAscent/KSearch/Kemeny.lean`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean) resolves Open Problem 6.1 unconditionally for all orders $n \ge 4$ (`all_orders_strict_ascent`, `all_orders_terminal_iff_global`, `every_maximal_greedy_path_is_global`).

Every module ends with an automated kernel audit (`#ddf_audit_frontier_module`) verifying:
- **Zero `sorry` placeholders** across all public and private declarations.
- **Zero `native_decide` calls** (all finite checks use kernel reduction `decide +kernel`, `norm_num`, or algebraic `field_simp; ring`).
- **Zero custom axioms**: every theorem depends solely on Lean 4's standard axioms `{propext, Classical.choice, Quot.sound}`.

### 7.2 Theorem Crosswalk Table

| Paper Result | Lean 4 Declaration | Module & Line |
| :-- | :-- | :-- |
| Creation-code functional `kemenyCode` | [`kemenyCode`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L121) | `ThresholdKemenyFourRunElimination.lean` L121 |
| General $0$-run and $1$-run telescoping | [`kemenyLoop_replicate_false`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L155), [`kemenyLoop_replicate_true`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L191) | `ThresholdKemenyFourRunElimination.lean` L155, L191 |
| Universal bit-sign separation | [`kemeny_bit_sign_separation`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L373) | `ThresholdKemenyFourRunElimination.lean` L373 |
| Exact $2$-run, star, and $4$-run closed forms | [`kemenyCode_twoRun_exact`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L553), [`kemenyCode_star_exact`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L606), [`kemenyCode_fourRun_exact`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L621) | `ThresholdKemenyFourRunElimination.lean` L553, L606, L621 |
| All-orders $2$-run and $4$-run elimination | [`all_two_run_and_four_run_threshold_graphs_dominated_by_pineapple`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L1488) | `ThresholdKemenyFourRunElimination.lean` L1488 |
| Order-$8$ arXiv v1 discrepancy & $64$-code uniqueness | [`kemeny_concrete_witnesses_n5_n42_and_sixRun_counterexample`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L1761), [`kemeny_order8_unique_maximizer_pineapple3`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/ThresholdKemenyFourRunElimination.lean#L2427) | `ThresholdKemenyFourRunElimination.lean` L1761, L2427 |
| Connectivity & positive degrees of `thresholdGraph` | [`thresholdGraph_connected_and_pos_deg`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L229) | `KemenyTheorem38AndAllRunsElimination.lean` L229 |
| Haar Laplacian eigenmodes & $Z = U R$ inversion | [`thresholdGraph_laplacian_haarMode`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L412), [`thresholdFundInv_mul_and_inv`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L584) | `KemenyTheorem38AndAllRunsElimination.lean` L412, L584 |
| Theorem 1.1: Breen et al. Theorem 3.8 | [`graphK_thresholdGraph_eq_kemenyCode`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L906) | `KemenyTheorem38AndAllRunsElimination.lean` L906 |
| Theorem 1.1: Hitting-time recurrence & uniqueness | [`thresholdGraph_firstHit_recurrence_unique_and_kemeny`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L1039) | `KemenyTheorem38AndAllRunsElimination.lean` L1039 |
| Exact star gap $(4n - 15)/(6n) > 0$ ($n \ge 4$) | [`kemenyCode_pineapple2_sub_star_exact`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L1691) | `KemenyTheorem38AndAllRunsElimination.lean` L1691 |
| All-runs leading-$00$ elimination | [`leading_zero_zero_Q_cancelling_combo_pos`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L1596), [`every_kemeny_maximizer_second_bit_true`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L1883) | `KemenyTheorem38AndAllRunsElimination.lean` L1596, L1883 |
| Exact run-length evaluator & $n = 48{,}363$ witness | [`kemenyCode_expandRuns`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L2465), [`local_two_bit_interior_window_refutations_and_open_six_run_frontier`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyTheorem38AndAllRunsElimination.lean#L2684) | `KemenyTheorem38AndAllRunsElimination.lean` L2465, L2684 |
| Head-bit invariance of `thresholdGraph` and `graphK` | [`thresholdGraph_head_invariance`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L143), [`graphK_thresholdGraph_head_invariance`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L171) | `KemenyConjecture313CompleteProof.lean` L143, L171 |
| Combined potential $\Phi$ & step identities | [`combinedPotential`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L192), [`combinedPotential_zero_step`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L198), [`combinedPotential_one_step`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L211), [`combinedPotential_last_one`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L226) | `KemenyConjecture313CompleteProof.lean` L192-L226 |
| Equation (1): Whole-code telescoping in `graphK` | [`whole_code_telescoping_identity`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L553), [`whole_code_telescoping_identity_in_graphK`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L747) | `KemenyConjecture313CompleteProof.lean` L553, L747 |
| Consecutive-block telescoping & suffix affinity | [`wholeCodeTeleSum_affine`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L275), [`kemenyLoop_suffix_affine_in_halfVolume`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L771), [`wholeCodeTeleSum_range'_append`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L795) | `KemenyConjecture313CompleteProof.lean` L275, L771, L795 |
| Equations (2) and (3): Prefix-shift convexity & chord gap | [`shiftPrefixCode_equation2`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L957), [`rational_convex_chord_gap_identity`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1106), [`shiftPrefixCode_chord_gap_and_strict_ascent`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1119) | `KemenyConjecture313CompleteProof.lean` L957, L1106, L1119 |
| Global $2$-run elimination & local $2$-bit shift ascent | [`six_or_more_runs_strict_two_run_elimination`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1447), [`six_or_more_runs_local_two_bit_shift_ascent`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1581) | `KemenyConjecture313CompleteProof.lean` L1447, L1581 |
| Strong-induction reduction to $\le 4$ runs | [`six_or_more_runs_dominated_by_at_most_four_runs_same_n_R`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1782) | `KemenyConjecture313CompleteProof.lean` L1782 |
| Theorem 1.2: Conjecture 3.13 (all orders $n \ge 4$) | [`breen_conjecture_3_13_strict_domination_all_orders`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1908), [`breen_conjecture_3_13_global_maximizer_is_pineapple`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L1970), [`breen_conjecture_3_13_relabeled_threshold_graphs`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2593) | `KemenyConjecture313CompleteProof.lean` L1908, L1970, L2593 |
| Graph-isomorphism invariance & pineapple adjacency | [`graphK_iso_invariant`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2055), [`thresholdGraph_pineappleCode_adj`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2092) | `KemenyConjecture313CompleteProof.lean` L2055, L2092 |
| Theorem 1.3: Optimal selector $r_{\mathrm{opt}}(n)$ & $n = 21$ tie | [`kemenyCode_pineapple_eq_pineappleK`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2214), [`pineappleK_fwd_diff_pos`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2274), [`pineappleK_fwd_diff_neg`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2302), [`breen_conjecture_3_13_exact_optimal_pineapple_selector`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2456), [`pineapple_global_maximizer_tie_at_n21`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2617) | `KemenyConjecture313CompleteProof.lean` L2214-L2617 |
| Theorem 1.5: Fixed-$(n, R)$ & fixed-$(n, V)$ sharpness | [`fixed_n_R_maximizer_at_most_four_runs`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2673), [`fixed_n_R_counterexample_n20_R3`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2831), [`fixed_n_V_six_run_dominance_n6_V18`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L2876) | `KemenyConjecture313CompleteProof.lean` L2673, L2831, L2876 |
| Theorem 1.6(4): $M_1, \dots, M_4$ refutations up to $10^9$ | [`single_bit_moves_M1_to_M4_falsified_up_to_ten_to_nine`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyConjecture313CompleteProof.lean#L3133) | `KemenyConjecture313CompleteProof.lean` L3133 |
| Theorem 1.4: Ordering $K(K_n) < K(S_n) < K(\mathrm{PA})$ & $\Theta(\sqrt{n})$ band | [`complete_quorum_star_and_pineapple_latency_ordering`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L448), [`pineapple_capture_excess_grows_unbounded_sqrt`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L709) | `KemenyCaptureAndSingleBitConvexity.lean` L448, L709 |
| Exact $n = 21$ volume split & $n = 28$ benchmark | [`edge_volume_cannot_readout_capture_ceiling_at_n21`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L876), [`governance_benchmark_n28_federation_scale`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L945) | `KemenyCaptureAndSingleBitConvexity.lean` L876, L945 |
| Theorem 1.6(1): $1$-deletion run-interior strict convexity | [`one_deletion_run_interior_strict_convexity`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L1234) | `KemenyCaptureAndSingleBitConvexity.lean` L1234 |
| Theorem 1.6(2): $0$-insertion $\le 4$-point quadratic test | [`quadTestPoints`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L1602), [`discrete_quadratic_max_at_four_points`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L1617), [`zero_insertion_quadratic_test`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L1753) | `KemenyCaptureAndSingleBitConvexity.lean` L1602, L1617, L1753 |
| Theorem 1.6(3): All-$d$ $6$-run & asymptotic ascent | [`six_run_0101_0d_1_single_bit_ascent_all_d`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L1965), [`asymptotic_first_gap_insertion_positive`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L2109) | `KemenyCaptureAndSingleBitConvexity.lean` L1965, L2109 |
| Theorem 1.6(4): $n = 10^9$ improving flip at bit $19{,}103{,}203$ | [`ten_to_nine_bit_19103203_improves`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyCaptureAndSingleBitConvexity.lean#L2470) | `KemenyCaptureAndSingleBitConvexity.lean` L2470 |
| Follow-up: All-orders strict single-bit ascent ($01$-prefixed) | [`all_orders_strict_ascent`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean#L28), [`all_orders_terminal_iff_global`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean#L38), [`every_maximal_greedy_path_is_global`](../../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/KemenyAscent/KSearch/Kemeny.lean#L62) | `KemenyAscent/KSearch/Kemeny.lean` L28, L38, L62 |

### 7.3 Local Reproducibility

From the research directory, the four Lean 4 modules (including their built-in `#ddf_audit_frontier_module` axiom, `sorry`, `native_decide`, and non-vacuity checks) and the follow-up single-bit ascent package can be independently re-verified by running:

```powershell
cd formal/ddf-lean
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
lake build DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny
```

## References

1. J. Breen, S. Kim, A. Low Fung, A. Mann, A. A. Parfeni, and G. Tedesco, *Threshold graphs, Kemeny's constant, and related random walk parameters*, Linear Algebra and its Applications **709** (2025), 284-313, doi:10.1016/j.laa.2024.12.022; preprint arXiv:2310.08552.
2. J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, Princeton, NJ, 1960.
3. M. Levene and G. Loizou, *Kemeny's constant and the random surfer*, American Mathematical Monthly **109** (2002), no. 8, 741-745, doi:10.1080/00029890.2002.11919905.
4. J. J. Hunter, *The role of Kemeny's constant in properties of Markov chains*, Communications in Statistics, Theory and Methods **43** (2014), no. 7, 1309-1321.
5. N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics*, Annals of Discrete Mathematics **56**, North-Holland, Amsterdam, 1995.
6. S. Kirkland and Z. Zeng, *Kemeny's constant and an analogue of Braess' paradox for trees*, Electronic Journal of Linear Algebra **31** (2016), 444-464.
7. L. de Moura and S. Ullrich, *The Lean 4 theorem prover and programming language*, Automated Deduction (CADE 28), Lecture Notes in Computer Science **12699**, Springer, 2021, pp. 625-635.
8. The mathlib Community, *The Lean mathematical library*, Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, pp. 367-381.
