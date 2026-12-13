# What could distinguish the two surviving accounts of order?

[Systems theology](README.md) · [Lean proofs](../../../formal/ddf-lean/DDF/Reality/SourceDiscrimination.lean) · [Original solver](../../../formal/ddf-lean/DDF/Reality/InverseDivinitySolver.lean) · [Observation and probability models](../../../formal/ddf-lean/DDF/Reality/SilhouetteIdentifiability.lean)

The impersonal order that honors each bearer and the personal Logos agree on all six constraints. Could a clever choice of the next question draw out a difference?

**Every adaptive sequence preserves the tie.** The solver has three policy modes. Asking every constraint under every mode gives 18 answers. Across all 64 ordered pairs of models, equality of these answers yields exactly the original five classes. `adaptive_equivalence_iff_same_class` allows the next query to depend on the entire history, including an earlier decision to stop. It holds for each fixed random tape. For a joint feasibility claim, `feasible_iff_oracle` still requires one eligible mode to answer the whole list.

The solver's separately stipulated suffering and nonbelief forecasts can assign the survivors different weights. That comparison uses additional probabilistic assumptions. The six compatibility checks supply no such weights.

## A test that survives calibration error

Suppose each account predicts a table of real scores, one row per intervention and one column per response. Each account may freely fit a baseline for every row and column. A report fits $F$ when

$$
Y_{ij}=F_{ij}+r_i+c_j+e_{ij},\qquad |e_{ij}|\leq\varepsilon.
$$

For two forecasts put $D=F-G$. Pick a closed sequence of rows $i_0,\ldots,i_n=i_0$. At each step compare the two rows in one column $j_k$. A common report is impossible **exactly when** some finite sequence satisfies

$$
\sum_{k=0}^{n-1}(D_{i_k j_k}-D_{i_{k+1}j_k})>4n\varepsilon.
$$

The columns cancel within each comparison and the rows cancel around the loop. Two cells from each rival contribute four error terms per step. Conversely, if every loop stays within budget, infima of path costs construct compatible row offsets. Column offsets then exist and the two forecasts can meet at a midpoint. This works on arbitrary nonempty index sets. See `separation_iff_no_common_report`.

For two rows and columns, the absolute four-cell contrast must exceed $8\varepsilon$. With three rows the experiment may require more. In `rectangles_insufficient` every rectangle has contrast at most three. At $\varepsilon=3/8$ a six-cell loop scores six against a budget of $9/2$.

## What the result buys for systems theology

- **Attribution matters.** In `anchored_intervention` two existing mechanisms agree on every passive output law. Setting the intermediate state to the same independently identified value in both mechanisms separates them exactly for $\varepsilon<1/4$. Allow the state labels to swap and their response tables coincide.
- **A shared prior matters.** Mix the existing coupled and independent joint laws with one weight $p$ on coupling across all four cells. Every marginal stays at one half. Suppose independent arguments require $p\ge a$ under the Logos and $p\le b$ under the impersonal rival. Then `bands_recovery_iff` gives exact recovery precisely for $b+8\varepsilon<a$. Equality admits a common report.
- **A finite design needs justification.** In `survivor_recovery_iff` every cross-family pair needs a separating loop. If both forecast families are compact under pointwise convergence, `compact_recovery_iff_finite` gives one finite set of cells for every pair. In `recovery_without_finite_design` an effect can move to any untested row.

These are conditions on predictions. A historical claim of a response to a particular person still needs evidence for its attribution, independent identification of the addressee, and a reason to restrict what ordinary intermediaries could produce. If both accounts can produce a single common table, `attribution_collision` rules out universal recovery even at zero error. The calculation supplies no observed scores, probability of divine action or inference from responsiveness alone to the identity of God.

## Replay

From the research directory, run

```powershell
Set-Location -LiteralPath .\formal\ddf-lean
lake build DDF.Reality.SourceDiscrimination
```
