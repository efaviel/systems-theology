# Can an infinite order depend on one source?

[The shape of divinity](divinity.md) · [Lean proofs](../../../formal/ddf-lean/DDF/Reality/AseityCoverage.lean) · [Prior work and scope](../review/aseity-and-inverse-problems.md)

Imagine a world in which every layer of created reality depends on a deeper layer. Could all of them also depend on one self-existent source? **Yes, in the binary grounding model.** Give each positive integer a ground at every larger integer and a direct ground at zero. Zero has no ground. Following $1,2,3,\ldots$ never gets to zero, yet every positive integer reaches it in one step. Lean verifies the infinite descent, the unique root and the unique solution together in `infinite_example`.

This is an order of dependence. It says nothing about the age of the cosmos. The distinction has a close precedent in [Rabin and Rabern, Figure 4 and Definitions 12 and 13](https://www.pure.ed.ac.uk/ws/files/21548574/RabinRabern_Well_Founding_Grounding_Grounding_preprint_JPL_2015.pdf#page=10).

## Which beings does the equation select?

Let $E$ record presence. Write $xRy$ when a nonempty path leads from $x$ to a ground $y$. Form these paths before testing presence. Let $A$ denote the present beings with no direct ground, the [DDF definition of aseity](../../../formal/ddf-lean/DDF/Rivals/ClassicalThomisticSimplicity.lean#L31).

$$
F_E(S)=E\land\Box_R\neg S,\qquad M=F_E(E),\qquad S=F_E(S).
$$

Every solution equals $M$, the present beings with no present ancestor along a nonempty path. Suppose a selected $x$ had a present ancestor $y$. Every ancestor of $y$ is also an ancestor of $x$. The equation excludes all of them from $S$, so it selects $y$, contradicting its exclusion by $x$. Conversely, every member of $M$ must be selected. This proof uses transitivity alone (`solution_eq_minimum`).

The distinction between $M$ and $A$ matters. Take the chain $2\to1\to0$, with arrows pointing to grounds.

| Present beings | Unique solution $M$ | Aseity $A$ | What the test shows |
| :-- | :-- | :-- | :-- |
| $0,2$ | $\{0\}$ | $\{0\}$ | The path through absent $1$ still reaches present $0$. |
| $1,2$ | $\{1\}$ | $\varnothing$ | The absence of $0$ conceals the dependence of $1$. |

Exactly what makes $M=A$? Every present dependent must have **some present ancestor** along a nonempty path (`minimum_eq_aseity_iff`). Requiring every direct ground of a present being to be present suffices. The first row shows how much that requirement can weaken.

## How many iterations are needed?

Call a set a cover when each present being belongs to it or reaches a member. **A solution exists exactly when $M$ covers. Aseity itself solves the equation exactly when $A$ covers.** The following counts refer to applications of $F_E$. One application can inspect infinitely many ancestors.

| Exact condition | Result from every initial predicate $S$ | Lean theorem |
| :-- | :-- | :-- |
| $A$ covers | $F_E^2(S)=A$ | `two_steps_iff` |
| $M$ covers | $F_E^3(S)=M$ | `three_steps_iff` |

The second row of the chain example needs all three steps. Starting with every point selected gives $\varnothing$, then $\{1,2\}$, then $\{1\}$. If $M$ fails to cover, there is no solution. Starting from the empty set then produces a repeating pair of distinct predicates after the second step (`two_cycle`, `unique_iff`).

How widely must the test work? Holding the grounding relation fixed gives three answers.

* For the actual $E$, unique solvability is equivalent to Löb's formula holding everywhere at the single valuation $q=\neg E$ (`guarded_loeb_iff`).
* For every $E$ closed under taking grounds, it is equivalent to coverage by ungrounded roots on the full domain (`closed_uniform_iff`).
* For every subset $E$, it is equivalent to well-foundedness and hence full Löb frame validity (`uniform_iff_loeb`).

In the infinite example the first two tests pass. Keeping only the positive integers present defeats the third (`infinite_scope_separation`). The [literature review](../review/aseity-and-inverse-problems.md) relates this distinction to graph kernels and modal logic.

## When does one solution contain one source?

Give each $x_n$ two direct grounds, $x_{n+1}$ and a root chosen by parity, $a$ on even levels and $b$ on odd levels. Every immediate fork rejoins. From $x_{n+1}$ one can reach $x_{n+2}$ and take the same exit as $x_n$. Yet $x_0$ reaches both roots. The order is connected and acyclic. Its unique solution is $\{a,b\}$ (`alternating_example`).

Assume something is present, presence passes to grounds, and $A$ covers. **Exactly one root exists if and only if the present order is connected and confluent** (`unity_iff_of_covers`). Confluence asks whether any two ancestors of a present being, however distant, share an ancestor, allowing equality. Equivalently, taking any direct step toward a ground must preserve every root reachable from the starting point (`confluence_iff_preserves_roots`).

## Can a single root fail to ground the whole?

Yes. Replace the odd exit in the alternating example by a second chain $y_0\to y_1\to\cdots$. At each odd level $n$, the exit from $x_n$ goes to $y_{n+1}$. Every direct fork still rejoins. On the odd branch, both routes reach $y_{n+3}$. On the even branch, both reach $a$. The order is connected and acyclic and $a$ is its only root. **No $y_n$ reaches it.** The ordinary equation has no solution (`Uncovered.unique_without_coverage`).

There is a way to test one candidate $r$ without first assuming that roots cover the world. Assume $r$ is present and ungrounded, the present domain is connected, and grounds of present beings are present. Say $x$ reaches $r$ if $x=r$ or a finite route from $x$ leads to $r$. Mark just the following points.

$$
L_r=\{x\in E\mid x\text{ reaches }r
\text{ and some direct ground of }x\text{ cannot reach }r\}.
$$

If some present being cannot reach $r$, follow an undirected path from $r$ to that being. Just before the first crossing out of the region that reaches $r$, the path encounters a member of $L_r$. At a marked point choose one direct branch toward $r$ and one that loses it. If the branches rejoin, their meeting point cannot reach $r$, since that would restore the lost route. The finite path from the retaining branch to the meeting point must therefore pass a mark again.

This gives an exact obstruction (`failure_iff_split_or_infinite_loss`). Some present being fails to reach $r$ precisely when at least one of two things occurs.

1. A direct branch retaining $r$ and one losing $r$ have no common ancestor.
2. There is an infinite descent of marked points, each reached from the previous one by a nonempty finite path. A cycle can revisit a mark. In an acyclic order all marks on this descent are distinct.

When all such mixed forks join, the following three tests agree (`universal_iff_loss_wellFounded`, `universal_iff_loss_equation`, `loss_equation_iff_covered_unity`).

* Every present being reaches $r$.
* Descent terminates on $L_r$, counting paths between marks.
* The original recursive law has a solution when its presence predicate is replaced by $L_r$.

The third test uses $L_r$ as a mathematical selection of points. If any marks exist, each leads to a mark, so the selection has no minimum and the equation fails. If there are no marks, its unique solution is empty. Thus **one selected equation tests both ordinary solvability and unity**. Infinite descent elsewhere remains permissible. Determining the marks already requires reachability information, which can involve the whole order.

Both qualifications matter. In `finite_split_example` two roots share one dependent. The selected equation has a solution, yet their fork cannot rejoin. In `alternating_loss_separation`, exactly the odd levels can lose the even root. No two marked points are adjacent, yet the path through the intervening even levels gives an infinite descent of marks.

## What remains to establish necessity?

The bridge to necessity requires a further premise. Every actual being absent in some alternative must have a ground. The unique root then exists in every alternative. Under the [constitutive laws](../../../formal/ddf-lean/DDF/Rivals/ClassicalThomisticSimplicity.lean#L44), it also has no proper principle or passive potency (`one_necessary_source_of_covers`). Its agency and reasons for creating remain separate questions. So does the interpretation of an edge when several grounds are required jointly.

From `formal/ddf-lean`, replay the proof with `lake --no-cache env lean -DwarningAsError=true DDF/Reality/AseityCoverage.lean`.
