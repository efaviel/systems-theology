# How many reports preserve a repeated binary decision?

**Can a sensor keep the best decision with one bit per observation?**

Run `python -B sensor.py` to [compare raw readings and one-bit messages](sensor.py). Use `python -B complexity.py` for the graph examples and `python -B examples.py --cards` for the order experiments. The [independent Lean project](RepeatedReportProof/README.md) checks individual steps. The full complexity reduction and sensor criterion have written proofs.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

A sensor applies the same deterministic quantizer to each of several independent draws from one of two finite probability laws. We determine the smallest message alphabet that preserves the Bayes error of the full sample at equal priors. An interval partition of the ordered likelihood ratios suffices. Independent randomization on each draw cannot reduce the minimum. Strict crossings of the decision threshold force individual cuts, and ties impose a vertex cover problem on the remaining boundaries. For two draws the graph is a subgraph of a ladder, which yields a polynomial-time algorithm for rational laws. For every fixed sample size of at least three, every finite simple graph can occur. Deciding whether a given alphabet size suffices is complete for nondeterministic polynomial time even for positive integer counts encoded in unary and likelihood ratios arbitrarily close to one. For a fixed experiment the minimum eventually stabilizes, but it can decrease arbitrarily many times before then, even on three symbols.

## Results

* With overlapping supports the minimum equals one plus the number of forced cuts and the minimum vertex cover size on the remaining boundaries. An interval recorder attains it, and independent randomization cannot improve it.
* At two draws the graph lies in a ladder. A dynamic program with four states finds a minimum cover in linear time after the ratios are sorted.
* For every fixed sample size of at least three, every finite simple graph can occur. The decision problem is NP-complete even for positive integer counts in unary and ratios arbitrarily close to one.
* For any positive integer q, a pair of laws on three symbols gives exactly q decreases from three messages to two before stabilization.
* Two experiments on finite orders have exact minima of two messages at one draw, seven at two draws and ten at every larger horizon.
* For the stated positive likelihood model, an integer test determines whether a one-bit recorder is lossless. In the sensor example the nominal eight-reading error is 1.3325 percent. A multiplicative tolerance of sqrt(9/8) per ratio preserves the decisions, allowing ties. The error can change.

## Formal statements

* [DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.RepeatedReports](../../formal/ddf-lean/DDF/UnifiedReality/CombinatoricsAndGraphs/CausalDeckLimits/RepeatedReports.lean)
