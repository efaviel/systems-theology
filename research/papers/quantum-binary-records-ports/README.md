# Paired binary quantum records

**How does a measurement’s implementation change the resources it needs?**

Run `python -B check_rows.py` to [check the allocation formulas](check_rows.py) on a finite grid. The result concerns a specified implementation. The paper distinguishes real and complex amplitudes and the effect of classical randomization.

[Read the paper](paper.pdf) · [TeX source](main.tex) · [Cite](../CITATIONS.bib) · [All papers](../README.md)

## Abstract

We determine the minimum number of nonzero scalar Kraus rows needed to reproduce two binary records on a fixed plus qubit with a computational reference and deterministic readout. Two inequalities characterize the feasible calibration errors a,b and disagreement rates d,r before and after a relative sign change, even in arbitrary finite dimension. Four complex rows are necessary exactly when (d+r)/2 lies strictly between 1/2 and a+b-2ab. The real minimum is four when both inequalities are strict and equals the complex minimum otherwise. If a classical random choice of measurement is free, three real rows per choice always suffice. We give an exact test for when mixtures of projective qubit measurements reproduce all four rates.

## Results

* The four rates are feasible exactly when d and r are probabilities, (1−a−b)² ≤ (1−d)(1−r) and (b−a)² ≤ dr. A fixed plus qubit, computational reference and one real scalar row per output pair suffice.
* For m=(d+r)/2 and m_ind=a+b−2ab, the complex minimum is two if m is 0 or 1 or if m=m_ind=1/2. It is four strictly between 1/2 and m_ind and three otherwise. The real minimum is four if both feasibility inequalities are strict and equals the complex minimum otherwise.
* With free classical randomization, three real rows per setting suffice. For t=min(m,1−m), two suffice exactly when the absolute signed sum of the larger sector is at most 1−2t plus the square root of the smaller sector product. This criterion is proved in the manuscript.
* The dephased disagreement equals m. At fixed errors the attainable contrasts satisfy (d−r)² ≤ 16a(1−a)b(1−b), and at equality m=m_ind.
* For a separate copied-register model, perfect readout needs access to some distinguishing register. Unit return under the specified reversible control needs access to all of them.

## Formal statements

* [DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordAgreement.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordNoise](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordNoise.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordRegion](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumRecordRegion.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.OneHistoryQuantumContinuity](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/OneHistoryQuantumContinuity.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.CausalAccess](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/CausalAccess.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumPersonalRecords.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.QuantumHistorySelection](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/QuantumHistorySelection.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/ThreePlusOneRelativityAndHorizons.lean)
* [DDF.UnifiedReality.QuantumAndRelativity.PhaseContrast](../../formal/ddf-lean/DDF/UnifiedReality/QuantumAndRelativity/PhaseContrast.lean)
