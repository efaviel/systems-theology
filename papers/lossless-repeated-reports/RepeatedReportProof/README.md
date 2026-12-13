# Repeated binary reports

Use Lean 4.36.0 and Mathlib v4.36.0. Run the following from this folder in an environment with Lean and Lake available. Lake resolves the Mathlib dependency on the first run.

```powershell
lake update
lake exe cache get
lake build RepeatedReports
lake env lean ReportResults.lean
```

The supplement contains one mathematical module and a short index. The assertions in the index use at most propositional extensionality, classical choice and quotient soundness. The article identifies which arguments are on paper. In particular the graph proof in Lean assumes an increasing step score. The written argument connects it to a partition of the likelihood order.

To reproduce the integer checks in the parent directory, use Python 3.10 or later and run `python -B examples.py --cards`. Only the standard library is required. The census can take several minutes, since it checks unrestricted partitions of ten levels on the three-draw experiments.

The revised index has 13 declarations. Five check arithmetic and local steps in the complexity argument. The full reduction and the bit bounds are proved on paper. Run `python -B complexity.py` from the parent directory to reproduce the graph experiments.
