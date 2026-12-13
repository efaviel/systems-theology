# Four policies and three crossings

This independent supplement checks the finite example. It does not cover the continuous example or the general bounds. Use Lean 4.36.0 and Mathlib v4.36.0. From the directory containing lakefile.toml run

~~~powershell
lake update
lake exe cache get
lake build FourPolicyTurns
lake env lean CheckTurns.lean
~~~

Inspect the hypotheses of FourPolicyTurns.counterexample and compare them with the mathematical statement being tested.
