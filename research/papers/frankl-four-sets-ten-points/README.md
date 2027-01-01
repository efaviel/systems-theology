# The Frankl-complete threshold for four-sets on ten points

**Working paper · Elijah Faviel · Systems Theology Research Division · 31 December 2026**

[The combined working paper](../frankl-four-sets/README.md) gives the exact threshold at every order and contains a revised treatment of this result.

[Read the paper](paper.pdf) · [LaTeX source](main.tex) · [Lower bound](lower.py) · [Upper bound and replay instructions](replay/README.md)

Twenty distinct four-element subsets of a ten-point set suffice to force an original point into at least half the members of every finite union-closed family containing them. Nineteen can fail. In the notation of the paper, **F(10) = 20**. Extra points are allowed in the containing family.

The [earlier DDF note](https://github.com/efaviel/systems-theology/blob/15eab954b6401687de78fbd405a3409b7679a2e9/research/formal/ddf-explorations/ThreeProblems/FCSearch/TwentyProof.tex) already stated this equality. This paper gives a different proof. A count of pairs chooses a second point to delete and reduces the hardest case to 35 smaller families. The supplement checks 10,168 integer certificates.

## Reproduce the bounds

Run these commands from this directory with Python 3 and a C++20 compiler. Use Python with assertions enabled.

~~~powershell
python -B lower.py
Set-Location replay
clang++ -std=c++20 -O3 ten.cpp -o verify.exe
.\verify.exe
~~~

The lower check counts 1,761,693 members in an extension of Liu's nineteen-set example. The most frequent original point occurs 880,846 times, one occurrence short of the required 880,847. For the upper check, compare the output with the [reference run](replay/verification.log), allowing for timing differences.

The upper proof assumes the coverage of the seven- and eight-point catalogues in [Liu's paper](https://hexagonmath.org/pdf/2612.04284v2). The [supplement](replay/README.md) documents the included inputs, their provenance and the [license](replay/LICENSE-Liu.txt). The computation runs offline with no solver. It is external to Lean. The result gives a single threshold and leaves its behavior at larger orders open.

OpenAI Codex assisted with the mathematical arguments, programming, checks and drafting under the author's direction.
