# Deleting a tip and an anchor on thirteen labels

The subsection in [pair.tex](pair.tex) proves the tip and anchor
lemma using the earlier eleven-label and twelve-label theorems,
the nine-label bound and the fixed allocation criterion. Its only
data file is [allocations.txt](allocations.txt). The replay needs
a C++20 compiler and its standard library.

From this directory in native PowerShell, run

~~~powershell
$env:TMP = $env:TEMP = (Get-Location).Path
clang++ -std=c++20 -O3 verify.cpp -o verify.exe
.\verify.exe
~~~

[verify.cpp](verify.cpp) constructs the 24-set family from the
formula in the eleven-label theorem. On bits 0 through 10, the five
classes P,Q,R,S,T use the respective masks 272,68,33,1538,136.
Bits 11 and 12 are x and a. All 96 permutations preserve the base.
The verifier generates every marking and every possible addition.
It checks the final strict inequality separately at each remaining
marking. The expected output is in [replay.log](replay.log).

Each data row gives the number m of blocks, their m masks, the 13
positive point weights in label order, then 4m incidence masses.
At each point take the incident blocks in the given row order.
Normalize its nonnegative masses by their positive sum and multiply
by its weight. For each admissible set, multiply the allocation
inequality by this sum before checking. Every input weight and mass
is at most one million, and each product sum is bounded by
\(35\cdot13\cdot10^{12}\), within signed 64-bit arithmetic.
A missing certificate keeps a marking or addition as a possibility.
Duplicate, unused or invalid certificates fail the replay.

The first stage checks 409 records in 13,054,873 inequalities.
The second checks 1,822 in 56,636,937 inequalities. All 14
remaining labelled additions are counted with their actual orbit
multiplicities. The last line of a successful replay is PASS.
