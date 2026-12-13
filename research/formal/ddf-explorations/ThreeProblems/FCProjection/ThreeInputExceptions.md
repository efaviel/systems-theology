# Branch-free certificates for the eight remaining nine-point sources

Each of the 113 positive source families in FCAnchors/DirectSources.json.gz now has a branch-free certificate. The earlier two-input search supplied 105. For each remaining source, a nonnegative combination of two-input and three-input inequalities gives the Poonen score of every one of the 512 masks exactly. Source numbers below are zero-based.

| Source | Mask orbits | Orbit rules | Triple orbit rules | Direct pair rules | Direct triple rules |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 82 | 288 | 274 | 4 | 482 | 10 |
| 86 | 216 | 205 | 3 | 485 | 5 |
| 88 | 144 | 136 | 23 | 430 | 67 |
| 91 | 144 | 137 | 4 | 492 | 9 |
| 98 | 216 | 206 | 28 | 439 | 58 |
| 105 | 120 | 110 | 14 | 431 | 54 |
| 108 | 90 | 78 | 15 | 400 | 80 |
| 111 | 144 | 129 | 18 | 420 | 61 |

## The implication

For an active sublist $S$ of the three input masks and an output $v$, collect the elements of $S$ contained in $v$. At least one such element is necessary. Their union, together with the union of all source generators contained in $v$, must equal $v$. Any union-closed test stable under adjoining the generators and containing $S$ must then contain $v$.

Check that at least $|S|$ of the three output occurrences are forced, for every sublist $S$. Multiplicities count. Applying this condition to exactly those inputs present in a test proves that the sum of its three input indicators is at most the sum of its three output indicators.

The sublist test is also necessary for validity over all stable union-closed families. The smallest such family containing $S$ consists of the unions of a nonempty choice from $S$ and any choice of source generators. An output belongs to that family exactly when the union test above accepts it. Applying a valid indicator inequality to this smallest family forces at least $|S|$ output occurrences. This argument holds for any number of inputs and outputs.

For a fixed ordered triple, each possible output has a monotone truth table on the seven nonempty sublists. Encode that table by setting bit $s-1$ if sublist $s$ forces the output, where the three low bits of $s$ select the inputs. There are 18 nonzero tables and 263 valid unordered triples of these tables. Under componentwise inclusion, up to output permutation, 11 triples are minimal. Relabeling the inputs leaves five representatives, namely $(64,116,127)$, $(64,117,126)$, $(68,112,127)$, $(68,119,120)$, and $(85,102,120)$. The verifier obtains these numbers directly by enumerating the tables.

All five representatives preserve the number of true inputs at every assignment. They can be written using the Boolean comparator $(x,y)\mapsto(x\land y,x\lor y)$. In this table $A,B,C$ indicate which input occurrences are present.

| Masks | Requirements for the three outputs |
| --- | --- |
| 64, 116, 127 | All three are present, at least two are present, at least one is present. |
| 64, 117, 126 | $A\land B\land C$, $A\lor(B\land C)$, $B\lor C$. |
| 68, 112, 127 | $A\land B$, $(A\lor B)\land C$, $A\lor B\lor C$. |
| 68, 119, 120 | $A\land B$, $A\lor B$, $C$. |
| 85, 102, 120 | $A$, $B$, $C$. |

Thus a fixed triple of input masks can be priced by five comparator patterns up to relabeling. A middle Boolean expression in a comparator computation need not occur as the reachability table of an actual mask.

## Certificate search and verification

The initial LP uses orbit sums of all existing pair inequalities. For each source its separating vector evaluated negatively on sampled three-input rules. For any selected triple, the native routine finds the cheapest valid outputs by taking a minimum over its eleven table patterns. One batch of violated columns sufficed in all eight cases. The floating-point LP selects a support. FLINT reconstructs the coefficients over the rationals, and the verifier scales them to integers and checks every coordinate by integer addition.

The 13,828-byte ThreeInputExceptions.json.gz contains the orbit proofs. Each listed rule is applied under every source automorphism, with multiplicity. The point weights in this format must be multiplied by the automorphism group order when checking the expanded balance. The independently verified ThreeInputExceptionsSparse.json.gz gives a second certificate with explicit masks and no orbit computation. Each source uses between 480 and 501 rules in that format.

Run the checks from this directory with native PowerShell. The verification and Lean source generator use the Python standard library.

~~~powershell
python -B ThreeInputExceptionsEmit.py
~~~

Generating the witnesses again uses the existing private SciPy and FLINT dependencies. Scratch stays under the owning directory.

~~~powershell
$work = [IO.Directory]::CreateDirectory((Join-Path $PWD.Path '.build/ThreeInputExceptions')).FullName
$env:TMP = $env:TEMP = $work
$env:OPENBLAS_NUM_THREADS = $env:OMP_NUM_THREADS = '1'
clang++ -std=c++20 -O3 -march=native -shared ThreeInputExceptions.cpp -o .build/ThreeInputExceptions/price.dll
python -B ThreeInputExceptions.py 108 111 105 88 91 86 98 82 --samples 450000 --full
python -B ThreeInputExceptionsCompress.py
python -B ThreeInputExceptionsEmit.py --collect --emit
~~~

The Lean checker uses the existing exact radix balance of FCBulk.ConeRadix. Each unit move from $a$ to $b$ is represented for the balance check by the ordinary cone tuple $(511,a,b)$, since $511\cup a=511$. The inequalities themselves are licensed by the explicit subset tests. The aggregate module is FCProjection.ThreeInputExceptionsAll.

Replay the generic implication and all eight concrete theorems from this directory.

~~~powershell
..\Check.ps1 FCProjection\ThreeInputExceptions.lean -Strict -Emit -Quick
..\Check.ps1 FCProjection\ThreeInputExceptionsAll.lean -Strict -Emit
~~~
