# Pair deletion on twelve labels

## Families of 29 blocks

[The proof](pair.tex) establishes that every pair of labels meets at least twelve members of a non-FC family with these parameters. The calculation excludes every case where some pair deletion leaves at least eighteen sets. It makes no claim about the other cases.

### Running the check

Use a C++20 compiler and its standard library. From the directory containing [verify.cpp](verify.cpp) and [data](data/) run

~~~powershell
clang++ -std=c++20 -O3 verify.cpp -o verify.exe
.\verify.exe
~~~

The executable takes no arguments. It reads only its bundled inputs and writes to standard output and standard error. The three exact lookup tables occupy 96 MiB. No numerical solver, network connection or precompiled binary is needed. The [verification log](verification.log) records a full run. A failed check returns a nonzero exit code. The successful run ends with

~~~text
PASS every pair meets at least 12 sets
~~~

## Mathematical inputs

Use the upper covers and the ten-label bound of Lemma `lem:eleven-bases`, the fixed-mass allocation test of Lemma `lem:eleven-static` and the eleven-label bound of Theorem `thm:unique-eleven`. These statements are proved separately in the accompanying paper. The replay checks coverage of this twelve-label search relative to those inputs. It does not classify families retained in any smaller cover.

The nine cover files are identical to the corresponding inputs of the eleven-label replay. The seven- and eight-label catalogues come from [Mingchang Liu's released files](https://github.com/michaeliu4/frankl-complete-four-sets/tree/17002022f9bb033fb6b40e7b5d1484e78ceb0ac2/fc49), with [MIT notice](LICENSE-Liu.txt).

| Labels | Set counts | Files in data | Rows |
| --- | --- | --- | --- |
| 7 | from 5 | ten_input7.txt | 309 including smaller rows |
| 8 | from 9 | ten_input8.txt | 68 |
| 8 | 7 and 8 | pre7_need.txt, pre8_need.txt | 9,201 and 4,322 |
| 9 | 13, 14 and 15 | roots13.txt, roots14.txt, roots15.txt | 40, 5 and 14 |
| 10 | 18 and 19 | c18.strict.txt, c19.rem | 31 and 4 |

Each family row starts with its cardinality followed by the distinct four-set masks in increasing order. Bit zero denotes label zero. Labels ten and eleven, with masks 1024 and 2048, are the restored pair. The smaller lists expand under all permutations for exact lookup on seven, eight and nine labels starting at set counts 5, 9 and 13. For the other two eight-label tables the test uses an invariant obtained from the multiset of all edge intersection profiles. A collision can only enlarge the search. During single-label restoration, ten-label restrictions of size 18 or 19 are compared up to a permutation using refinement and individualization. The final two-label join uses the invariant on these ten-label restrictions.
## Integer records and coverage

For each record the family row is followed by one weight per label and then the masses for each link. Centers occur in label order and masses follow the order of the incident sets in the record. Every point weight is positive. Masses are nonnegative with positive total for each link. All are integers at most one million. The verifier evaluates every admissible inequality using signed 64-bit integers. Each product is at most \(29\cdot12\cdot10^{12}\). The invariant is computed separately with intentional unsigned wraparound.

| Records | Labels | Certified families | Inequalities |
| --- | --- | --- | --- |
| side.proofs | 11 | 1,567 | 11,311,633 |
| c2.proofs | 12 | 7,845 | 123,106,652 |
| hits12.proofs | 12 | 28 | 415,108 |

**One restored label.** The function `buildSides` visits the four 19-set bases followed by the 31 18-set bases in file order. The first 35 progress rows give the numbers of surviving nonempty choices of each size, starting at size one. The empty choice is retained for every base. The representative of a tested family is an actual relabelling of its full edge list. Of 1,976 tested representatives, 409 are retained without a certificate.

**Both labels in each added set.** The function `buildCommon` tests the base with one or two common edges modulo permutations preserving that base. It considers 11,511 representatives. Every unexcluded choice is expanded under the full group, leaving a graph of compatible pairs for each base.

**Combining the choices.** The function `Restore12::solve` enumerates 74,680 unordered pairs of retained sides including repetitions. There are 61,467 calls to the clique search and 904,948 recursive states in all. The second 35 progress rows give cumulative counts after each base. Every final family must have a verified allocation on its exact labelled row. The program also requires every supplied allocation to have been used.


## Families of 28 blocks

The [equality case](eq28.tex) uses the same preliminary tables. A pair meeting at most ten blocks gives 3,586 completions after the degree and restriction checks. Each has a first block or matches an integer FC certificate in [hits28.proofs](hits28.proofs). The remaining argument for families with every pair meeting at least eleven blocks is in [short12.tex](../../structure/short12.tex).

Run the [paper-wide check](../../run.ps1) or compile [eq28.cpp](eq28.cpp) with the same flags as above and run it from this directory. It includes the preliminary verifier directly.
