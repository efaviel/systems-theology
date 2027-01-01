# The threshold on twelve labels

The proof establishes F(12) = 29, conditional on the smaller classification inputs used in the eleven-label proof. It uses the full upper covers of 31 and four ten-label families, 59 nine-label families and the unique 24-set family on eleven labels. All three finite stages here are offline integer checks. They require no bound on the number of extra labels in a union-closed extension.

Read the following in order after the two eleven-label sections. The virtual triple argument in the final section also serves the preceding two-star lemma.

1. [Deleting two labels](pair/pair.tex) and [pair replay](pair/README.md).
2. [Two stars](stars/double.tex) and [two-star replay](stars/README.md).
3. [The threshold](local/twelve.tex) and [local allocation replay](local/README-local12.md).

Run these commands in native PowerShell from this directory with a C++20 compiler, Python 3.10 or later and ordinary Python assertions enabled.

~~~powershell
Push-Location pair
clang++ -std=c++20 -O3 verify.cpp -o verify.exe
.\verify.exe
Pop-Location
python -B stars/check.py
python -B local/verify12.py
~~~

The shared catalogues in the pair directory and the four smaller inputs in the stars directory must match the eleven-label package. Retain both Liu license files. All new records are supplied locally. The logical use of the computations and the hand arguments is explained in the accompanying sections.
