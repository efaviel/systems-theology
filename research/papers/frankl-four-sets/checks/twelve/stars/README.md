# Two-star verification

This is the finite part of [the two-star lemma](double.tex). From this directory run `python -B check.py` with ordinary Python 3.10 or later and a C++20 compiler. The driver uses clang++ by default. Set CXX to another compatible compiler to override the default. The temporary executable and compiler scratch files stay inside a temporary subdirectory here. No solver or network is required.

[prices.py](prices.py) checks ten local assignments at the four distinguished points using rational arithmetic on all 669 nonempty admissible tests. The order of masses at each center is the order of the incident members among the two virtual triples, the exceptional set and the chosen tail member, with absent members omitted.

[check.py](check.py) generates every residual configuration using the four input lists in data. They are the eight-point input from Liu and the three nine-point lists of sizes 13, 14 and 15 from the eleven-label proof. There are 40, five and fourteen representatives in the latter lists. Regard point zero as the low bit of each decimal mask.

The driver sends each regenerated family and its record from data/positive.txt.gz to [integer.cpp](integer.cpp). Each record first repeats the size and every mask of the family in construction order. It then gives twelve positive weights followed by nonnegative masses for each center in increasing order and each incident set in construction order. Each scalar is at most one million. The sum of masses at a point is positive. Multiply by the center weight and divide by this sum to normalize. After clearing denominators the largest product is bounded by 29 times 12 times 10^12, within signed 64-bit range.

A successful replay reports 21,232 positive records and 298,104,041 integer tests with no exceptions. For one extra set the positive records are for the subfamilies before that set is restored. The two-point deletion lemma and the unique 24-set theorem justify the degree and pair filters.
