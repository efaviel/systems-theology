import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

/-!
# A variable deletion rank when the first one-run is long

The argument here treats every number of later runs. It combines the two
finite algebraic certificates in `LargeHead.py` with a real-variable
endpoint estimate. The Lean theorems below check the interpolation steps.
The module KProof.LongAscent combines kernel proofs of both coefficient
bounds with the endpoint estimates to obtain a legal improving flip
for R>=900. The finite range also has an independent Python checker.

## Claim and notation

Write T(r)=r(r+1)/2. Count the ones after the initial zero by R. Let a
be the positive length of the leading one-run and let q=R-a >= 2. Let
S be the sum of the zero-based one positions and D=S-T(R). Suppose

    R >= 9,   R >= 3q,   4 D^2 > R^3.

Then either adding the first zero after the leading one-run or deleting
one of the next q-1 nonterminal ones strictly increases graph Kemeny.

Choose 0 <= 2h <= q-2 and delete the (h+1)st one after the leading run.
Its position j has K=q-h remaining ones, counting the bit at j. Let G
count the intervening zeros, Q=R+1, H=Q+G, so j=H-K and G>=1. The
pair test in KLocal.Pair is the sum of the two graphK gains multiplied
by (S+a+1)/(a+1) and (S-j)/j respectively. Its sign is therefore
sufficient. Denote j times that test by W.

## Local inequalities

For any zero before the target let r count remaining ones, y be the
zero position plus r, c=y-Q, e=H-y-1 and P the preceding one-position
sum. Thus K<=r<=q. The first a positions are fixed. The remaining q-r
earlier ones each have between zero and c preceding extra zeros, so

    T(Q-r-1) <= P <= T(Q-r-1) + c(q-r).

Completing the suffix in consecutive positions, with each of the e
subsequent prefix zeros contributing at least K, gives a lower bound
P+r(y-r)+T(r)+Ke for the packed-suffix total S0. The gap correction
in KLocal.ZeroPositions is increasing in S by its formula for
correctionSlope. In the account of KContinuum.PackedBound take
C=j(Q-q+1)/(q Q (Q+1)). At S0 each gap satisfies

    y(y+1)(gapCorrection - charge)
      >= Q(5e-c)/2 - (Q-4q)Hh/q - Q y h(e+1)/(q(q-1)).                 (1)

The routine check_correction clears positive denominators after using
the bound on S0. The residue is affine in P since the P^2 terms cancel.
It checks both endpoints as polynomials in the six nonnegative integers
K-2-h, r-K, q-r, Q-3q-1, c and e.

The weights 1/(y(y+1)) decrease as c increases, hence the weighted
mean of c is at most (G-1)/2. This follows also by pairing c with
G-1-c. Their total weight is G/(QH). Since e=G-1-c and Q/(y+1)<=1,
summing the right side of (1) after division by y(y+1) gives at least

    G(G-1)/H - (1-4q/Q) h G/q - h G(G+1)/(2q(q-1)).

The telescoping account cancels the packed excess from the first
threshold exactly. The remaining cost is
B=jK/(H(H-1))+(Q+q+1)j/(Q(Q+1)) <= 4H/(3Q), using j<=H-1.

For the slope of W in S, use T(R-K) for the lower bound on the
deletion prefix. In each gap use P >= T(R-q) and r <= q in

    2P(1/((r-1)(y-1)y) - 1/(r y(y+1))) + 2j/(r y(y+1)).

The bracket decreases with r, since it equals
1/(r(r-1)(y-1)y) + 2/(r(y-1)y(y+1)). Summation gives the bound

    L = (Q-K-1)(Q-K)/((K-1)(H-1)H) + 2jG/(qQH)
      + (Q-q-1)(Q-q) (G/((q-1)(Q-1)(H-1)) - G/(qQH))
      - j(Q-q+1)/(qQ(Q+1))
      >= Q(h+G+1/2)/(2q^2 H).                                        (2)

The last inequality is check_slope, with variables K-2-h, h, Q-3q-1
and G-1. The unpadded suffix excess S-S0 is nonnegative and at least
D-qG since a prefix zero adds at most q to the packed excess. Combining
(1), (2), the bound on B and 4q/Q >= 3q/R proves

    W >= G(G-1)/H - (1-3q/R)hG/q - h G(G+1)/(2q(q-1)) - 4H/(3Q)
         + Q(h+G+1/2) max(D-qG,0)/(2q^2 H).                          (3)

## Endpoint reduction

For fixed R,q,h replace D in (3) by any lower bound d. On [1,d/q]
multiply by H to obtain leftValue below, and above d/q multiply by
H/G^2 to obtain rightValue. The parameters in those functions are

    A=(1-3q/R)h/q, B=h/(2q(q-1)), C=4/(3Q), M=Q/(2q^2), u=h+1/2.

All are nonnegative and Mq>=1. The two functions are concave on their
intervals, as the exact chord identities below show. In particular,
checking both endpoints of each interval suffices. When h=0 the
right function increases, so its left endpoint alone suffices.

Apply this first with h=0 and d=qR. The two endpoint tests G=1 and
G=R are positive for R>=9. Indeed at 1 the value divided by Q is
3(R-1)/(4q) - 4(1+1/Q)^2/3 > 0, and at R the value is
R(R-1) - 4(2R+1)^2/(3Q) > 0. Hence, unless ascent is already proved,
D < qR. Each of the G zeros contributes at least K to D, so G<2R.

For 9<=R<900, finite() in LargeHead.py checks every pair (R,q). It
uses d=floor(sqrt(R^3/4))+1. The coarse tests use (3) at 1,d/q,2R.
The finer tests keep B,L and 1-4q/Q unchanged and check integer G
from 1 through floor((qR-1)/K). The final 13 pairs are checked with
the exact first two pair tests. If the first gap has length b, the
first rank requires D>=qb. The second rank requires D>=b+(q-1)G.
For fixed prefix both tests increase in D by (2), so checking the
minimum possible D suffices.

## Large parameters

For R>=900 and D<qR write t=2D/R and m=q/R<=1/3. Then t^2>=R and
t>=30. Take d=D=Rt/2 and h=max(0,floor(7q^2/(Rt)-1/2)). Then
h+3/2>=7q^2/(Rt) and 0<=h<=7q^2/(Rt). If h is positive, q>=32 by
Rt<=7q^2, and h/q<=7/(3t) ensures 2h<=q-2. We have 1<G0=d/q<2R.
We check the three endpoints of (3).

* At 1 the left value divided by Q is at least
  (7/2)(1/2-1/90) - (4/3)(902/901)^2 - (14/90)(902/901) > 0.
  This uses h/q and h/(q(q-1)) both at most 7/90.
* At 2R the right value is at least
  1 - 1/1800 - (7/90)(3/2+1/1800)
    - (7/2)(32/31)(3+1/900)(1+1/1800)/30
    - 4(3/2+1/1800)^2/(3*901) > 0.
  In terms involving h we may use q/(q-1)<=32/31 when h>0.
* At G0 set U=H/G0=1+2mQ/t. The right value is
  1 - 2m/t - A U - B H(1+2m/t) - C U^2.
  The sum A U + C U^2 is at most
  (Q/R)(14m^2(1-3m)+16m^2/3) + 7/(12t) + 16/(9t) + 4/(3Q)
  since Q/t^2<=Q/R and m(1-3m)<=1/12. The cubic is at most 2/3
  by cubic_budget below. Also B H(1+2m/t) is at most
  (7/2)(32/31)(901/(900*30)+1/64)(1+1/45), using
  H/(Rt)=Q/(Rt)+1/(2q) and q>=32 if h>0.
  Substituting t>=30 and Q>=901 gives a strictly positive remainder.

This covers every R>=9 in the stated range without restrictions on the
length or arrangement of the suffix.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

set_option maxHeartbeats 2500000


def leftValue (Q A B C M u q d x : ℚ) : ℚ :=
  x * (x - 1) - A * x * (Q + x) - B * x * (x + 1) * (Q + x) -
    C * (Q + x) ^ 2 + M * (x + u) * (d - q * x)

def rightValue (Q A B C x : ℚ) : ℚ :=
  1 - 1 / x - A * (1 + Q / x) - B * (Q + x) * (1 + 1 / x) -
    C * (1 + Q / x) ^ 2

theorem left_chord (Q A B C M u q d lo x hi : ℚ) :
    (hi - lo) * leftValue Q A B C M u q d x -
      (hi - x) * leftValue Q A B C M u q d lo -
      (x - lo) * leftValue Q A B C M u q d hi =
    (hi - lo) * (x - lo) * (hi - x) *
      (B * (lo + x + hi) + A + B * (Q + 1) + C + M * q - 1) := by
  unfold leftValue
  ring

theorem right_chord (Q A B C lo x hi : ℚ) (hlo : 0 < lo) (hx : 0 < x) (hhi : 0 < hi) :
    (hi - lo) * rightValue Q A B C x -
      (hi - x) * rightValue Q A B C lo -
      (x - lo) * rightValue Q A B C hi =
    (hi - lo) * (x - lo) * (hi - x) *
      ((1 + A * Q + B * Q + 2 * C * Q) / (lo * x * hi) +
        C * Q ^ 2 * (lo * x + lo * hi + x * hi) / (lo ^ 2 * x ^ 2 * hi ^ 2)) := by
  unfold rightValue
  field_simp
  ring

private theorem chord_positive (f : ℚ → ℚ) (lo x hi : ℚ) (hl : lo ≤ x) (hu : x ≤ hi)
    (hf : 0 < f lo) (hg : 0 < f hi)
    (hc : 0 ≤ (hi - lo) * f x - (hi - x) * f lo - (x - lo) * f hi) : 0 < f x := by
  rcases hl.eq_or_lt with h | h
  · rwa [← h]
  have h1 := mul_nonneg (sub_nonneg.mpr hu) hf.le
  have h2 := mul_pos (sub_pos.mpr h) hg
  have h3 : 0 < (hi - lo) * f x := by linarith only [hc, h1, h2]
  exact pos_of_mul_pos_right h3 (sub_nonneg.mpr (hl.trans hu))

theorem left_positive (Q A B C M u q d lo x hi : ℚ)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hM : 1 ≤ M * q)
    (hp : 0 ≤ lo) (hl : lo ≤ x) (hu : x ≤ hi)
    (hf : 0 < leftValue Q A B C M u q d lo) (hg : 0 < leftValue Q A B C M u q d hi) :
    0 < leftValue Q A B C M u q d x := by
  apply chord_positive _ _ _ _ hl hu hf hg
  rw [left_chord]
  have h1 := sub_nonneg.mpr (hl.trans hu)
  have h2 := sub_nonneg.mpr hl
  have h3 := sub_nonneg.mpr hu
  have h4 : 0 ≤ lo + x + hi := by linarith
  have h5 : 0 ≤ B * (lo + x + hi) + A + B * (Q + 1) + C + M * q - 1 := by
    linarith only [hM, hA, hC, mul_nonneg hB h4,
      mul_nonneg hB (show 0 ≤ Q + 1 by linarith)]
  exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h5

theorem right_positive (Q A B C lo x hi : ℚ)
    (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : 0 < lo) (hl : lo ≤ x) (hu : x ≤ hi)
    (hf : 0 < rightValue Q A B C lo) (hg : 0 < rightValue Q A B C hi) :
    0 < rightValue Q A B C x := by
  have hx := lt_of_lt_of_le hp hl
  have hh := lt_of_lt_of_le hx hu
  apply chord_positive _ _ _ _ hl hu hf hg
  rw [right_chord _ _ _ _ _ _ _ hp hx hh]
  have h1 := sub_nonneg.mpr (hl.trans hu)
  have h2 := sub_nonneg.mpr hl
  have h3 := sub_nonneg.mpr hu
  positivity

theorem right_unbounded (Q C lo x : ℚ) (hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hp : 0 < lo) (hl : lo ≤ x) (hf : 0 < rightValue Q 0 0 C lo) :
    0 < rightValue Q 0 0 C x := by
  apply lt_of_lt_of_le hf
  simp only [rightValue, zero_mul, sub_zero]
  have hx := lt_of_lt_of_le hp hl
  gcongr

theorem cubic_budget (m : ℚ) (hm : 0 ≤ m) :
    14 * m ^ 2 * (1 - 3 * m) + 16 * m ^ 2 / 3 ≤ 2 / 3 := by
  have h : 0 ≤ (m - 58 / 189) ^ 2 * (42 * m + 58 / 9) := by positivity
  linarith only [h]

theorem endpoint_constants :
    (0 : ℚ) < 7/2 * (1/2 - 1/90) - 4/3 * (902/901)^2 - 14/90 * (902/901) ∧
    (0 : ℚ) < 1 - 1/1800 - (7/90) * (3/2 + 1/1800) -
      (7/2) * (32/31) * (3 + 1/900) * (1 + 1/1800) / 30 -
      4 * (3/2 + 1/1800)^2 / (3 * 901) ∧
    (0 : ℚ) < 1 - 1/45 - 901/900 * (2/3) - 7/360 - 16/270 - 4/2703 -
      (7/2) * (32/31) * (901/27000 + 1/64) * (1 + 1/45) := by
  norm_num

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.LongHead

