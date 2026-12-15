module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelDual

/-!
# Exhausting the three-pair choices of a four-bit SIC

In the joint eigenbasis of the two half-shifts, a covariant table needs
only the four low-index representatives. The four fields of a Block are
the diagonal, the 01 and 23 entries, the 02 and 13 entries, and the 03
and 12 entries. Complex entries use consecutive real and imaginary parts.
Each observable below is an unnormalized Walsh coefficient. A mask is
the sum of the bit weights, with the low bit on the right.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Cover
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

structure Four where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Four.add (x y : Four) : Four := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def zero : Four := ⟨0,0,0,0⟩

structure Block where
  diag : Four
  x : Four
  z : Four
  both : Four
  deriving DecidableEq

def Block.add (A B : Block) : Block :=
  ⟨A.diag.add B.diag,A.x.add B.x,A.z.add B.z,A.both.add B.both⟩

structure Orbit where
  p : Block
  q : Block
  r : Block
  s : Block

abbrev G := ℤ × ℤ
def norm (x : G) := x.1*x.1+x.2*x.2
def pivot (a : ℤ) (x y z : G) : G :=
  (a*z.1-x.1*y.1-x.2*y.2,a*z.2-x.1*y.2+x.2*y.1)

/-- Fraction-free Hermitian elimination. A positive first pivot
reduces the test to the scaled three-by-three Schur complement. -/
def test (M : Block) : Bool :=
  let a := M.diag.a - 10
  let b := (M.x.a,M.x.b)
  let c := (M.z.a,M.z.b)
  let d := (M.both.a,M.both.b)
  let e := a*(M.diag.b-10)-norm b
  let f := pivot a b c (M.both.c,M.both.d)
  let g := pivot a b d (M.z.c,M.z.d)
  let j := a*(M.diag.c-10)-norm c
  let k := pivot a c d (M.x.c,M.x.d)
  let l := a*(M.diag.d-10)-norm d
  let h := e*j-norm f
  decide (0 < a ∧ 0 < e ∧ 0 < h ∧ norm (pivot e f g k) < h*(e*l-norm g))

def total (o : Orbit) (f : Block → Four) :=
  ((f o.p).add (f o.q)).add ((f o.r).add (f o.s))

def first (o : Orbit) (f : Block → Four) :=
  (f o.p).add (f o.r) == (f o.q).add (f o.s)

def second (o : Orbit) (f : Block → Four) :=
  (f o.p).add (f o.q) == (f o.r).add (f o.s)

def invisible (o : Orbit) : ℕ → Bool
  | 3 => first o Block.x
  | 5 => (o.p.diag.add o.s.diag == o.q.diag.add o.r.diag)
  | 6 => second o Block.x
  | 9 => first o Block.z
  | 10 => total o Block.both == zero
  | 12 => second o Block.z
  | _ => false

def singles (o : Orbit) : Bool :=
  total o Block.diag == zero && first o Block.diag && second o Block.diag &&
  total o Block.x == zero && total o Block.z == zero

def target : Orbit :=
  ⟨⟨⟨10000,10000,42361,10000⟩,⟨7071,7071,14553,-14553⟩,⟨14553,-14553,-7071,-7071⟩,⟨0,-10000,0,-20582⟩⟩,
   ⟨⟨42361,10000,10000,10000⟩,⟨-14553,14553,7071,7071⟩,⟨14553,14553,7071,-7071⟩,⟨0,20582,0,-10000⟩⟩,
   ⟨⟨10000,10000,10000,42361⟩,⟨7071,-7071,14553,14553⟩,⟨-7071,7071,-14553,-14553⟩,⟨-20582,0,-10000,0⟩⟩,
   ⟨⟨10000,42361,10000,10000⟩,⟨-14553,-14553,7071,-7071⟩,⟨-7071,-7071,14553,-14553⟩,⟨-10000,0,20582,0⟩⟩⟩

def alt0 : Orbit :=
  ⟨⟨⟨3314,-3273,-956,4104⟩,⟨14,-2001,1432,2302⟩,⟨-1146,2276,2165,-537⟩,⟨655,-2767,1532,7478⟩⟩,
   ⟨⟨-3314,3273,956,-4104⟩,⟨-14,2001,-1432,-2302⟩,⟨1146,-2276,-2165,537⟩,⟨2901,-6641,-662,-1418⟩⟩,
   ⟨⟨-3314,3273,956,-4104⟩,⟨-14,2001,-1432,-2302⟩,⟨1146,-2276,-2165,537⟩,⟨5689,-1113,-508,572⟩⟩,
   ⟨⟨3314,-3273,-956,4104⟩,⟨14,-2001,1432,2302⟩,⟨-1146,2276,2165,-537⟩,⟨-2689,-1403,-4846,-4680⟩⟩⟩

def alt1 : Orbit :=
  ⟨⟨⟨0,0,0,0⟩,⟨361,-1121,2179,3832⟩,⟨-844,-334,2490,-1489⟩,⟨1684,386,1152,1558⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-2141,-3711,359,-822⟩,⟨-5532,2912,-164,321⟩,⟨-5046,-1246,812,252⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-361,1121,-2179,-3832⟩,⟨3364,-2804,-784,1457⟩,⟨1364,1102,1906,-586⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨2141,3711,-359,822⟩,⟨3012,226,-1542,-289⟩,⟨1998,-242,-3870,-1224⟩⟩⟩

def alt2 : Orbit :=
  ⟨⟨⟨0,0,0,0⟩,⟨0,-5320,0,5778⟩,⟨0,5778,8822,0⟩,⟨3401,3557,12017,8565⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨0,-5778,0,-5320⟩,⟨0,-5778,-8822,0⟩,⟨12017,-8565,-3401,3557⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨0,5320,0,-5778⟩,⟨0,-8822,5778,0⟩,⟨8565,-12017,3557,-3401⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨0,5778,0,5320⟩,⟨0,8822,-5778,0⟩,⟨3557,3401,-8565,-12017⟩⟩⟩

def alt3 : Orbit :=
  ⟨⟨⟨2127,-1949,-1348,1759⟩,⟨6,-1577,-26,758⟩,⟨-1720,-2119,2611,521⟩,⟨-1979,811,1349,3254⟩⟩,
   ⟨⟨-2127,1949,1348,-1759⟩,⟨-6,1577,26,-758⟩,⟨-1040,1687,393,795⟩,⟨-633,-2617,1633,-1344⟩⟩,
   ⟨⟨-2127,1949,1348,-1759⟩,⟨-6,1577,26,-758⟩,⟨2300,-807,-1553,989⟩,⟨3905,827,531,348⟩⟩,
   ⟨⟨2127,-1949,-1348,1759⟩,⟨6,-1577,-26,758⟩,⟨460,1239,-1451,-2305⟩,⟨-1293,979,-3513,-2258⟩⟩⟩

def alt4 : Orbit :=
  ⟨⟨⟨2699,-479,-1497,2375⟩,⟨1598,-1855,-273,2750⟩,⟨4,-669,1175,-1015⟩,⟨-1761,446,2338,2058⟩⟩,
   ⟨⟨-2699,479,1497,-2375⟩,⟨644,-1055,-581,-574⟩,⟨-4,669,-1175,1015⟩,⟨-429,-3502,-114,-360⟩⟩,
   ⟨⟨-2699,479,1497,-2375⟩,⟨-1598,1855,273,-2750⟩,⟨1204,-2039,307,2145⟩,⟨4055,1310,288,906⟩⟩,
   ⟨⟨2699,-479,-1497,2375⟩,⟨-644,1055,581,574⟩,⟨-1204,2039,-307,-2145⟩,⟨-1865,1746,-2512,-2604⟩⟩⟩

def alt5 : Orbit :=
  ⟨⟨⟨0,0,0,0⟩,⟨-2403,620,3486,7025⟩,⟨4262,11257,7198,-2028⟩,⟨7555,5223,7599,2830⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨2403,-620,-3486,-7025⟩,⟨-8864,-15861,350,7350⟩,⟨-12709,-12543,-317,6232⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-3121,-1242,2452,-4893⟩,⟨-574,-1947,4880,-2446⟩,⟨1077,1443,2091,-4706⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨3121,1242,-2452,4893⟩,⟨5176,6551,-12428,-2876⟩,⟨4077,5877,-9373,-4356⟩⟩⟩

def alt6 : Orbit :=
  ⟨⟨⟨0,0,0,0⟩,⟨-6087,-59,984,7012⟩,⟨1366,15408,6656,-260⟩,⟨6461,7853,5541,5509⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨6087,59,-984,-7012⟩,⟨-1366,-15408,-6656,260⟩,⟨12043,-14343,-1795,5067⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-6087,59,984,-7012⟩,⟨-260,-6656,15408,-1366⟩,⟨5509,-5541,7853,-6461⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨6087,-59,-984,7012⟩,⟨260,6656,-15408,1366⟩,⟨5067,1795,-14343,-12043⟩⟩⟩

def alt7 : Orbit :=
  ⟨⟨⟨0,0,0,0⟩,⟨-1086,-493,3990,9744⟩,⟨606,2925,5464,-1712⟩,⟨5364,3007,1483,1455⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨4168,-9733,-5250,-334⟩,⟨-606,-2925,-5464,1712⟩,⟨-9836,-8253,-3237,3355⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-2264,353,3522,-9236⟩,⟨-822,-3875,3320,74⟩,⟨1648,1451,3695,-5021⟩⟩,
   ⟨⟨0,0,0,0⟩,⟨-818,9873,-2262,-174⟩,⟨822,3875,-3320,-74⟩,⟨2824,3795,-1941,211⟩⟩⟩

def alt8 : Orbit :=
  ⟨⟨⟨818,-3515,-362,2643⟩,⟨-621,-3572,2640,275⟩,⟨-2081,-162,2978,-386⟩,⟨-198,-449,3001,5152⟩⟩,
   ⟨⟨-818,3515,362,-2643⟩,⟨621,3572,-2640,-275⟩,⟨1443,-2614,772,1912⟩,⟨-1292,-4081,1,-1220⟩⟩,
   ⟨⟨-818,3515,362,-2643⟩,⟨-219,-906,-1616,-1255⟩,⟨2081,162,-2978,386⟩,⟨2534,3265,-367,1234⟩⟩,
   ⟨⟨818,-3515,-362,2643⟩,⟨219,906,1616,1255⟩,⟨-1443,2614,-772,-1912⟩,⟨-1044,1265,-2635,-5166⟩⟩⟩

def alt9 : Orbit :=
  ⟨⟨⟨568,-3598,1616,3303⟩,⟨-3273,-7702,-2418,13383⟩,⟨720,8940,2324,307⟩,⟨-1981,8725,370,12800⟩⟩,
   ⟨⟨-568,3598,-1616,-3303⟩,⟨1379,-6212,-4088,-4095⟩,⟨-720,-8940,-2324,-307⟩,⟨-2467,-8679,96,2820⟩⟩,
   ⟨⟨-568,3598,-1616,-3303⟩,⟨2563,2218,2476,-13875⟩,⟨-720,-8940,-2324,-307⟩,⟨2727,-4661,2340,-6270⟩⟩,
   ⟨⟨568,-3598,1616,3303⟩,⟨-669,11696,4030,4587⟩,⟨720,8940,2324,307⟩,⟨1721,4615,-2806,-9350⟩⟩⟩

def checked (o : Orbit) : Bool :=
  o.p != ⟨zero,zero,zero,zero⟩ && singles o &&
  test (target.p.add o.p) && test (target.q.add o.q) &&
  test (target.r.add o.r) && test (target.s.add o.s)

def candidates := [alt0,alt1,alt2,alt3,alt4,alt5,alt6,alt7,alt8,alt9]

theorem checked_all : candidates.all checked = true := by decide +kernel

def masks : Fin 6 → ℕ := ![3,5,6,9,10,12]

def triangle (a b c : ℕ) : Bool := (a ||| b ||| c) != 15

def analytic (a b c : ℕ) : Bool :=
  (a == 3 && b == 5 && c == 9) ||
  (a == 5 && b == 6 && c == 9) ||
  (a == 5 && b == 9 && c == 10)

def agrees (a b c : ℕ) (o : Orbit) := invisible o a && invisible o b && invisible o c

theorem exhaustive : ∀ i j k : Fin 6, i < j → j < k →
    triangle (masks i) (masks j) (masks k) ||
    analytic (masks i) (masks j) (masks k) ||
    candidates.any (agrees (masks i) (masks j) (masks k)) := by decide +kernel

theorem three (i j k : Fin 6) (a : i < j) (b : j < k)
    (spans : triangle (masks i) (masks j) (masks k) = false)
    (ordinary : analytic (masks i) (masks j) (masks k) = false) :
    ∃ o, checked o = true ∧ agrees (masks i) (masks j) (masks k) o = true := by
  have t := exhaustive i j k a b
  simp only [spans,ordinary,Bool.false_or,List.any_eq_true] at t
  obtain ⟨o,h,w⟩ := t
  exact ⟨o,List.all_eq_true.mp checked_all o h,w⟩

end DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Cover
end
