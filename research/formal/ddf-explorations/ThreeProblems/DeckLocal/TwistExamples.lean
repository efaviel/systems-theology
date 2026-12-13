import DeckGraphs.Certificates
import DeckPaths.Rotor

/-! Explicit height-three alternatives for the fifteen-interior rotor.
The third construction uses one middle path vertex and takes the minimal
transitive closure from the three ports to the upper end of each arm. -/

namespace DeckLocal.Twist

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

inductive ArmRule
  | original | nested | reverseNested | middle | thin
  deriving DecidableEq,Repr

def coreRel (b : Bool) (x y : Nat) : Bool :=
  let i := x % 3
  let j := y % 3
  (x<3 && 3≤y && y<6 && i==j) ||
  (3≤x && x<6 && 6≤y && y<9 && i==j) ||
  (x<3 && 6≤y && y<9 && (i==j || j==(i+(if b then 2 else 1))%3))

def lower (x : Nat) : Bool := x<3 || x==12 || x==13
def upper (x : Nat) : Bool := (9≤x && x≤11) || x==14

def pathEdge (x y : Nat) : Bool :=
  (x<3 && y==x+9) || (x∈[12,13] && y==x-2) || (x==13 && y==14)

def sample (mode : ArmRule) (b : Bool) (x y : Nat) : Bool :=
  coreRel b x y ||
  match mode with
  | .original | .thin =>
    (lower x && upper y && (if mode==.thin then pathEdge x y else !(pathEdge x y))) ||
      (mode==.original && (x==12 || x==13) && (3≤y && y<9))
  | .nested =>
    ((3≤x && x<6 && 9≤y && y≤11) && x-3==y-9) ||
    ((x<3 && 9≤y && y≤11) && x==y-9) ||
    ((9≤x && x≤11 && 6≤y && y<9) && x-9==y-6) ||
    (((x==12 && y==10) || (x==13 && y==11)) ||
      (x==12 && y==7) || (x==13 && y==8) || (x==13 && y==14))
  | .reverseNested =>
    ((3≤x && x<6 && 9≤y && y≤11) && x-3==y-9) ||
    ((x<3 && 9≤y && y≤11) && x==y-9) ||
    ((9≤x && x≤11 && 6≤y && y<9) && x-9==y-6) ||
    ((x==10 && y==12) || (x==11 && y==13) ||
      (x==4 && y==12) || (x==5 && y==13) ||
      (x==1 && y==12) || (x==2 && y==13) ||
      (x==14 && y==13))
  | .middle =>
    (x<3 && 9≤y && y≤11 && x==y-9) ||
    (9≤x && x≤11 && 6≤y && y<9 && x-9==y-6) ||
    ((x==12 && y==10) || (x==13 && y==11) || (x==12 && y==7) ||
      (x==13 && y==8) || (x==13 && y==14))

def bounded (mode : ArmRule) (b : Bool) (x y : Fin 17) : Prop :=
  x.val<y.val ∧ (x=0 ∨ y=16) ∨
    0<x.val ∧ x.val<16 ∧ 0<y.val ∧ y.val<16 ∧ sample mode b (x.val-1) (y.val-1) = true

instance (mode : ArmRule) (b : Bool) : DecidableRel (bounded mode b) := fun x y => by
  unfold bounded
  infer_instance

def front (r : Nat → Nat → Bool) (n : Nat) (x : Nat) : Nat :=
  (List.range n).foldl (fun z y => if r x y then z ||| (1 <<< y) else z) 0

private def choices (r : Nat → Nat → Bool) (x y z : Nat) : Nat :=
  (if r x z then 1 else if r z x then 2 else 0) + 3*(if r y z then 1 else if r z y then 2 else 0)

def thirdPrice (a b c d : Bool) : Nat :=
  let i := if a then 1 else if b then 2 else 0
  let j := if c then 1 else if d then 2 else 0
  let entries : Array Nat := #[1,7,11,19,43,5,31,2,17]
  entries[i+3*j]?.getD 0

def quickScore (r : Nat → Nat → Bool) (n k : Nat) : Nat := Id.run do
  let mut sum := 0
  let tab := #[1,7,11,19,43,5,31,2,17]
  for x in [:n] do
    for y in [:n] do
      let mut point := 0
      for z in [:n] do
        point := point + tab[choices r x y z]!
      let a := if r x y then 3 else if r y x then 9 else 11
      sum := sum + a*point^k
  return sum

def checkMoments (r : Bool → Nat → Nat → Bool) (n : Nat) : List (Nat × Int) :=
  (List.range 8).map fun k => (k,(quickScore (r false) n k : Int) - quickScore (r true) n k)

#eval checkMoments (fun b x y => (DeckPaths.row b x).testBit y) 17
#eval [ArmRule.original,.thin,.nested,.reverseNested,.middle].map (fun m => (m,checkMoments (sample m) 15))

/-- Count the printed local degree pattern of the first unresolved card:
four sinks receiving three arrows, one receiving four, and four sources
with respective outdegrees 3, 4, 4 and 5. -/
def chosenMasks : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 =>
    if k+1>n+1 then [] else chosenMasks n (k+1) ++ (chosenMasks n k).map (fun s => s ||| (1 <<< n))

def bits (s : Nat) : Nat := (List.range 18).countP s.testBit

def signature (n : Nat) (r : Nat → Nat → Bool) (k : Nat) : Nat × Nat := Id.run do
  let keys := (List.range n).toArray
  let inn := keys.map (front (fun x y => r y x) n)
  let out := keys.map (front r n)
  let pc := ((List.range (1 <<< n)).map bits).toArray
  let mut count := 0
  let mut entire := 0
  for set in chosenMasks n k do
    let mut profile := 0
    let mut total := 0
    for x in keys do
      if set.testBit x then
        let a := pc[set &&& inn[x]!]!
        let b := pc[set &&& out[x]!]!
        let index := if a==0 && b==3 then 0 else if a==0 && b==4 then 1 else if b==0 && a==3 then 2 else
          if b==0 && a==4 then 3 else if b==0 && a==5 then 4 else 5
        profile := profile + (1 <<< (4*index))
        total := total + (if a==0 && b==0 then 1 else 3^(23*a+b))
    if profile==0x12114 || profile==0x14121 then count:=count+1
    entire := entire + total^3
  return (count,entire)

#eval signature 17 (fun x y => (DeckPaths.row false x).testBit y) 9 |>.1
#eval signature 17 (fun x y => (DeckPaths.row true x).testBit y) 9 |>.1

#eval [ArmRule.original,.thin,.nested,.reverseNested,.middle].map fun m =>
  let x := signature 15 (sample m false) 9
  let y := signature 15 (sample m true) 9
  (m,x.1,y.1,x.2==y.2)

def codeProfile (out inn : Array Nat) (pc : Array Nat) (n mask : Nat) : Nat :=
  (List.range n).foldl (fun total i =>
    if mask.testBit i then
      let a := pc[mask &&& inn[i]!]!
      let b := pc[mask &&& out[i]!]!
      total + 9^(a*10+b)
    else total) 0

def degreeBuckets (r : Nat → Nat → Bool) (n k : Nat) : Std.TreeMap Nat Nat := Id.run do
  let out := (List.range n).toArray.map (front r n)
  let inn := (List.range n).toArray.map (front (fun i j => r j i) n)
  let pc := ((List.range (1 <<< n)).map bits).toArray
  let mut buckets : Std.TreeMap Nat Nat := {}
  for s in chosenMasks n k do
    let key := codeProfile out inn pc n s
    buckets := buckets.insert key (buckets.getD key 0 + 1)
  return buckets

def firstDifference (r : Bool → Nat → Nat → Bool) (n k : Nat) : Option (Nat × Nat × Nat) :=
  let a := degreeBuckets (r false) n k
  let b := degreeBuckets (r true) n k
  let diffs := a.toList.filter (fun p => b.getD p.1 0 ≠ p.2)
  diffs.head?.map (fun p => (p.1,p.2,b.getD p.1 0))

#eval firstDifference (sample .thin) 15 9
#eval firstDifference (sample .middle) 15 9

end DeckLocal.Twist
