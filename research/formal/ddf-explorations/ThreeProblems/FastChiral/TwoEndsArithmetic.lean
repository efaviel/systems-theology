import FastChiral.TwoEndsModel

namespace FastChiral.TwoEnds

def bothReach (T : Table) (i : Bool) := T (some i) none + T none none

def cell (T : Table) (B : Boundary) (i j : Bool) := T (some i) (some j) + (B i j).toNat

def row (T : Table) (B : Boundary) (i : Bool) :=
  cell T B i false + cell T B i true + bothReach T i + T none (some false) + T none (some true)

def twoSum (f : Bool → Nat) := f false + f true

structure PairData (p d q e : Bool → Nat) : Prop where
  sumP : twoSum p=twoSum q
  prodP : twoSum (fun i => (p i)^2)=twoSum (fun i => (q i)^2)
  sumD : twoSum d=twoSum e
  prodD : twoSum (fun i => (d i)^2)=twoSum (fun i => (e i)^2)
  mixed : twoSum (fun i => p i*d i)=twoSum (fun i => q i*e i)

private theorem unordered {a b c d : Nat} (linear : a+b=c+d) (quadratic : a^2+b^2=c^2+d^2) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  zify at linear quadratic
  have z : 2*((a : Int)-c)*(a-d)=0 := by
    linear_combination quadratic - ((b : Int)+c+d-a)*linear
  rcases mul_eq_zero.mp z with mul|zero
  · rcases mul_eq_zero.mp mul with two|zero
    · norm_num at two
    · exact .inl ⟨by omega,by omega⟩
  · exact .inr ⟨by omega,by omega⟩

def turn (b : Bool) : Equiv.Perm Bool :=
  if b then Equiv.swap false true else Equiv.refl _

private theorem decode {x y z t K : Nat} (xz : x*K+z=y*K+t) (lz : z<K) (lt : t<K) :
    x=y ∧ z=t := by
  have h := congrArg (· % K) xz
  simp [Nat.add_mod,Nat.mod_eq_of_lt lz,Nat.mod_eq_of_lt lt] at h
  obtain rfl := h
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel xz),rfl⟩

theorem simultaneous {p d q e : Bool → Nat} (h : PairData p d q e) :
    ∃ b : Bool,∀ i, p i=q (turn b i) ∧ d i=e (turn b i) := by
  let K := 1+d false+d true+e false+e true
  let l := fun i => p i*K+d i
  let r := fun i => q i*K+e i
  have lin : l false+l true=r false+r true := by
    calc
      _ = twoSum p*K+twoSum d := by dsimp [l,twoSum]; ring
      _ = twoSum q*K+twoSum e := by rw [h.sumP,h.sumD]
      _ = _ := by dsimp [r,twoSum]; ring
  have sq : (l false)^2+(l true)^2=(r false)^2+(r true)^2 := by
    calc
      _ = twoSum (fun i => (p i)^2)*K^2 + 2*K*twoSum (fun i => p i*d i) + twoSum (fun i => (d i)^2) := by dsimp [l,twoSum]; ring
      _ = twoSum (fun i => (q i)^2)*K^2 + 2*K*twoSum (fun i => q i*e i) + twoSum (fun i => (e i)^2) := by rw [h.prodP,h.mixed,h.prodD]
      _ = _ := by dsimp [r,twoSum]; ring
  have dj (i) : d i<K := by cases i <;> dsimp [K] <;> omega
  have ej (i) : e i<K := by cases i <;> dsimp [K] <;> omega
  rcases unordered lin sq with ⟨f,t⟩|⟨f,t⟩
  · exact ⟨false,fun i => by cases i; exact decode f (dj _) (ej _); exact decode t (dj _) (ej _)⟩
  · exact ⟨true,fun i => by cases i; exact decode f (dj _) (ej _); exact decode t (dj _) (ej _)⟩

private theorem unpackCell {x y : Nat} {v w : Bool} (h : x+v.toNat=y+w.toNat)
    (vx : 0<x → v=true) (wy : 0<y → w=true) : x=y ∧ v=w := by
  cases v <;> cases w <;> simp_all

/-- Matching the marked populations and extremal degrees aligns every
incidence class and every optional extremal comparison. -/
theorem mirrorData {T : Table} {B : Boundary} (law : Lawful T B)
    (data : PairData (bothReach T) (row T B) (bothReach (Function.swap T))
      (row (Function.swap T) (Function.swap B))) :
    ∃ z : Bool,
      (∀ a b,T a b=T (b.map (turn z)) (a.map (turn z))) ∧
      (∀ i j,B i j=B (turn z j) (turn z i)) := by
  obtain ⟨z,match'⟩ := simultaneous data
  have m (i) : T (some i) none=T none (some (turn z i)) := by
    have h := (match' i).1
    simpa [bothReach,Function.swap] using h
  have total : T (some false) none+T (some true) none=T none (some false)+T none (some true) := by
    have g := data.sumP
    simp only [twoSum,bothReach,Function.swap] at g
    omega
  have w (i) : cell T B i false + cell T B i true =
      cell T B false (turn z i) + cell T B true (turn z i) := by
    have g := (match' i).2
    have p := (match' i).1
    unfold row at g
    change cell T B i false+cell T B i true+bothReach T i+_+_=
      cell T B false (turn z i)+cell T B true (turn z i)+bothReach (Function.swap T) (turn z i)+_+_ at g
    simp only [Function.swap] at g
    omega
  have swapped (i j) : cell T B i j=cell T B (turn z j) (turn z i) := by
    have h0 := w false
    have h1 := w true
    cases z <;> cases i <;> cases j <;> simp_all [turn] <;> omega
  have values (i j) := unpackCell (swapped i j) (law _ _) (law _ _)
  refine ⟨z,?_,fun i j => (values i j).2⟩
  rintro (_|i) (_|j)
  · rfl
  · change T none (some j)=T (some (turn z j)) none
    rw [m]
    cases z <;> cases j <;> rfl
  · exact m i
  · exact (values i j).1

#print axioms simultaneous
#print axioms mirrorData

end FastChiral.TwoEnds
