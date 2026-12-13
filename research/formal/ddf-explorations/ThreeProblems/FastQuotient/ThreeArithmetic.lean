import Mathlib

/-! Exact arithmetic for the three by six height-two quotient.
A base-eight digit records the excess over one in each of nine classes. -/

namespace FastQuotient.Three

def digit : ℕ → ℕ → ℕ
  | w,0 => w % 8
  | w,i+1 => digit (w/8) i

def pack (v : List ℕ) : ℕ := v.foldr (fun a z => a + 8*z) 0

def codes : ℕ → ℕ → List ℕ
  | 0,e => if e = 0 then [0] else []
  | n+1,e => (List.range (e+1)).flatMap fun a => (codes n (e-a)).map (fun z => a+8*z)

theorem pack_mem (v : List ℕ) : pack v ∈ codes v.length v.sum := by
  induction v with
  | nil => simp [pack,codes]
  | cons a v ih =>
    simp only [List.length_cons,List.sum_cons,codes,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨a,by omega,pack v,by simpa using ih,rfl⟩

theorem digit_pack (v : List ℕ) (small : ∀ a ∈ v, a < 8) (i : Fin v.length) :
    digit (pack v) i.val = v.get i := by
  induction v with
  | nil => exact Fin.elim0 i
  | cons a v ih =>
    have ha := small a (by simp)
    have tail : ∀ z ∈ v, z < 8 := fun z hz => small z (List.mem_cons_of_mem _ hz)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pack,digit,Nat.mod_eq_of_lt ha]
    · change digit ((a+8*pack v)/8) j.val = v.get j
      rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,Nat.zero_add]
      exact ih tail j

/-- Indices list missing one of the seven nonempty neighborhoods on three rows. -/
def col (m j : ℕ) := if j < m then j+2 else j+1

def mass (w i : ℕ) := digit w i+1
def y (m w j : ℕ) := if j=m then 0 else mass w (col m j)

def product (w : ℕ) := ((List.range 9).map (mass w)).prod

/-- These six numbers are the transversal product, four vertex-degree power
sums, and the mixed degree sum across edges with exponents two and one. -/
def data (m w : ℕ) : List ℕ :=
  let a := mass w 0
  let b := mass w 1
  let c := mass w 2
  let y1 := y m w 1
  let y2 := y m w 2
  let y3 := y m w 3
  let y4 := y m w 4
  let y5 := y m w 5
  let y6 := y m w 6
  let y7 := y m w 7
  let u := y1+y3+y5+y7
  let v := y2+y3+y6+y7
  let z := y4+y5+y6+y7
  let incoming := fun p => y1*a^p + y2*b^p + y3*(a+b)^p + y4*c^p +
    y5*(a+c)^p + y6*(b+c)^p + y7*(a+b+c)^p
  let outgoing := fun p => a*u^p + b*v^p + c*z^p
  let mixed := a*u^2*(y1*a + y3*(a+b) + y5*(a+c) + y7*(a+b+c)) +
    b*v^2*(y2*b + y3*(a+b) + y6*(b+c) + y7*(a+b+c)) +
    c*z^2*(y4*c + y5*(a+c) + y6*(b+c) + y7*(a+b+c))
  [product w,outgoing 2,incoming 2,outgoing 3,incoming 3,mixed]

def key (m w : ℕ) := (data m w).foldl (fun z t => 1048576*z+t) 0

def moves (m : ℕ) : List (List ℕ) :=
  if m=1 then [[0,1,2,3,4,5,6,7,8],[0,2,1,5,6,3,4,7,8]]
  else if m=3 then [[0,1,2,3,4,5,6,7,8],[1,0,2,4,3,5,7,6,8]]
  else [[0,1,2,3,4,5,6,7,8],[0,2,1,3,6,7,4,5,8],[1,0,2,4,3,5,6,8,7],[1,2,0,4,6,8,3,5,7],[2,0,1,6,3,7,4,8,5],[2,1,0,6,4,8,3,7,5]]

def move (p : List ℕ) (w : ℕ) := pack (p.map (digit w))
def canonical (m w : ℕ) := ((moves m).map (fun p => move p w)).foldl min w

private theorem fold_min_mem (a : ℕ) (v : List ℕ) : v.foldl min a = a ∨ v.foldl min a ∈ v := by
  induction v generalizing a with
  | nil => exact Or.inl rfl
  | cons h t ih =>
    rcases ih (min a h) with same | mem
    · by_cases le : a ≤ h
      · exact Or.inl (same.trans (min_eq_left le))
      · exact Or.inr (List.mem_cons.mpr (Or.inl (same.trans (min_eq_right (by omega)))))
    · exact Or.inr (List.mem_cons_of_mem _ mem)

theorem canonical_witness (m w : ℕ) :
    canonical m w = w ∨ ∃ p ∈ moves m, move p w = canonical m w := by
  rcases fold_min_mem w ((moves m).map (fun p => move p w)) with h|h
  · exact Or.inl h
  · exact Or.inr (List.mem_map.mp h)

def hash (m w : ℕ) := (key m w) % 1000000007

def checks (m : ℕ) (decode : ℕ → ℕ) (ws : List ℕ) :=
  ws.all (fun w => decode (hash m w) == canonical m w)

theorem checks_sound {m : ℕ} {decode : ℕ → ℕ} {ws : List ℕ} (ok : checks m decode ws = true)
    {u v : ℕ} (hu : u ∈ ws) (hv : v ∈ ws) (eq : data m u = data m v) : canonical m u = canonical m v := by
  have observe (w : ℕ) (hw : w ∈ ws) : decode (hash m w) = canonical m w :=
    eq_of_beq (List.all_eq_true.mp ok w hw)
  have e : hash m u = hash m v := congrArg (fun a : List ℕ => (a.foldl (fun z t => 1048576*z+t) 0) % 1000000007) eq
  exact (observe u hu).symm.trans ((congrArg decode e).trans (observe v hv))

end FastQuotient.Three

