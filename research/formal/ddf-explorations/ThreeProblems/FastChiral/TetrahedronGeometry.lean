import FastChiral.Transversal

namespace FastChiral.Tetrahedron

abbrev End := Option (Fin 3)
abbrev Edge := Fin 3 × Bool

/-- For coordinate i, false represents the edge joining the central vertex
to i. True represents its opposite edge between the other two vertices. -/
def incident : End → Edge → Bool
  | none,(_,b) => !b
  | some a,(i,b) => if b then a != i else a == i

def third (a i : Fin 3) : Fin 3 := ⟨(6-a.val-i.val)%3,Nat.mod_lt _ (by decide)⟩

def change (a : End) (e : Edge) : Edge :=
  match a with
  | none => e
  | some j => (third j e.1, if e.1=j then e.2 else !e.2)

private theorem change_twice : ∀ a e, change a (change a e)=e := by decide +kernel

def edgeChange (a : End) : Equiv.Perm Edge := ⟨change a, change a, change_twice a, change_twice a⟩

def endChange (a : End) := Equiv.swap none a

@[simp] theorem change_incident : ∀ a p e, incident (endChange a p) (edgeChange a e)=incident p e := by
  decide +kernel

/-- Every transversal of the three opposite-edge pairs is a tetrahedral
vertex star or the complement of a vertex star. -/
private theorem transversal_star : ∀ a : Fin 3 → Bool, ∃ p : End, ∃ c : Bool,
    ∀ i t, incident p (i,t)=c ↔ t=a i := by decide +kernel

def shifted (p q : End) (f : Equiv.Perm Edge) :=
  ((edgeChange p).trans f).trans (edgeChange q)

private theorem color_rule : ∀ x y a b : Bool,
    ((!x)=a ↔ (!y)=b) → y = if a=b then x else !x := by decide +kernel

/-- Rechoosing a central vertex on each end reduces an arbitrary edge
bijection to two independent permutations, with one global choice of
whether the central stars are matched or interchanged with complements. -/
theorem normalize (f : Equiv.Perm Edge) : ∃ p q : End, ∃ c : Bool,
    ∀ e : Edge, (shifted p q f e).2 = if c then !e.2 else e.2 := by
  obtain ⟨a,b,ab⟩ := FastChiral.commonTransversal f
  obtain ⟨p,s,ps⟩ := transversal_star a
  obtain ⟨q,t,qt⟩ := transversal_star b
  refine ⟨p,q,decide (s≠t),?_⟩
  intro e
  let h := edgeChange p e
  have step : incident p h=s ↔ incident q (f h)=t :=
    (ps h.1 h.2).trans ((ab h.1 h.2).symm.trans (qt (f h).1 (f h).2).symm)
  have low : incident p h = !e.2 := by
    have z := change_incident p none e
    simpa [endChange,h,incident] using z
  have high : incident q (f h) = !(shifted p q f e).2 := by
    have z := change_incident q q (f h)
    simpa [endChange,h,shifted,incident] using z.symm
  rw [low,high] at step
  have rule := color_rule _ _ _ _ step
  split_ifs at rule ⊢ <;> simp_all

inductive Vertex where
  | low (a : End)
  | mid (e : Edge)
  | high (a : End)
  deriving DecidableEq,Fintype

/-- The upper tetrahedron reads edge names through f. The only other
possible arrows go directly from the lower to the upper tetrahedron. -/
def raw (f : Equiv.Perm Edge) (B : End → End → Prop) : Vertex → Vertex → Prop
  | .low a,.mid e => incident a e=true
  | .mid e,.high a => incident a (f e)=true
  | .low a,.high b => B a b
  | _,_ => False

def changeVertex (p q : End) : Equiv.Perm Vertex where
  toFun
    | .low a => .low (endChange p a)
    | .mid e => .mid (edgeChange p e)
    | .high b => .high (endChange q b)
  invFun
    | .low a => .low (endChange p a)
    | .mid e => .mid (edgeChange p e)
    | .high b => .high (endChange q b)
  left_inv z := by
    cases z <;> simp [endChange,edgeChange,change_twice]
  right_inv z := by
    cases z <;> simp [endChange,edgeChange,change_twice]

def changedBoundary (p q : End) (B : End → End → Prop) (a b : End) : Prop :=
  B (endChange p a) (endChange q b)

def changeIso (f : Equiv.Perm Edge) (B : End → End → Prop) (p q : End) :
    raw f B ≃r raw (shifted p q f) (changedBoundary p q B) where
  toEquiv := changeVertex p q
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp only [changeVertex,Equiv.coe_fn_mk,raw,change_incident]
    case low.high i j => simp [changedBoundary,endChange]
    case mid.high e j =>
      have et : edgeChange p (edgeChange p e)=e := change_twice p e
      simp [shifted,et]

#print axioms normalize
#print axioms changeIso

end FastChiral.Tetrahedron
