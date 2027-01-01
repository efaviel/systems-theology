import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PaperSeven

/-- A triple seen from its first coordinate. All masses are in units of 1 / scale. -/
structure Port where
  v : Nat
  x : Nat
  y : Nat
  a : Nat

abbrev Weight := Nat → Nat

def hit (s : Nat → Bool) (p : Port) : Nat :=
  (if s p.x then p.a else 0) + (if s p.y then p.a else 0) +
  (if s p.x && s p.y then p.a else 0)

def price (j : Nat) (p : Port) : Nat :=
  (if p.x = j then p.a else 0) + (if p.y = j then p.a else 0)

def view (s : Finset Nat) (x : Nat) : Bool := decide (x ∈ s)
def mates (p : Port) (x : Nat) : Bool := decide (x = p.x) || decide (x = p.y)

def total (ps : List Port) (f : Port → Nat) : Nat :=
  (ps.map f).sum

def admissible (ps : List Port) (s : Finset Nat) : Prop :=
  ∀ p ∈ ps, p.x ∈ s → p.y ∈ s → s = {p.x,p.y}

def conditionOne (ps : List Port) (w : Weight) (labels : List Nat) : Prop :=
  ∀ s : Finset Nat, (∀ j ∈ s, j ∈ labels) → admissible ps s →
    total ps (hit (view s)) ≤ ∑ j ∈ s, w j

theorem hit_pow (p : Port) (s : Nat → Bool) :
    hit s p = (2 ^ ((s p.x).toNat + (s p.y).toNat) - 1) * p.a := by
  unfold hit
  cases s p.x <;> cases s p.y <;> simp
  omega

theorem hit_finset (p : Port) (s : Finset Nat) (hxy : p.x ≠ p.y) :
    hit (view s) p = (2 ^ (({p.x,p.y} : Finset Nat) ∩ s).card - 1) * p.a := by
  rw [hit_pow]
  by_cases hx : p.x ∈ s <;> by_cases hy : p.y ∈ s <;>
    simp [view, hx, hy, hxy, Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem]

theorem reward (v a : Nat) (s : Finset Nat) :
    (∑ j ∈ s, if v = j then a else 0) = (if v ∈ s then a else 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, ih]
    by_cases h : v = j
    · subst v
      simp [hj]
    · simp [h]

theorem additive (ps : List Port) (s : Finset Nat)
    (none : ∀ p ∈ ps, ¬(p.x ∈ s ∧ p.y ∈ s)) :
    total ps (hit (view s)) = ∑ j ∈ s, total ps (price j) := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    have nodouble := none p (by simp)
    have one : hit (view s) p = ∑ j ∈ s, price j p := by
      simp [hit, view, price, Finset.sum_add_distrib, nodouble, reward]
    simp only [total, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at *
    rw [one, ih (fun q hq => none q (List.mem_cons_of_mem _ hq))]

def localCheck (ps : List Port) (w : Weight) (labels : List Nat) : Bool :=
  labels.all (fun j => decide (total ps (price j) ≤ w j)) &&
  ps.all (fun p => decide (p.x ≠ p.y) &&
    decide (total ps (hit (mates p)) ≤ w p.x + w p.y))

theorem local_sound {ps : List Port} {w : Weight} {labels : List Nat}
    (ok : localCheck ps w labels = true) : conditionOne ps w labels := by
  simp only [localCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  intro s hs ha
  by_cases h : ∃ p ∈ ps, p.x ∈ s ∧ p.y ∈ s
  · obtain ⟨p,hp,hx,hy⟩ := h
    rw [ha p hp hx hy]
    obtain ⟨hne,hb⟩ := ok.2 p hp
    have same : view {p.x,p.y} = mates p := by
      funext x
      simp [view, mates]
    rw [same]
    simpa [hne] using hb
  · rw [additive ps s (fun p hp hxy => h ⟨p,hp,hxy⟩)]
    exact Finset.sum_le_sum (fun j hj => ok.1 j (hs j hj))

structure Triangle where
  i : Nat
  j : Nat
  k : Nat
  a : Nat
  b : Nat
  c : Nat

def Triangle.ports (t : Triangle) : List Port :=
  [⟨t.i,t.j,t.k,t.a⟩, ⟨t.j,t.i,t.k,t.b⟩, ⟨t.k,t.i,t.j,t.c⟩]

structure Table where
  n : Nat
  anchor : Nat
  scale : Nat
  ws : List Nat
  ts : List Triangle

def Table.labels (d : Table) := (List.range d.n).map Nat.succ
def Table.w (d : Table) (j : Nat) := d.ws[j]?.getD 0
def Table.fan (d : Table) (v : Nat) :=
  (d.ts.flatMap Triangle.ports).filter (fun p => p.v == v)
def Table.offset (d : Table) (v : Nat) := if v = d.anchor then d.scale else 0

def Table.check (d : Table) : Bool :=
  decide (0 < d.scale) && d.labels.all (fun v =>
    decide (0 < d.w v) &&
    decide (d.w v = d.offset v + total (d.fan v) Port.a) &&
    localCheck (d.fan v) d.w d.labels)

def Table.valid (d : Table) : Prop :=
  0 < d.scale ∧ ∀ v ∈ d.labels,
    0 < d.w v ∧ d.w v = d.offset v + total (d.fan v) Port.a ∧
    conditionOne (d.fan v) d.w d.labels

theorem Table.sound (d : Table) (h : d.check = true) : d.valid := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h.2 v hv
  exact ⟨h₁,h₂,local_sound h₃⟩

end PaperSeven
