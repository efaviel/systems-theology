"""Emit the finite Lean tables from the independently checked integer data."""
import json
from VerifyMoments import BASE, DEGREES, HERE, POINTS, certificate, modular_tests


def arr(items):
    return "#[" + ",".join(map(str,items)) + "]"


def pairs(items):
    return "[" + ",".join(f"({a},{b})" for a,b in items if b) + "]"


def emit(name, text):
    (HERE/(name+".lean")).write_text(text.strip()+"\n",encoding="utf-8")


def points():
    data = arr(f"({i},{j})" for i,j in POINTS)
    emit("Points", """import Mathlib

namespace ThreeProblems.DeckDegrees

private def points : Array (ℕ × ℕ) := """+data+"""

def cell (z : Fin 120) : ℕ × ℕ := points[z.val]?.getD (0,0)

def binomialRow (a b : ℕ) (z : Fin 120) : ℤ :=
  ((cell z).1.choose a : ℤ) * ((cell z).2.choose b : ℤ)

theorem cell_bound : ∀ z : Fin 120, (cell z).1 + (cell z).2 ≤ 14 := by decide +kernel

theorem cell_injective : Function.Injective cell := by
  change ∀ i j : Fin 120, cell i = cell j → i = j
  decide +kernel

private theorem finite_covered : ∀ i j : Fin 15, i.val + j.val ≤ 14 →
    ∃ z : Fin 120, cell z = (i.val,j.val) := by decide +kernel

theorem cell_exists (i j : ℕ) (h : i+j ≤ 14) : ∃ z : Fin 120, cell z = (i,j) :=
  finite_covered ⟨i,by omega⟩ ⟨j,by omega⟩ h

theorem cell_exists_unique (i j : ℕ) (h : i+j ≤ 14) : ∃! z : Fin 120, cell z = (i,j) := by
  obtain ⟨z,hz⟩ := cell_exists i j h
  exact ⟨z,hz,fun z' hz' => cell_injective (hz'.trans hz.symm)⟩

def residue (s : Fin 8) (z : Fin 120) : Fin 7 :=
  ⟨(if s.val = 0 then (cell z).2 else (cell z).1 + (s.val-1)*(cell z).2) % 7,
    Nat.mod_lt _ (by decide)⟩

def indicator (s : Fin 8) (r : Fin 7) (z : Fin 120) : ℤ := if residue s z = r then 1 else 0

end ThreeProblems.DeckDegrees""")
    table = "#[\n"+",\n".join(arr(col) for col in zip(*BASE))+"\n]"
    exps=arr(f"({a},{b})" for a,b in DEGREES)
    emit("Design","""import DeckDegrees.Points
import DeckDegrees.Separation

namespace ThreeProblems.DeckDegrees

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def table : Array (Array ℤ) := """+table+"""

def design (s : ℕ) (z : Fin 120) : ℤ :=
  if s < 101 then ((table[z.val]?.getD #[])[s]?).getD 0 else 0

def momentBase (s : ℕ) (z : Fin 120) : ℤ := if s < 45 then design s z else 0

private def exponents : Array (ℕ × ℕ) := """+exps+"""

def powers (s : Fin 45) : ℕ × ℕ := exponents[s.val]?.getD (0,0)

theorem powers_bound : ∀ s : Fin 45, (powers s).1 + (powers s).2 ≤ 8 := by decide +kernel

theorem design_moment : ∀ (s : Fin 45) (z : Fin 120),
    design s.val z = binomialRow (powers s).1 (powers s).2 z := by decide +kernel

theorem design_line : ∀ (s : Fin 8) (r : Fin 7) (z : Fin 120),
    design (45+7*s.val+r.val) z = indicator s r z := by decide +kernel

end ThreeProblems.DeckDegrees""")

def projections():
    rules=modular_tests()
    data="#[\n"+",\n".join(pairs(enumerate(v%q for v in vs)) for q,vs in rules)+"\n]"
    emit("ProjectionData","""import DeckDegrees.Design

namespace ThreeProblems.DeckDegrees

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def rules : Array (List (ℕ × ℤ)) := """+data+"""

def projectionRule (s : Fin 8) (t : Fin 9) : List (ℕ × ℤ) :=
  rules[9*s.val+t.val]?.getD []

def modulus (t : Fin 9) : ℤ := if t.val < 7 then 7 else 49

def projected (s : Fin 8) (t : Fin 9) (z : Fin 120) : ℤ :=
  if t.val < 7 then (if (residue s z).val = t.val then 1 else 0)
  else if t.val = 7 then (residue s z).val else ((residue s z).val.choose 2 : ℕ)

theorem projectionRule_checked : ∀ (s : Fin 8) (t : Fin 9) (z : Fin 120),
    combination momentBase (projectionRule s t) z % modulus t = projected s t z % modulus t := by
  decide +kernel

end ThreeProblems.DeckDegrees""")

def step_data():
    certificate()
    raw=json.loads((HERE/"MomentWitness.json").read_text(encoding="utf-8"))
    active=list(range(len(POINTS)))
    steps=[]
    for point,c in raw:
        t=POINTS.index(tuple(point))
        active.remove(t)
        peak=max(abs(sum(x*y for x,y in zip(c,[r[k] for r in BASE]))) for k in active)
        steps.append((t,peak,c))
    # Full column rank modulo 31. Track row operations to produce one explicit use per remaining coordinate.
    p=31
    A=[[r[k]%p for k in active]+[int(i==j) for j in range(len(BASE))] for i,r in enumerate(BASE)]
    for j in range(len(active)):
        i=next(i for i in range(j,len(A)) if A[i][j])
        A[j],A[i]=A[i],A[j]
        d=pow(A[j][j],-1,p)
        A[j]=[(x*d)%p for x in A[j]]
        for i in range(j+1,len(A)):
            d=A[i][j]
            if d:A[i]=[(x-d*y)%p for x,y in zip(A[i],A[j])]
    for j in reversed(range(len(active))):
        steps.append((active[j],-1,A[j][len(active):]))
    return steps

def rows():
    data="[\n"+",\n".join(f"⟨{t},{peak},{pairs(enumerate(c))}⟩" for t,peak,c in step_data())+"\n]"
    emit("SignedRows","""import DeckDegrees.Design

namespace ThreeProblems.DeckDegrees

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def steps : List Step := """+data+"""

private theorem signed_check : replay design [] steps = true := by decide +kernel

theorem from_design (c : Fin 120 → ℤ) (hc : mass c ≤ 30) (hz : ∀ s, pairing c (design s) = 0) :
    ∀ i, c i = 0 :=
  replay_sound c design hc hz [] steps (by simp [Known]) signed_check

end ThreeProblems.DeckDegrees""")

if __name__=="__main__":
    points()
    projections()
    rows()
