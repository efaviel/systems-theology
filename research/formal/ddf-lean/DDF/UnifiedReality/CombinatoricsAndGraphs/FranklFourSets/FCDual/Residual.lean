import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
import Std.Data.TreeMap.Lemmas

/-! Residual flow along a path, with one counter for each original directed edge.
The cut potential occurs only in proofs. Running the checker updates sparse maps. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual

namespace Residual

local instance : Ord (Nat × Nat) := lexOrd
set_option linter.unusedSimpArgs false

abbrev Bank (α : Type) [Ord α] := Std.TreeMap α Nat

structure State where
  neg : Bank Nat := ∅
  pos : Bank Nat := ∅
  imp : Bank (Nat × Nat) := ∅
  deriving Inhabited

inductive Arc where
  | baseSource (a : Nat)
  | baseSink (a : Nat)
  | forceIn (a : Nat)
  | forceOut (a : Nat)
  | join (a g : Nat)
  deriving Inhabited, Repr

structure Hop where
  forward : Bool
  arc : Arc
  deriving Inhabited, Repr

structure Path where
  amount : Nat
  steps : List Hop
  deriving Inhabited, Repr

structure Inputs where
  N : Nat
  neg : Nat → Nat
  pos : Nat → Nat
  gen : Nat → Bool

structure Decisions where
  yes : Nat := 0
  no : Nat := 0
  deriving Inhabited

def Arc.ends (N : Nat) : Arc → Nat × Nat
  | .baseSource a | .forceIn a => (N, a)
  | .baseSink a | .forceOut a => (a, N+1)
  | .join a g => (a, a ||| g)

def Arc.valid (d : Inputs) (ctx : Decisions) : Arc → Bool
  | .baseSource a | .baseSink a => a < d.N
  | .forceIn a => decide (a < d.N) && ctx.yes.testBit a
  | .forceOut a => decide (a < d.N) && ctx.no.testBit a
  | .join a g => decide ((a ||| g) < d.N) && decide (a < d.N) &&
      (d.gen g || ctx.yes.testBit g)

def bump (fw : Bool) (h old : Nat) : Option Nat :=
  if fw then some (old + h) else if h ≤ old then some (old - h) else none

def finiteBump (fw : Bool) (h old cap : Nat) : Option Nat := do
  let new ← bump fw h old
  if old ≤ cap && new ≤ cap then some new else none

def move (d : Inputs) (ctx : Decisions) (st : State) (h : Nat) (step : Hop) :
    Option State := do
  if !step.arc.valid d ctx then none else
    match step.arc with
    | .baseSource a =>
      let v ← finiteBump step.forward h (st.neg.getD a 0) (d.neg a)
      return {st with neg := st.neg.insert a v}
    | .baseSink a =>
      let v ← finiteBump step.forward h (st.pos.getD a 0) (d.pos a)
      return {st with pos := st.pos.insert a v}
    | arc =>
      let e := arc.ends d.N
      let v ← bump step.forward h (st.imp.getD e 0)
      return {st with imp := st.imp.insert e v}

def dirEnds (N : Nat) (step : Hop) : Nat × Nat :=
  let e := step.arc.ends N
  if step.forward then e else e.swap

def walk (d : Inputs) (ctx : Decisions) (h : Nat) : List Hop → Nat → State → Option State
  | [], u, st => if u = d.N+1 then some st else none
  | edge :: tail, u, st => do
    let e := dirEnds d.N edge
    if u ≠ e.1 then none else
      let next ← move d ctx st h edge
      walk d ctx h tail e.2 next

def push (d : Inputs) (ctx : Decisions) (st : State) (p : Path) : Option State :=
  walk d ctx p.amount p.steps d.N st

def indicator (B : Nat → Bool) (i : Nat) : Int := if B i then 1 else 0

def bankSum {α : Type} [Ord α] (idx : Finset α) (m : Bank α) (f : α → Nat → Int) : Int :=
  ∑ i ∈ idx, f i (m.getD i 0)

theorem bankSum_insert {α : Type} [Ord α] [Std.LawfulEqOrd α] [Std.TransOrd α]
    (idx : Finset α) (m : Bank α) (f : α → Nat → Int) (i v) (hi : i ∈ idx) :
    bankSum idx (m.insert i v) f = bankSum idx m f + (f i v - f i (m.getD i 0)) := by
  classical
  unfold bankSum
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ (fun j => f j (m.getD j 0)) hi]
  rw [Std.TreeMap.getD_insert_self]
  have hs : (∑ j ∈ idx.erase i, f j ((m.insert i v).getD j 0)) =
      ∑ j ∈ idx.erase i, f j (m.getD j 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.ne_of_mem_erase hj
    simp [Std.TreeMap.getD_insert, hji, Ne.symm hji]
  rw [hs]
  omega

def negCredit (d : Inputs) (B : Nat → Bool) (i f : Nat) : Int :=
  if B i then 0 else ↑(d.neg i - f)

def posCredit (d : Inputs) (B : Nat → Bool) (i f : Nat) : Int :=
  if B i then ↑(d.pos i - f) else 0

def impCredit (B : Nat → Bool) (e : Nat × Nat) (f : Nat) : Int :=
  if !B e.1 && B e.2 then ↑f else 0

def potential (d : Inputs) (B : Nat → Bool) (s : State) : Int :=
  bankSum (Finset.range d.N) s.neg (negCredit d B) +
  bankSum (Finset.range d.N) s.pos (posCredit d B) +
  bankSum ((Finset.range (d.N+2)) ×ˢ (Finset.range (d.N+2))) s.imp (impCredit B)

theorem potential_nonneg (d : Inputs) (B : Nat → Bool) (s : State) :
    0 ≤ potential d B s := by
  have nn {α : Type} [Ord α] (idx : Finset α) (m : Bank α) (f : α → Nat → Int)
      (hf : ∀ i v, 0 ≤ f i v) : 0 ≤ bankSum idx m f :=
    Finset.sum_nonneg (fun i _ => hf i _)
  exact add_nonneg (add_nonneg (nn _ _ _ (fun _ _ => by unfold negCredit; split <;> positivity))
    (nn _ _ _ (fun _ _ => by unfold posCredit; split <;> positivity)))
    (nn _ _ _ (fun _ _ => by unfold impCredit; split <;> positivity))

structure Model (d : Inputs) (ctx : Decisions) (B : Nat → Bool) : Prop where
  source : B d.N = true
  sink : B (d.N + 1) = false
  yes : ∀ i, ctx.yes.testBit i = true → B i = true
  no : ∀ i, ctx.no.testBit i = true → B i = false
  join : ∀ a g, a < d.N → (a ||| g) < d.N → B a = true → (d.gen g || ctx.yes.testBit g) = true → B (a ||| g) = true

private theorem bump_delta {fw h old new} (e : bump fw h old = some new) :
    (new : Int) - old = (if fw then (h : Int) else -(h : Int)) := by
  cases fw <;> simp [bump] at e ⊢
  · omega
  · omega

private theorem finite_delta {fw h old cap new} (e : finiteBump fw h old cap = some new) :
    (↑(cap-new) : Int) - ↑(cap-old) = (if fw then -(h : Int) else (h : Int)) := by
  unfold finiteBump at e
  cases hu : bump fw h old with
  | none => simp [hu] at e
  | some v =>
    simp [hu] at e
    obtain ⟨⟨_,_⟩,rfl⟩ := e
    have hb := bump_delta hu
    cases fw <;> simp_all <;> omega

private def signed (fw : Bool) (h : Nat) : Int := if fw then (h : Int) else -↑h

private theorem change_neg (d : Inputs) (B : Nat → Bool) (s : State) {fw h a v}
    (ha : a < d.N) (hv : finiteBump fw h (s.neg.getD a 0) (d.neg a) = some v)
    (src : B d.N = true) :
    potential d B {s with neg := s.neg.insert a v} =
      potential d B s + signed fw h * (indicator B a - indicator B d.N) := by
  simp only [potential]
  rw [bankSum_insert _ _ _ _ _ (Finset.mem_range.mpr ha)]
  have hd := finite_delta hv
  cases hb : B a <;> cases fw <;> simp_all [negCredit, indicator, signed] <;> omega

private theorem change_pos (d : Inputs) (B : Nat → Bool) (s : State) {fw h a v}
    (ha : a < d.N) (hv : finiteBump fw h (s.pos.getD a 0) (d.pos a) = some v)
    (dst : B (d.N+1) = false) :
    potential d B {s with pos := s.pos.insert a v} =
      potential d B s + signed fw h * (indicator B (d.N+1) - indicator B a) := by
  simp only [potential]
  rw [bankSum_insert _ _ _ _ _ (Finset.mem_range.mpr ha)]
  have hd := finite_delta hv
  cases hb : B a <;> cases fw <;> simp_all [posCredit, indicator, signed] <;> omega

private theorem change_imp (d : Inputs) (B : Nat → Bool) (s : State) {fw h u t v}
    (hu : u < d.N+2) (ht : t < d.N+2)
    (valid : B u = true → B t = true)
    (hv : bump fw h (s.imp.getD (u,t) 0) = some v) :
    potential d B {s with imp := s.imp.insert (u,t) v} =
      potential d B s + signed fw h * (indicator B t - indicator B u) := by
  simp only [potential]
  rw [bankSum_insert _ _ _ _ _
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr ht⟩)]
  have hd := bump_delta hv
  cases hbu : B u <;> cases hbt : B t <;> cases fw <;>
    simp_all [impCredit, indicator, signed] <;> omega

theorem move_sound {d : Inputs} {ctx : Decisions} {B : Nat → Bool} (model : Model d ctx B)
    {s t : State} {h : Nat} {hop : Hop} (hm : move d ctx s h hop = some t) :
    potential d B t = potential d B s +
      (h : Int) * (indicator B (dirEnds d.N hop).2 - indicator B (dirEnds d.N hop).1) := by
  rcases hop with ⟨fw,arc⟩
  have hv : arc.valid d ctx = true := by
    by_contra! bad
    simp [move,bad] at hm
  have finish (e : Nat × Nat)
      (he : potential d B t = potential d B s + signed fw h *
        (indicator B e.2 - indicator B e.1)) :
      potential d B t = potential d B s + (h : Int) *
        (indicator B (if fw then e else e.swap).2 - indicator B (if fw then e else e.swap).1) := by
    cases fw <;> simp_all [signed]
    ring
  apply finish (arc.ends d.N)
  cases arc with
  | baseSource a =>
    have ha : a < d.N := by simpa [Arc.valid] using hv
    cases eq : finiteBump fw h (s.neg.getD a 0) (d.neg a) with
    | none => simp [move,hv,eq] at hm
    | some v =>
      simp [move,hv,eq] at hm
      subst t
      exact change_neg d B s ha eq model.source
  | baseSink a =>
    have ha : a < d.N := by simpa [Arc.valid] using hv
    cases eq : finiteBump fw h (s.pos.getD a 0) (d.pos a) with
    | none => simp [move,hv,eq] at hm
    | some v =>
      simp [move,hv,eq] at hm
      subst t
      exact change_pos d B s ha eq model.sink
  | forceIn a =>
    obtain ⟨hal, has⟩ : a < d.N ∧ ctx.yes.testBit a = true := by simpa [Arc.valid] using hv
    cases eq : bump fw h (s.imp.getD (d.N,a) 0) with
    | none => simp [move,hv,Arc.ends,eq] at hm
    | some v =>
      simp [move,hv,Arc.ends,eq] at hm
      subst t
      exact change_imp d B s (by omega) (by omega) (fun _ => model.yes _ has) eq
  | forceOut a =>
    obtain ⟨hal, han⟩ : a < d.N ∧ ctx.no.testBit a = true := by simpa [Arc.valid] using hv
    cases eq : bump fw h (s.imp.getD (a,d.N+1) 0) with
    | none => simp [move,hv,Arc.ends,eq] at hm
    | some v =>
      simp [move,hv,Arc.ends,eq] at hm
      subst t
      exact change_imp d B s (by omega) (by omega) (fun hx => by simp [model.no _ han] at hx) eq
  | join a g =>
    obtain ⟨⟨hagl, hal⟩, hand⟩ : ((a ||| g) < d.N ∧ a < d.N) ∧
        (d.gen g || ctx.yes.testBit g) = true := by simpa [Arc.valid] using hv
    cases eq : bump fw h (s.imp.getD (a,a ||| g) 0) with
    | none => simp [move,hv,Arc.ends,eq] at hm
    | some v =>
      simp [move,hv,Arc.ends,eq] at hm
      subst t
      exact change_imp d B s (by omega) (by omega) (fun x => model.join _ _ hal hagl x hand) eq

theorem walk_sound {d : Inputs} {ctx : Decisions} {B : Nat → Bool} (model : Model d ctx B)
    {s t : State} {h u : Nat} {path : List Hop} (hw : walk d ctx h path u s = some t) :
    potential d B t = potential d B s +
      (h : Int) * (indicator B (d.N+1) - indicator B u) := by
  induction path generalizing u s with
  | nil =>
    by_cases he : u = d.N+1
    · simp [walk, he] at hw
      simp [hw, he]
    · simp [walk, he] at hw
  | cons edge rest ih =>
    by_cases he : u = (dirEnds d.N edge).1
    · cases eq : move d ctx s h edge with
      | none => simp [walk, he, eq] at hw
      | some next =>
        have tail : walk d ctx h rest (dirEnds d.N edge).2 next = some t := by
          simpa [walk, he, eq] using hw
        have hh := move_sound model eq
        rw [ih tail, hh, he]
        ring
    · simp [walk,he] at hw

theorem push_sound {d : Inputs} {ctx : Decisions} {B : Nat → Bool} (model : Model d ctx B)
    {s t : State} {p : Path} (hw : push d ctx s p = some t) :
    potential d B t + p.amount = potential d B s := by
  have e := walk_sound model hw
  simp [indicator,model.source,model.sink] at e
  omega

end Residual

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual
