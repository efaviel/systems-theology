import FCPositive.FastBank

/-! Paged-counter evaluation refines the established sparse residual checker. -/

namespace FCPositive.Fast

open ThreeProblems.FCDual.Residual
local instance : Ord (Nat × Nat) := lexOrd

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

structure Counters where
  neg : Bank := default
  pos : Bank := default
  imp : Bank := default
  deriving Inhabited

def key (e : Nat × Nat) := Nat.pair e.1 e.2

private theorem key_injective : Function.Injective key := by
  rintro ⟨a,b⟩ ⟨x,y⟩ h
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp h
  rfl

structure Related (s : Counters) (t : State) : Prop where
  neg : ∀ a, get s.neg a = t.neg.getD a 0
  pos : ∀ a, get s.pos a = t.pos.getD a 0
  imp : ∀ e, get s.imp (key e) = t.imp.getD e 0

private theorem related_zero : Related {} {} :=
  ⟨fun i => by simp [get_zero], fun i => by simp [get_zero], fun e => by simp [get_zero]⟩

private theorem update_aux {α : Type} [Ord α] [Std.LawfulEqOrd α] [Std.TransOrd α]
    (addr : α → Nat) (hinj : Function.Injective addr)
    (f : Bank) (t : Std.TreeMap α Nat) (sim : ∀ y, get f (addr y) = t.getD y 0)
    (x : α) (v : Nat) (hv : v < 65536) (y : α) :
    get (put f (addr x) v) (addr y) = (t.insert x v).getD y 0 := by
  rw [get_put _ _ _ _ hv]
  by_cases eq : y=x
  · subst y
    simp
  · have neq : addr y ≠ addr x := fun h => eq (hinj h)
    simp [neq, Std.TreeMap.getD_insert, eq, Ne.symm eq, sim]

def update (b : Bank) (a : Nat) (op : Nat → Option Nat) : Option Bank := do
  let v ← op (get b a)
  if v < 65536 then some (put b a v) else none

private theorem update_sound {α : Type} [Ord α] [Std.LawfulEqOrd α] [Std.TransOrd α]
    (addr : α → Nat) (inj : Function.Injective addr)
    (f : Bank) (t : Std.TreeMap α Nat) (sim : ∀ y, get f (addr y) = t.getD y 0)
    (x : α) (op : Nat → Option Nat) {bank : Bank}
    (ok : update f (addr x) op = some bank) :
    ∃ v, op (t.getD x 0) = some v ∧ ∀ y, get bank (addr y) = (t.insert x v).getD y 0 := by
  cases h : op (get f (addr x)) with
  | none => simp [update,h] at ok
  | some v =>
    by_cases hv : v < 65536
    · simp [update,h,hv] at ok
      subst bank
      exact ⟨v, by rwa [← sim], update_aux addr inj f t sim x v hv⟩
    · simp [update,h,hv] at ok

def hopUpdate (d : Inputs) (ctx : Decisions) (s : Counters) (amount : Nat) (step : Hop) :
    Option Counters := do
  if !step.arc.valid d ctx then none else
    match step.arc with
    | .baseSource a =>
      let b ← update s.neg a (fun old => finiteBump step.forward amount old (d.neg a))
      return {s with neg := b}
    | .baseSink a =>
      let b ← update s.pos a (fun old => finiteBump step.forward amount old (d.pos a))
      return {s with pos := b}
    | arc =>
      let b ← update s.imp (key (arc.ends d.N)) (bump step.forward amount)
      return {s with imp := b}

private theorem hopUpdate_sound {d : Inputs} {ctx : Decisions} {s f : Counters} {t : State}
    (rel : Related s t) {amount : Nat} {hop : Hop}
    (ok : hopUpdate d ctx s amount hop = some f) :
    ∃ t', move d ctx t amount hop = some t' ∧ Related f t' := by
  rcases hop with ⟨fw,arc⟩
  have valid : arc.valid d ctx = true := by
    by_contra! bad
    simp [hopUpdate,bad] at ok
  have imp_case (e : Nat × Nat)
      (hf : (do
        let b ← update s.imp (key e) (bump fw amount)
        pure ({s with imp := b} : Counters)) = some f) :
      ∃ t', (do
        let v ← bump fw amount (t.imp.getD e 0)
        pure ({t with imp := t.imp.insert e v} : State)) = some t' ∧ Related f t' := by
    cases h : update s.imp (key e) (bump fw amount) with
    | none => simp [h] at hf
    | some bank =>
      simp [h] at hf
      subst f
      obtain ⟨v,hv,hb⟩ := update_sound key key_injective s.imp t.imp rel.imp e _ h
      exact ⟨{t with imp := t.imp.insert e v}, by simp [hv], ⟨rel.neg,rel.pos,hb⟩⟩
  cases arc with
  | baseSource a =>
    let op := fun old => finiteBump fw amount old (d.neg a)
    cases h : update s.neg a op with
    | none => simp [op] at h; simp [hopUpdate,valid,h] at ok
    | some bank =>
      obtain ⟨v,hv,hb⟩ := update_sound id Function.injective_id s.neg t.neg rel.neg a op h
      dsimp [op] at h hv
      simp [hopUpdate,valid,h] at ok
      subst f
      exact ⟨{t with neg := t.neg.insert a v}, by simp [move,valid,hv], ⟨hb,rel.pos,rel.imp⟩⟩
  | baseSink a =>
    let op := fun old => finiteBump fw amount old (d.pos a)
    cases h : update s.pos a op with
    | none => simp [op] at h; simp [hopUpdate,valid,h] at ok
    | some bank =>
      obtain ⟨v,hv,hb⟩ := update_sound id Function.injective_id s.pos t.pos rel.pos a op h
      dsimp [op] at h hv
      simp [hopUpdate,valid,h] at ok
      subst f
      exact ⟨{t with pos := t.pos.insert a v}, by simp [move,valid,hv], ⟨rel.neg,hb,rel.imp⟩⟩
  | forceIn a =>
    simpa [move,valid] using imp_case (Arc.ends d.N (.forceIn a)) (by
      simpa [hopUpdate,valid] using ok)
  | forceOut a =>
    simpa [move,valid] using imp_case (Arc.ends d.N (.forceOut a)) (by
      simpa [hopUpdate,valid] using ok)
  | join a g =>
    simpa [move,valid] using imp_case (Arc.ends d.N (.join a g)) (by
      simpa [hopUpdate,valid] using ok)

def runWalk (d : Inputs) (ctx : Decisions) (h : Nat) : List Hop → Nat → Counters → Option Counters
  | [], u, st => if u = d.N+1 then some st else none
  | edge :: rest, u, st => do
    let e := dirEnds d.N edge
    if u != e.1 then none else
      let st' ← hopUpdate d ctx st h edge
      runWalk d ctx h rest e.2 st'

private theorem runWalk_sound {d : Inputs} {ctx : Decisions} {h : Nat} {path : List Hop}
    {u : Nat} {s f : Counters} {t : State} (rel : Related s t)
    (ok : runWalk d ctx h path u s = some f) :
    ∃ t', walk d ctx h path u t = some t' ∧ Related f t' := by
  induction path generalizing u s t with
  | nil =>
    by_cases he : u = d.N+1
    · simp [runWalk,he] at ok
      exact ⟨t,by simp [walk,he],ok ▸ rel⟩
    · simp [runWalk,he] at ok
  | cons head tail ih =>
    by_cases he : u = (dirEnds d.N head).1
    · cases hu : hopUpdate d ctx s h head with
      | none => simp [runWalk,he,hu] at ok
      | some next =>
        have hh : runWalk d ctx h tail (dirEnds d.N head).2 next = some f := by
          simpa [runWalk,he,hu] using ok
        obtain ⟨t',ht',r'⟩ := hopUpdate_sound rel hu
        obtain ⟨last,hLast,rLast⟩ := ih r' hh
        exact ⟨last, by simpa [walk,he,ht'] using hLast, rLast⟩
    · simp [runWalk,he] at ok

def check (d : Inputs) (act : Nat → Nat → Nat) :
    Tree → Decisions → List Nat → Counters → Nat → Bool
  | .leaf, _, _, _, need => need == 0
  | .augment p next, ctx, group, st, need =>
    match runWalk d ctx p.amount p.steps d.N st with
    | none => false
    | some st' => decide (p.amount ≤ need) && check d act next ctx group st' (need - p.amount)
  | .split s incl excl, ctx, group, st, need =>
    let o := orbit act group s
    decide (s < d.N) &&
      check d act incl (plus ctx s) (group.filter (fun p => act p s == s)) st need &&
      check d act excl (minus ctx o) (group.filter (keeps act o)) st need

theorem check_sound {d : Inputs} {act : Nat → Nat → Nat} {tree : Tree} {ctx : Decisions}
    {group : List Nat} {s : Counters} {t : State} {need : Nat} (r : Related s t)
    (ok : check d act tree ctx group s need = true) :
    treeCheck d act tree ctx group t need = true := by
  induction tree generalizing ctx group s t need with
  | leaf => exact ok
  | augment p tree ih =>
    cases hr : runWalk d ctx p.amount p.steps d.N s with
    | none => simp [check,hr] at ok
    | some f =>
      obtain ⟨t',ht,rf⟩ := runWalk_sound r hr
      obtain ⟨hh,hs⟩ : p.amount ≤ need ∧ check d act tree ctx group f (need - p.amount) = true := by
        simpa [check,hr] using ok
      simp [treeCheck,push,ht,hh,ih rf hs]
  | split a left right ileft iright =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨⟨ha,hl⟩,hr⟩ := ok
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,ileft r hl⟩, iright r hr⟩

theorem from_empty {d : Inputs} {act : Nat → Nat → Nat} {tree : Tree} {group : List Nat} {need : Nat}
    (ok : check d act tree {} group {} need = true) :
    treeCheck d act tree {} group {} need = true := check_sound related_zero ok

end FCPositive.Fast

