import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

inductive Tree where
  | leaf
  | augment (path : Path) (next : Tree)
  | split (s : Nat) (incl excl : Tree)
  deriving Inhabited

def maskOf : List Nat → Nat
  | [] => 0
  | i :: t => 2^i ||| maskOf t

@[simp] theorem maskOf_bit (xs : List Nat) (i : Nat) :
    (maskOf xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [maskOf]
  | cons a xs ih =>
    simp only [maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, ih]
    aesop

def orbit (act : Nat → Nat → Nat) (group : List Nat) (s : Nat) : List Nat :=
  (group.map (fun p => act p s)).eraseDups

def keeps (act : Nat → Nat → Nat) (o : List Nat) (p : Nat) : Bool :=
  o.all fun s => o.contains (act p s)

def plus (ctx : Decisions) (s : Nat) : Decisions :=
  {ctx with yes := ctx.yes ||| 2^s}

def minus (ctx : Decisions) (o : List Nat) : Decisions :=
  {ctx with no := ctx.no ||| maskOf o}

def treeCheck (d : Inputs) (act : Nat → Nat → Nat) :
    Tree → Decisions → List Nat → State → Nat → Bool
  | .leaf, _, _, _, need => need == 0
  | .augment p next, ctx, group, st, need =>
    match push d ctx st p with
    | none => false
    | some st' => decide (p.amount ≤ need) && treeCheck d act next ctx group st' (need - p.amount)
  | .split s incl excl, ctx, group, st, need =>
    let o := orbit act group s
    decide (s < d.N) &&
      treeCheck d act incl (plus ctx s) (group.filter (fun p => act p s == s)) st need &&
      treeCheck d act excl (minus ctx o) (group.filter (keeps act o)) st need

def Fits (ctx : Decisions) (B : Nat → Bool) : Prop :=
  (∀ i, ctx.yes.testBit i = true → B i = true) ∧
  (∀ i, ctx.no.testBit i = true → B i = false)

theorem fits_plus {ctx : Decisions} {B : Nat → Bool} {s} :
    Fits (plus ctx s) B ↔ Fits ctx B ∧ B s = true := by
  simp only [Fits, plus, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  aesop

theorem fits_minus {ctx : Decisions} {B : Nat → Bool} {o} :
    Fits (minus ctx o) B ↔ Fits ctx B ∧ ∀ i ∈ o, B i = false := by
  simp only [Fits, minus, Nat.testBit_or, maskOf_bit, Bool.or_eq_true]
  aesop

def Symmetric {Ω : Type} (N : Nat) (B : Ω → Nat → Bool) (cost : Ω → Int)
    (ctx : Decisions) (act : Nat → Nat → Nat) (p : Nat) : Prop :=
  (∀ s < N, act p s < N) ∧ ∀ x, Fits ctx (B x) →
    ∃ y, Fits ctx (B y) ∧ cost y = cost x ∧ ∀ s < N, B y s = B x (act p s)

theorem symmetric_plus {Ω : Type} {N : Nat} {B : Ω → Nat → Bool} {cost : Ω → Int}
    {ctx : Decisions} {act : Nat → Nat → Nat} {p s : Nat}
    (h : Symmetric N B cost ctx act p) (hs : s < N) (he : act p s = s) :
    Symmetric N B cost (plus ctx s) act p := by
  refine ⟨h.1, ?_⟩
  intro x hx
  obtain ⟨base, bit⟩ := fits_plus.mp hx
  obtain ⟨y,hy,hc,hm⟩ := h.2 x base
  exact ⟨y, fits_plus.mpr ⟨hy, by rwa [hm _ hs, he]⟩, hc, hm⟩

theorem symmetric_minus {Ω : Type} {N : Nat} {B : Ω → Nat → Bool} {cost : Ω → Int}
    {ctx : Decisions} {act : Nat → Nat → Nat} {p : Nat} {o : List Nat}
    (h : Symmetric N B cost ctx act p) (ho : ∀ s ∈ o, s < N) (he : keeps act o p = true) :
    Symmetric N B cost (minus ctx o) act p := by
  refine ⟨h.1, ?_⟩
  intro x hx
  obtain ⟨base, bit⟩ := fits_minus.mp hx
  obtain ⟨y,hy,hc,hm⟩ := h.2 x base
  refine ⟨y, fits_minus.mpr ⟨hy, ?_⟩, hc, hm⟩
  intro i hi
  rw [hm _ (ho _ hi)]
  apply bit
  simpa [keeps] using (List.all_eq_true.mp he i hi)

theorem treeCheck_sound {Ω : Type} {d : Inputs} {B : Ω → Nat → Bool} {cost : Ω → Int}
    {act : Nat → Nat → Nat}
    (model : ∀ ctx x, Fits ctx (B x) → Model d ctx (B x))
    {tr : Tree} {ctx : Decisions} {group : List Nat} {st : State} {need : Nat}
    (sym : ∀ p ∈ group, Symmetric d.N B cost ctx act p)
    (budget : ∀ x, Fits ctx (B x) → potential d (B x) st - (need : Int) ≤ cost x)
    (ok : treeCheck d act tr ctx group st need = true) :
    ∀ x, Fits ctx (B x) → 0 ≤ cost x := by
  induction tr generalizing ctx group st need with
  | leaf =>
    have hn : need = 0 := by simpa [treeCheck] using ok
    intro x hx
    have := budget x hx
    have hp := potential_nonneg d (B x) st
    omega
  | augment p next ih =>
    cases eq : push d ctx st p with
    | none => simp [treeCheck,eq] at ok
    | some st' =>
      obtain ⟨hamt,hnext⟩ : p.amount ≤ need ∧ _ := by simpa [treeCheck,eq] using ok
      apply ih sym (st := st') (need := need - p.amount) _ hnext
      intro x hx
      have hp := push_sound (model ctx x hx) eq
      have hh := budget x hx
      omega
  | split s incl excl ihp ihm =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hs, hp⟩, hm⟩ := ok
    let o := orbit act group s
    have orbit_mem {j} : j ∈ o ↔ ∃ p ∈ group, act p s = j := by
      simp [o,orbit]
    have ho (j) (hj : j ∈ o) : j < d.N := by
      obtain ⟨p,hp,rfl⟩ := orbit_mem.mp hj
      exact (sym _ hp).1 _ hs
    have pos := ihp (ctx := plus ctx s) (group := group.filter (fun p => act p s == s))
      (st := st) (need := need)
      (fun p h => by
        obtain ⟨mem,he⟩ := List.mem_filter.mp h
        exact symmetric_plus (sym p mem) hs (by simpa using he))
      (fun x hx => budget x (fits_plus.mp hx).1) hp
    have neg := ihm (ctx := minus ctx o) (group := group.filter (keeps act o))
      (st := st) (need := need)
      (fun p h => by
        obtain ⟨mem,he⟩ := List.mem_filter.mp h
        exact symmetric_minus (sym p mem) ho he)
      (fun x hx => budget x (fits_minus.mp hx).1) hm
    intro x hx
    by_cases hit : ∃ j ∈ o, B x j = true
    · obtain ⟨j,hj,bit⟩ := hit
      obtain ⟨p,hp,rfl⟩ := orbit_mem.mp hj
      obtain ⟨y,hy,hc,hb⟩ := (sym p hp).2 x hx
      rw [← hc]
      exact pos y (fits_plus.mpr ⟨hy, (hb s hs).trans bit⟩)
    · apply neg x
      refine fits_minus.mpr ⟨hx, ?_⟩
      intro i hi
      cases he : B x i with
      | false => rfl
      | true => exact (hit ⟨i,hi,he⟩).elim

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
