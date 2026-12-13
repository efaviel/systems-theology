/-!
# Propositional core with a verified decision procedure

Everything the system concludes about a passage is, in the end, a statement of
this kind: "these formulas entail that formula" or "these formulas cannot all
hold". This module defines those two questions for propositional formulas over
any type of atom and proves that the functions answering them are correct:

* `entails_iff`     : `entails Γ φ = true` exactly when every valuation that
                      satisfies all of `Γ` satisfies `φ`.
* `satisfiable_iff` : `satisfiable Γ = true` exactly when some valuation
                      satisfies all of `Γ`.

The procedure enumerates valuations over the atoms that occur, so it is meant
for passage-sized problems. Larger problems go to an external solver through
`TextLogic.Reason.Export`.
-/

namespace TextLogic

/-- Propositional formulas over atoms of type `α`. -/
inductive PForm (α : Type) where
  | atom (a : α)
  | tt
  | ff
  | neg (φ : PForm α)
  | and (φ ψ : PForm α)
  | or (φ ψ : PForm α)
  | imp (φ ψ : PForm α)
  deriving Repr, DecidableEq

namespace PForm

variable {α : Type}

/-- Truth of a formula under a valuation of the atoms. -/
def eval (v : α → Bool) : PForm α → Bool
  | atom a => v a
  | tt => true
  | ff => false
  | neg φ => !(eval v φ)
  | and φ ψ => eval v φ && eval v ψ
  | or φ ψ => eval v φ || eval v ψ
  | imp φ ψ => !(eval v φ) || eval v ψ

/-- Conjunction of a list of formulas. -/
def conj : List (PForm α) → PForm α
  | [] => tt
  | [φ] => φ
  | φ :: rest => and φ (conj rest)

section Decision

variable [DecidableEq α]

/-- Insert an atom unless it is already present. -/
def addAtom (a : α) (l : List α) : List α := if a ∈ l then l else a :: l

theorem mem_addAtom {a x : α} {l : List α} : x ∈ addAtom a l ↔ x = a ∨ x ∈ l := by
  unfold addAtom
  split
  · rename_i h
    constructor
    · intro hx; exact Or.inr hx
    · intro hx
      cases hx with
      | inl hx => rw [hx]; exact h
      | inr hx => exact hx
  · simp

/-- The atoms of a formula, added to `acc` without repeats. -/
def collect : PForm α → List α → List α
  | atom a, acc => addAtom a acc
  | tt, acc => acc
  | ff, acc => acc
  | neg φ, acc => collect φ acc
  | and φ ψ, acc => collect ψ (collect φ acc)
  | or φ ψ, acc => collect ψ (collect φ acc)
  | imp φ ψ, acc => collect ψ (collect φ acc)

theorem subset_collect (φ : PForm α) :
    ∀ (acc : List α) (x : α), x ∈ acc → x ∈ collect φ acc := by
  induction φ with
  | atom a => intro acc x h; exact mem_addAtom.mpr (Or.inr h)
  | tt => intro acc x h; exact h
  | ff => intro acc x h; exact h
  | neg φ ih => intro acc x h; exact ih acc x h
  | and φ ψ ih1 ih2 => intro acc x h; exact ih2 _ x (ih1 acc x h)
  | or φ ψ ih1 ih2 => intro acc x h; exact ih2 _ x (ih1 acc x h)
  | imp φ ψ ih1 ih2 => intro acc x h; exact ih2 _ x (ih1 acc x h)

/-- The value of a formula depends only on the atoms that occur in it. -/
theorem eval_congr (φ : PForm α) :
    ∀ (acc : List α) (v w : α → Bool),
      (∀ a, a ∈ collect φ acc → v a = w a) → eval v φ = eval w φ := by
  induction φ with
  | atom a => intro acc v w h; exact h a (mem_addAtom.mpr (Or.inl rfl))
  | tt => intro _ _ _ _; rfl
  | ff => intro _ _ _ _; rfl
  | neg φ ih =>
    intro acc v w h
    have h' : eval v φ = eval w φ := ih acc v w h
    simp only [eval, h']
  | and φ ψ ih1 ih2 =>
    intro acc v w h
    have hh : ∀ a, a ∈ collect ψ (collect φ acc) → v a = w a := h
    have h1 : eval v φ = eval w φ := ih1 acc v w (fun a ha => hh a (subset_collect ψ _ a ha))
    have h2 : eval v ψ = eval w ψ := ih2 (collect φ acc) v w hh
    simp only [eval, h1, h2]
  | or φ ψ ih1 ih2 =>
    intro acc v w h
    have hh : ∀ a, a ∈ collect ψ (collect φ acc) → v a = w a := h
    have h1 : eval v φ = eval w φ := ih1 acc v w (fun a ha => hh a (subset_collect ψ _ a ha))
    have h2 : eval v ψ = eval w ψ := ih2 (collect φ acc) v w hh
    simp only [eval, h1, h2]
  | imp φ ψ ih1 ih2 =>
    intro acc v w h
    have hh : ∀ a, a ∈ collect ψ (collect φ acc) → v a = w a := h
    have h1 : eval v φ = eval w φ := ih1 acc v w (fun a ha => hh a (subset_collect ψ _ a ha))
    have h2 : eval v ψ = eval w ψ := ih2 (collect φ acc) v w hh
    simp only [eval, h1, h2]

/-- The atoms of a list of formulas. -/
def collectAll : List (PForm α) → List α → List α
  | [], acc => acc
  | φ :: rest, acc => collectAll rest (collect φ acc)

theorem subset_collectAll (Γ : List (PForm α)) :
    ∀ (acc : List α) (x : α), x ∈ acc → x ∈ collectAll Γ acc := by
  induction Γ with
  | nil => intro acc x h; exact h
  | cons φ rest ih => intro acc x h; exact ih _ x (subset_collect φ acc x h)

theorem eval_congr_all (Γ : List (PForm α)) :
    ∀ (acc : List α) (v w : α → Bool),
      (∀ a, a ∈ collectAll Γ acc → v a = w a) →
        ∀ γ, γ ∈ Γ → eval v γ = eval w γ := by
  induction Γ with
  | nil => intro _ _ _ _ γ hγ; cases hγ
  | cons φ rest ih =>
    intro acc v w h γ hγ
    have hh : ∀ a, a ∈ collectAll rest (collect φ acc) → v a = w a := h
    cases hγ with
    | head => exact eval_congr φ acc v w (fun a ha => hh a (subset_collectAll rest _ a ha))
    | tail _ hmem => exact ih (collect φ acc) v w hh γ hmem

/-- Every valuation over a list of atoms, each given as the atoms it makes true. -/
def assignments : List α → List (List α)
  | [] => [[]]
  | a :: rest => assignments rest ++ (assignments rest).map (fun t => a :: t)

omit [DecidableEq α] in
theorem filter_mem_assignments (p : α → Bool) :
    ∀ l : List α, l.filter p ∈ assignments l := by
  intro l
  induction l with
  | nil => simp [assignments]
  | cons a rest ih =>
    unfold assignments
    cases h : p a
    · have e : (a :: rest).filter p = rest.filter p := by simp [h]
      rw [e]; exact List.mem_append.mpr (Or.inl ih)
    · have e : (a :: rest).filter p = a :: rest.filter p := by simp [h]
      rw [e]; exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

/-- The valuation that makes exactly the listed atoms true. -/
def valOf (t : List α) : α → Bool := fun a => decide (a ∈ t)

theorem valOf_filter (l : List α) (v : α → Bool) (a : α) (h : a ∈ l) :
    valOf (l.filter v) a = v a := by
  unfold valOf
  cases hv : v a
  · simp [List.mem_filter, hv]
  · simp [List.mem_filter, hv, h]

/-- The atoms that matter for a question about `Γ` and `φ`. -/
def support (Γ : List (PForm α)) (φ : PForm α) : List α := collectAll Γ (collect φ [])

/-- Does every valuation satisfying all of `Γ` satisfy `φ`? -/
def entails (Γ : List (PForm α)) (φ : PForm α) : Bool :=
  (assignments (support Γ φ)).all fun t =>
    !(Γ.all (fun γ => eval (valOf t) γ)) || eval (valOf t) φ

/-- A valuation (as its true atoms) satisfying `Γ` and falsifying `φ`, if one exists. -/
def countermodel (Γ : List (PForm α)) (φ : PForm α) : Option (List α) :=
  (assignments (support Γ φ)).find? fun t =>
    Γ.all (fun γ => eval (valOf t) γ) && !(eval (valOf t) φ)

/-- Can all of `Γ` hold together? -/
def satisfiable (Γ : List (PForm α)) : Bool :=
  (assignments (collectAll Γ [])).any fun t => Γ.all (fun γ => eval (valOf t) γ)

/-- A valuation (as its true atoms) satisfying all of `Γ`, if one exists. -/
def model (Γ : List (PForm α)) : Option (List α) :=
  (assignments (collectAll Γ [])).find? fun t => Γ.all (fun γ => eval (valOf t) γ)

theorem entails_sound {Γ : List (PForm α)} {φ : PForm α} (h : entails Γ φ = true)
    (v : α → Bool) (hΓ : ∀ γ, γ ∈ Γ → eval v γ = true) : eval v φ = true := by
  have ht := filter_mem_assignments v (support Γ φ)
  have hagree : ∀ a, a ∈ support Γ φ → valOf ((support Γ φ).filter v) a = v a :=
    fun a ha => valOf_filter _ v a ha
  have hstep := List.all_eq_true.mp h _ ht
  have hΓ' : (Γ.all fun γ => eval (valOf ((support Γ φ).filter v)) γ) = true := by
    apply List.all_eq_true.mpr
    intro γ hγ
    have e := eval_congr_all Γ (collect φ []) _ v hagree γ hγ
    rw [e]; exact hΓ γ hγ
  have hφ : eval (valOf ((support Γ φ).filter v)) φ = true := by
    simpa [hΓ'] using hstep
  have e := eval_congr φ [] _ v
    (fun a ha => hagree a (subset_collectAll Γ _ a ha))
  rw [← e]; exact hφ

theorem entails_complete {Γ : List (PForm α)} {φ : PForm α}
    (h : ∀ v : α → Bool, (∀ γ, γ ∈ Γ → eval v γ = true) → eval v φ = true) :
    entails Γ φ = true := by
  apply List.all_eq_true.mpr
  intro t _
  cases hall : Γ.all fun γ => eval (valOf t) γ
  · simp
  · have := h (valOf t) (fun γ hγ => List.all_eq_true.mp hall γ hγ)
    simp [this]

/-- The decision procedure for entailment is correct. -/
theorem entails_iff (Γ : List (PForm α)) (φ : PForm α) :
    entails Γ φ = true ↔
      ∀ v : α → Bool, (∀ γ, γ ∈ Γ → eval v γ = true) → eval v φ = true :=
  ⟨fun h v hv => entails_sound h v hv, entails_complete⟩

theorem satisfiable_sound {Γ : List (PForm α)} (h : satisfiable Γ = true) :
    ∃ v : α → Bool, ∀ γ, γ ∈ Γ → eval v γ = true := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact ⟨valOf t, fun γ hγ => List.all_eq_true.mp ht γ hγ⟩

theorem satisfiable_complete {Γ : List (PForm α)}
    (h : ∃ v : α → Bool, ∀ γ, γ ∈ Γ → eval v γ = true) : satisfiable Γ = true := by
  obtain ⟨v, hv⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨(collectAll Γ []).filter v, filter_mem_assignments v _, ?_⟩
  apply List.all_eq_true.mpr
  intro γ hγ
  have e := eval_congr_all Γ [] _ v (fun a ha => valOf_filter _ v a ha) γ hγ
  rw [e]; exact hv γ hγ

/-- The decision procedure for joint satisfiability is correct. -/
theorem satisfiable_iff (Γ : List (PForm α)) :
    satisfiable Γ = true ↔ ∃ v : α → Bool, ∀ γ, γ ∈ Γ → eval v γ = true :=
  ⟨satisfiable_sound, satisfiable_complete⟩

/-- Remove the element at position `i`. -/
def dropAt : Nat → List β → List β
  | _, [] => []
  | 0, _ :: rest => rest
  | n + 1, x :: rest => x :: dropAt n rest

/-- `S` entails `φ` and stops doing so when any single member is removed.
Entailment is monotone, so this is the same as being a smallest premise set. -/
def isMinimalSupport (S : List (PForm α)) (φ : PForm α) : Bool :=
  entails S φ && (List.range S.length).all fun i => !(entails (dropAt i S) φ)

/-- Shrink a premise list to a minimal one that still entails `φ`, trying to
drop premises from the left. Returns the positions kept. -/
def shrinkSupport (Γ : List (PForm α)) (φ : PForm α) : List Nat :=
  let rec go (fuel : Nat) (kept : List (Nat × PForm α)) (i : Nat) : List (Nat × PForm α) :=
    match fuel with
    | 0 => kept
    | fuel + 1 =>
      if i ≥ kept.length then kept
      else
        let trial := dropAt i kept
        if entails (trial.map Prod.snd) φ then go fuel trial i else go fuel kept (i + 1)
  let indexed := (List.range Γ.length).zip Γ
  if entails Γ φ then (go (Γ.length + 1) indexed 0).map Prod.fst else []

end Decision

end PForm

end TextLogic
