import TextLogic.Overlay.Catalog

namespace TextLogic.Overlay

/-- A finite sensitivity experiment. Bits are independent switches.
A route fires only when all its prerequisites are on. Opposing choices
cannot be on together. Profiles themselves must be dependency closed. -/
structure Problem where
  size : Nat
  routes : List (List Nat)
  exclusions : List (Nat × Nat)
  deriving Repr, Lean.ToJson

def Problem.universe (p : Problem) := List.range p.size

def Problem.model (p : Problem) : FiniteModel Nat (List Nat) Unit where
  worlds := subsets p.universe
  admissible w := !p.exclusions.any fun (i,j) => w.contains i && w.contains j
  accepts t w := w.contains t
  holds _ w := p.routes.any fun r => r.all w.contains

structure Experiment where
  ids : List String
  problem : Problem

def Experiment.project (e : Experiment) (ids : List String) :=
  e.problem.universe.filter fun i => ids.contains (e.ids[i]?.getD "")

def Experiment.names (e : Experiment) (bits : List Nat) :=
  bits.filterMap fun i => e.ids[i]?

/-- Remove a route already covered by a weaker route before allocating
switches. Two opposite scans handle either input order. -/
def prune [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | a :: as =>
    let rest := prune as
    if rest.any (fun r => r.all (fun t => decide (t ∈ a))) then rest else a :: rest

theorem prune_preserves [DecidableEq α] (rs : List (List α)) (enabled : α → Bool) :
    (∃ r ∈ prune rs, ∀ t ∈ r, enabled t = true) ↔
      (∃ r ∈ rs, ∀ t ∈ r, enabled t = true) := by
  induction rs with
  | nil => simp [prune]
  | cons a as ih =>
    rw [prune]
    split
    · next h =>
      obtain ⟨r, hr, sub⟩ := List.any_eq_true.mp h
      constructor
      · intro h
        obtain ⟨b,hb,hb'⟩ := ih.mp h
        exact ⟨b, List.mem_cons_of_mem _ hb, hb'⟩
      · rintro ⟨b,hb,hb'⟩
        rcases List.mem_cons.mp hb with h | h
        · subst b
          exact ⟨r, hr, fun t ht => hb' t (of_decide_eq_true (List.all_eq_true.mp sub t ht))⟩
        · exact ih.mpr ⟨b,h,hb'⟩
    · constructor
      · rintro ⟨b,hb,hb'⟩
        rcases List.mem_cons.mp hb with h | h
        · exact ⟨b,List.mem_cons.mpr (.inl h),hb'⟩
        · obtain ⟨d,hd,hv⟩ := ih.mp ⟨b,h,hb'⟩
          exact ⟨d,List.mem_cons_of_mem _ hd,hv⟩
      · rintro ⟨b,hb,hb'⟩
        rcases List.mem_cons.mp hb with h | h
        · exact ⟨b,List.mem_cons.mpr (.inl h),hb'⟩
        · obtain ⟨d,hd,hv⟩ := ih.mpr ⟨b,h,hb'⟩
          exact ⟨d,List.mem_cons_of_mem _ hd,hv⟩

/-- Project to a claim's dependency closure and the actions that can
block those routes. Other switches cannot affect a conjunct or exclude
a route under an audited profile. -/
def compileClaim (c : Catalog) (q : ClaimSpec) : Experiment := Id.run do
  let routes := (prune (prune (q.routes.map (closure c))).reverse).reverse
  let core := c.selectedTags routes.flatten
  let ts := c.tags.filter fun t =>
    core.any fun u => t.id == u.id || incompatible t u
  let ids := ts.map (·.id)
  let exclusions := ts.zipIdx.flatMap fun (t,i) =>
    ts.zipIdx.filterMap fun (u,j) =>
      if i < j && incompatible t u then some (i,j) else none
  let rs := if q.evidence.all (·.holds c) then
      routes.map fun r => (List.range ids.length).filter fun i => r.contains (ids[i]?.getD "")
    else []
  return ⟨ids, ids.length, rs, exclusions⟩

abbrev Bits := List Nat
abbrev Removal := Bits × Nat × Option Bits
abbrev Verdict := ClaimClassification × Option Bits × Option Bits × List Bits
abbrev Results := List Bits × List Bits × Bits × List Removal × List Verdict

def switchLimit := 7

/-- Certificate payload. A missing result means that the explicit exhaustive
search budget was exceeded. No partial enumeration is treated as complete. -/
def solve (p : Problem) (selections : List Bits) : Option Results :=
  if p.size > switchLimit then none else
  let m := p.model
  let u := p.universe
  let ss := findAllMinimalSupports m () u
  let hits := findMinimalHittingSets u ss
  let necessary := u.filter fun i => !ss.isEmpty && ss.all (·.contains i)
  let dependencies := ss.flatMap fun g =>
    g.map fun i => (g,i,findCounterexample m (g.erase i) ())
  let outcomes := selections.map fun g =>
    let active := ss.filter fun r => r.all g.contains
    (classifyClaim m g (), findCounterexample m g (), findCounterexample m.opposite g (),
     if active.isEmpty then [] else findMinimalHittingSets g active)
  some (ss,hits,necessary,dependencies,outcomes)

/-- An invariant needs a consistent profile. An empty or wholly contradictory
register cannot produce a discovery. -/
def profileInvariant (p : Problem) (gs : List Bits) :=
  decide (p.size ≤ switchLimit) && gs.any (checkSat p.model) &&
    gs.all (fun g => !(checkSat p.model g) || checkEntails p.model g ())

def ProfileInvariant (p : Problem) (gs : List Bits) : Prop :=
  p.size ≤ switchLimit ∧ (∃ g ∈ gs, ∃ w, Fits p.model.sem g w) ∧
  ∀ g ∈ gs, (∃ w, Fits p.model.sem g w) → Entails p.model.sem g ()

theorem profileInvariant_iff (p : Problem) (gs : List Bits) :
    profileInvariant p gs = true ↔ ProfileInvariant p gs := by
  have impl (a b : Prop) : (¬a ∨ b) ↔ (a → b) := by
    constructor
    · intro h ha; exact h.resolve_left (not_not_intro ha)
    · intro h; by_cases ha : a
      · exact .inr (h ha)
      · exact .inl ha
  simp only [profileInvariant, ProfileInvariant, Bool.and_eq_true, Bool.or_eq_true,
    List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, checkSat_iff, checkEntails_iff, and_assoc, ne_eq, impl]

def findProfileInvariantClaims (xs : List α) (experiment : α → Problem)
    (profiles : α → List Bits) :=
  xs.filter fun x => profileInvariant (experiment x) (profiles x)

theorem findProfileInvariantClaims_iff (xs : List α) (experiment : α → Problem)
    (profiles : α → List Bits) (x : α) :
    x ∈ findProfileInvariantClaims xs experiment profiles ↔
      x ∈ xs ∧ ProfileInvariant (experiment x) (profiles x) := by
  simp [findProfileInvariantClaims, profileInvariant_iff]

theorem findProfileInvariantClaims_sound (xs : List α) (experiment : α → Problem)
    (profiles : α → List Bits) (x : α) (h : x ∈ findProfileInvariantClaims xs experiment profiles) :
    ProfileInvariant (experiment x) (profiles x) :=
  ((findProfileInvariantClaims_iff ..).mp h).2

end TextLogic.Overlay
