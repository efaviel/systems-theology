import TextLogic.Evidence

/-! A finite model lists its complete universe. All correctness results
below concern that universe, including the case where it is empty. -/

namespace TextLogic.Overlay

structure Semantics (Tag World Claim : Type) where
  admissible : World → Prop
  accepts : Tag → World → Prop
  holds : Claim → World → Prop

variable {T W C : Type}

def Fits (s : Semantics T W C) (Γ : List T) (w : W) : Prop :=
  s.admissible w ∧ ∀ t ∈ Γ, s.accepts t w

def Entails (s : Semantics T W C) (Γ : List T) (c : C) : Prop :=
  (∃ w, Fits s Γ w) ∧ ∀ w, Fits s Γ w → s.holds c w

def Counterexample (s : Semantics T W C) (Γ : List T) (c : C) : Prop :=
  ∃ w, Fits s Γ w ∧ ¬s.holds c w

def RawEntails (s : Semantics T W C) (c : C) := Entails s [] c

def Requires (s : Semantics T W C) (Γ : List T) (t : T) (c : C) :=
  t ∉ Γ ∧ Entails s (t :: Γ) c ∧ Counterexample s Γ c

def MinimalSupport [DecidableEq T] (s : Semantics T W C) (Γ : List T) (c : C) :=
  Γ.Nodup ∧ Entails s Γ c ∧ ∀ t ∈ Γ, Counterexample s (Γ.erase t) c

/-- The universe orders tags. Canonical subsets are its sublists. -/
def GloballyNecessary [DecidableEq T] (s : Semantics T W C) (u : List T) (t : T) (c : C) :=
  (∃ g, g.Sublist u ∧ MinimalSupport s g c) ∧
  ∀ g, g.Sublist u → MinimalSupport s g c → t ∈ g

theorem contradictory_assumptions_never_entail (s : Semantics T W C) (Γ : List T)
    (h : ¬∃ w, Fits s Γ w) (c : C) : ¬Entails s Γ c := fun e => h e.1

structure FiniteModel (Tag World Claim : Type) where
  worlds : List World
  admissible : World → Bool
  accepts : Tag → World → Bool
  holds : Claim → World → Bool

variable (m : FiniteModel T W C) (Γ : List T) (c : C)

def FiniteModel.sem : Semantics T W C :=
  ⟨fun w => w ∈ m.worlds ∧ m.admissible w = true,
   fun t w => m.accepts t w = true, fun k w => m.holds k w = true⟩

def evalFits (w : W) := m.admissible w && Γ.all fun t => m.accepts t w

theorem evalFits_iff {w : W} (hw : w ∈ m.worlds) :
    evalFits m Γ w = true ↔ Fits m.sem Γ w := by
  simp [evalFits, Fits, FiniteModel.sem, hw]

def checkSat := m.worlds.any (evalFits m Γ)

theorem checkSat_iff : checkSat m Γ = true ↔ ∃ w, Fits m.sem Γ w := by
  simp only [checkSat, List.any_eq_true]
  exact ⟨fun ⟨w,h,a⟩ => ⟨w, (evalFits_iff m Γ h).mp a⟩,
    fun ⟨w,h⟩ => ⟨w, h.1.1, (evalFits_iff m Γ h.1.1).mpr h⟩⟩

def findCounterexample :=
  m.worlds.find? fun w => evalFits m Γ w && !m.holds c w

theorem findCounterexample_sound {w : W} (h : findCounterexample m Γ c = some w) :
    Fits m.sem Γ w ∧ ¬m.sem.holds c w := by
  have hw := List.mem_of_find?_eq_some h
  unfold findCounterexample at h
  have val := List.find?_some h
  have a := Bool.and_eq_true_iff.mp val
  exact ⟨(evalFits_iff m Γ hw).mp a.1, by simpa [FiniteModel.sem] using a.2⟩

theorem findCounterexample_iff :
    (findCounterexample m Γ c).isSome = true ↔ Counterexample m.sem Γ c := by
  rw [findCounterexample, List.find?_isSome]
  constructor
  · rintro ⟨w, hw, h⟩
    have a := Bool.and_eq_true_iff.mp h
    exact ⟨w, (evalFits_iff m Γ hw).mp a.1, by simpa [FiniteModel.sem] using a.2⟩
  · rintro ⟨w,h,n⟩
    exact ⟨w,h.1.1,Bool.and_eq_true_iff.mpr
      ⟨(evalFits_iff m Γ h.1.1).mpr h, by simpa [FiniteModel.sem] using n⟩⟩

def checkEntails := checkSat m Γ && !(findCounterexample m Γ c).isSome

private theorem negBool (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> decide

theorem checkEntails_iff : checkEntails m Γ c = true ↔ Entails m.sem Γ c := by
  rw [checkEntails, Bool.and_eq_true_iff, checkSat_iff, negBool,
      findCounterexample_iff]
  simp [Entails, Counterexample, FiniteModel.sem]

variable [DecidableEq T]

def checkRequires (t : T) :=
  decide (t ∉ Γ) && (checkEntails m (t :: Γ) c && (findCounterexample m Γ c).isSome)

theorem checkRequires_iff (t : T) :
    checkRequires m Γ c t = true ↔ Requires m.sem Γ t c := by
  simp only [checkRequires, Bool.and_eq_true_iff, decide_eq_true_eq,
    checkEntails_iff, findCounterexample_iff, Requires]

def checkMinimalSupport :=
  decide Γ.Nodup && (checkEntails m Γ c &&
    Γ.all fun t => (findCounterexample m (Γ.erase t) c).isSome)

theorem checkMinimalSupport_iff :
    checkMinimalSupport m Γ c = true ↔ MinimalSupport m.sem Γ c := by
  simp only [checkMinimalSupport, Bool.and_eq_true_iff, decide_eq_true_eq, checkEntails_iff,
    List.all_eq_true, findCounterexample_iff, MinimalSupport]

def subsets : List T → List (List T)
  | [] => [[]]
  | t :: ts => let ss := subsets ts
               ss ++ ss.map (t :: ·)

omit [DecidableEq T] in
theorem mem_subsets (g u : List T) : g ∈ subsets u ↔ g.Sublist u := by
  induction u generalizing g with
  | nil => simp [subsets]
  | cons a u ih =>
    rw [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨l,h,rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨l, rfl, (ih l).mp h⟩
    · rintro (h | ⟨l,rfl,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨l,(ih l).mpr h,rfl⟩

def findAllMinimalSupports (u : List T) :=
  (subsets u).filter fun g => checkMinimalSupport m g c

theorem findAllMinimalSupports_iff (u : List T) :
    Γ ∈ findAllMinimalSupports m c u ↔ Γ.Sublist u ∧ MinimalSupport m.sem Γ c := by
  rw [findAllMinimalSupports, List.mem_filter, mem_subsets, checkMinimalSupport_iff]

theorem findAllMinimalSupports_sound (u : List T) (h : Γ ∈ findAllMinimalSupports m c u) :
    MinimalSupport m.sem Γ c := ((findAllMinimalSupports_iff m Γ c u).mp h).2

theorem findAllMinimalSupports_complete (u : List T) (h : Γ.Sublist u)
    (a : MinimalSupport m.sem Γ c) : Γ ∈ findAllMinimalSupports m c u :=
  (findAllMinimalSupports_iff m Γ c u).mpr ⟨h,a⟩

def checkNecessary (u : List T) (t : T) :=
  let ss := findAllMinimalSupports m c u
  ss.any (fun _ => true) && ss.all (fun g => decide (t ∈ g))

theorem checkNecessary_iff (u : List T) (t : T) :
    checkNecessary m c u t = true ↔ GloballyNecessary m.sem u t c := by
  simp [checkNecessary, GloballyNecessary, findAllMinimalSupports_iff]

def Hits (sets : List (List T)) (r : List T) : Prop :=
  ∀ g ∈ sets, ∃ t ∈ g, t ∈ r

def MinimalHittingSet (sets : List (List T)) (r : List T) :=
  r.Nodup ∧ Hits sets r ∧ ∀ t ∈ r, ¬Hits sets (r.erase t)

def checkHits (sets : List (List T)) (r : List T) :=
  sets.all fun g => g.any fun t => decide (t ∈ r)

theorem checkHits_iff (sets : List (List T)) (r : List T) :
    checkHits sets r = true ↔ Hits sets r := by simp [checkHits, Hits]

def findMinimalHittingSets (u : List T) (sets : List (List T)) :=
  (subsets u).filter fun r => decide r.Nodup &&
    (checkHits sets r && r.all fun t => !checkHits sets (r.erase t))

theorem findMinimalHittingSets_iff (u : List T) (sets : List (List T)) :
    Γ ∈ findMinimalHittingSets u sets ↔ Γ.Sublist u ∧ MinimalHittingSet sets Γ := by
  simp only [findMinimalHittingSets, List.mem_filter, mem_subsets, Bool.and_eq_true_iff,
    List.all_eq_true, negBool, checkHits_iff, MinimalHittingSet, decide_eq_true_eq]

inductive ClaimClassification where
  | rawEntailed | conditionallyEntailed | minimalSupport | globallyNecessary
  | underdetermined | refuted | conflict | unknown
  deriving DecidableEq, Repr, Lean.ToJson

def FiniteModel.opposite : FiniteModel T W C :=
  { m with holds := fun k w => !m.holds k w }

def classifyClaim (complete := true) : ClaimClassification :=
  if !complete then .unknown
  else if !checkSat m Γ then .conflict
  else if checkEntails m [] c then .rawEntailed
  else if checkMinimalSupport m Γ c then .minimalSupport
  else if checkEntails m Γ c then .conditionallyEntailed
  else if checkEntails m.opposite Γ c then .refuted
  else .underdetermined

/-- Global necessity classifies a tag across routes, separately from the
classification of a claim within one profile. -/
def classifyDependency (u : List T) (t : T) : Option ClaimClassification :=
  if checkNecessary m c u t then some .globallyNecessary else none

theorem classifyDependency_iff (u : List T) (t : T) :
    classifyDependency m c u t = some .globallyNecessary ↔ GloballyNecessary m.sem u t c := by
  simp [classifyDependency, checkNecessary_iff]

open scoped Classical in
noncomputable def classificationSpec (complete : Bool) : ClaimClassification :=
  if complete ≠ true then .unknown
  else if ¬∃ w, Fits m.sem Γ w then .conflict
  else if RawEntails m.sem c then .rawEntailed
  else if MinimalSupport m.sem Γ c then .minimalSupport
  else if Entails m.sem Γ c then .conditionallyEntailed
  else if Entails m.opposite.sem Γ c then .refuted
  else .underdetermined

theorem classifyClaim_iff (complete : Bool) (k : ClaimClassification) :
    classifyClaim m Γ c complete = k ↔ classificationSpec m Γ c complete = k := by
  unfold classifyClaim classificationSpec RawEntails
  repeat' first | rfl | (split <;> simp_all only [negBool, checkSat_iff, checkEntails_iff, checkMinimalSupport_iff, ne_eq])

structure Derivation (Tag Claim : Type) where
  ruleId : String
  sourceAnchors : List Anchor
  premises : List Claim
  assumptions : List Tag
  conclusion : Claim
  deriving Repr

/-- A registry authenticates rule and source identities. Recheck every
premise and the conclusion against the very same assumptions. -/
def checkDerivation (registered : Derivation T C → Bool) (d : Derivation T C) :=
  registered d && (d.premises.all (checkEntails m d.assumptions) &&
    checkEntails m d.assumptions d.conclusion)

omit [DecidableEq T] in
theorem checkDerivation_sound (registered : Derivation T C → Bool) (d : Derivation T C)
    (h : checkDerivation m registered d = true) : Entails m.sem d.assumptions d.conclusion := by
  exact (checkEntails_iff ..).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2

end TextLogic.Overlay
