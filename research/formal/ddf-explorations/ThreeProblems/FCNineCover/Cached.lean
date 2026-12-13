import FCNineCover.Facts

/-! # Reusing parent-specific data for all of its single-block replacements -/

namespace ThreeProblems.FCNineCover

open ThreeProblems.FCExact.Catalogue

def replaceBranch (n : Nat) (allowed : Nat → Bool) (keep : Array (List Nat))
    (A : List Nat) (replaced : Nat → Nat → Nat) (g w : Nat) : Bool :=
  if A.contains g then true else
  if w < 2^n then A.contains w && !allowed (replaced g w) else
    let v := w - 2^n
    let p := v / 65536
    keep[v % 65536]?.any fun B => valid n p && matchesRow n p (g :: A) B true

theorem replaceBranch_eq (n : Nat) (value : List Nat → Nat) (allowed : Nat → Bool)
    (keep : Array (List Nat)) (A : List Nat) (replaced : Nat → Nat → Nat) (g w : Nat)
    (same : w∈A → replaced g w = value (g::A.erase w)) :
    replaceBranch n allowed keep A replaced g w = branch n value allowed keep A g w := by
  by_cases h : w∈A
  · simp only [replaceBranch,branch,same h]
  · have absent : A.contains w = false := by simpa using h
    simp only [replaceBranch,branch,absent,Bool.false_and]

def auditBy (f : Nat → Nat → Bool) (A : List Nat) : List Nat → Nat → List Nat → Bool
  | [],_,more => more.isEmpty
  | g::gs,bits,more =>
    if bits%16=15 then
      match more with
      | [] => false
      | w::ws => f g w && auditBy f A gs (bits/16) ws
    else f g (A[bits%16]?.getD 0) && auditBy f A gs (bits/16) more

private theorem auditBy_eq {n : Nat} {value : List Nat → Nat} {allowed : Nat → Bool}
    {keep : Array (List Nat)} {A : List Nat} (blocks : List Nat) (bits : Nat) (more : List Nat)
    {f : Nat → Nat → Bool} (same : ∀ g∈blocks, ∀ w, f g w = branch n value allowed keep A g w) :
    auditBy f A blocks bits more = audit n value allowed keep A blocks bits more := by
  induction blocks generalizing bits more with
  | nil => rfl
  | cons g gs ih =>
    have first := same g List.mem_cons_self
    have rest := fun z hz => same z (List.mem_cons_of_mem g hz)
    cases more <;> simp only [auditBy,audit,first,ih _ _ rest]

def layerBy (prepare : List Nat → Nat → Nat → Bool) (blocks : List Nat) :
    List (List Nat) → List (Nat × List Nat) → Bool
  | [],[] => true
  | A::rows,(bits,more)::ws =>
    auditBy (prepare A) A blocks bits more && layerBy prepare blocks rows ws
  | _,_ => false

theorem checked_of_layerBy {n : Nat} {value : List Nat → Nat} {allowed : Nat → Bool}
    {keep : Array (List Nat)} {blocks : List Nat} {rows : List (List Nat)}
    {ws : List (Nat × List Nat)} {prepare : List Nat → Nat → Nat → Bool}
    (same : ∀ A∈rows, ∀ g∈blocks, ∀ w, prepare A g w = branch n value allowed keep A g w)
    (ok : layerBy prepare blocks rows ws) : Checked n value allowed keep blocks rows := by
  apply checked_of_layer (ws:=ws)
  induction rows generalizing ws with
  | nil => cases ws <;> exact ok
  | cons A rows ih =>
    cases ws with
    | nil => exact ok
    | cons h ws =>
      obtain ⟨bits,more⟩ := h
      obtain ⟨this,rest⟩ := Bool.and_eq_true_iff.mp ok
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,ih (fun B hb => same B (List.mem_cons_of_mem _ hb)) rest⟩
      rwa [← auditBy_eq blocks bits more (same A List.mem_cons_self)]

end ThreeProblems.FCNineCover
