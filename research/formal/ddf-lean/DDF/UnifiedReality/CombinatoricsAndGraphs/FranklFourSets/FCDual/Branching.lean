import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Tables

/-! Any other exact flow representation can use the same symmetry and
stable-test rules by supplying a state invariant and a sound leaf check. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets

inductive ProofTree (Update Leaf : Type) where
  | leaf (claim : Leaf)
  | update (change : Update) (next : ProofTree Update Leaf)
  | split (mask : Nat) (middle outside : ProofTree Update Leaf)

def verifyTree {σ U L : Type} (N : Nat) (act : Nat → Nat → Nat)
    (change : Decisions → σ → U → Option σ) (leafOK : Decisions → σ → L → Bool)
    (inState : Nat → σ → σ) (outState : List Nat → σ → σ) :
    ProofTree U L → Decisions → List Nat → σ → Bool
  | .leaf claim, ctx, _, state => leafOK ctx state claim
  | .update step next, ctx, group, state =>
    match change ctx state step with
    | none => false
    | some updated => verifyTree N act change leafOK inState outState next ctx group updated
  | .split s incl excl, ctx, group, state =>
    let o := orbit act group s
    decide (s < N) &&
      verifyTree N act change leafOK inState outState incl (plus ctx s) (group.filter (fun p => act p s == s)) (inState s state) &&
      verifyTree N act change leafOK inState outState excl (minus ctx o) (group.filter (keeps act o)) (outState o state)

theorem verifyTree_sound {σ U L Ω : Type} {N : Nat} {act : Nat → Nat → Nat}
    {bits : Ω → Nat → Bool} {row : Ω → Int} {inv : Decisions → Ω → σ → Prop}
    {change : Decisions → σ → U → Option σ} {leafOK : Decisions → σ → L → Bool}
    {inState : Nat → σ → σ} {outState : List Nat → σ → σ}
    (include_sound : ∀ ctx st s x, Fits (plus ctx s) (bits x) → inv ctx x st →
      inv (plus ctx s) x (inState s st))
    (exclude_sound : ∀ ctx st o x, Fits (minus ctx o) (bits x) → inv ctx x st →
      inv (minus ctx o) x (outState o st))
    (step_sound : ∀ ctx st u st' x, Fits ctx (bits x) → inv ctx x st →
      change ctx st u = some st' → inv ctx x st')
    (leaf_sound : ∀ ctx st l x, Fits ctx (bits x) → inv ctx x st → leafOK ctx st l = true → 0 ≤ row x)
    {tr : ProofTree U L} {ctx : Decisions} {group : List Nat} {st : σ}
    (sym : ∀ p ∈ group, Symmetric N bits row ctx act p)
    (ancestor : ∀ x, Fits ctx (bits x) → inv ctx x st)
    (ok : verifyTree N act change leafOK inState outState tr ctx group st = true) :
    ∀ x, Fits ctx (bits x) → 0 ≤ row x := by
  induction tr generalizing ctx group st with
  | leaf claim => exact fun x hx => leaf_sound _ _ _ _ hx (ancestor x hx) ok
  | update u next ih =>
    cases eq : change ctx st u with
    | none => simp [verifyTree,eq] at ok
    | some st' =>
      apply ih sym (st := st') _ (by simpa [verifyTree,eq] using ok)
      exact fun x hx => step_sound _ _ _ _ _ hx (ancestor x hx) eq
  | split s incl excl ihp ihm =>
    simp only [verifyTree, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hs,hp⟩,hm⟩ := ok
    let o := orbit act group s
    have orbit_mem {j} : j ∈ o ↔ ∃ p ∈ group, act p s = j := by simp [o,orbit]
    have ho (j) (hj : j ∈ o) : j < N := by
      obtain ⟨p,hp,rfl⟩ := orbit_mem.mp hj
      exact (sym _ hp).1 _ hs
    have pos := ihp (ctx := plus ctx s) (group := group.filter (fun p => act p s == s))
      (st := inState s st) (fun p h => by
        obtain ⟨mem,he⟩ := List.mem_filter.mp h
        exact symmetric_plus (sym p mem) hs (by simpa using he))
      (fun x hx => include_sound _ _ _ _ hx (ancestor x (fits_plus.mp hx).1)) hp
    have neg := ihm (ctx := minus ctx o) (group := group.filter (keeps act o))
      (st := outState o st) (fun p h => by
        obtain ⟨mem,he⟩ := List.mem_filter.mp h
        exact symmetric_minus (sym p mem) ho he)
      (fun x hx => exclude_sound _ _ _ _ hx (ancestor x (fits_minus.mp hx).1)) hm
    intro x hx
    by_cases hit : ∃ j ∈ o, bits x j = true
    · obtain ⟨j,hj,bit⟩ := hit
      obtain ⟨p,hp,rfl⟩ := orbit_mem.mp hj
      obtain ⟨y,hy,hc,hb⟩ := (sym p hp).2 x hx
      rw [← hc]
      exact pos y (fits_plus.mpr ⟨hy,(hb s hs).trans bit⟩)
    · apply neg x
      refine fits_minus.mpr ⟨hx,?_⟩
      intro i hi
      cases he : bits x i with
      | false => rfl
      | true => exact (hit ⟨i,hi,he⟩).elim

theorem forcesOfRows {n : Nat} {A w : List Nat}
    (hw : ∃ i < n, 0 < pointWeight w i) (rows : ∀ x : Test n A, 0 ≤ cost w x) :
    ¬HasDeficientExtension (maskFamily n A) := by
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  intro impossible
  apply impossible
  obtain ⟨i,hi,hp⟩ := hw
  refine ⟨fun j => (pointWeight w j.val : Real), fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · refine ⟨⟨i,hi⟩, ?_⟩
    change (0 : Real) < (pointWeight w i : Real)
    exact_mod_cast hp
  · intro B hB
    have h := rows ⟨B,hB⟩
    change 0 ≤ ∑ s ∈ B, FCStructure.share (fun j : Fin n => pointWeight w j.val) s at h
    rw [FCStructure.share_sum] at h
    change (0 : Real) ≤ ∑ j : Fin n, (pointWeight w j.val : Real) * (frequencyRow B j : Real)
    exact_mod_cast h

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
