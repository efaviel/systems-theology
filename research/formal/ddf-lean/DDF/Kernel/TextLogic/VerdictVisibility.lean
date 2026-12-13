import DDF.Kernel.TextLogic.Corpus.Trials
import Mathlib.Data.List.Nodup

/-!
# Which switches must a researcher see?

A tag required in every route answers a necessity question. The tags
needed to reconstruct a verdict from a partial record answer an observation
question. On the domain of all consistent sublists the latter set is
exactly the union of the minimal supports. The result concerns the binary
entailment decision. Reporting conflict, refutation or the full status is
a separate task.
-/

namespace DDF.Kernel.TextLogicBridge.Visibility

open TextLogic.Overlay

variable {T W C : Type} {s : Semantics T W C} {c : C} {u : List T}

def Consistent (s : Semantics T W C) (g : List T) := ∃ w, Fits s g w

def Agrees (visible : T → Prop) (g h : List T) :=
  ∀ t, visible t → (t ∈ g ↔ t ∈ h)

def Sufficient (s : Semantics T W C) (c : C) (u : List T) (visible : T → Prop) :=
  ∀ g h, g.Sublist u → h.Sublist u → Consistent s g → Consistent s h →
    Agrees visible g h → (Entails s g c ↔ Entails s h c)

private theorem restrict_fits {g h : List T} {w : W} (sub : h ⊆ g)
    (a : Fits s g w) : Fits s h w := ⟨a.1, fun t ht => a.2 t (sub ht)⟩

variable [DecidableEq T]

/-- Repeatedly delete a switch while truth is preserved. A satisfying
world survives every deletion, so failure of entailment provides an
actual counterexample. -/
theorem extract (g : List T) (nd : g.Nodup) (ent : Entails s g c) :
    ∃ m, m.Sublist g ∧ MinimalSupport s m c := by
  classical
  by_cases done : ∀ t ∈ g, Counterexample s (g.erase t) c
  · exact ⟨g, List.Sublist.refl _, nd, ent, done⟩
  replace done : ∃ t ∈ g, ¬ Counterexample s (g.erase t) c := by
    by_contra none
    exact done fun t ht => Classical.byContradiction fun h => none ⟨t,ht,h⟩
  obtain ⟨t, ht, keep⟩ := done
  have smaller : Entails s (g.erase t) c := by
    obtain ⟨w, hw⟩ := ent.1
    exact ⟨⟨w, restrict_fits List.erase_subset hw⟩,
      fun v hv => Classical.byContradiction fun bad => keep ⟨v,hv,bad⟩⟩
  obtain ⟨m,sub,cert⟩ := extract (g.erase t) (List.erase_sublist.nodup nd) smaller
  exact ⟨m,sub.trans List.erase_sublist,cert⟩
termination_by g.length
decreasing_by
  rw [List.length_erase_of_mem ht]
  have := List.length_pos_of_mem ht
  omega

theorem sufficient_iff (nd : u.Nodup) (visible : T → Prop) :
    Sufficient s c u visible ↔
      ∀ m, m.Sublist u → MinimalSupport s m c → ∀ t ∈ m, visible t := by
  classical
  constructor
  · intro ok m sub supp t ht
    by_contra hidden
    obtain ⟨w,hw,bad⟩ := supp.2.2 t ht
    have same : Agrees visible m (m.erase t) := by
      intro v hv
      exact (List.mem_erase_of_ne (show v ≠ t from fun e => hidden (e ▸ hv))).symm
    have e := (ok m (m.erase t) sub (List.erase_sublist.trans sub) supp.2.1.1
      ⟨w,hw⟩ same).mp supp.2.1
    exact bad (e.2 w hw)
  · intro all g h sg sh cg ch same
    have forward (a b : List T) (sa : a.Sublist u) (cb : Consistent s b)
        (eqv : Agrees visible a b) (ent : Entails s a c) : Entails s b c := by
      obtain ⟨m, sm, supp⟩ := extract a (sa.nodup nd) ent
      have sub : m ⊆ b := by
        intro t ht
        exact (eqv t (all m (sm.trans sa) supp t ht)).mp (sm.subset ht)
      exact ⟨cb, fun w hw => supp.2.1.2 w (restrict_fits sub hw)⟩
    exact ⟨forward g h sg ch same, forward h g sh cg (fun t ht => (same t ht).symm)⟩

/-- An executable finite criterion for a proposed list of tags. -/
def enough (m : FiniteModel T W C) (c : C) (u v : List T) :=
  (findAllMinimalSupports m c u).all (fun g => g.all (fun t => decide (t ∈ v)))

theorem enough_iff (m : FiniteModel T W C) (c : C) (u v : List T) (nd : u.Nodup) :
    enough m c u v = true ↔ Sufficient m.sem c u (· ∈ v) := by
  simp [enough, sufficient_iff nd, findAllMinimalSupports_iff]

/-- In the testimony experiment Long is globally necessary. Recording
Long alone misses the difference between [Long] and [Long,Law].
The three visible tags suffice even without Short or Voice. -/
theorem testimony :
    let p := Corpus.explicit_testimony.p
    GloballyNecessary p.model.sem p.universe 1 () ∧
    ¬ Sufficient p.model.sem () p.universe (· ∈ [1]) ∧
    Sufficient p.model.sem () p.universe (· ∈ [1,2,3]) := by
  dsimp only
  have nd : Corpus.explicit_testimony.p.universe.Nodup := List.nodup_range
  rw [← checkNecessary_iff, ← enough_iff _ _ _ [1] nd,
    ← enough_iff _ _ _ [1,2,3] nd]
  decide

/-- With all three projected switches visible, a contradiction can
still hide in the omitted Short reading. -/
theorem conflict_hidden :
    let p := Corpus.explicit_testimony.p
    Agrees (· ∈ [1,2,3]) [1,2] [0,1,2] ∧
    Entails p.model.sem [1,2] () ∧ ¬ Consistent p.model.sem [0,1,2] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl|rfl <;> decide
  · rw [← checkEntails_iff]
    decide
  · unfold Consistent
    rw [← checkSat_iff]
    decide

end DDF.Kernel.TextLogicBridge.Visibility
