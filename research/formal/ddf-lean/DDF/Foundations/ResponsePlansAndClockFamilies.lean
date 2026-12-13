import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Basic

namespace DDF.Foundations.ResponsePlansAndClockFamilies

abbrev ResponsePlan (M : Type*) := Set M → M → Prop

def DependsOn {M : Type*} (P : ResponsePlan M) (past : M → M → Prop) : Prop :=
  ∀ H K e, (∀ p, past p e → (p ∈ H ↔ p ∈ K)) → (P H e ↔ P K e)

def Influences {M : Type*} (P : ResponsePlan M) (p e : M) : Prop :=
  ∃ H K, (∀ q, q ≠ p → (q ∈ H ↔ q ∈ K)) ∧ P H e ∧ ¬ P K e

def FinitelyObserved {M : Type*} (P : ResponsePlan M) : Prop :=
  ∀ H e, ∃ s : Finset M, ∀ K, (∀ p ∈ s, p ∈ H ↔ p ∈ K) → (P H e ↔ P K e)

def petitionRule {M : Type*} (rel : M → M → Prop) : ResponsePlan M :=
  fun H e => ∃ p ∈ H, rel p e

theorem petitionRule_influences {M : Type*} (rel : M → M → Prop) (p e : M) :
    Influences (petitionRule rel) p e ↔ rel p e := by
  constructor
  · rintro ⟨H, K, agree, ⟨q, hq, edge⟩, no⟩
    by_cases eq : q = p
    · exact eq ▸ edge
    · exact (no ⟨q, (agree q eq).mp hq, edge⟩).elim
  · intro edge
    exact ⟨{p}, ∅, fun q h => by simp [h], ⟨p, rfl, edge⟩, fun ⟨_, h, _⟩ => h⟩

/-- Each clock specifies the strict past its decisions can inspect. -/
structure ClockFamily (M ι : Type*) where
  earlier : ι → M → M → Prop

namespace ClockFamily

variable {M ι : Type*} (C : ClockFamily M ι)

def commonPast (p e : M) : Prop := ∀ i, C.earlier i p e

theorem influence_edge {P : ResponsePlan M} (locality : ∀ i, DependsOn P (C.earlier i))
    {p e : M} (hit : Influences P p e) : C.commonPast p e := by
  obtain ⟨H, K, agree, yes, no⟩ := hit
  intro i
  by_contra missed
  exact no ((locality i H K e (fun q hq => agree q (fun eq => missed (eq ▸ hq)))).mp yes)

/-- Patching a finite determining set one site at a time gives locality in the common past. -/
theorem finite_locality {P : ResponsePlan M} (locality : ∀ i, DependsOn P (C.earlier i))
    (finite : FinitelyObserved P) : DependsOn P C.commonPast := by
  classical
  intro H K e agree
  let mix (s : Finset M) : Set M := {p | if p ∈ s then p ∈ K else p ∈ H}
  have stable (s : Finset M) : P H e ↔ P (mix s) e := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert p s _ ih =>
      apply ih.trans
      by_cases edge : C.commonPast p e
      · have same : mix s = mix (insert p s) := by
          ext q
          by_cases eq : q = p
          · subst q
            simp [mix, agree p edge]
          · simp [mix, eq]
        rw [same]
      · obtain ⟨i, missed⟩ := not_forall.mp edge
        apply locality i
        intro q earlier
        have ne : q ≠ p := fun eq => missed (eq ▸ earlier)
        simp [mix, ne]
  obtain ⟨s, settles⟩ := finite K e
  exact (stable s).trans ((settles (mix s) (fun p hp => by simp [mix, hp])).symm)

theorem petition_iff (rel : M → M → Prop) :
    (∀ i, DependsOn (petitionRule rel) (C.earlier i)) ↔ ∀ p e, rel p e → C.commonPast p e := by
  constructor
  · exact fun h p e hp => C.influence_edge h ((petitionRule_influences rel p e).mpr hp)
  · intro sub i H K e agree
    constructor
    · rintro ⟨p, hp, edge⟩
      exact ⟨p, (agree p (sub p e edge i)).mp hp, edge⟩
    · rintro ⟨p, hp, edge⟩
      exact ⟨p, (agree p (sub p e edge i)).mpr hp, edge⟩

end ClockFamily

end DDF.Foundations.ResponsePlansAndClockFamilies
