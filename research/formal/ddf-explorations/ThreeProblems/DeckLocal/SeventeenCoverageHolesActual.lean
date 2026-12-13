import DeckLocal.SeventeenCoverageHolesProfile
import DeckLocal.SeparationOrder

/-! Transfer of the six-by-two-by-six classification along an arbitrary
rank presentation of a fourteen-point causal order. -/

namespace DeckLocal.SeventeenCoverage.Holes

open Finset DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

def rank : V Side → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private theorem missing (p : Side → Prop) [DecidablePred p] (h : (univ.filter p).card=5) :
    ∃ m : Side,∀ x,p x ↔ x≠m := by
  classical
  have c : (univ.filter p)ᶜ.card=1 := by rw [card_compl,Fintype.card_fin,h]
  obtain ⟨m,eq⟩ := card_eq_one.mp c
  refine ⟨m,fun x => ?_⟩
  have no : ¬p x ↔ x=m := by
    have := Finset.ext_iff.mp eq x
    simpa using this
  tauto

/-- An actual relation presented on ranks of sizes 6,2,6 reverses whenever
each middle event has five neighbors on each flank and its degree profile is
symmetric. Both optional low/high incidences and the original labels are arbitrary. -/
theorem presented {A : Type} [Fintype A] (q : A → A → Prop) [DecidableRel q] (e : V Side ≃ A)
    (levels : ∀ i j,q (e i) (e j) → rank i < rank j)
    (trans : ∀ {x y z},q x y → q y z → q x z)
    (below : ∀ b,(univ.filter fun x => q (e (low x)) (e (mid b))).card=5)
    (above : ∀ b,(univ.filter fun x => q (e (mid b)) (e (top x))).card=5)
    (symmetry : degreeProfile q=degreeProfile (flipRel q)) : Nonempty (q ≃r flipRel q) := by
  choose L hl using fun b => missing _ (below b)
  choose R hr using fun b => missing _ (above b)
  let E (x y : Side) := q (e (low x)) (e (top y))
  have force : Forced L R E := fun x y b lx ry => trans ((hl b x).mpr lx) ((hr b y).mpr ry)
  let f : shape L R E ≃r q := ⟨e,by
    rintro (x|b|x) (y|c|y)
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩
    · exact hl c x
    · rfl
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩
    · exact hr b y
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩
    · exact ⟨fun edge => by have h := levels _ _ edge; simp [rank] at h,False.elim⟩⟩
  have ds := (degreeProfile_congr f).trans (symmetry.trans (degreeProfile_congr (relIsoFlip f)).symm)
  obtain ⟨self⟩ := five_neighbors force ds
  exact ⟨f.symm.trans (self.trans (relIsoFlip f))⟩

theorem presented_six {A : Type} [Fintype A] (q : A → A → Prop) [DecidableRel q] (e : V Side ≃ A)
    (levels : ∀ i j,q (e i) (e j) → rank i < rank j)
    (trans : ∀ {x y z},q x y → q y z → q x z)
    (below : ∀ b,(univ.filter fun x => q (e (low x)) (e (mid b))).card=6)
    (above : ∀ b,(univ.filter fun x => q (e (mid b)) (e (top x))).card=6)
    (symmetry : degreeProfile q=degreeProfile (flipRel q)) : Nonempty (q ≃r flipRel q) := by
  have all (p : Side → Prop) [DecidablePred p] (c : (univ.filter p).card=6) : ∀ x,p x := by
    simpa using (card_filter_eq_iff.mp (show (univ.filter p).card=univ.card by simpa using c))
  have fill (i j : V Side) (h : rank i < rank j) : q (e i) (e j) := by
    rcases i with x|b|x <;> rcases j with y|c|y
    · exact (Nat.lt_irrefl _ h).elim
    · exact all _ (below c) x
    · exact trans (all (fun z => q (e (low z)) (e (mid false))) (below false) x)
        (all (fun z => q (e (mid false)) (e (top z))) (above false) y)
    · simp [rank] at h
    · exact (Nat.lt_irrefl _ h).elim
    · exact all _ (above b) y
    · simp [rank] at h
    · simp [rank] at h
    · exact (Nat.lt_irrefl _ h).elim
  have eq (x y : A) : q x y ↔ rank (e.symm x)<rank (e.symm y) := by
    simpa using Iff.intro (levels (e.symm x) (e.symm y)) (fill (e.symm x) (e.symm y))
  apply DeckLocal.Separation.ferrers_reconstruct symmetry
  intro y z
  have nested (a b : A) (h : rank (e.symm a)≤rank (e.symm b)) :
      DeckLocal.Separation.past q a⊆DeckLocal.Separation.past q b := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(eq x b).mpr (((eq x a).mp (mem_filter.mp hx).2).trans_le h)⟩
  exact (le_total (rank (e.symm z)) (rank (e.symm y))).elim (fun h => Or.inl (nested _ _ h)) (fun h => Or.inr (nested _ _ h))

#print axioms presented
#print axioms presented_six
end
end DeckLocal.SeventeenCoverage.Holes

