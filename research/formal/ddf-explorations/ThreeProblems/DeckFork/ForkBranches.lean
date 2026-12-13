import DeckFork.Middle
import DeckFork.Observations

/-! Five tuple positions isolate the two ordered branch pairs, leaving four
positions for joint branch-specific observations in a nine-card deck. -/

namespace DeckFork
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {n k : ℕ} {P Q : BoundedCausalSet (Fin n)} [DecidableRel P.before] [DecidableRel Q.before]

omit [DecidableRel P.before] in
private theorem no_bottom {x y : Fin n} (ne : x ≠ y) (xy : ¬P.before x y) : x ≠ P.bot := by
  rintro rfl
  exact xy (P.bot_before y ne.symm)

omit [DecidableRel P.before] in
private theorem no_top {x y : Fin n} (ne : x ≠ y) (yx : ¬P.before y x) : x ≠ P.top := by
  rintro rfl
  exact yx (P.before_top y ne.symm)

private theorem positive_future {x : Fin n} (nt : x ≠ P.top) : 0 < outDeg P.before x :=
  Finset.card_pos.mpr ⟨P.top,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.before_top x nt⟩⟩

private theorem common_le_in (x y : Fin n) : commonPredCount P.before x y ≤ inDeg P.before x :=
  Finset.card_le_card fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩

theorem MiddleFork.common_pred_ge_two (F : MiddleFork P) : 2 ≤ commonPredCount P.before F.left F.right := by
  have ms := ((F.exhaustive F.stem).2 (Or.inl rfl)).2
  obtain ⟨a,_,as⟩ := below_chain ms
  have ne : a ≠ F.stem := fun h => P.irrefl _ (h ▸ as)
  have sub : {a,F.stem} ⊆ (Finset.univ.filter fun x => P.before x F.left ∧ P.before x F.right) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.trans as F.leftBranch,P.trans as F.rightBranch⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.leftBranch,F.rightBranch⟩
  simpa [commonPredCount,ne] using Finset.card_le_card sub

theorem MiddleFork.branch_weight_pos (F : MiddleFork P) : 0 < forkWeight P.before F.left F.right := by
  have common := F.common_pred_ge_two
  have l := ((F.exhaustive F.left).2 (Or.inr (Or.inl rfl))).1
  have r := ((F.exhaustive F.right).2 (Or.inr (Or.inr rfl))).1
  exact mul_pos (by change 0 < (commonPredCount P.before F.left F.right : ℤ) - 1; omega)
    (mul_pos (by omega) (by omega))

private theorem orient_branches {z : Bool → Fin n} (F : MiddleFork P) (ne : z false ≠ z true)
    (xy : ¬P.before (z false) (z true)) (yx : ¬P.before (z true) (z false))
    (mx : IsMiddle P.before (z false)) (my : IsMiddle P.before (z true)) :
    z = branchPair F.left F.right ∨ z = branchPair F.right F.left := by
  have pair {a b : Fin n} (ha : z false = a) (hb : z true = b) : z = branchPair a b := by
    funext i
    cases i <;> assumption
  rcases (F.exhaustive _).1 mx with xs | xl | xr <;> rcases (F.exhaustive _).1 my with ys | yl | yr
  · exact False.elim (ne (xs.trans ys.symm))
  · exact False.elim (xy (xs ▸ yl ▸ F.leftBranch))
  · exact False.elim (xy (xs ▸ yr ▸ F.rightBranch))
  · exact False.elim (yx (ys ▸ xl ▸ F.leftBranch))
  · exact False.elim (ne (xl.trans yl.symm))
  · exact Or.inl (pair xl yr)
  · exact False.elim (yx (ys ▸ xr ▸ F.rightBranch))
  · exact Or.inr (pair xr yl)
  · exact False.elim (ne (xr.trans yr.symm))

/-- For every bounded fork, the five-slot signed gate vanishes everywhere
except the two possible orderings of its branches. Their weight is positive. -/
theorem MiddleFork.branch_marker (F : MiddleFork P) :
    TwoMarks (rooted P.before forkProbe) (branchPair F.left F.right) (branchPair F.right F.left)
      (forkWeight P.before F.left F.right) := by
  intro z
  rw [rooted_forkProbe]
  have pairs : branchPair F.left F.right ≠ branchPair F.right F.left := fun eq => F.apart (congrFun eq false)
  by_cases forward : z = branchPair F.left F.right
  · subst z
    have h : F.left ≠ F.right ∧ ¬P.before F.left F.right ∧ ¬P.before F.right F.left :=
      ⟨F.apart,F.noLeft,F.noRight⟩
    simp only [branchPair,Bool.cond_false,Bool.cond_true] at pairs ⊢
    simp [h,pairs]
  by_cases reverse : z = branchPair F.right F.left
  · subst z
    have h : F.right ≠ F.left ∧ ¬P.before F.right F.left ∧ ¬P.before F.left F.right :=
      ⟨F.apart.symm,F.noRight,F.noLeft⟩
    simp only [branchPair,Bool.cond_false,Bool.cond_true] at pairs ⊢
    simp [h,pairs.symm,forkWeight_comm P.before F.right F.left]
  simp only [ite_eq_right forward,ite_eq_right reverse,add_zero]
  split
  · rename_i pat
    obtain ⟨ne,xy,yx⟩ := pat
    by_contra big
    have ix := no_bottom (P := P) ne xy
    have iy := no_bottom (P := P) ne.symm yx
    have pos : 0 < commonPredCount P.before (z false) (z true) :=
      Finset.card_pos.mpr ⟨P.bot,Finset.mem_filter.mpr ⟨Finset.mem_univ _,P.bot_before _ ix,P.bot_before _ iy⟩⟩
    have ax := positive_future (no_top (P := P) ne yx)
    have ay := positive_future (no_top (P := P) ne.symm xy)
    have c : 2 ≤ commonPredCount P.before (z false) (z true) := by
      by_contra! small
      have one : commonPredCount P.before (z false) (z true) = 1 := by omega
      simp [forkWeight,one] at big
    have o0 : 2 ≤ outDeg P.before (z false) := by
      by_contra! small
      have one : outDeg P.before (z false) = 1 := by omega
      simp [forkWeight,one] at big
    have o1 : 2 ≤ outDeg P.before (z true) := by
      by_contra! small
      have one : outDeg P.before (z true) = 1 := by omega
      simp [forkWeight,one] at big
    have c' : 2 ≤ commonPredCount P.before (z true) (z false) := by
      rwa [commonPredCount_comm]
    have middle0 : IsMiddle P.before (z false) := ⟨o0,c.trans (common_le_in _ _)⟩
    have middle1 : IsMiddle P.before (z true) := ⟨o1,c'.trans (common_le_in _ _)⟩
    exact (orient_branches F ne xy yx middle0 middle1).elim forward reverse
  · rfl

/-- All features in the family are coherently oriented, provided any pair
uses at most the remaining four observation slots at k = 9. -/
theorem align_branch_features {ι : Type*} (F : MiddleFork P) (G : MiddleFork Q)
    (deck : SameDeck P.before Q.before k) (hkn : k ≤ n)
    {arity : ι → ℕ} (A : (i : ι) → Probe (Bool ⊕ Fin (arity i)))
    (budget : ∀ i j, 5 + arity i + arity j ≤ k) :
    (profile P.before A (branchPair F.left F.right) = profile Q.before A (branchPair G.left G.right) ∧
     profile P.before A (branchPair F.right F.left) = profile Q.before A (branchPair G.right G.left)) ∨
    (profile P.before A (branchPair F.left F.right) = profile Q.before A (branchPair G.right G.left) ∧
     profile P.before A (branchPair F.right F.left) = profile Q.before A (branchPair G.left G.right)) :=
  align_marked_profiles deck hkn forkProbe F.branch_marker G.branch_marker F.branch_weight_pos.ne' A
    (fun i j => by simpa using budget i j)

#print axioms MiddleFork.branch_marker
#print axioms align_branch_features
end DeckFork
