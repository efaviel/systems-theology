import DeckLocal.HeightPencil
import DeckLocal.HeightPosition

/-! The explicit per-window cost allows collinear triples among the interior
degree points. Only concentrations on lines through each selected endpoint enter. -/

namespace DeckLocal.Height

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def pencilCost (T : Finset Degree) (p : Degree) : ℕ :=
  max ((T.card+1)/2) (T.sup (pencilLoad T p))

def directedCost (S : Finset Degree) (score : Degree → ℕ) (t : Degree × Degree) : ℕ :=
  pencilCost (S.filter fun x => score x<score t.1) t.1 +
  pencilCost (S.filter fun x => score t.2<score x) t.2

theorem pencil_window (S : Finset Degree) (score : Degree → ℕ) (k : ℕ) (t : Degree × Degree)
    (budget : directedCost S score t+2≤k) : WindowCertificate S score k t := by
  classical
  let A := S.filter fun z => score z<score t.1
  let B := S.filter fun z => score t.2<score z
  have cover (T : Finset Degree) (p : Degree) (out : p∉T) :
      ∃ F : List DegreeLine,F.length≤pencilCost T p ∧ (∀ f∈F,f.atPoint p≠0) ∧
        ∀ z∈T,∃ f∈F,f.atPoint z=0 := by
    apply pencil_cover p T (pencilCost T p) out
    · have h : (T.card+1)/2≤pencilCost T p := le_max_left _ _
      omega
    · intro z hz
      exact (Finset.le_sup (f:=pencilLoad T p) hz).trans (le_max_right _ _)
  obtain ⟨X,sx,nzX,zeroX⟩ := cover A t.1 (by simp [A])
  obtain ⟨Y,sy,nzY,zeroY⟩ := cover B t.2 (by simp [B])
  let L := X.map DegreeLine.onSource ++ Y.map DegreeLine.onTarget
  have size : L.length=X.length+Y.length := by simp [L]
  change pencilCost A t.1+pencilCost B t.2+2≤k at budget
  refine ⟨L.length,by omega,L.get,?_,?_⟩
  · apply prod_ne_zero_iff.mpr
    intro i _
    have mem : L.get i∈L := List.get_mem L i
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨f,hf,eqn⟩ := List.mem_map.mp h
      change (L.get i).eval t.1 t.2≠0
      rw [← eqn,DegreeLine.eval_source]
      exact nzX f hf
    · obtain ⟨f,hf,eqn⟩ := List.mem_map.mp h
      change (L.get i).eval t.1 t.2≠0
      rw [← eqn,DegreeLine.eval_target]
      exact nzY f hf
  · intro u hu v hv sides
    have killed : ∃ f∈L,f.eval u v=0 := by
      rcases sides with left|right
      · obtain ⟨f,hf,eqn⟩ := zeroX u (mem_filter.mpr ⟨hu,left⟩)
        exact ⟨f.onSource,List.mem_append_left _ (List.mem_map.mpr ⟨f,hf,rfl⟩),by simpa using eqn⟩
      · obtain ⟨f,hf,eqn⟩ := zeroY v (mem_filter.mpr ⟨hv,right⟩)
        exact ⟨f.onTarget,List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,rfl⟩),by simpa using eqn⟩
    obtain ⟨f,mem,zero⟩ := killed
    obtain ⟨j,eqn⟩ := List.mem_iff_get.mp mem
    exact prod_eq_zero (mem_univ j) (by simpa only [eqn] using zero)

theorem reconstruct_pencil_cost {n k : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before]
    (profile : degreeProfile A.before=degreeProfile B.before) (deck : SameDeck A.before B.before k)
    (hkn : k≤n) (hn : 0<n) (uniform : UniformClasses A.before)
    (cost : ∀ t∈unresolvedKeys A.before,directedCost (middleColors A) (orderedCode n) t+2≤k) :
    Nonempty (A.before ≃r B.before) := by
  apply position_from_windows A B profile deck hkn hn uniform
  intro v hv _ _ _
  exact pencil_window _ _ _ _ (cost _ (mem_image_of_mem _ hv))

theorem nine_pencil_cost {n : ℕ} (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (uniform : UniformClasses A.before)
    (cost : ∀ t∈unresolvedKeys A.before,directedCost (middleColors A) (orderedCode n) t≤7) :
    Nonempty (A.before ≃r B.before) :=
  reconstruct_pencil_cost A B five.2.2.2.1 deck hn (by omega) uniform (fun t ht => by have := cost t ht; omega)

#print axioms reconstruct_pencil_cost
#print axioms nine_pencil_cost

end DeckLocal.Height

