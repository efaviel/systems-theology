import DeckLocal.SeventeenDisconnectedForkTransfer

/-! Filtering both tips of a marked fork by their incoming degrees. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

theorem fork_tip_maximal {n : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] {a : Fin 3 → Fin n}
    (h : a∈forkMarks P.before) {j : Fin 3} (nj : j≠0) :
    outDeg P.before (a j)=0 ∧ 0 < inDeg P.before (a j) := by
  have ok := mem_copies.mp (mem_filter.mp h).1
  let e := copyEmbedding ok
  have low : P.before (a 0) (a j) := e.map_rel_iff.mpr ⟨rfl,nj⟩
  refine ⟨card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw => ?_),degree_in_pos low⟩
  have jw := (mem_filter.mp hw).2
  have mem : w∈univ.filter (P.before (a 0)) := mem_filter.mpr ⟨mem_univ _,P.trans low jw⟩
  rw [fork_tips h] at mem
  obtain rfl|rfl : w=a 1 ∨ w=a 2 := by simpa using mem
  · exact nj (e.map_rel_iff.mp jw).1
  · exact nj (e.map_rel_iff.mp jw).1

private def wall (m : ℕ) : Line := ⟨m,0,-1⟩

noncomputable def walls (U : Finset ℕ) := U.toList.map wall

theorem tip_clear (U : Finset ℕ) (c : Color) (bad : c.2∈U) : value (walls U) c=0 := by
  unfold value
  apply List.prod_eq_zero
  refine List.mem_map.mpr ⟨wall c.2,List.mem_map.mpr ⟨c.2,Finset.mem_toList.mpr bad,rfl⟩,?_⟩
  simp [wall,Line.eval]

theorem tip_live (U : Finset ℕ) (one : 1∉U) : value (walls U) (0,1)≠0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨u,hu,zero⟩ := List.mem_map.mp h
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
  have ne : m≠1 := fun eq => one (eq ▸ Finset.mem_toList.mp hm)
  simp [Line.eval,wall] at zero
  omega

theorem tip_constant (U : Finset ℕ) (c : Color) (h : c.2=1) : value (walls U) c=value (walls U) (0,1) := by
  simp [value,walls,List.map_map,Function.comp_def,wall,Line.eval,h]

theorem fork_tips_test {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (deck : SameDeck P.before Q.before k) (fit : k≤n) (L : List Line) (live : value L (2,0)≠0)
    (ar : ∀ a∈copies forkShape P.before,color P.before (a 0)≠(2,0) → value L (color P.before (a 0))=0)
    (as' : ∀ a∈copies forkShape Q.before,color Q.before (a 0)≠(2,0) → value L (color Q.before (a 0))=0)
    (U : Finset ℕ) (one : 1∉U)
    (pmax : ∀ a∈forkMarks P.before,∀ i : Fin 3,i≠0 → inDeg P.before (a i)≠1 → inDeg P.before (a i)∈U)
    (qmax : ∀ a∈forkMarks Q.before,∀ i : Fin 3,i≠0 → inDeg Q.before (a i)≠1 → inDeg Q.before (a i)∈U)
    (budget : 3+L.length+2*U.card≤k) (src : ForkHit P) : ForkHit Q := by
  classical
  let L1 := (walls U).map (fun l => ((1 : Fin 3),l))
  let L2 := (walls U).map (fun l => ((2 : Fin 3),l))
  let w : ℕ → ℤ := fun z => if z=2 then 1 else 0
  let v := value (walls U) (0,1)
  have nv : v≠0 := tip_live U one
  have term (c : Fin 3 → Color) : factors (L1++L2) c=value (walls U) (c 1)*value (walls U) (c 2) := by
    simp [L1,L2,factors,value,List.map_map,Function.comp_def]
  have parse (R : CausalSet (Fin n)) [DecidableRel R.before]
      (cover : ∀ a∈forkMarks R.before,∀ i : Fin 3,i≠0 → inDeg R.before (a i)≠1 → inDeg R.before (a i)∈U)
      (a) (ha : a∈forkMarks R.before) :
      factors (L1++L2) (fun j => color R.before (a j))=(v*v)*w (forkScore R.before a) := by
    rw [term]
    have p := (fork_tip_maximal R ha (j:=1) (by decide)).2
    have q := (fork_tip_maximal R ha (j:=2) (by decide)).2
    by_cases left : inDeg R.before (a 1)=1
    · rw [tip_constant U (color R.before (a 1)) left]
      by_cases right : inDeg R.before (a 2)=1
      · rw [tip_constant U (color R.before (a 2)) right]
        simp [w,forkScore,left,right,v]
      · rw [tip_clear U (color R.before (a 2)) (cover a ha 2 (by decide) right)]
        simp [w,forkScore,show inDeg R.before (a 1)+inDeg R.before (a 2)≠2 by omega]
    · rw [tip_clear U (color R.before (a 1)) (cover a ha 1 (by decide) left)]
      simp [w,forkScore,show inDeg R.before (a 1)+inDeg R.before (a 2)≠2 by omega]
  have aggregate (R : CausalSet (Fin n)) [DecidableRel R.before]
      (cover : ∀ a∈forkMarks R.before,∀ i : Fin 3,i≠0 → inDeg R.before (a i)≠1 → inDeg R.before (a i)∈U) :
      (∑ a∈forkMarks R.before,factors (L1++L2) (fun i => color R.before (a i))) =
      (v*v)*2*(∑ a∈forkReps R.before,w (forkScore R.before a)) := by
    rw [mul_assoc,←sum_fork_twice]
    rw [mul_sum]
    exact sum_congr rfl (fun a ha => parse R cover a ha)
  have obs := marked_factors deck fit forkShape 0 (2,0) L live ar as' (L1++L2) (by simp [L1,L2,walls]; omega)
  rw [aggregate P pmax,aggregate Q qmax] at obs
  have eq := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero nv nv) (by decide : (2:ℤ)≠0)) obs
  have count (R : CausalSet (Fin n)) [DecidableRel R.before] :
      (((forkReps R.before).filter (fun a => forkScore R.before a=2)).card:ℤ)=∑ a∈forkReps R.before,w (forkScore R.before a) := by
    simp only [w,←sum_filter]
    simp
  rw [←count,←count] at eq
  have sizes : ((forkReps P.before).filter (fun a => forkScore P.before a=2)).card=
      ((forkReps Q.before).filter (fun a => forkScore Q.before a=2)).card := by exact_mod_cast eq
  obtain ⟨a,ha,hit⟩ := src
  have pos : 0<((forkReps P.before).filter (fun a => forkScore P.before a=2)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hit⟩⟩
  obtain ⟨b,hb⟩ := card_pos.mp (sizes ▸ pos)
  exact ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩

#print axioms fork_tips_test

end DeckLocal.Seventeen
