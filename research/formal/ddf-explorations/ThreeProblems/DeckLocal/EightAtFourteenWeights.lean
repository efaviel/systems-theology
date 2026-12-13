import DeckLocal.EightAtFourteenTable

namespace DeckLocal.EightAtFourteen.Cycle14

open DeckLocal.EightAtSeventeen.Cubic DeckLocal.EightAtSeventeen.Evidence
open DeckLocal.EightAtSeventeen.Cycle (Alias validated group fastStat fast_eq)
open Finset DeckLocal.RigidCore

private def a := FiveRows.get8 798
private theorem good : group.all (valid a) = true := by decide +kernel
private theorem full : fullCover a group = true := by decide +kernel
private theorem separate : separateCodes group = true := by decide +kernel

private theorem cubic_relabel (w : V → ℕ) (g : Rel a ≃r Rel a) : cubic group w = cubic group (fun i => w (g i)) := by
  classical
  apply cubic_eq good full separate
  intro d _
  let reindex : (Rel a ≃r Rel a) ≃ (Rel a ≃r Rel a) :=
    { toFun := fun h => h.trans g
      invFun := fun h => h.trans g.symm
      left_inv := fun h => by ext; simp
      right_inv := fun h => by ext; simp }
  symm
  exact Fintype.sum_equiv reindex _ _ (fun _ => rfl)

theorem decode_aliases (word score : ℕ → ℕ)
    (rows : ∀ i : Fin 464, fastStat (repAt (word i.val)) = score i.val ∧ decode (score i.val) = word i.val)
    (all : ∀ xs ∈ compositions 8 6, Alias word xs) :
    (compositions 8 6).all (agrees group decode) = true := by
  apply List.all_eq_true.mpr
  intro xs mem
  obtain ⟨i,p,hp,coords⟩ := all xs mem
  let g := autoOf a p ((List.all_eq_true.mp good) _ hp)
  have rep : (fun j => wordAt xs (g j)) = repAt (word i.val) := funext coords
  have ec := cubic_relabel (wordAt xs) g
  rw [rep,← fast_eq (repAt (word i.val)),(rows i).1] at ec
  have finalWord := (congrArg decode ec).trans (rows i).2
  apply List.any_eq_true.mpr
  refine ⟨p,hp,List.all_eq_true.mpr fun j _ => ?_⟩
  exact beq_iff_eq.mpr ((coords j).trans (congrArg (fun v => repAt v j) finalWord).symm)

theorem aligns14 {a : ℕ} {codes : List ℕ} (good : codes.all (valid a) = true)
    (decode : ℕ → ℕ) (checked : (compositions 8 6).all (agrees codes decode) = true)
    (w v : V → ℕ) (wp : ∀ i, 0 < w i) (vp : ∀ i, 0 < v i)
    (ws : (∑ i, w i) = 14) (vs : (∑ i, v i) = 14) (same : cubic codes w = cubic codes v) :
    ∃ g : Rel a ≃r Rel a, ∀ i, w i = v (g i) := by
  classical
  have represents (u : V → ℕ) (pos : ∀ i, 0 < u i) (total : (∑ i, u i) = 14) :
      ∃ g : Rel a ≃r Rel a, ∀ i, u (g i) = repAt (decode (cubic codes u)) i := by
    let xs := List.ofFn u
    have inC := composition_member xs (fun x hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact pos i)
    have len : xs.length = 8 := List.length_ofFn
    have sum : xs.sum = 14 := by simpa only [xs,Fin.sum_ofFn] using total
    rw [sum,len] at inC
    obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ((List.all_eq_true.mp checked) _ inC)
    refine ⟨autoOf a p ((List.all_eq_true.mp good) _ hp),?_⟩
    have hw : wordAt xs = u := funext (wordAt_ofFn u)
    intro i
    have h := eq_of_beq (List.all_eq_true.mp e i (List.mem_finRange i))
    change wordAt xs (digit p i) = repAt (decode (cubic codes (wordAt xs))) i at h
    change u (digit p i) = _
    simpa only [hw] using h
  obtain ⟨g,hg⟩ := represents w wp ws
  obtain ⟨h,hh⟩ := represents v vp vs
  refine ⟨g.symm.trans h,fun i => ?_⟩
  have s := (hg (g.symm i)).trans ((congrArg (fun t => repAt (decode t) (g.symm i)) same).trans (hh _).symm)
  change w i = v (h (g.symm i))
  simpa only [g.apply_symm_apply] using s


#print axioms aligns14

end DeckLocal.EightAtFourteen.Cycle14
