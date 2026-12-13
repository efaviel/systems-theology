import FCNineCover.OrbitData
import FCNineCover.DoubleTransport

namespace ThreeProblems.FCNineCover.Double

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeficit

abbrev SolvedPairs := ∀ i, i<7955 → ∀ m X, pairAt i=some (m,X) →
  ∀ M, marks[m]?=some M → Safe (unpack 7 (M.blocks cores)) (unpack 7 M.marked) (unpack 7 X)

private theorem markAt_val (i : Fin marks.size) : markAt i.val = marks[i] := by
  simp only [markAt,Array.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

private theorem mk_info (i : Fin marks.size) (h : markOK i.val) :
    (marks[i]).core<cores.size ∧ Good 7 (marks[i].blocks cores) ∧ Good 7 marks[i].marked ∧
      checkStabilizer (marks[i].blocks cores) marks[i].marked (fixedAt i.val) ∧
      ((marks[i].blocks cores).length + 2*marks[i].marked.length ≤ 16 →
        checkImages marks[i].marked (orbitAt marks[i].core) (groupAt marks[i].core) (imageDataAt i.val)) := by
  unfold markOK at h
  rw [markAt_val i] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine ⟨h.1,masksOK_good h.2.1,masksOK_good h.2.2.1,h.2.2.2.1,?_⟩
  intro fits
  rcases h.2.2.2.2 with tooLarge | yes
  · omega
  · exact yes

private theorem selected_info (i : Fin marks.size) (h : transportsOK i.val)
    (v : Fin (orbitAt marks[i].core).size) :
    let X := (orbitAt marks[i].core)[v]
    Good 7 X ∧ (X.length ≤ marks[i].marked.length →
      (marks[i].blocks cores).length+marks[i].marked.length+X.length ≤ 16 →
      checkTransport i.val X (fixedAt i.val) (transportWord i.val v.val)) := by
  unfold transportsOK at h
  rw [markAt_val i] at h
  have z:=List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt)
  rw [Array.getElem?_eq_getElem v.isLt,Option.getD_some] at z
  obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp z
  refine ⟨masksOK_good good,?_⟩
  intro a b
  rcases Bool.or_eq_true_iff.mp rest with tooLarge |yes
  · have : marks[i].marked.length < ((orbitAt marks[i].core)[v]).length ∨
        16 < (marks[i].blocks cores).length + marks[i].marked.length + ((orbitAt marks[i].core)[v]).length :=
      of_decide_eq_true tooLarge
    omega
  · exact yes

theorem joined_safe (markDone : NumRange (fun i => markOK i=true) 0 350)
    (moveDone : NumRange (fun i => transportsOK i=true) 0 350)
    (completeCores : ∀ (i j : Fin cores.size) (p : Equiv.Perm (Fin 7)),
      rename p (unpack 7 cores[i]) = unpack 7 cores[j] →
      i=j ∧ ∃ w ∈ groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv = p)
    (safe : SolvedPairs) (i j : Fin marks.size) (p : Equiv.Perm (Fin 7))
    (core : rename p (unpack 7 (marks[j].blocks cores)) = unpack 7 (marks[i].blocks cores))
    (order : (unpack 7 marks[j].marked).card ≤ (unpack 7 marks[i].marked).card)
    (room : (unpack 7 (marks[i].blocks cores)).card+(unpack 7 marks[i].marked).card+
      (unpack 7 marks[j].marked).card ≤ 16) :
    Safe (unpack 7 (marks[i].blocks cores)) (unpack 7 marks[i].marked)
      (rename p (unpack 7 marks[j].marked)) := by
  have idx (v : Fin marks.size) : v.val<350 := lt_of_lt_of_eq v.isLt mark_length
  obtain ⟨ci,gci,gyi,stab,_⟩ := mk_info i (markDone i.val (by omega) (idx i))
  obtain ⟨cj,_,gyj,_,images⟩ := mk_info j (markDone j.val (by omega) (idx j))
  rw [good_card gyi,good_card gyj] at order
  rw [good_card gci,good_card gyi,good_card gyj] at room
  have cc : rename p (unpack 7 cores[marks[j].core]) = unpack 7 cores[marks[i].core] := by
    simpa only [Mark.blocks,Array.getElem?_eq_getElem ci,Array.getElem?_eq_getElem cj,Option.getD_some] using core
  obtain ⟨same,w,hw,hv,per⟩ := completeCores ⟨_,cj⟩ ⟨_,ci⟩ p cc
  have same' : marks[j].core=marks[i].core := congrArg Fin.val same
  have cLen : (marks[j].blocks cores).length=(marks[i].blocks cores).length := by simp only [Mark.blocks,same']
  have images' : checkImages marks[j].marked (orbitAt marks[i].core) (groupAt marks[j].core) (imageDataAt j.val) := by
    rw [← same']
    exact images (by omega)
  obtain ⟨v,img⟩ := checked_image images' hw hv
  rw [per] at img
  obtain ⟨gx,transport⟩ := selected_info i (moveDone i.val (by omega) (idx i)) v
  have len : ((orbitAt marks[i].core)[v]).length=marks[j].marked.length := by
    rw [← good_card gx,← img,rename,Finset.card_map,good_card gyj]
  obtain ⟨index,bound,Z,tag,e,ec,ey,ex⟩ :=
    transport_of_check stab (transport (by omega) (by omega))
  have cand := safe index bound i.val Z tag marks[i] (Array.getElem?_eq_getElem i.isLt)
  rw [img]
  apply safe_pull e
  rwa [ec,ey,ex]

end ThreeProblems.FCNineCover.Double


