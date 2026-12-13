import DeckLocal.SeventeenDisconnectedChain

/-! The two endpoint spectra of a chain factor. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def upperDegrees (D : Finset Color) (t : ℕ) := insert t ((otherAt t (transposeColors D)).image Prod.fst)

theorem chain_plan {n k t d : ℕ} (pos : 0<t) (P Q : CausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] {D : Finset Color}
    (pd : activeColors (colors P.before) t=D) (qd : activeColors (colors Q.before) t=D)
    (deck : SameDeck P.before Q.before k) (fit : k≤n) (budget : t+1+d≤k)
    (plan : PlanAt t D (frequency (color P.before) (t,0)) d) :
    ChainHit P t ↔ ChainHit Q t := by
  classical
  have clear (R : CausalSet (Fin n)) [DecidableRel R.before] (eq : activeColors (colors R.before) t=D)
      (a) (ha : a∈copies (chainShape t) R.before) (ne : color R.before (a 0)≠(t,0)) :
      value plan.lines (color R.before (a 0))=0 := by
    have el := eligible_of_embedding (copyEmbedding (mem_copies.mp ha)) (0 : Fin (t+1))
    rw [chain_color] at el
    have ge : t≤(color R.before (a 0)).1 := by
      have z := el.1
      change t-(0 : Fin (t+1)).val≤(color R.before (a 0)).1 at z
      simpa using z
    apply plan.clear _ _ (by omega) ne
    rw [←eq]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,Or.inl ge⟩
  have hit (R : CausalSet (Fin n)) [DecidableRel R.before] (eq : activeColors (colors R.before) t=D)
      (a) (ha : a∈marked (chainShape t) R.before 0 (t,0)) : inDeg R.before (a (Fin.last t))∈upperDegrees D t := by
    let z := a (Fin.last t)
    obtain ⟨cp,bottom⟩ := mem_filter.mp ha
    have ok := mem_copies.mp cp
    have el := eligible_of_embedding (copyEmbedding ok) (Fin.last t)
    rw [chain_color] at el
    have ge : t ≤ inDeg R.before z := el.2
    have last : outDeg R.before z=0 := by simpa [z] using chain_out ok (congrArg Prod.fst bottom) (Fin.last t)
    by_cases same : inDeg R.before z=t
    · exact mem_insert.mpr (.inl same)
    · apply mem_insert.mpr
      apply Or.inr
      refine mem_image.mpr ⟨(color R.before z).swap,mem_filter.mpr ⟨mem_transpose.mpr ?_,pos.trans_le ge,last,same⟩,rfl⟩
      rw [←eq,Prod.swap_swap]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,Or.inr ge⟩
  have card : (upperDegrees D t).card-1≤(otherAt t (transposeColors D)).card := by
    have a := card_insert_le t ((otherAt t (transposeColors D)).image Prod.fst)
    have b := card_image_le (s := otherAt t (transposeColors D)) (f := Prod.fst)
    dsimp [upperDegrees]
    omega
  have b := marked_chain_bound P t
  have z := plan.size
  have room : Fintype.card (Fin (t+1))+plan.lines.length+
      min (marked (chainShape t) P.before 0 (t,0)).card ((upperDegrees D t).card-1)≤k := by
    rw [Fintype.card_fin]
    omega
  have hist := marked_incoming deck fit (chainShape t) 0 (Fin.last t) (t,0) plan.lines plan.live
    (clear P pd) (clear Q qd) _ (hit P pd) (hit Q qd) room
  have iffMem (R : CausalSet (Fin n)) [DecidableRel R.before] : ChainHit R t ↔
      t∈(marked (chainShape t) R.before 0 (t,0)).val.map (fun a => inDeg R.before (a (Fin.last t))) :=
    Multiset.mem_map.symm
  rw [iffMem P,iffMem Q,hist]

theorem reverse_chain_hit {n t : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before] (h : ChainHit P t) :
    ChainHit (reversePoset P) t := by
  obtain ⟨a,hm,top⟩ := h
  obtain ⟨cp,bottom⟩ := mem_filter.mp hm
  have ok := mem_copies.mp cp
  have last := chain_out ok (congrArg Prod.fst bottom) (Fin.last t)
  simp only [Fin.val_last,Nat.sub_self] at last
  let b (i : Fin (t+1)) := a i.rev
  have copy : IsCopy (chainShape t) (reversePoset P).before b := by
    refine ⟨fun _ _ e => Fin.rev_injective (ok.1 e),?_⟩
    intro i j
    apply decide_eq_decide.mpr
    exact (copyEmbedding ok).map_rel_iff.trans Fin.rev_lt_rev
  refine ⟨b,mem_filter.mpr ⟨mem_copies.mpr copy,?_⟩,?_⟩
  · change (inDeg P.before (a (Fin.rev 0)),outDeg P.before (a (Fin.rev 0)))=(t,0)
    rw [Fin.rev_zero]
    exact Prod.ext top last
  · change outDeg P.before (a (Fin.rev (Fin.last t)))=t
    rw [Fin.rev_last]
    exact congrArg Prod.fst bottom

theorem chain_transfer_under_active {n k t : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (pos : 0<t) (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (fit : k≤n) (budget : t+1+(activePoints (color P.before) t).card/2≤k) (h : ChainHit P t) :
    ChainHit Q t := by
  obtain ⟨a,ma,top⟩ := h
  have root := (mem_filter.mp ma).2
  have last := chain_out (mem_copies.mp (mem_filter.mp ma).1) (congrArg Prod.fst root) (Fin.last t)
  simp only [Fin.val_last,Nat.sub_self] at last
  have make (o) (x) (eq : color P.before x=o) : 0<frequency (color P.before) o :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have pq := congrArg (fun D => activeColors D t) (colors_congr profile)
  rcases active_plan (color P.before) t pos (make _ _ root) (make _ _ (Prod.ext last top)) with ⟨p⟩|⟨p⟩
  · exact (chain_plan pos P Q rfl pq.symm deck fit budget (Classical.choice p)).mp ⟨a,ma,top⟩
  · have cp (R : CausalSet (Fin n)) [DecidableRel R.before] : activeColors (colors (reversePoset R).before) t=
        transposeColors (activeColors (colors R.before) t) :=
      (congrArg (fun D => activeColors D t) (colors_swap_image (color R.before)).symm).trans (active_swap ..)
    have pop : frequency (color (reversePoset P).before) (t,0)=frequency (color P.before) (0,t) := by
      unfold frequency
      apply congrArg Finset.card
      ext i
      simp only [mem_filter,mem_univ,true_and,Prod.ext_iff]
      exact and_comm
    rw [←pop] at p
    have forward := chain_plan pos (reversePoset P) (reversePoset Q) (cp P)
      ((cp Q).trans (congrArg _ pq.symm)) (Separation.sameDeck_flip deck) fit budget (Classical.choice p)
    exact reverse_chain_hit (reversePoset Q) (forward.mp (reverse_chain_hit P ⟨a,ma,top⟩))

#print axioms chain_transfer_under_active

end DeckLocal.Seventeen
