import DeckLocal.SeventeenDisconnectedUniversal
import DeckLocal.SeventeenDisconnectedActive
import DeckLocal.SeventeenDisconnectedSecond

/-! A chain whose first point has exactly its displayed successors is
determined by its first point. Its terminal degree detects a closed copy. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

abbrev ChainRel (t : ℕ) := ((· < ·) : Fin (t+1) → Fin (t+1) → Prop)
abbrev chainShape (t : ℕ) := Diagram (ChainRel t)

theorem chain_color {t : ℕ} (i : Fin (t+1)) : color (ChainRel t) i=(t-i.val,i.val) := by
  have a : (univ.filter fun j : Fin (t+1) => i<j)=Ioi i := by ext j; simp
  have b : (univ.filter fun j : Fin (t+1) => j < i)=Iio i := by ext j; simp
  simp [color,outDeg,inDeg,a,b,Fin.card_Ioi,Fin.card_Iio,ChainRel]

variable {n t : ℕ} {P : CausalSet (Fin n)} [DecidableRel P.before]

theorem chain_upper {a : Fin (t+1) → Fin n} (ok : IsCopy (chainShape t) P.before a)
    (full : outDeg P.before (a 0)=t) {w} (hw : P.before (a 0) w) : ∃ j,a j=w := by
  classical
  let e := copyEmbedding ok
  have sub : (Ioi (0 : Fin (t+1))).map e.toEmbedding ⊆ univ.filter (P.before (a 0)) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (mem_Ioi.mp hu)⟩
  have sz : (univ.filter (P.before (a 0))).card≤((Ioi (0 : Fin (t+1))).map e.toEmbedding).card := by
    simp
    exact (filter_card_irrel ..).le.trans full.le
  have found := (eq_of_subset_of_card_le sub sz).symm ▸ (mem_filter.mpr ⟨mem_univ w,hw⟩ :
    w∈univ.filter (P.before (a 0)))
  obtain ⟨j,_,eq⟩ := mem_map.mp found
  exact ⟨j,eq⟩

theorem chain_out {a : Fin (t+1) → Fin n} (ok : IsCopy (chainShape t) P.before a)
    (full : outDeg P.before (a 0)=t) (i : Fin (t+1)) : outDeg P.before (a i)=t-i.val := by
  classical
  let e := copyEmbedding ok
  have f : (univ.filter (P.before (a i)))=(Ioi i).map e.toEmbedding := by
    ext w
    constructor
    · intro h
      have iw := (mem_filter.mp h).2
      have bw : P.before (a 0) w := by
        rcases (Fin.zero_le i).lt_or_eq with less|eq
        · exact P.trans (e.map_rel_iff.mpr less) iw
        · simpa [eq] using iw
      obtain ⟨j,rfl⟩ := chain_upper ok full bw
      exact mem_map.mpr ⟨j,mem_Ioi.mpr (e.map_rel_iff.mp iw),rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (mem_Ioi.mp hj)⟩
  change (univ.filter (P.before (a i))).card=_
  rw [f,card_map,Fin.card_Ioi]
  simp

theorem chain_inward {a : Fin (t+1) → Fin n} (ok : IsCopy (chainShape t) P.before a)
    (top : inDeg P.before (a (Fin.last t))=t) {w} (hw : P.before w (a (Fin.last t))) : ∃ j,a j=w := by
  classical
  let e := copyEmbedding ok
  have sub : (Iio (Fin.last t)).map e.toEmbedding ⊆ univ.filter (fun z => P.before z (a (Fin.last t))) := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,e.map_rel_iff.mpr (mem_Iio.mp hu)⟩
  have sz : (univ.filter fun z => P.before z (a (Fin.last t))).card≤((Iio (Fin.last t)).map e.toEmbedding).card := by
    simp
    exact (filter_card_irrel ..).le.trans top.le
  have found := (eq_of_subset_of_card_le sub sz).symm ▸ (mem_filter.mpr ⟨mem_univ w,hw⟩ :
    w∈univ.filter (fun z => P.before z (a (Fin.last t))))
  obtain ⟨j,_,eq⟩ := mem_map.mp found
  exact ⟨j,eq⟩

theorem chain_chart_unique {a b : Fin (t+1) → Fin n} (ma : a∈marked (chainShape t) P.before 0 (t,0))
    (mb : b∈marked (chainShape t) P.before 0 (t,0)) (root : a 0=b 0) : a=b := by
  obtain ⟨ca,fa⟩ := mem_filter.mp ma
  obtain ⟨cb,fb⟩ := mem_filter.mp mb
  have ea := mem_copies.mp ca
  have eb := mem_copies.mp cb
  have outA : outDeg P.before (a 0)=t := congrArg Prod.fst fa
  have outB : outDeg P.before (b 0)=t := congrArg Prod.fst fb
  funext i
  rcases (Fin.zero_le i).lt_or_eq with less|eq
  · have rel : P.before (b 0) (a i) := root ▸ (copyEmbedding ea).map_rel_iff.mpr less
    obtain ⟨j,hj⟩ := chain_upper eb outB rel
    have x := chain_out ea outA i
    have y := chain_out eb outB j
    rw [hj] at y
    have eq : i=j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    simpa [eq] using hj.symm
  · simpa [←eq] using root

theorem marked_chain_bound (P : CausalSet (Fin n)) [DecidableRel P.before] (t : ℕ) :
    (marked (chainShape t) P.before 0 (t,0)).card≤frequency (color P.before) (t,0) := by
  classical
  apply card_le_card_of_injOn (fun a => a 0)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
  · intro a ha b hb eq
    exact chain_chart_unique ha hb eq

def ChainHit (P : CausalSet (Fin n)) [DecidableRel P.before] (t : ℕ) :=
  ∃ a,a∈marked (chainShape t) P.before 0 (t,0) ∧ inDeg P.before (a (Fin.last t))=t

theorem factor_of_chain_hit {P : CausalSet (Fin n)} [DecidableRel P.before] (h : ChainHit P t) :
    ∃ S,matchesCut False False P.before S ∧ Nonempty (ChainRel t ≃r restrict P.before S) := by
  obtain ⟨a,ha,top⟩ := h
  obtain ⟨ha,base⟩ := mem_filter.mp ha
  have ok := mem_copies.mp ha
  let e := copyEmbedding ok
  refine ⟨Set.range a,?_,⟨imageIso e⟩⟩
  rintro _ ⟨i,rfl⟩ w absent
  constructor
  · apply iff_false_intro
    intro iw
    apply absent
    apply chain_upper ok (congrArg Prod.fst base)
    rcases (Fin.zero_le i).lt_or_eq with less|eq
    · exact P.trans (e.map_rel_iff.mpr less) iw
    · simpa [eq] using iw
  · apply iff_false_intro
    intro wi
    apply absent
    apply chain_inward ok top
    rcases (Fin.le_last i).lt_or_eq with less|eq
    · exact P.trans wi (e.map_rel_iff.mpr less)
    · simpa [eq] using wi

#print axioms chain_chart_unique
#print axioms marked_chain_bound
#print axioms factor_of_chain_hit

end DeckLocal.Seventeen
