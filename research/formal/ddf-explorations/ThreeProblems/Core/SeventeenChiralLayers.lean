import Core.SeventeenChiralConnected
import DeckLocal.Separation

/-! Exact layer counts for reversal-invariant decks. In an even,
connected obstruction the number of points that have both a strict
predecessor and a strict successor is even. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset DeckLocal DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

abbrev minima (r : V → V → Prop) [DecidableRel r] : Set V := {x | inDeg r x=0}
abbrev maxima (r : V → V → Prop) [DecidableRel r] : Set V := {x | outDeg r x=0}
abbrev middlePoints (r : V → V → Prop) [DecidableRel r] : Set V := {x | 0 < inDeg r x ∧ 0 < outDeg r x}

private theorem lower_deg (P : CausalSet V) [DecidableRel P.before] {x y} (xy : P.before x y) :
    inDeg P.before x < inDeg P.before y := by
  apply card_lt_card
  apply Finset.ssubset_iff.mpr
  refine ⟨x,by simp [P.irrefl],?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact mem_filter.mpr ⟨mem_univ _,xy⟩
  · exact mem_filter.mpr ⟨mem_univ _,P.trans (mem_filter.mp h).2 xy⟩

private theorem below (P : CausalSet V) [DecidableRel P.before] (y : V) :
    ∃ a, a∈minima P.before ∧ (a=y ∨ P.before a y) := by
  classical
  let T := {a : V // a=y ∨ P.before a y}
  let : Nonempty T := ⟨⟨y,.inl rfl⟩⟩
  obtain ⟨a,h⟩ := Finite.exists_min (fun t : T => inDeg P.before t.1)
  refine ⟨a.1,?_,a.2⟩
  change (univ.filter fun v => P.before v a.1).card=0
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have va := (mem_filter.mp hv).2
  have inT : v=y ∨ P.before v y := a.2.elim (fun e => .inr (e ▸ va)) (fun ay => .inr (P.trans va ay))
  exact (not_lt_of_ge (h ⟨v,inT⟩)) (lower_deg P va)

private theorem at_least_two (P : CausalSet V) [DecidableRel P.before] (room : 2 ≤ Fintype.card V)
    (conn : Connected (incomparable P.before)) : 2 ≤ (minima P.before).ncard := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp room
  obtain ⟨x⟩ := conn.1
  obtain ⟨a,ha,_⟩ := below P x
  have pos := (Set.ncard_pos (Set.toFinite _)).mpr (show (minima P.before).Nonempty from ⟨a,ha⟩)
  by_contra! small
  obtain ⟨u,one⟩ := Set.ncard_eq_one.mp (show (minima P.before).ncard=1 by omega)
  have least (v : V) (ne : v≠u) : P.before u v := by
    obtain ⟨z,hz,c⟩ := below P v
    obtain rfl : z=u := Set.mem_singleton_iff.mp (one ▸ hz)
    exact c.resolve_left (Ne.symm ne)
  have step (v w) (h : incomparable P.before v w) : v=u ↔ w=u := by
    constructor
    · rintro rfl
      exact Classical.byContradiction (fun no => h.1 (least w no))
    · rintro rfl
      exact Classical.byContradiction (fun no => h.2 (least v no))
  obtain ⟨w,nw⟩ := exists_ne u
  exact nw ((walk_keeps (·=u) step (conn.2 u w)).mp rfl)

theorem layer_counts {m : ℕ} (P : CausalSet (Fin m)) [DecidableRel P.before]
    (lo : 9 ≤ m) (hi : m ≤ 15) (deck : SameDeck P.before (flipRel P.before) 9)
    (ord : Connected (incomparable P.before)) (comp : Connected P.before) :
    2 ≤ (minima P.before).ncard ∧ (minima P.before).ncard=(maxima P.before).ncard ∧
      2*(minima P.before).ncard+(middlePoints P.before).ncard=m := by
  classical
  have degree := ThreeProblems.DeckDegrees.degreeProfile_of_nineDeck P (reverseStrict P) deck lo hi
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ degree
  have align (x : Fin m) : x∈minima P.before ↔ e x∈maxima P.before := by
    change inDeg P.before x=0 ↔ outDeg P.before (e x)=0
    have d : outDeg P.before (e x)=inDeg P.before x := (deg x).2
    rw [d]
  have equal : (minima P.before).ncard=(maxima P.before).ncard := Nat.card_congr (e.subtypeEquiv align)
  have clear : Disjoint (minima P.before) (maxima P.before) := by
    apply Set.disjoint_left.mpr
    intro x least last
    have hno (v : Fin m) : ¬P.before x v ∧ ¬P.before v x := by
      constructor
      · intro edge
        have pos := card_pos.mpr (show (univ.filter (P.before x)).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,edge⟩⟩)
        exact (show outDeg P.before x=0 from last).not_gt pos
      · intro edge
        have pos := card_pos.mpr (show (univ.filter (fun z => P.before z x)).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,edge⟩⟩)
        exact (show inDeg P.before x=0 from least).not_gt pos
    have step (v w) (edge : P.before v w) : v=x ↔ w=x := by
      constructor
      · rintro rfl
        exact ((hno w).1 edge).elim
      · rintro rfl
        exact ((hno v).2 edge).elim
    have sub : Subsingleton (Fin m) := ⟨fun v w =>
      ((walk_keeps (·=x) step (comp.2 x v)).mp rfl).trans ((walk_keeps (·=x) step (comp.2 x w)).mp rfl).symm⟩
    have size := Fintype.card_le_one_iff_subsingleton.mpr sub
    rw [Fintype.card_fin] at size
    omega
  have complement : (minima P.before ∪ maxima P.before)ᶜ=middlePoints P.before := by
    ext x
    change ¬(inDeg P.before x=0 ∨ outDeg P.before x=0) ↔ 0 < inDeg P.before x ∧ 0 < outDeg P.before x
    omega
  have count := (minima P.before ∪ maxima P.before).ncard_add_ncard_compl
  rw [Set.ncard_union_eq clear,complement,Nat.card_fin,←equal] at count
  exact ⟨at_least_two P (by simpa using (show 2 ≤ m by omega)) ord,equal,by omega⟩

theorem fourteen_middle (P : CausalSet (Fin 14)) [DecidableRel P.before]
    (deck : SameDeck P.before (flipRel P.before) 9) (ord : Connected (incomparable P.before)) (comp : Connected P.before) :
    Even (middlePoints P.before).ncard ∧ (middlePoints P.before).ncard ≤ 10 := by
  obtain ⟨low,_,total⟩ := layer_counts P (by decide) (by decide) deck ord comp
  exact ⟨⟨7-(minima P.before).ncard,by omega⟩,by omega⟩

#print axioms layer_counts
#print axioms fourteen_middle

end
end ThreeProblems.Core.OrdinalBlocks
