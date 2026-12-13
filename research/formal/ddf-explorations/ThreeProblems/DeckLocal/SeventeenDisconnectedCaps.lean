import DeckLocal.SeventeenDisconnectedFringe

/-! Two ten-predecessor maxima and two one-predecessor maxima on fifteen
events. Each large maximum misses one nonmaximal event, whose successors
are all among the four maxima. -/

namespace DeckLocal.Seventeen.Switch

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

structure FourCaps (P : CausalSet (Fin 15)) [DecidableRel P.before] where
  cap : Fin 4 ↪ Fin 15
  degrees : ∀ j,color P.before (cap j)=(0,if j.val<2 then 10 else 1)
  away : ∀ z,z∉Set.range cap → 2 ≤ outDeg P.before z

variable {P Q : CausalSet (Fin 15)} [DecidableRel P.before] [DecidableRel Q.before]

theorem fourCaps_congr (c : FourCaps P) (profile : degreeProfile P.before=degreeProfile Q.before) : Nonempty (FourCaps Q) := by
  obtain ⟨e,m⟩ := Separation.degree_alignment P.before Q.before profile
  let z := c.cap.trans e.toEmbedding
  refine ⟨⟨z,fun j => (Prod.ext (m (c.cap j)).1 (m (c.cap j)).2).trans (c.degrees j),?_⟩⟩
  intro y notin
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [(m x).1]
  exact c.away _ fun ⟨j,eq⟩ => notin ⟨j,congrArg e eq⟩

def FourCaps.pool (c : FourCaps P) : Finset (Fin 15) := (univ.map c.cap)ᶜ

theorem FourCaps.mem_pool (c : FourCaps P) (x : Fin 15) : x∈c.pool ↔ x∉Set.range c.cap := by
  simp [FourCaps.pool,Set.mem_range]

theorem FourCaps.pool_card (c : FourCaps P) : c.pool.card=11 := by simp [FourCaps.pool,card_compl]

theorem FourCaps.top (c : FourCaps P) (i : Fin 4) (x : Fin 15) : ¬P.before (c.cap i) x := by
  intro h
  have p := degree_out_pos h
  rw [c.degrees] at p
  exact Nat.lt_irrefl _ p

theorem FourCaps.pred_pool (c : FourCaps P) {z y : Fin 15} (h : P.before z y) : z∈c.pool := by
  apply (c.mem_pool _).mpr
  rintro ⟨i,rfl⟩
  exact c.top i y h

theorem FourCaps.miss (c : FourCaps P) (i : Fin 4) (large : i.val<2) :
    ∃ a∈c.pool,∀ z∈c.pool,P.before z (c.cap i) ↔ z≠a := by
  classical
  let U := univ.filter (fun z => P.before z (c.cap i))
  have sub : U⊆c.pool := fun _ hz => c.pred_pool (mem_filter.mp hz).2
  have size : U.card=10 := by
    have d : (color P.before (c.cap i)).2=10 := by simpa [large] using congrArg Prod.snd (c.degrees i)
    exact (filter_card_irrel ..).trans d
  have total := card_sdiff_add_card_eq_card sub
  rw [size,c.pool_card] at total
  obtain ⟨a,ss⟩ := card_eq_one.mp (show (c.pool\U).card=1 by omega)
  have aMem : a∈c.pool\U := by simp [ss]
  refine ⟨a,(mem_sdiff.mp aMem).1,fun z hz => ?_⟩
  constructor
  · rintro rel rfl
    exact (mem_sdiff.mp aMem).2 (mem_filter.mpr ⟨mem_univ _,rel⟩)
  · intro nz
    by_contra no
    have h : z∈c.pool\U := mem_sdiff.mpr ⟨hz,fun h => no (mem_filter.mp h).2⟩
    rw [ss,mem_singleton] at h
    exact nz h

theorem FourCaps.unique_low (c : FourCaps P) (i : Fin 4) (simple : 2 ≤ i.val) :
    ∃ b∈c.pool,∀ z,P.before z (c.cap i) ↔ z=b := by
  classical
  let U := univ.filter (fun z => P.before z (c.cap i))
  have d : (color P.before (c.cap i)).2=1 := by simpa [show ¬i.val<2 by omega] using congrArg Prod.snd (c.degrees i)
  have size : U.card=1 := (filter_card_irrel ..).trans d
  obtain ⟨b,eq⟩ := card_eq_one.mp size
  have rule (z : Fin 15) : P.before z (c.cap i) ↔ z=b := by
    have m : z∈U ↔ z=b := by rw [eq,mem_singleton]
    simpa [U] using m
  exact ⟨b,c.pred_pool ((rule b).mpr rfl),rule⟩

theorem FourCaps.all_above_miss (c : FourCaps P) {a : Fin 15} (inpool : a∈c.pool) {i : Fin 4}
    (missing : ∀ z∈c.pool,P.before z (c.cap i) ↔ z≠a) {w : Fin 15} (rel : P.before a w) :
    w∈Set.range c.cap := by
  by_contra h
  have wa : w≠a := fun e => P.irrefl _ (e ▸ rel)
  have wu := (missing w ((c.mem_pool w).mpr h)).mpr wa
  exact (missing a inpool).mp (P.trans rel wu) rfl

theorem FourCaps.at_least_two (c : FourCaps P) {a : Fin 15} (ha : a∈c.pool)
    {b : Fin 15} (cover : ∀ w,P.before a w → w=b) : False := by
  classical
  have sub : univ.filter (P.before a)⊆{b} := fun _ hw => mem_singleton.mpr (cover _ (mem_filter.mp hw).2)
  have bound := card_le_card sub
  rw [card_singleton] at bound
  have large := c.away a ((c.mem_pool _).mp ha)
  have eq : (univ.filter (P.before a)).card=outDeg P.before a := filter_card_irrel ..
  omega

#print axioms fourCaps_congr
#print axioms FourCaps.miss
#print axioms FourCaps.all_above_miss

end DeckLocal.Seventeen.Switch
