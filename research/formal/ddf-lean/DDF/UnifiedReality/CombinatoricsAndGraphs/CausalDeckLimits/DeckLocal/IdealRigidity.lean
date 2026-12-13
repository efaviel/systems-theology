import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealSwitch
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealCards
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.Separation
import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.SmallWitness
import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-! A single induced pair of disjoint two-element chains cannot conceal
a nonisomorphic order with the same joint degrees and four-chain count. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {α β : Type*}

theorem fixed_of_margins [Fintype α] {r s : α → α → Prop} [DecidableRel r] [DecidableRel s]
    (outgoing : ∀ x, outDeg r x = outDeg s x) (incoming : ∀ x, inDeg r x = inDeg s x) :
    FixedComparable r s := by
  intro y cmp x
  apply Separation.column_fixed (fun i => (outgoing i).symm) (fun i => (incoming i).symm) y _ x
  intro z
  rcases cmp z with inc | inc
  · exact Or.inl (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc i (Finset.mem_filter.mp hi).2⟩)
  · exact Or.inr (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,inc i (Finset.mem_filter.mp hi).2⟩)

theorem to_switch {r s : α → α → Prop} {a b c d : α}
    (original : Crossing r a b c d) (other : Crossing s a b d c) (away : AgreeOff r s a b c d) :
    SmallWitness.Switch r s a b c d :=
  ⟨original.rows,original.cols,original.ac,original.bd,original.ad,original.bc,
    other.ad,other.bc,other.ac,other.bd,away⟩

theorem iso_of_indexed_margins [Fintype α] [DecidableEq α]
    (P Q : CausalSet α) [DecidableRel P.before] [DecidableRel Q.before]
    (outgoing : ∀ x, outDeg P.before x = outDeg Q.before x)
    (incoming : ∀ x, inDeg P.before x = inDeg Q.before x)
    (chains : chainHistogram P.before 4 = chainHistogram Q.before 4)
    (atMost : AtMostOneCrossing P.before) : Nonempty (P.before ≃r Q.before) := by
  classical
  have columns := fixed_of_margins outgoing incoming
  by_cases has : ∃ a b c d, Crossing P.before a b c d
  · obtain ⟨a,b,c,d,sq⟩ := has
    have onlyOne := atMost a b c d sq
    have rows : FixedComparable (flipRel P.before) (flipRel Q.before) :=
      fixed_of_margins (r:=flipRel P.before) (s:=flipRel Q.before) incoming outgoing
    have away := agree_off_crossing onlyOne columns rows
    rcases crossing_alternatives sq away outgoing incoming with all | sw
    · exact ⟨⟨Equiv.refl _,fun {x y} => (all x y).symm⟩⟩
    · exact iso_from_zero_product P.irrefl P.trans sq onlyOne sw away
        (SmallWitness.switch_chain4 P Q (to_switch sq sw away) chains)
  · refine ⟨⟨Equiv.refl _,fun {x y} => columns y (comparable_of_no_crossing ?_ y) x⟩⟩
    intro a b c d sq
    exact has ⟨a,b,c,d,sq⟩

def pullOrder [Fintype α] (e : α ≃ β) (Q : CausalSet β) : CausalSet α where
  before x y := Q.before (e x) (e y)
  irrefl x := Q.irrefl (e x)
  trans := Q.trans
  finiteDiamond _ _ := Set.toFinite _

instance [Fintype α] (e : α ≃ β) (Q : CausalSet β) [d : DecidableRel Q.before] :
    DecidableRel (pullOrder e Q).before := fun x y => d (e x) (e y)

def pullIso [Fintype α] (e : α ≃ β) (Q : CausalSet β) :
    (pullOrder e Q).before ≃r Q.before := ⟨e,Iff.rfl⟩

/-- The two scalar data sets suffice at every finite order, without choosing
names for individual vertices or requiring distinct degree pairs. -/
theorem iso_of_single_two_chain_card [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : CausalSet α) (Q : CausalSet β) [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before = degreeProfile Q.before)
    (chains : chainHistogram P.before 4 = chainHistogram Q.before 4)
    (small : (twoChainCards P.before).card ≤ 1) : Nonempty (P.before ≃r Q.before) := by
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let iso := pullIso e Q
  obtain ⟨f⟩ := iso_of_indexed_margins P (pullOrder e Q)
    (fun x => (deg x).1.symm.trans (outDeg_congr iso x).symm)
    (fun x => (deg x).2.symm.trans (inDeg_congr iso x).symm)
    (chains.trans (chainHistogram_congr iso 4).symm) (atMostOne_of_card P.irrefl P.trans small)
  exact ⟨f.trans iso⟩

/-- Every genuine five-invariant collision contains at least two distinct
four-element induced copies of the order of two disjoint chains on each side. -/
theorem collision_two_chain_floor [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : BoundedCausalSet α) (Q : BoundedCausalSet β) [DecidableRel P.before] [DecidableRel Q.before]
    (five : SameFiveInvariants P Q) (different : ¬ IsoOrDual P.before Q.before) :
    2 ≤ (twoChainCards P.before).card ∧ 2 ≤ (twoChainCards Q.before).card := by
  constructor
  · by_contra! small
    exact different (Or.inl (iso_of_single_two_chain_card P.toCausalSet Q.toCausalSet
      five.2.2.2.1 (five.1 4) (by omega)))
  · by_contra! small
    obtain ⟨e⟩ := iso_of_single_two_chain_card Q.toCausalSet P.toCausalSet
      five.2.2.2.1.symm (five.1 4).symm (by omega)
    exact different (Or.inl ⟨e.symm⟩)

end DeckLocal.Ideal
