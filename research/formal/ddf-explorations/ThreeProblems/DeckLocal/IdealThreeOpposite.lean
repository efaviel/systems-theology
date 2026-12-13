import DeckLocal.IdealThreeWide

/-! Three exceptional column ideals have exactly the exceptional row
futures as their partially incident sources. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]

theorem partial_is_opposite (small : (exceptionalIdeals r).card≤3) :
    partialRows r (exceptionalIdeals r)⊆exceptionalIdeals (flipRel r) := by
  classical
  intro x hx
  by_contra out
  have ord := ordinary_of_notMem out
  have lower {a b : Fin n} (yes : r x a) (no : ¬r x b) : PastSubset r b a := by
    intro y yb
    rcases ord y with first|second
    · exact (no (first b yb)).elim
    · exact second a yes
  obtain ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩⟩ := partial_witness hx
  obtain ⟨u,hu,au,ua⟩ := exceptional_neighbor ha
  obtain ⟨v,hv,bv,vb⟩ := exceptional_neighbor hb
  have xu : r x u := of_not_not (fun h => ua (lower xa h))
  have xv : ¬r x v := fun h => bv (lower h xb)
  have au' : a≠u := fun e => au (e ▸ fun _ p => p)
  have ab' : a≠b := fun e => xb (e ▸ xa)
  have av' : a≠v := fun e => xv (e ▸ xa)
  have ub' : u≠b := fun e => xb (e ▸ xu)
  have uv' : u≠v := fun e => xv (e ▸ xu)
  have bv' : b≠v := fun e => bv (e ▸ fun _ p => p)
  have sz : ({a,u,b,v} : Finset (Fin n)).card=4 := by simp [au',ab',av',ub',uv',bv']
  have sub : ({a,u,b,v} : Finset (Fin n))⊆exceptionalIdeals r := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha (And.intro hu (And.intro hb hv))
  have bound := card_le_card sub
  omega

theorem collision_partial_colors (three : (exceptionalIdeals r).card≤3)
    (future : (exceptionalIdeals (flipRel r)).card≤3) (repeated : FourOrRepeated (flipRel r)) :
    ((partialRows r (exceptionalIdeals r)).image (rowCode r)).card≤2 := by
  classical
  let F := exceptionalIdeals (flipRel r)
  have size : F.card≤3 := future
  rcases repeated with four|tied
  · omega
  obtain ⟨a,ha,b,hb,ne,tag⟩ := tied
  have degrees : Height.label r a=Height.label r b := by
    have out : outDeg r a=outDeg r b := congrArg Prod.snd tag
    have inc : inDeg r a=inDeg r b := congrArg Prod.fst tag
    exact Prod.ext out inc
  have same := congrArg (tagCode n) degrees
  have image : (F.image (rowCode r)).card≤F.card := card_image_le
  have diff : (F.image (rowCode r)).card≠F.card := by
    intro eqn
    exact ne (injOn_of_card_image_eq eqn ha hb same)
  apply le_trans (card_le_card (image_subset_image (f := rowCode r) (partial_is_opposite three)))
  change (F.image (rowCode r)).card≤2
  omega

#print axioms partial_is_opposite
#print axioms collision_partial_colors
end DeckLocal.Ideal

