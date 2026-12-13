import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.Core.Density
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.LinkPeeling

/-! # The light part of every non-FC four-family

An original triple is light at level L if at most L blocks contain it.
A block is light when each of its four triples is light in the original
family. All estimates below keep the original multiplicities.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n r : ℕ} {G : Family (Fin n)}

private theorem subset_nonfc {A B : Family (Fin n)} (sub : A ⊆ B)
    (hn : PoonenNonFC B) : PoonenNonFC A := by
  rintro ⟨w,nn,pos,ok⟩
  apply hn
  exact ⟨w,nn,pos,fun S hS => ok S ⟨hS.1,fun u hu g hg => hS.2 u hu g (sub hg)⟩⟩

theorem light_bound (hu : FourUniform G) (hn : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) (L : ℕ) :
    (light G L).card ≤ 3*(8*L+32)*r*n := by
  have sub : light G L ⊆ G := fun _ hg => (mem_light.mp hg).1
  exact FCStructure.LinkAudit.bounded_pair_peeling (light G L)
    (fun g hg => hu g (sub hg)) (subset_nonfc sub hn)
    (fun _ _ xy => light_pair_bound hu hn L xy) size

theorem exists_large_triple (hu : FourUniform G) (hn : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) {L : ℕ} (many : 3*(8*L+32)*r*n < G.card) :
    ∃ t : Finset (Fin n), t.card = 3 ∧ L < (fiber G t).card := by
  by_contra! small
  have eq : light G L = G := by
    ext g
    rw [mem_light, and_iff_left_iff_imp]
    exact fun _ t ht => small t (mem_powersetCard.mp ht).2
  have bound := light_bound hu hn size L
  rw [eq] at bound
  omega

/-- The number of heavy centers is the only further input needed for the
linear multiplicity statement. -/
theorem concentrated (hu : FourUniform G) (hn : PoonenNonFC G)
    (size : 4*n*7^r ≤ 8^r) {L B d : ℕ}
    (centers : (heavy G L).card ≤ B)
    (many : B*d+3*(8*L+32)*r*n < G.card) :
    ∃ t ∈ heavy G L, d < (fiber G t).card :=
  large_triple centers (light_bound hu hn size L) many

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.TripleConcentration
