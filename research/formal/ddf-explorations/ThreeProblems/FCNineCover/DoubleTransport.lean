import FCNineCover.DoubleCharts
import FCDeficit.Basic

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment ThreeProblems.FCDeletePair
open ThreeProblems.FCDeficit

private theorem at_old {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLabels (Fin.last n) p i.castSucc = (p i).castSucc := by
  simpa only [Fin.succAbove_last] using liftLabels_other (Fin.last n) p i

theorem safe_pull (p : Equiv.Perm (Fin 7)) (C Y X : Family (Fin 7))
    (s : Safe (rename p C) (rename p Y) (rename p X)) : Safe C Y X := by
  intro W two size low bad
  let f:=liftLabels (Fin.last 8) (liftLabels (Fin.last 7) p)
  apply s (rename p W) _ (by simpa only [rename,Finset.card_map] using size) _ (pair_rename p C Y X W ▸ deficient_rename f bad)
  · intro w hw
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
    simpa using two b hb
  · intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    have old : f j.castSucc.castSucc = (p j).castSucc.castSucc := by
      dsimp only [f]
      rw [at_old (liftLabels (Fin.last 7) p) j.castSucc,at_old p j]
    have d := degree_at_image f (pairFamily C Y X W) j.castSucc.castSucc
    rw [old,pair_rename] at d
    simpa only [rename,Finset.card_map,← d] using low j

def Charted (cores : Array (List Nat)) (marks : Array Mark) (C Y : Family (Fin 7)) : Prop :=
  ∃ i : Fin marks.size, ∃ p : Equiv.Perm (Fin 7),
    rename p C = unpack 7 (marks[i].blocks cores) ∧ rename p Y = unpack 7 marks[i].marked

theorem safe_from_charts {cores : Array (List Nat)} {marks : Array Mark}
    {C Y X : Family (Fin 7)} (yc : Charted cores marks C Y) (xc : Charted cores marks C X)
    (order : X.card≤Y.card) (room : C.card+Y.card+X.card≤16)
    (go : ∀ (i j : Fin marks.size) (p : Equiv.Perm (Fin 7)),
      rename p (unpack 7 (marks[j].blocks cores)) = unpack 7 (marks[i].blocks cores) →
      (unpack 7 marks[j].marked).card ≤ (unpack 7 marks[i].marked).card →
      (unpack 7 (marks[i].blocks cores)).card + (unpack 7 marks[i].marked).card + (unpack 7 marks[j].marked).card ≤16 →
      Safe (unpack 7 (marks[i].blocks cores)) (unpack 7 marks[i].marked)
        (rename p (unpack 7 marks[j].marked))) : Safe C Y X := by
  obtain ⟨i,f,hc,hy⟩ := yc
  obtain ⟨j,g,hc',hx⟩ := xc
  let p:=g.symm.trans f
  have comp (B : Family (Fin 7)) : rename p (rename g B) = rename f B := by
    have ep : g.trans p = f := by ext i; simp [p]
    rw [rename_trans,ep]
  apply safe_pull f
  have equal : rename p (unpack 7 (marks[j].blocks cores)) = unpack 7 (marks[i].blocks cores) := by
    rw [← hc',comp,hc]
  have h := go i j p equal (by simpa only [← hx,← hy,rename,Finset.card_map] using order)
    (by simpa only [← hc,← hy,← hx,rename,Finset.card_map] using room)
  simpa only [← hc,← hy,← hx,comp] using h

end ThreeProblems.FCNineCover.Double
