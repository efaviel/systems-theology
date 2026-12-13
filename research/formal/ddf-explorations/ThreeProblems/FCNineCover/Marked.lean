import FCDeletePair.Pair
import FCNineCover.Seed
import Mathlib.GroupTheory.Perm.Option

/-! # Permutations of a family with one distinguished point -/

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDeletePair

variable {n : Nat}

private theorem last_not_old (s : Finset (Fin n)) : Fin.last n ∉ oldBlock s := by
  intro h
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i he

private theorem old_inj : Function.Injective (@oldBlock n) := Finset.map_injective _

private theorem marked_inj : Function.Injective (@markedBlock n) := by
  intro a b e
  apply old_inj
  have h := congrArg (fun s : Finset (Fin (n+1)) => s.erase (Fin.last n)) e
  simpa [markedBlock,last_not_old] using h

private theorem separated (a b : Finset (Fin n)) : oldBlock a ≠ markedBlock b := by
  intro e
  apply last_not_old a
  rw [e]
  exact Finset.mem_insert_self _ _

private theorem old_part (B T : Family (Fin n)) (a : Finset (Fin n)) :
    oldBlock a ∈ restore B T ↔ a∈B := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h
      exact old_inj e ▸ hb
    · obtain ⟨b,_,e⟩ := Finset.mem_image.mp h
      exact (separated a b e.symm).elim
  · exact fun h => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,h,rfl⟩)

private theorem marked_part (B T : Family (Fin n)) (a : Finset (Fin n)) :
    markedBlock a ∈ restore B T ↔ a∈T := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨b,_,e⟩ := Finset.mem_image.mp h
      exact (separated b a e).elim
    · obtain ⟨b,hb,e⟩ := Finset.mem_image.mp h
      exact marked_inj e ▸ hb
  · exact fun h => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,h,rfl⟩)

theorem restore_inj {B T B' T' : Family (Fin n)} (h : restore B T = restore B' T') :
    B=B' ∧ T=T' := by
  constructor
  · ext a
    rw [← old_part B T a,h,old_part]
  · ext a
    rw [← marked_part B T a,h,marked_part]

theorem lift_refl : liftLabels (Fin.last n) (Equiv.refl (Fin n)) = Equiv.refl _ := by
  ext i
  simp [liftLabels,finSuccEquivLast]

theorem rename_restore (p : Equiv.Perm (Fin n)) (B T : Family (Fin n)) :
    rename (liftLabels (Fin.last n) p) (restore B T) = restore (rename p B) (rename p T) := by
  have h := restore_family (Fin.last n) (Equiv.refl _) (restore B T)
  change rename (liftLabels (Fin.last n) (Equiv.refl _)) _ = restore (rename (Equiv.refl _) _) (rename (Equiv.refl _) _) at h
  rw [lift_refl,rename_refl,rename_refl,rename_refl] at h
  obtain ⟨a,b⟩ := restore_inj h
  simpa only [← a,← b,rename] using restore_family (Fin.last n) p (restore B T)

theorem fix_last (p : Equiv.Perm (Fin (n+1))) (hp : p (Fin.last n) = Fin.last n) :
    ∃ q : Equiv.Perm (Fin n), p = liftLabels (Fin.last n) q := by
  let s : Equiv.Perm (Option (Fin n)) := (finSuccEquivLast.symm.trans p).trans finSuccEquivLast
  have hs : s none = none := by simp [s,hp]
  refine ⟨Equiv.removeNone s,?_⟩
  have eqn : (Equiv.removeNone s).optionCongr = s := by simp [hs,Equiv.Perm.one_def]
  unfold liftLabels
  change p = (finSuccEquivLast.trans (Equiv.removeNone s).optionCongr).trans finSuccEquivLast.symm
  rw [eqn]
  ext i
  simp [s]

theorem chart {C Y : Family (Fin n)} {R : Family (Fin (n+1))} (e : Equiv.Perm (Fin (n+1)))
    (he : rename e (restore C Y) = R) :
    ∃ q : Equiv.Perm (Fin n), rename q C = deleteVertexFamily (e (Fin.last n)) R ∧
      rename q Y = incident (e (Fin.last n)) R := by
  let y := e (Fin.last n)
  let t := liftLabels y (Equiv.refl _)
  have hp : (e.trans t) (Fin.last n) = Fin.last n := by simp [t,y]
  obtain ⟨q,hq⟩ := fix_last _ hp
  refine ⟨q,restore_inj (show restore (rename q C) (rename q Y) = _ from ?_)⟩
  rw [← rename_restore,← hq,← rename_trans,he]
  have h := restore_family y (Equiv.refl _) R
  change rename t R = restore (rename (Equiv.refl _) _) (rename (Equiv.refl _) _) at h
  simpa only [rename_refl] using h

theorem chart_certificate {C Y C' Y' : Family (Fin n)}
    (p : Equiv.Perm (Fin (n+1))) (hf : p (Fin.last n) = Fin.last n)
    (h : rename p (restore C Y) = restore C' Y') :
    ∃ q : Equiv.Perm (Fin n), rename q C = C' ∧ rename q Y = Y' := by
  obtain ⟨q,rfl⟩ := fix_last p hf
  rw [rename_restore] at h
  exact ⟨q,restore_inj h⟩

theorem pair_rename (p : Equiv.Perm (Fin 7)) (C Y X W : Family (Fin 7)) :
    rename (liftLabels (Fin.last 8) (liftLabels (Fin.last 7) p)) (pairFamily C Y X W) =
    pairFamily (rename p C) (rename p Y) (rename p X) (rename p W) := by
  simp only [pairFamily,rename_restore]

end ThreeProblems.FCNineCover.Double
