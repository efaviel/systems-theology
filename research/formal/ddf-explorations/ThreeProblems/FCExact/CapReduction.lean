import FCExact.CapLocal
import FCExact.Five

/-! Reduction of the capped seven-block eight-point boundary to two unconditional
seven-point catalogues. -/

namespace ThreeProblems.FCExact.CapThree

open ThreeProblems.FCExact ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCRegular ThreeProblems.FCSeedEight
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def Good (k : Nat) (floor : Array (List Nat)) : Prop :=
  ∀ b ∈ floor, (∀ a ∈ b, a<128) ∧ Row codes (7-k) b

structure Subject (d : Nat) where
  base : List Nat
  verified : EightPositive → Row codes d base

theorem group_checked {k : Nat} (old : Array (List Nat)) (data : List (Subject (7-k)))
    (eq : old.toList = data.map Subject.base)
    (bounds : old.toList.all (fun r => r.all (fun a => decide (a<128))))
    (good : EightPositive) : Good k old := by
  intro b hb
  have h := (show b∈old.toList by simpa using hb)
  rw [eq] at h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  exact ⟨SmallCoverage.widths bounds _ hb,r.verified good⟩

private theorem at_degree {k : Nat} (old : Array (List Nat)) (base : Covers 7 k old.toList)
    (ext : Good k old) (H : Family (Fin 8)) (uniform : FourUniform H) (size : H.card=7)
    (bad : HasDeficientExtension H) (cap : Capped 3 H) (x : Fin 8)
    (least : ∀ v, vertexDegree H x ≤ vertexDegree H v) (deg : k+vertexDegree H x=7) :
    Covered H keep.toList := by
  obtain ⟨count,hu,hb⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 x H
  obtain ⟨b,mem,e,eq⟩ := base _ (hu uniform) (show (deleteVertexFamily x H).card=k by omega)
    ((deficient_extension_iff_strict_separator _).mpr (hb ((deficient_extension_iff_strict_separator _).mp bad)))
  obtain ⟨T,hcard,triples,hrestore⟩ := normalized_augmentation x H uniform (unpack 7 b) e eq
  obtain ⟨L,hL,hlen,marks⟩ := choose_indices pool pool_full triples (B:=unpack 7 b)
  obtain ⟨bounds,step⟩ := ext b (by simpa using mem)
  let f := liftLabels x e
  have restoreEq : rename f H = restore (unpack 7 b) T := hrestore
  have card7 : (restore (unpack 7 b) T).card=7 := by rw [←restoreEq,rename,Finset.card_map,size]
  have minD : ∀ v, 7-k ≤ vertexDegree (restore (unpack 7 b) T) v := by
    intro v
    rw [←restoreEq,SmallCoverage.degree_rename]
    exact (by omega : 7-k=vertexDegree H x) ▸ least _
  have maxD : ∀ v, vertexDegree (restore (unpack 7 b) T) v ≤ 28-7*(7-k) := by
    intro v
    rw [←restoreEq,SmallCoverage.degree_rename]
    exact SmallDegree.upper_degree uniform size (fun j => by have := least j; omega) _
  obtain ⟨r,hr,perm,hp⟩ := step _ card7 (restoreEq ▸ deficient_rename f bad)
    (restoreEq ▸ capped_rename cap f) minD maxD (fun _ h => old_in_restore bounds _ h)
    L hL (by omega) marks
  exact ⟨r,hr,f.trans perm,by rw [←rename_trans,restoreEq,hp]⟩

theorem reduce (four : Good 4 Seven.keep4) (five : Good 5 Seven.keep5)
    (H : Family (Fin 8)) (uniform : FourUniform H) (size : H.card=7)
    (bad : HasDeficientExtension H) (low : ∀ v, 2≤vertexDegree H v) (cap : Capped 3 H) :
    Covered H keep.toList := by
  obtain ⟨x,least,upper⟩ := (fourUniform_degree_sum_and_min_degree H uniform).2 (by decide)
  rw [size] at upper
  have hx := low x
  by_cases d : vertexDegree H x=3
  · exact at_degree Seven.keep4 Seven.covers4_any four H uniform size bad cap x least (by omega)
  · exact at_degree Seven.keep5 Seven.covers_five five H uniform size bad cap x least (by omega)

#print axioms reduce

end ThreeProblems.FCExact.CapThree
