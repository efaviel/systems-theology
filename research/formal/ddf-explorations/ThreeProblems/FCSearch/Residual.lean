import FCSearch.Hyper
import FCExact.Catalogue
import FCSearch.FiveFacts

/-! Lifting a verified set of residual extensions through a large deletion catalogue. -/

namespace ThreeProblems.FCSearch.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open ThreeProblems.FCSearch.Clique ThreeProblems.FCSearch.Augment ThreeProblems.FCSearch.Hyper

theorem covered_residual {n : Nat} {H : Family (Fin n)} {allRows residual : List (List Nat)}
    (covered : Covered H allRows) (h : HasDeficientExtension H)
    (other : ∀ row ∈ allRows, row ∉ residual → ¬ HasDeficientExtension (maskFamily n row)) :
    Covered H residual := by
  obtain ⟨row,hr,e,he⟩ := covered
  by_cases hx : row ∈ residual
  · exact ⟨row,hx,e,he⟩
  · have transported := deficient_rename e h
    rw [he] at transported
    exact False.elim ((other row hr hx) transported)

theorem eliminate {n d : Nat} {db : Array Pattern} {pool : Array Nat} {records : List Record}
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    (run : records.all (Hyper.check db (n+1) d pool) = true)
    (old : (records.map (fun r => r.anchor.base)).all (fun a => a.all (fun b => decide (b < 2^n))) = true)
    (positive : ∀ q ∈ db, ¬ HasDeficientExtension (maskFamily q.n q.blocks))
    {H : Family (Fin (n+1))} (uniform : FourUniform H) {x : Fin (n+1)}
    (degree : vertexDegree H x = d) (cov : Covered (deleteVertexFamily x H) (records.map (fun r => r.anchor.base))) :
    ¬ HasDeficientExtension H := by
  intro h
  obtain ⟨row,hrow,e,he⟩ := cov
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨T,hT,ht,eq⟩ := normalized_augmentation x H uniform (maskFamily _ r.anchor.base) e he
  have low := List.all_eq_true.mp old _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have exc := Hyper.normalized positive (List.all_eq_true.mp run _ hr)
    (fun b hb => of_decide_eq_true (List.all_eq_true.mp low b hb)) full (hT.trans degree) ht
  apply exc
  rw [← eq]
  exact deficient_rename _ h

theorem database_positive {db : Array Pattern} {refs : List Five.Source}
    (checked : db.toList.map (fun q => (q.n,q.blocks)) =
      (refs.map Five.materialize).map (fun q => (q.n,q.blocks)))
    (p7 : ∀ r ∈ ThreeProblems.FCExact.Seven.positive, ¬HasDeficientExtension (maskFamily 7 r))
    (p8 : ∀ r ∈ ThreeProblems.FCExact.Eight.positive, ¬HasDeficientExtension (maskFamily 8 r))
    (ps : ∀ r ∈ ThreeProblems.FCBulk.supplement, ¬HasDeficientExtension (maskFamily 8 r))
    (p9 : ∀ i, ¬HasDeficientExtension (maskFamily 9 (FCPositive.ninePatterns i))) :
    ∀ q ∈ db, ¬HasDeficientExtension (maskFamily q.n q.blocks) := by
  intro q hq
  have mem : (q.n,q.blocks) ∈ db.toList.map (fun q => (q.n,q.blocks)) :=
    List.mem_map.mpr ⟨q,by simpa using hq,rfl⟩
  rw [checked] at mem
  obtain ⟨p,hp,he⟩ := List.mem_map.mp mem
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
  have pos : ¬ HasDeficientExtension (maskFamily (Five.materialize s).n (Five.materialize s).blocks) := by
    cases s with
    | seven i => exact p7 _ (Array.getElem_mem i.isLt)
    | eight i => exact p8 _ (Array.getElem_mem i.isLt)
    | supp i => exact ps _ (Array.getElem_mem i.isLt)
    | nine i => exact p9 _
  have inj : Function.Injective (fun t : Pattern => (t.n,t.blocks)) := by
    rintro ⟨n,a⟩ ⟨m,b⟩ eq
    cases eq
    rfl
  rw [← inj he]
  exact pos

end ThreeProblems.FCSearch.Residual


